/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.BDDHP17UniformDetCore

/-!
# Boralevi–van Doornmalen–Draisma–Hochstenbach–Plestenjak: Cartan Lattice and Blokhuis Bounds

This module formalizes Sections 4 and 5 (including the upper-bound half of Theorem 1.3) of
Ada Boralevi, Jasper van Doornmalen, Jan Draisma, Michiel E. Hochstenbach, and Bor Plestenjak,
*"Uniform determinantal representations"*, *SIAM Journal on Applied Algebra and Geometry* **1**
(2017), pp. 415–441 (`doi:10.1137/16M1085656`, `arXiv:1607.04873`).

## Main definitions and results

* **Section 1 (Chains from monomial sets and subspaces, Propositions 4.3 and 5.2):**
  Builds a `ConnectedChain` (from `PNP.BDDHP17UniformDetCore`) from any `ConnectedToZero` finite
  exponent set (sorted by total degree) and from any finite-dimensional `ConnectedToOne` subspace
  over a field, yielding the full subspace and monomial forms of Propositions 4.3 and 5.2.
* **Section 2 (The `A_{n-1}` Cartan lattice, Example 4.4, Theorem 4.5):**
  Constructs the `(n - 1) × (n - 1)` Cartan matrix of type `A_{n-1}` (correcting the type-`A_n`
  slip in the paper), proves `det = n` and exact generation of the index-`n` lattice
  `Λ = {v ∈ ℤ^{n-1} | ∑ (k + 1) v_k ≡ 0 (mod n)}` inline, constructs the connected simplex subset
  `S = S₀ ∪ ⋃ᵢ Sᵢ` with `n · |S| ≤ C(n + d, n) + (n² + n) C(n - 1 + d, n - 1)`, and combines this
  with inequality (4.1) for sharpness of one-dimensional witness representations.
* **Section 4 (Bivariate `2d + 1` and repaired `2d - 1` representations, Examples 5.1 and 5.3):**
  Proves `N*(2, d) ≤ 2d + 1` (Example 5.1) and `N*(2, d) ≤ 2d - 1` for `d ≥ 1` (repaired
  Example 5.3, correcting the `(3, 4) = -1` sign error in Eq. (5.2)), formally refutes the
  printed `d = 4` matrix (`det = p - 2(c₃₀ x³ + c₄₀ x⁴)` and `1233 ≠ 1281` at `(2, 5)`), and
  bridges the `d = 4` representation to `Plestenjak17MinimalDetRepTheorem.sec5Uniform7x7`.
* **Section 5 (Even-`n` split and Blokhuis 2-adic fractal, Theorem 1.3 upper bound):**
  Proves `N*(2m, d) ≤ 2 C(m + d, m) - 1`, constructs Blokhuis's 2-adic bit-splitting sets
  `A₀*, A₁*` in pure `ℕ`, proves `(N*(n, d))² ≤ 36 · 4ⁿ · dⁿ` for all `n ≥ 3, d ≥ 1`, and
  combines the lower and upper bounds into Theorem 1.3 for every `n ≥ 2`.
-/

set_option autoImplicit false

namespace PNP.BDDHP17CartanAndBlokhuisBounds

open scoped BigOperators Matrix
open MvPolynomial
open PNP.BDDHP17UniformDetCore

/-! ## Section 1: Chains from monomial sets and subspaces (Props 4.3 & 5.2) -/

/-- Every polynomial of total degree at most `1` can be written as `C a₀ + ∑ i, C (a₁ i) * X i`. -/
theorem exists_affine_decomp {K : Type*} [CommRing K] {n : ℕ} {p : MvPolynomial (Fin n) K}
    (hp : p ∈ restrictTotalDegree (Fin n) K 1) :
    ∃ (a0 : K) (a1 : Fin n → K), p = C a0 + ∑ i : Fin n, C (a1 i) * X i := by
  classical
  have hdeg : p.totalDegree ≤ 1 := (mem_restrictTotalDegree _ _ _).mp hp
  have hsum := sum_coeff_mul_xpow hdeg
  refine ⟨p.coeff 0, fun i => p.coeff (Finsupp.single i 1), ?_⟩
  rw [← hsum]
  have hsimp : simplex n 1 =
      insert (0 : Fin n → ℕ) (Finset.univ.image fun i : Fin n => (Pi.single i 1 : Fin n → ℕ)) := by
    ext a
    simp only [mem_simplex, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ha
      by_cases h0 : a = 0
      · exact Or.inl h0
      · right
        have hex : ∃ i, a i ≠ 0 := by
          by_contra h
          push Not at h
          exact h0 (funext h)
        obtain ⟨i, hi⟩ := hex
        refine ⟨i, funext fun j => ?_⟩
        by_cases hij : j = i
        · subst hij
          have hle : a j ≤ 1 :=
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans ha
          simp only [Pi.single_eq_same]
          omega
        · have hpair : a i + a j ≤ ∑ t, a t := by
            have := Finset.sum_le_sum_of_subset (f := a)
              (Finset.subset_univ ({i, j} : Finset (Fin n)))
            simpa [Finset.sum_pair (Ne.symm hij)] using this
          simp only [Pi.single_eq_of_ne hij]
          omega
    · rintro (rfl | ⟨i, rfl⟩)
      · simp
      · simp
  have h0not : (0 : Fin n → ℕ) ∉ Finset.univ.image
      (fun i : Fin n => (Pi.single i 1 : Fin n → ℕ)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨i, hi⟩
    have := congrFun hi i
    simp at this
  have hinj : Set.InjOn (fun i : Fin n => (Pi.single i 1 : Fin n → ℕ))
      (Finset.univ : Finset (Fin n)) := by
    intro i _ j _ hij
    by_contra hne
    have h1 := congrFun hij i
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1
    exact one_ne_zero h1
  conv_lhs => rw [← hsum]
  rw [hsimp, Finset.sum_insert h0not, Finset.sum_image hinj]
  have h0eq : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := Finsupp.ext fun _ => rfl
  rw [h0eq, xpow_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hieq : Finsupp.equivFunOnFinite.symm (Pi.single i 1 : Fin n → ℕ) = Finsupp.single i 1 := by
    ext j
    simp [Finsupp.single_apply]
  rw [hieq, xpow_single]

/-- Every element of `F₁ · span(range g)` is an explicit `F₁`-linear combination of `g`. -/
theorem mem_F1_mul_span {K : Type*} [CommRing K] {n : ℕ} {ι : Type*} [Fintype ι]
    (g : ι → MvPolynomial (Fin n) K) {q : MvPolynomial (Fin n) K}
    (hq : q ∈ restrictTotalDegree (Fin n) K 1 * Submodule.span K (Set.range g)) :
    ∃ (a0 : ι → K) (a1 : ι → Fin n → K),
      q = ∑ k : ι, (C (a0 k) + ∑ i : Fin n, C (a1 k i) * X i) * g k := by
  let S : Submodule K (MvPolynomial (Fin n) K) :=
    { carrier := {p | ∃ (a0 : ι → K) (a1 : ι → Fin n → K),
        p = ∑ k : ι, (C (a0 k) + ∑ i : Fin n, C (a1 k i) * X i) * g k}
      zero_mem' := ⟨0, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a0, a1, rfl⟩ ⟨b0, b1, rfl⟩
        refine ⟨a0 + b0, a1 + b1, ?_⟩
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
        ring
      smul_mem' := by
        rintro c _ ⟨a0, a1, rfl⟩
        refine ⟨fun k => c * a0 k, fun k i => c * a1 k i, ?_⟩
        rw [smul_eq_C_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_assoc, mul_add, Finset.mul_sum, map_mul]
        refine congrArg (· * g k) (congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_))
        rw [map_mul, mul_assoc] }
  have hle : restrictTotalDegree (Fin n) K 1 * Submodule.span K (Set.range g) ≤ S := by
    rw [Submodule.mul_le]
    intro ℓ hℓ u hu
    obtain ⟨a0, a1, rfl⟩ := exists_affine_decomp hℓ
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hu
    refine ⟨fun k => a0 * c k, fun k i => a1 i * c k, ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [smul_eq_C_mul, map_mul, add_mul, Finset.sum_mul]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      ring
  exact hle hq

/-- Every `ConnectedToZero` finite set of exponents yields a monomial `ConnectedChain` ordered by
total degree. -/
noncomputable def ConnectedToZero.toChain {K : Type*} [CommRing K] {n : ℕ}
    {S : Finset (Fin n → ℕ)} (hS : ConnectedToZero S) :
    ConnectedChain K n (S.card - 1) := by
  classical
  let leDeg : (Fin n → ℕ) → (Fin n → ℕ) → Bool := fun a b => decide (∑ i, a i ≤ ∑ i, b i)
  let L : List (Fin n → ℕ) := S.toList.mergeSort leDeg
  have hperm : L.Perm S.toList := List.mergeSort_perm S.toList leDeg
  have hlen : L.length = S.card := hperm.length_eq.trans S.length_toList
  have hnodup : L.Nodup := hperm.nodup_iff.mpr S.nodup_toList
  have hmem : ∀ a, a ∈ L ↔ a ∈ S := fun a => hperm.mem_iff.trans Finset.mem_toList
  have hcard : 1 ≤ S.card := Finset.one_le_card.mpr ⟨0, hS.1⟩
  have hcard_eq : S.card - 1 + 1 = S.card := Nat.sub_add_cancel hcard
  have hpair : L.Pairwise (fun a b => ∑ i, a i ≤ ∑ i, b i) := by
    have hp := List.pairwise_mergeSort (le := leDeg)
      (by intro a b c hab hbc; simp only [leDeg, decide_eq_true_eq] at *; omega)
      (by intro a b; simp [leDeg]; omega) S.toList
    exact hp.imp fun h => by simpa [leDeg] using h
  have h0 : L[0]'(by omega) = 0 := by
    obtain ⟨idx, hidx, hLidx⟩ := List.getElem_of_mem ((hmem 0).mpr hS.1)
    by_cases hidx0 : idx = 0
    · subst hidx0; exact hLidx
    · have hle := (List.pairwise_iff_getElem.mp hpair) 0 idx (by omega) hidx (by omega)
      rw [hLidx] at hle
      simp only [Pi.zero_apply, Finset.sum_const_zero, Nat.le_zero] at hle
      funext i
      exact (Finset.sum_eq_zero_iff.mp hle) i (Finset.mem_univ i)
  have hsum_gt_aux : ∀ (β : Fin n → ℕ) (i : Fin n),
      ∑ t, (β + Pi.single i 1 : Fin n → ℕ) t = (∑ t, β t) + 1 := by
    intro β i
    simp [Pi.add_apply, Finset.sum_add_distrib]
  have hpred : ∀ r : Fin (S.card - 1),
      ∃ p : Fin (S.card - 1 + 1) × Fin n,
        p.1.1 < r.1 + 1 ∧ L[r.1 + 1]'(by omega) = L[p.1.1]'(by omega) + Pi.single p.2 1 := by
    intro r
    have hrlt := r.isLt
    have hmemr : L[r.1 + 1]'(by omega) ∈ S := (hmem _).mp (List.getElem_mem _)
    have hner : L[r.1 + 1]'(by omega) ≠ 0 := by
      intro heq
      rw [← h0] at heq
      have := (List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨r.1 + 1, by omega⟩) (a₂ := ⟨0, by omega⟩) heq
      simp at this
    obtain ⟨β, hβS, i, hαβ⟩ := hS.2 _ hmemr hner
    obtain ⟨j, hj, hLj⟩ := List.getElem_of_mem ((hmem β).mpr hβS)
    have hsum_gt : ∑ t, L[j] t < ∑ t, (L[r.1 + 1]'(by omega)) t := by
      rw [hαβ, hLj, hsum_gt_aux]
      omega
    have hjlt : j < r.1 + 1 := by
      by_contra hge
      push Not at hge
      rcases lt_or_eq_of_le hge with hlt | heq
      · have hle := (List.pairwise_iff_getElem.mp hpair) (r.1 + 1) j (by omega) hj hlt
        omega
      · subst heq
        omega
    refine ⟨(⟨j, by omega⟩, i), hjlt, ?_⟩
    simpa [hLj] using hαβ
  let choosePred := fun r : Fin (S.card - 1) => Classical.choose (hpred r)
  have hchoose := fun r : Fin (S.card - 1) => Classical.choose_spec (hpred r)
  exact
    { f := fun k => xpow K (L[k.1]'(by have := k.isLt; omega))
      c0 := fun _ _ => 0
      c1 := fun r k i => if k = (choosePred r).1 ∧ i = (choosePred r).2 then 1 else 0
      f_zero := by simp [h0]
      c0_eq_zero := fun _ _ _ => rfl
      c1_eq_zero := fun r k i hk => by
        have hlt : (choosePred r).1.1 < r.1 + 1 := (hchoose r).1
        have hne : k ≠ (choosePred r).1 := fun h => by
          have := congrArg Fin.val h
          omega
        simp [hne]
      f_succ := fun r => by
        have hstep := (hchoose r).2
        rw [Finset.sum_eq_single (choosePred r).1]
        · rw [Finset.sum_eq_single (choosePred r).2]
          · simp only [map_zero, true_and, ite_true, map_one, one_mul, zero_add]
            rw [← xpow_single, ← xpow_add, add_comm (Pi.single (choosePred r).2 1)]
            exact congrArg (xpow K) hstep
          · intro i _ hi
            simp [hi]
          · intro h
            exact absurd (Finset.mem_univ _) h
        · intro k _ hk
          simp [hk]
        · intro h
          exact absurd (Finset.mem_univ _) h }

/-- Every monomial `x^α` for `α ∈ S` occurs in the chain `hS.toChain K`. -/
theorem ConnectedToZero.mem_range_toChain {K : Type*} [CommRing K] {n : ℕ}
    {S : Finset (Fin n → ℕ)} (hS : ConnectedToZero S) {a : Fin n → ℕ} (ha : a ∈ S) :
    ∃ k : Fin (S.card - 1 + 1), (ConnectedToZero.toChain (K := K) hS).f k = xpow K a := by
  classical
  let leDeg : (Fin n → ℕ) → (Fin n → ℕ) → Bool := fun a b => decide (∑ i, a i ≤ ∑ i, b i)
  let L : List (Fin n → ℕ) := S.toList.mergeSort leDeg
  have hperm : L.Perm S.toList := List.mergeSort_perm S.toList leDeg
  have hlen : L.length = S.card := hperm.length_eq.trans S.length_toList
  have hcard : 1 ≤ S.card := Finset.one_le_card.mpr ⟨0, hS.1⟩
  have hmem : a ∈ L := hperm.mem_iff.mpr (Finset.mem_toList.mpr ha)
  obtain ⟨idx, hidx, hLidx⟩ := List.getElem_of_mem hmem
  refine ⟨⟨idx, by omega⟩, ?_⟩
  change xpow K (L[idx]'hidx) = xpow K a
  rw [hLidx]

/-- The monomial span of a `ConnectedToZero` set is `ConnectedToOne` (Definition 4.1). -/
theorem ConnectedToZero.connectedToOne {K : Type*} [CommRing K] {n : ℕ}
    {S : Finset (Fin n → ℕ)} (hS : ConnectedToZero S) :
    ConnectedToOne (monomialSpan K S) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [← xpow_zero K n]
    exact Submodule.subset_span ⟨0, hS.1, rfl⟩
  · intro e p hp
    have hpV : p ∈ monomialSpan K S := hp.1
    have hpD : p.totalDegree ≤ e + 1 := (mem_restrictTotalDegree _ _ _).mp hp.2
    -- Every monomial in `p.support` lies in `S` (by linear independence of monomials).
    have hsupp : ∀ m ∈ p.support, (⇑m : Fin n → ℕ) ∈ S := by
      let suppSub : Submodule K (MvPolynomial (Fin n) K) :=
        { carrier := {q | ∀ m ∈ q.support, (⇑m : Fin n → ℕ) ∈ S}
          zero_mem' := by intro m hm; simp at hm
          add_mem' := by
            intro q1 q2 h1 h2 m hm
            rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
            · exact h1 m h
            · exact h2 m h
          smul_mem' := by
            intro c q hq m hm
            have hm' : m ∈ q.support := by
              rw [MvPolynomial.mem_support_iff] at hm ⊢
              intro h0
              exact hm (by rw [MvPolynomial.coeff_smul, h0, smul_zero])
            exact hq m hm' }
      have hsub : monomialSpan K S ≤ suppSub := by
        rw [monomialSpan, Submodule.span_le]
        rintro _ ⟨a, ha, rfl⟩ m hm
        rw [xpow_eq_monomial] at hm
        have hmeq : m = Finsupp.equivFunOnFinite.symm a := by
          have := MvPolynomial.support_monomial_subset hm
          simpa using this
        subst hmeq
        simpa using ha
      exact hsub hpV
    rw [← p.support_sum_monomial_coeff]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hmS : (⇑m : Fin n → ℕ) ∈ S := hsupp m hm
    have hmdeg : ∑ i, m i ≤ e + 1 := by
      have h := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
      exact h.trans hpD
    have hmon : monomial m (p.coeff m) = p.coeff m • xpow K (⇑m : Fin n → ℕ) := by
      rw [xpow_eq_monomial, smul_monomial, smul_eq_mul, mul_one,
        show Finsupp.equivFunOnFinite.symm (⇑m : Fin n → ℕ) = m from Finsupp.ext fun _ => rfl]
    rw [hmon]
    refine Submodule.smul_mem _ _ ?_
    by_cases hm0 : (⇑m : Fin n → ℕ) = 0
    · rw [hm0, xpow_zero, ← one_mul (1 : MvPolynomial (Fin n) K)]
      refine Submodule.mul_mem_mul ((mem_restrictTotalDegree _ _ _).mpr (by simp)) ⟨?_, ?_⟩
      · rw [← xpow_zero K n]
        exact Submodule.subset_span ⟨0, hS.1, rfl⟩
      · exact (mem_restrictTotalDegree _ _ _).mpr (by simp)
    · obtain ⟨β, hβS, i, hβeq⟩ := hS.2 _ hmS hm0
      rw [hβeq, xpow_add, xpow_single, mul_comm (xpow K β) (X i)]
      have hX1 : (X i : MvPolynomial (Fin n) K) ∈ restrictTotalDegree (Fin n) K 1 :=
        (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_monomial_le _ _).trans (by simp))
      have hβdeg : (xpow K β).totalDegree ≤ e := by
        rw [xpow_eq_monomial]
        refine (totalDegree_monomial_le _ _).trans ?_
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        have hsum : ∑ t, m t = (∑ t, β t) + 1 := by
          have := congrArg (fun f : Fin n → ℕ => ∑ t, f t) hβeq
          simpa [Pi.add_apply, Finset.sum_add_distrib] using this
        change ∑ t, β t ≤ e
        omega
      exact Submodule.mul_mem_mul hX1
        ⟨Submodule.subset_span ⟨β, hβS, rfl⟩, (mem_restrictTotalDegree _ _ _).mpr hβdeg⟩

/-- **Proposition 4.3 (monomial-set form).**  If `S ⊆ ℕⁿ` is connected to `0` and every exponent
in `Δ_d` equals `β` or `β + eᵢ` for some `β ∈ S`, then there exists a uniform determinantal
representation of size `|S|` whose `M₀` has a zero row. -/
theorem prop43_of_connectedToZero {K : Type*} [CommRing K] {n d : ℕ}
    {S : Finset (Fin n → ℕ)} (hS : ConnectedToZero S)
    (hcov : ∀ a ∈ simplex n d, ∃ β ∈ S, a = β ∨ ∃ i : Fin n, a = β + Pi.single i 1) :
    ∃ (rep : UniformDetRep K n d (Fin S.card)) (i0 : Fin S.card),
      (∀ j, rep.A0 i0 j = 0) ∧ (∀ i j, rep.A i i0 j = 0) := by
  classical
  have hcard : 1 ≤ S.card := Finset.one_le_card.mpr ⟨0, hS.1⟩
  let ch := ConnectedToZero.toChain (K := K) hS
  have hpick : ∀ a, a ∈ simplex n d →
      ∃ p : Fin (S.card - 1 + 1) × Option (Fin n),
        (match p.2 with | none => 1 | some i => X i) * ch.f p.1 = xpow K a := by
    intro a ha
    obtain ⟨β, hβS, hcase⟩ := hcov a ha
    obtain ⟨k, hk⟩ := ConnectedToZero.mem_range_toChain (K := K) hS hβS
    rcases hcase with rfl | ⟨i, rfl⟩
    · refine ⟨(k, none), ?_⟩
      dsimp only [ch]
      rw [one_mul, hk]
    · refine ⟨(k, some i), ?_⟩
      dsimp only [ch]
      rw [hk, xpow_add, xpow_single, mul_comm]
  let l0 : (Fin n → ℕ) → Fin (S.card - 1 + 1) → K := fun a k =>
    if ha : a ∈ simplex n d then
      if (Classical.choose (hpick a ha)).1 = k ∧ (Classical.choose (hpick a ha)).2 = none then 1
      else 0
    else 0
  let l1 : (Fin n → ℕ) → Fin (S.card - 1 + 1) → Fin n → K := fun a k i =>
    if ha : a ∈ simplex n d then
      if (Classical.choose (hpick a ha)).1 = k ∧ (Classical.choose (hpick a ha)).2 = some i then 1
      else 0
    else 0
  have hcov_ch : ∀ a ∈ simplex n d,
      ∑ k : Fin (S.card - 1 + 1), (C (l0 a k) + ∑ i, C (l1 a k i) * X i) * ch.f k =
        xpow K a := by
    intro a ha
    let p := Classical.choose (hpick a ha)
    have hp : (match p.2 with | none => 1 | some i => X i) * ch.f p.1 = xpow K a :=
      Classical.choose_spec (hpick a ha)
    rw [Finset.sum_eq_single p.1]
    · cases hopt : p.2 with
      | none =>
        simp only [l0, l1, ha, dite_true, p, hopt, and_true, ite_true, map_one,
          reduceCtorEq, and_false, ite_false, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
        simpa [hopt] using hp
      | some i =>
        simp only [l0, l1, ha, dite_true, p, hopt, reduceCtorEq, and_false, ite_false, map_zero,
          zero_add, true_and, Option.some.injEq]
        rw [Finset.sum_eq_single i]
        · simp only [ite_true, map_one, one_mul]
          simpa [hopt] using hp
        · intro j _ hj
          simp [Ne.symm hj]
        · intro h
          exact absurd (Finset.mem_univ _) h
    · intro k _ hk
      have hne : p.1 ≠ k := Ne.symm hk
      simp [l0, l1, ha, p, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  let rep0 := ch.toOneFactorRep l0 l1 hcov_ch
  let e : Fin (S.card - 1 + 1) ≃ Fin S.card := finCongr (Nat.sub_add_cancel hcard)
  refine ⟨rep0.reindex e, e 0, ?_, ?_⟩
  · intro j
    change rep0.A0 (e.symm (e 0)) (e.symm j) = 0
    rw [Equiv.symm_apply_apply]
    exact (ch.toOneFactorRep_row_zero l0 l1 hcov_ch).1 (e.symm j)
  · intro i j
    change rep0.A i (e.symm (e 0)) (e.symm j) = 0
    rw [Equiv.symm_apply_apply]
    exact (ch.toOneFactorRep_row_zero l0 l1 hcov_ch).2 i (e.symm j)

/-- **Proposition 5.2 (monomial-set form).**  If `S, T ⊆ ℕⁿ` are connected to `0` and every
exponent in `Δ_d` equals `β + γ` or `β + γ + eᵢ` with `β ∈ S`, `γ ∈ T`, then there exists a
uniform determinantal representation of size `|S| + |T| - 1` (hence
`N*(n, d) ≤ |S| + |T| - 1`). -/
theorem prop52_of_connectedToZero {K : Type*} [CommRing K] {n d : ℕ}
    {S T : Finset (Fin n → ℕ)} (hS : ConnectedToZero S) (hT : ConnectedToZero T)
    (hcov : ∀ a ∈ simplex n d,
      ∃ β ∈ S, ∃ γ ∈ T, a = β + γ ∨ ∃ i : Fin n, a = β + γ + Pi.single i 1) :
    HasUniformDetRep K n d (S.card + T.card - 1) := by
  classical
  have hScard : 1 ≤ S.card := Finset.one_le_card.mpr ⟨0, hS.1⟩
  have hTcard : 1 ≤ T.card := Finset.one_le_card.mpr ⟨0, hT.1⟩
  let chS := ConnectedToZero.toChain (K := K) hS
  let chT := ConnectedToZero.toChain (K := K) hT
  have hpick : ∀ a, a ∈ simplex n d →
      ∃ p : Fin (T.card - 1 + 1) × Fin (S.card - 1 + 1) × Option (Fin n),
        (match p.2.2 with | none => 1 | some i => X i) * chT.f p.1 * chS.f p.2.1 = xpow K a := by
    intro a ha
    obtain ⟨β, hβS, γ, hγT, hcase⟩ := hcov a ha
    obtain ⟨c, hc⟩ := ConnectedToZero.mem_range_toChain (K := K) hS hβS
    obtain ⟨r, hr⟩ := ConnectedToZero.mem_range_toChain (K := K) hT hγT
    rcases hcase with rfl | ⟨i, rfl⟩
    · refine ⟨(r, c, none), ?_⟩
      rw [hr, hc, one_mul, ← xpow_add, add_comm]
    · refine ⟨(r, c, some i), ?_⟩
      rw [hr, hc, xpow_add, xpow_add, xpow_single]
      ring
  let l0 : (Fin n → ℕ) → Fin (T.card - 1 + 1) → Fin (S.card - 1 + 1) → K := fun a r c =>
    if ha : a ∈ simplex n d then
      if (Classical.choose (hpick a ha)).1 = r ∧ (Classical.choose (hpick a ha)).2.1 = c ∧
          (Classical.choose (hpick a ha)).2.2 = none then 1 else 0
    else 0
  let l1 : (Fin n → ℕ) → Fin (T.card - 1 + 1) → Fin (S.card - 1 + 1) → Fin n → K :=
    fun a r c i =>
      if ha : a ∈ simplex n d then
        if (Classical.choose (hpick a ha)).1 = r ∧ (Classical.choose (hpick a ha)).2.1 = c ∧
            (Classical.choose (hpick a ha)).2.2 = some i then 1 else 0
      else 0
  have hcov_ch : ∀ a ∈ simplex n d,
      ∑ r : Fin (T.card - 1 + 1), ∑ c : Fin (S.card - 1 + 1),
        (C (l0 a r c) + ∑ i, C (l1 a r c i) * X i) * chT.f r * chS.f c = xpow K a := by
    intro a ha
    let p := Classical.choose (hpick a ha)
    have hp : (match p.2.2 with | none => 1 | some i => X i) * chT.f p.1 * chS.f p.2.1 =
        xpow K a := Classical.choose_spec (hpick a ha)
    rw [Finset.sum_eq_single p.1]
    · rw [Finset.sum_eq_single p.2.1]
      · cases hopt : p.2.2 with
        | none =>
          simp only [l0, l1, ha, dite_true, p, hopt, true_and, ite_true, map_one, reduceCtorEq,
            ite_false, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
          simpa [hopt] using hp
        | some i =>
          simp only [l0, l1, ha, dite_true, p, hopt, true_and, reduceCtorEq, ite_false, map_zero,
            zero_add, Option.some.injEq]
          rw [Finset.sum_eq_single i]
          · simp only [ite_true, map_one, one_mul]
            simpa [hopt] using hp
          · intro j _ hj
            simp [Ne.symm hj]
          · intro h
            exact absurd (Finset.mem_univ _) h
      · intro c _ hc
        have hne : p.2.1 ≠ c := Ne.symm hc
        simp [l0, l1, ha, p, hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro r _ hr
      refine Finset.sum_eq_zero fun c _ => ?_
      have hne : p.1 ≠ r := Ne.symm hr
      simp [l0, l1, ha, p, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  let rep0 := ConnectedChain.toTwoFactorRep chS chT l0 l1 hcov_ch
  let e : Fin (S.card - 1 + 1 + (T.card - 1)) ≃ Fin (S.card + T.card - 1) :=
    finCongr (by omega)
  exact ⟨rep0.reindex e⟩

private theorem exists_finite_basis_vec {K : Type*} [Field K] {M : Type*} [AddCommGroup M]
    [Module K M] (W : Submodule K M) [Module.Finite K W] :
    ∃ (s : ℕ) (u : Fin s → M), LinearIndependent K u ∧ Submodule.span K (Set.range u) = W := by
  have : Module.Free K W := Module.Free.of_divisionRing K W
  let b := Module.finBasis K W
  refine ⟨Module.finrank K W, fun j => (b j).1, ?_, ?_⟩
  · refine Fintype.linearIndependent_iff.mpr fun g hg j => ?_
    have h0 : ∑ i, g i • b i = 0 := Subtype.ext (by
      simpa [AddSubmonoidClass.coe_finsetSum] using hg)
    exact Fintype.linearIndependent_iff.mp b.linearIndependent g h0 j
  · refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact (b j).2
    · intro x hx
      have hmem : (⟨x, hx⟩ : W) ∈ Submodule.span K (Set.range b) := by
        rw [b.span_eq]; exact Submodule.mem_top
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hmem
      have hx_eq : x = ∑ j, c j • (b j).1 := by
        have := congrArg Subtype.val hc
        simpa [AddSubmonoidClass.coe_finsetSum] using this.symm
      rw [hx_eq]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private theorem exists_chain_step {K : Type*} [Field K] {n t : ℕ}
    {Ve Ve1 : Submodule K (MvPolynomial (Fin n) K)} [Module.Finite K Ve1]
    (hle : Ve ≤ Ve1) (hstep : Ve1 ≤ restrictTotalDegree (Fin n) K 1 * Ve)
    (ch : ConnectedChain K n t) (hli : LinearIndependent K ch.f)
    (hspan : Submodule.span K (Set.range ch.f) = Ve) :
    ∃ (s : ℕ) (ch' : ConnectedChain K n (t + s)),
      LinearIndependent K ch'.f ∧ Submodule.span K (Set.range ch'.f) = Ve1 := by
  classical
  let U : Submodule K Ve1 := Ve.comap Ve1.subtype
  obtain ⟨W0, hUW0⟩ := Submodule.exists_isCompl U
  let W : Submodule K (MvPolynomial (Fin n) K) := W0.map Ve1.subtype
  have hW_le : W ≤ Ve1 := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have hVW_disj : Ve ⊓ W = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hxV, ⟨y, hyW0, rfl⟩⟩
    have hy : y ∈ U ⊓ W0 := ⟨hxV, hyW0⟩
    rw [hUW0.inf_eq_bot, Submodule.mem_bot] at hy
    exact congrArg Subtype.val hy
  have hVW_sup : Ve ⊔ W = Ve1 := by
    refine le_antisymm (sup_le hle hW_le) fun x hx => ?_
    have hmem : (⟨x, hx⟩ : Ve1) ∈ U ⊔ W0 := by
      rw [hUW0.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨u, hu, w, hw, hsum⟩ := Submodule.mem_sup.mp hmem
    exact Submodule.mem_sup.mpr ⟨u.1, hu, w.1, ⟨w, hw, rfl⟩, congrArg Subtype.val hsum⟩
  have : Module.Finite K W :=
    Module.Finite.of_injective (Submodule.inclusion hW_le) (Submodule.inclusion_injective _)
  obtain ⟨s, u, hu_li, hu_span⟩ := exists_finite_basis_vec W
  have hu_mem : ∀ j : Fin s, u j ∈ W := fun j => by
    rw [← hu_span]; exact Submodule.subset_span ⟨j, rfl⟩
  have hnew : ∀ j : Fin s,
      ∃ (a0 : Fin (t + 1) → K) (a1 : Fin (t + 1) → Fin n → K),
        u j = ∑ k : Fin (t + 1), (C (a0 k) + ∑ i, C (a1 k i) * X i) * ch.f k := by
    intro j
    have hj : u j ∈ restrictTotalDegree (Fin n) K 1 * Submodule.span K (Set.range ch.f) := by
      rw [hspan]
      exact hstep (hW_le (hu_mem j))
    exact mem_F1_mul_span ch.f hj
  let f' : Fin (t + s + 1) → MvPolynomial (Fin n) K := fun k =>
    if hk : k.1 < t + 1 then ch.f ⟨k.1, hk⟩ else u ⟨k.1 - (t + 1), by omega⟩
  let c0' : Fin (t + s) → Fin (t + s + 1) → K := fun r k =>
    if hr : r.1 < t then
      if hk : k.1 < t + 1 then ch.c0 ⟨r.1, hr⟩ ⟨k.1, hk⟩ else 0
    else
      if hk : k.1 < t + 1 then (Classical.choose (hnew ⟨r.1 - t, by omega⟩)) ⟨k.1, hk⟩ else 0
  let c1' : Fin (t + s) → Fin (t + s + 1) → Fin n → K := fun r k i =>
    if hr : r.1 < t then
      if hk : k.1 < t + 1 then ch.c1 ⟨r.1, hr⟩ ⟨k.1, hk⟩ i else 0
    else
      if hk : k.1 < t + 1 then
        (Classical.choose (Classical.choose_spec (hnew ⟨r.1 - t, by omega⟩))) ⟨k.1, hk⟩ i
      else 0
  have hsum_cut : ∀ (g0 : Fin (t + 1) → K) (g1 : Fin (t + 1) → Fin n → K),
      (∑ k : Fin (t + s + 1),
        (C (if hk : k.1 < t + 1 then g0 ⟨k.1, hk⟩ else 0) +
          ∑ i, C (if hk : k.1 < t + 1 then g1 ⟨k.1, hk⟩ i else 0) * X i) * f' k) =
      ∑ k : Fin (t + 1), (C (g0 k) + ∑ i, C (g1 k i) * X i) * ch.f k := by
    intro g0 g1
    rw [← Finset.sum_subset
        (s₁ := Finset.univ.filter fun k : Fin (t + s + 1) => k.1 < t + 1)
        (Finset.filter_subset _ _)]
    · refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab
        exact Fin.ext (congrArg (fun x : Fin (t + 1) => x.1) hab)
      · intro k _
        have hklt := k.isLt
        exact ⟨⟨k.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext rfl⟩
      · intro k hk
        have hk1 : k.1 < t + 1 := (Finset.mem_filter.mp hk).2
        simp only [f', hk1, dite_true]
    · intro k _ hnk
      have hkge : ¬ k.1 < t + 1 := fun h => hnk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [hkge]
  let ch' : ConnectedChain K n (t + s) :=
    { f := f'
      c0 := c0'
      c1 := c1'
      f_zero := by simp [f', ch.f_zero]
      c0_eq_zero := fun r k hk => by
        simp only [c0']
        by_cases hr : r.1 < t
        · by_cases hk1 : k.1 < t + 1
          · simp [hr, hk1, ch.c0_eq_zero ⟨r.1, hr⟩ ⟨k.1, hk1⟩ (by dsimp; omega)]
          · simp [hr, hk1]
        · have hk1 : ¬ k.1 < t + 1 := by omega
          simp [hr, hk1]
      c1_eq_zero := fun r k i hk => by
        simp only [c1']
        by_cases hr : r.1 < t
        · by_cases hk1 : k.1 < t + 1
          · simp [hr, hk1, ch.c1_eq_zero ⟨r.1, hr⟩ ⟨k.1, hk1⟩ i (by dsimp; omega)]
          · simp [hr, hk1]
        · have hk1 : ¬ k.1 < t + 1 := by omega
          simp [hr, hk1]
      f_succ := fun r => by
        by_cases hr : r.1 < t
        · have hrf : f' r.succ = ch.f (⟨r.1, hr⟩ : Fin t).succ := by
            simp [f', hr]
          rw [hrf, ch.f_succ ⟨r.1, hr⟩, ← hsum_cut]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [c0', c1', hr]
        · have hrlt := r.isLt
          have hnot : ¬ r.succ.1 < t + 1 := by simp; omega
          have hrf : f' r.succ = u ⟨r.1 - t, by omega⟩ := by
            simp only [f', hnot, dite_false]
            congr 1
            ext; simp
          have hspec := Classical.choose_spec (Classical.choose_spec (hnew ⟨r.1 - t, by omega⟩))
          rw [hrf, hspec, ← hsum_cut]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [c0', c1', hr] }
  refine ⟨s, ch', ?_, ?_⟩
  · refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
    have hsplit : (∑ k : Fin (t + s + 1), g k • f' k) =
        (∑ k : Fin (t + 1), g ⟨k.1, by omega⟩ • ch.f k) +
          (∑ j : Fin s, g ⟨t + 1 + j.1, by omega⟩ • u j) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Fin (t + s + 1) => k.1 < t + 1)]
      congr 1
      · refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ hab
          exact Fin.ext (congrArg (fun x : Fin (t + 1) => x.1) hab)
        · intro k _
          have hklt := k.isLt
          exact ⟨⟨k.1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext rfl⟩
        · intro k hk
          have hk1 : k.1 < t + 1 := (Finset.mem_filter.mp hk).2
          simp only [f', hk1, dite_true]
      · refine Finset.sum_bij (fun k hk => ⟨k.1 - (t + 1), by
          have := (Finset.mem_filter.mp hk).2; have := k.isLt; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb hab
          have ha1 := (Finset.mem_filter.mp ha).2
          have hb1 := (Finset.mem_filter.mp hb).2
          have hv := congrArg (fun x : Fin s => x.1) hab
          dsimp at hv
          exact Fin.ext (by omega)
        · intro j _
          have hjlt := j.isLt
          refine ⟨⟨t + 1 + j.1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
          ext; simp
        · intro k hk
          have hk1 : ¬ k.1 < t + 1 := (Finset.mem_filter.mp hk).2
          have hkeq : (⟨t + 1 + (k.1 - (t + 1)), by omega⟩ : Fin (t + s + 1)) = k :=
            Fin.ext (by dsimp; omega)
          simp only [f', hk1, dite_false, hkeq]
    change ∑ k : Fin (t + s + 1), g k • f' k = 0 at hg
    rw [hsplit] at hg
    let u0 : MvPolynomial (Fin n) K := ∑ k : Fin (t + 1), g ⟨k.1, by omega⟩ • ch.f k
    let w0 : MvPolynomial (Fin n) K := ∑ j : Fin s, g ⟨t + 1 + j.1, by omega⟩ • u j
    have hu0 : u0 ∈ Ve := by
      rw [← hspan]
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have hw0_in_W : w0 ∈ W := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hu_mem j)
    have hw0_in_Ve : w0 ∈ Ve := by
      have heq : w0 = -u0 := eq_neg_of_add_eq_zero_right hg
      rw [heq]
      exact Ve.neg_mem hu0
    have hw0_zero : w0 = 0 := by
      have hmem_bot : w0 ∈ Ve ⊓ W := ⟨hw0_in_Ve, hw0_in_W⟩
      rwa [hVW_disj, Submodule.mem_bot] at hmem_bot
    have hgW : ∀ j : Fin s, g ⟨t + 1 + j.1, by omega⟩ = 0 :=
      fun j => Fintype.linearIndependent_iff.mp hu_li _ hw0_zero j
    have hu0_zero : u0 = 0 := by
      change u0 + w0 = 0 at hg
      rwa [hw0_zero, add_zero] at hg
    have hgU : ∀ k : Fin (t + 1), g ⟨k.1, by omega⟩ = 0 :=
      fun k => Fintype.linearIndependent_iff.mp hli _ hu0_zero k
    intro k
    by_cases hk : k.1 < t + 1
    · exact hgU ⟨k.1, hk⟩
    · have hkeq : (⟨t + 1 + (k.1 - (t + 1)), by omega⟩ : Fin (t + s + 1)) = k :=
        Fin.ext (by dsimp; omega)
      rw [← hkeq]
      exact hgW ⟨k.1 - (t + 1), by omega⟩
  · refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      change f' k ∈ Ve1
      simp only [f']
      by_cases hk : k.1 < t + 1
      · simp only [hk, dite_true]
        have hmem : ch.f ⟨k.1, hk⟩ ∈ Ve := by
          rw [← hspan]
          exact Submodule.subset_span ⟨⟨k.1, hk⟩, rfl⟩
        exact hle hmem
      · simp only [hk, dite_false]
        exact hW_le (hu_mem ⟨k.1 - (t + 1), by omega⟩)
    · rw [← hVW_sup, sup_le_iff, ← hspan, ← hu_span]
      refine ⟨Submodule.span_mono ?_, Submodule.span_mono ?_⟩
      · rintro _ ⟨k, rfl⟩
        have hklt := k.isLt
        exact ⟨⟨k.1, by omega⟩, by simp only [ch', f', hklt, dite_true]⟩
      · rintro _ ⟨j, rfl⟩
        refine ⟨⟨t + 1 + j.1, by omega⟩, ?_⟩
        have hnot : ¬ t + 1 + j.1 < t + 1 := by omega
        simp only [ch', f', hnot, dite_false]
        congr 1
        ext; simp

/-- **Subspace chain existence.**  Every finite-dimensional subspace `V ⊆ K[x₁, …, xₙ]` over a
field `K` that is connected to `1` has positive dimension and admits a `ConnectedChain` whose
entries form a `K`-basis of `V`. -/
theorem ConnectedToOne.exists_chain {K : Type*} [Field K] {n : ℕ}
    (V : Submodule K (MvPolynomial (Fin n) K)) [Module.Finite K V] (hV : ConnectedToOne V) :
    1 ≤ Module.finrank K V ∧
      ∃ ch : ConnectedChain K n (Module.finrank K V - 1),
        Submodule.span K (Set.range ch.f) = V := by
  classical
  have h1V : 1 ≤ Module.finrank K V := by
    rw [Nat.succ_le_iff, Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨1, hV.1⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩
  have hstep : ∀ e : ℕ, ∃ (t : ℕ) (ch : ConnectedChain K n t),
      LinearIndependent K ch.f ∧
        Submodule.span K (Set.range ch.f) = V ⊓ restrictTotalDegree (Fin n) K e := by
    intro e
    induction e with
    | zero =>
      refine ⟨0,
        { f := fun _ => 1
          c0 := fun r => r.elim0
          c1 := fun r => r.elim0
          f_zero := rfl
          c0_eq_zero := fun r => r.elim0
          c1_eq_zero := fun r => r.elim0
          f_succ := fun r => r.elim0 }, ?_, ?_⟩
      · refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
        have hi : i = 0 := Fin.ext (by omega)
        subst hi
        have h1 : g 0 • (1 : MvPolynomial (Fin n) K) = 0 := by simpa using hg
        rw [smul_eq_C_mul, mul_one] at h1
        exact C_eq_zero.mp h1
      · refine le_antisymm ?_ ?_
        · rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          exact ⟨hV.1, (mem_restrictTotalDegree _ _ _).mpr (by simp)⟩
        · intro p hp
          have hdeg : p.totalDegree ≤ 0 := (mem_restrictTotalDegree _ _ _).mp hp.2
          have hp0 : p = C (p.coeff 0) := by
            have hs := sum_coeff_mul_xpow hdeg
            have hsimp : simplex n 0 = {(0 : Fin n → ℕ)} := by
              ext a
              simp only [mem_simplex, Finset.mem_singleton, Nat.le_zero, Finset.sum_eq_zero_iff,
                Finset.mem_univ, forall_true_left]
              exact ⟨fun h => funext h, fun h i => by simp [h]⟩
            rw [hsimp, Finset.sum_singleton, xpow_zero, mul_one] at hs
            have h0eq : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 :=
              Finsupp.ext fun _ => rfl
            rw [h0eq] at hs
            exact hs.symm
          rw [hp0, ← mul_one (C (p.coeff 0)), ← smul_eq_C_mul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    | succ e ih =>
      obtain ⟨t, ch, hli, hspan⟩ := ih
      have : Module.Finite K (↥(V ⊓ restrictTotalDegree (Fin n) K (e + 1))) :=
        Module.Finite.of_injective
          (Submodule.inclusion (inf_le_left : V ⊓ restrictTotalDegree (Fin n) K (e + 1) ≤ V))
          (Submodule.inclusion_injective _)
      have hle : V ⊓ restrictTotalDegree (Fin n) K e ≤
          V ⊓ restrictTotalDegree (Fin n) K (e + 1) :=
        inf_le_inf_left V fun p hp => (mem_restrictTotalDegree _ _ _).mpr
          (((mem_restrictTotalDegree _ _ _).mp hp).trans (Nat.le_succ e))
      obtain ⟨s, ch', hli', hspan'⟩ := exists_chain_step hle (hV.2 e) ch hli hspan
      exact ⟨t + s, ch', hli', hspan'⟩
  let bV := Module.finBasis K V
  let D : ℕ := Finset.univ.sup fun i => (bV i).1.totalDegree
  have hVD : V ≤ restrictTotalDegree (Fin n) K D := by
    intro p hp
    have hp_span : (⟨p, hp⟩ : V) ∈ Submodule.span K (Set.range bV) := by
      rw [bV.span_eq]; exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hp_span
    have hp_eq : p = ∑ i, c i • (bV i).1 := by
      have := congrArg Subtype.val hc
      simpa [AddSubmonoidClass.coe_finsetSum] using this.symm
    rw [hp_eq]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact (mem_restrictTotalDegree _ _ _).mpr (Finset.le_sup (f := fun i => (bV i).1.totalDegree)
      (Finset.mem_univ i))
  obtain ⟨t, ch, hli, hspan⟩ := hstep D
  rw [inf_eq_left.mpr hVD] at hspan
  have hdim : t + 1 = Module.finrank K V := by
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  have ht : t = Module.finrank K V - 1 := by omega
  subst ht
  exact ⟨h1V, ch, hspan⟩

/-- **Proposition 4.3 (general subspace form).**  If `V ⊆ K[x₁, …, xₙ]` is a finite-dimensional
subspace connected to `1` over a field `K` with `F₁ · V ⊇ F_d`, then there exists a uniform
determinantal representation of size `dim V` whose `M₀` has a zero row. -/
theorem prop43_subspace {K : Type*} [Field K] {n d : ℕ}
    (V : Submodule K (MvPolynomial (Fin n) K)) [Module.Finite K V]
    (hV : ConnectedToOne V)
    (hcov : restrictTotalDegree (Fin n) K d ≤ restrictTotalDegree (Fin n) K 1 * V) :
    ∃ (rep : UniformDetRep K n d (Fin (Module.finrank K V))) (i0 : Fin (Module.finrank K V)),
      (∀ j, rep.A0 i0 j = 0) ∧ (∀ i j, rep.A i i0 j = 0) := by
  classical
  obtain ⟨h1V, ch, hspan⟩ := ConnectedToOne.exists_chain V hV
  have hpick : ∀ a, a ∈ simplex n d →
      ∃ (a0 : Fin (Module.finrank K V - 1 + 1) → K)
        (a1 : Fin (Module.finrank K V - 1 + 1) → Fin n → K),
        xpow K a = ∑ k, (C (a0 k) + ∑ i, C (a1 k i) * X i) * ch.f k := by
    intro a ha
    have hdeg : (xpow K a).totalDegree ≤ d := by
      rw [xpow_eq_monomial]
      refine (totalDegree_monomial_le _ _).trans ?_
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact mem_simplex.mp ha
    have hmem : xpow K a ∈ restrictTotalDegree (Fin n) K 1 * Submodule.span K (Set.range ch.f) := by
      rw [hspan]
      exact hcov ((mem_restrictTotalDegree _ _ _).mpr hdeg)
    exact mem_F1_mul_span ch.f hmem
  let l0 : (Fin n → ℕ) → Fin (Module.finrank K V - 1 + 1) → K := fun a =>
    if ha : a ∈ simplex n d then Classical.choose (hpick a ha) else 0
  let l1 : (Fin n → ℕ) → Fin (Module.finrank K V - 1 + 1) → Fin n → K := fun a =>
    if ha : a ∈ simplex n d then Classical.choose (Classical.choose_spec (hpick a ha)) else 0
  have hcov_ch : ∀ a ∈ simplex n d,
      ∑ k, (C (l0 a k) + ∑ i, C (l1 a k i) * X i) * ch.f k = xpow K a := by
    intro a ha
    simpa [l0, l1, ha] using (Classical.choose_spec (Classical.choose_spec (hpick a ha))).symm
  let rep0 := ch.toOneFactorRep l0 l1 hcov_ch
  let e : Fin (Module.finrank K V - 1 + 1) ≃ Fin (Module.finrank K V) :=
    finCongr (Nat.sub_add_cancel h1V)
  refine ⟨rep0.reindex e, e 0, ?_, ?_⟩
  · intro j
    change rep0.A0 (e.symm (e 0)) (e.symm j) = 0
    rw [Equiv.symm_apply_apply]
    exact (ch.toOneFactorRep_row_zero l0 l1 hcov_ch).1 (e.symm j)
  · intro i j
    change rep0.A i (e.symm (e 0)) (e.symm j) = 0
    rw [Equiv.symm_apply_apply]
    exact (ch.toOneFactorRep_row_zero l0 l1 hcov_ch).2 i (e.symm j)

/-- **Proposition 5.2 (general subspace form).**  If `V, W ⊆ K[x₁, …, xₙ]` are finite-dimensional
subspaces connected to `1` over a field `K` with `F₁ · V · W ⊇ F_d`, then
`N*(n, d) ≤ dim V + dim W - 1`. -/
theorem prop52_subspace {K : Type*} [Field K] {n d : ℕ}
    (V W : Submodule K (MvPolynomial (Fin n) K)) [Module.Finite K V] [Module.Finite K W]
    (hV : ConnectedToOne V) (hW : ConnectedToOne W)
    (hcov : restrictTotalDegree (Fin n) K d ≤ restrictTotalDegree (Fin n) K 1 * (V * W)) :
    HasUniformDetRep K n d (Module.finrank K V + Module.finrank K W - 1) := by
  classical
  obtain ⟨h1V, chV, hspanV⟩ := ConnectedToOne.exists_chain V hV
  obtain ⟨h1W, chW, hspanW⟩ := ConnectedToOne.exists_chain W hW
  let prodGen : Fin (Module.finrank K W - 1 + 1) × Fin (Module.finrank K V - 1 + 1) →
      MvPolynomial (Fin n) K := fun p => chW.f p.1 * chV.f p.2
  have hprod_span : V * W ≤ Submodule.span K (Set.range prodGen) := by
    rw [Submodule.mul_le]
    intro v hv w hw
    rw [← hspanV] at hv
    rw [← hspanW] at hw
    obtain ⟨cv, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hv
    obtain ⟨cw, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hw
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun c _ => ?_
    have hmul : (cv c • chV.f c) * (cw r • chW.f r) = (cv c * cw r) • prodGen (r, c) := by
      simp only [prodGen, smul_eq_C_mul, map_mul]
      ring
    rw [hmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(r, c), rfl⟩)
  have hpick : ∀ a, a ∈ simplex n d →
      ∃ (a0 : Fin (Module.finrank K W - 1 + 1) × Fin (Module.finrank K V - 1 + 1) → K)
        (a1 : Fin (Module.finrank K W - 1 + 1) × Fin (Module.finrank K V - 1 + 1) → Fin n → K),
        xpow K a = ∑ p, (C (a0 p) + ∑ i, C (a1 p i) * X i) * prodGen p := by
    intro a ha
    have hdeg : (xpow K a).totalDegree ≤ d := by
      rw [xpow_eq_monomial]
      refine (totalDegree_monomial_le _ _).trans ?_
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact mem_simplex.mp ha
    have hmem : xpow K a ∈ restrictTotalDegree (Fin n) K 1 *
        Submodule.span K (Set.range prodGen) :=
      (Submodule.mul_le.mpr fun p hp q hq => Submodule.mul_mem_mul hp (hprod_span hq))
        (hcov ((mem_restrictTotalDegree _ _ _).mpr hdeg))
    exact mem_F1_mul_span prodGen hmem
  let l0 : (Fin n → ℕ) → Fin (Module.finrank K W - 1 + 1) →
      Fin (Module.finrank K V - 1 + 1) → K := fun a r c =>
    if ha : a ∈ simplex n d then Classical.choose (hpick a ha) (r, c) else 0
  let l1 : (Fin n → ℕ) → Fin (Module.finrank K W - 1 + 1) →
      Fin (Module.finrank K V - 1 + 1) → Fin n → K := fun a r c i =>
    if ha : a ∈ simplex n d then
      Classical.choose (Classical.choose_spec (hpick a ha)) (r, c) i
    else 0
  have hcov_ch : ∀ a ∈ simplex n d,
      ∑ r, ∑ c, (C (l0 a r c) + ∑ i, C (l1 a r c i) * X i) * chW.f r * chV.f c = xpow K a := by
    intro a ha
    have hspec := (Classical.choose_spec (Classical.choose_spec (hpick a ha))).symm
    rw [Fintype.sum_prod_type] at hspec
    simpa [l0, l1, ha, prodGen, mul_assoc] using hspec
  let rep0 := ConnectedChain.toTwoFactorRep chV chW l0 l1 hcov_ch
  let e : Fin (Module.finrank K V - 1 + 1 + (Module.finrank K W - 1)) ≃
      Fin (Module.finrank K V + Module.finrank K W - 1) := finCongr (by omega)
  exact ⟨rep0.reindex e⟩

/-! ## Section 2: The `A_{n-1}` Cartan lattice construction and sharpness (Theorem 4.5) -/

/-- The `m × m` Cartan matrix of root system type `A_m` (`2` on the diagonal, `-1` on the first
super- and sub-diagonals).  For `n` variables, the relevant lattice lives in `ℤ^{n-1}` and is
generated by the rows of `cartanMatrixA (n - 1)`, of type `A_{n-1}` (correcting the type-`A_n`
label in Theorem 4.5 of the paper). -/
def cartanMatrixA (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j =>
    if i = j then 2
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1
    else 0

/-- The `m × m` Cartan matrix of type `A_m` has determinant `m + 1` (so `det(A_{n-1}) = n`). -/
theorem det_cartanMatrixA : ∀ m : ℕ, (cartanMatrixA m).det = (m + 1 : ℤ)
  | 0 => by simp
  | 1 => by simp [cartanMatrixA]
  | m + 2 => by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have htail : ∀ j : Fin m,
        (-1 : ℤ) ^ j.succ.succ.1 * cartanMatrixA (m + 2) 0 j.succ.succ *
          ((cartanMatrixA (m + 2)).submatrix Fin.succ j.succ.succ.succAbove).det = 0 := by
      intro j
      have h0 : cartanMatrixA (m + 2) 0 j.succ.succ = 0 := by
        simp [cartanMatrixA, Fin.ext_iff]
      rw [h0, mul_zero, zero_mul]
    simp only [htail, Finset.sum_const_zero, add_zero]
    have h00 : cartanMatrixA (m + 2) 0 0 = 2 := by simp [cartanMatrixA]
    have h01 : cartanMatrixA (m + 2) 0 (0 : Fin (m + 1)).succ = -1 := by
      simp [cartanMatrixA, Fin.ext_iff]
    have hsub0 : (cartanMatrixA (m + 2)).submatrix Fin.succ (0 : Fin (m + 2)).succAbove =
        cartanMatrixA (m + 1) := by
      ext i j
      simp [cartanMatrixA, Fin.succAbove_zero]
    have hsub1_det : ((cartanMatrixA (m + 2)).submatrix Fin.succ
        ((0 : Fin (m + 1)).succ).succAbove).det = -(cartanMatrixA m).det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have hcol : ∀ r : Fin m,
          (-1 : ℤ) ^ r.succ.1 *
            ((cartanMatrixA (m + 2)).submatrix Fin.succ ((0 : Fin (m + 1)).succ).succAbove)
              r.succ 0 *
            (((cartanMatrixA (m + 2)).submatrix Fin.succ ((0 : Fin (m + 1)).succ).succAbove).submatrix
              r.succ.succAbove Fin.succ).det = 0 := by
        intro r
        have hz : ((cartanMatrixA (m + 2)).submatrix Fin.succ
            ((0 : Fin (m + 1)).succ).succAbove) r.succ 0 = 0 := by
          simp [cartanMatrixA, Fin.succAbove, Fin.ext_iff]
        rw [hz, mul_zero, zero_mul]
      simp only [hcol, Finset.sum_const_zero, add_zero]
      have hent : ((cartanMatrixA (m + 2)).submatrix Fin.succ
          ((0 : Fin (m + 1)).succ).succAbove) 0 0 = -1 := by
        simp [cartanMatrixA, Fin.succAbove, Fin.ext_iff]
      have hsub2 : ((cartanMatrixA (m + 2)).submatrix Fin.succ
          ((0 : Fin (m + 1)).succ).succAbove).submatrix (0 : Fin (m + 1)).succAbove Fin.succ =
          cartanMatrixA m := by
        ext i j
        have hlt : ¬ j.succ.castSucc < (0 : Fin (m + 1)).succ := by simp [Fin.lt_def]
        simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succAbove, hlt, ite_false,
          cartanMatrixA, Matrix.of_apply]
        by_cases hij : i = j
        · subst hij; simp
        · have h1 : i.succ.succ ≠ j.succ.succ := fun h =>
            hij (Fin.succ_injective _ (Fin.succ_injective _ h))
          simp [hij, h1]
      rw [hent, hsub2]
      simp
    rw [h00, h01, hsub0, hsub1_det, det_cartanMatrixA (m + 1), det_cartanMatrixA m]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
    push_cast
    ring

/-- The index-`n` lattice `Λ = {v ∈ ℤ^{n-1} | n ∣ ∑_{k=0}^{n-2} (k + 1) v_k}` of type
`A_{n-1}`. -/
def cartanLattice (n : ℕ) : Set (Fin (n - 1) → ℤ) :=
  {v | (n : ℤ) ∣ ∑ k : Fin (n - 1), ((k.1 + 1 : ℕ) : ℤ) * v k}

/-- Every row of `cartanMatrixA (n - 1)` lies in `cartanLattice n`. -/
theorem cartanMatrixA_row_mem {n : ℕ} (hn : 2 ≤ n) (r : Fin (n - 1)) :
    cartanMatrixA (n - 1) r ∈ cartanLattice n := by
  have hr := r.isLt
  -- Evaluate the weighted sum `∑ k, (k + 1) * C_{r, k}` directly on `{r - 1, r, r + 1}`.
  let f : Fin (n - 1) → ℤ := fun k => ((k.1 + 1 : ℕ) : ℤ) * cartanMatrixA (n - 1) r k
  have hsum : ∑ k : Fin (n - 1), f k =
      (if r.1 + 1 = n - 1 then (n : ℤ) else 0) := by
    have hsplit : ∀ k : Fin (n - 1),
        f k = (if k = r then 2 * ((r.1 + 1 : ℕ) : ℤ) else 0) +
          (if k.1 + 1 = r.1 then -((k.1 + 1 : ℕ) : ℤ) else 0) +
          (if r.1 + 1 = k.1 then -((k.1 + 1 : ℕ) : ℤ) else 0) := by
      intro k
      simp only [f, cartanMatrixA, Matrix.of_apply]
      by_cases hkr : k = r
      · subst hkr
        simp
        ring
      · have hrk : r ≠ k := Ne.symm hkr
        by_cases h1 : k.1 + 1 = r.1
        · have h2 : ¬ r.1 + 1 = k.1 := by omega
          simp [hkr, hrk, h1, h2]
        · by_cases h2 : r.1 + 1 = k.1
          · simp [hkr, hrk, h1, h2]
          · simp [hkr, hrk, h1, h2]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hprev : (∑ k : Fin (n - 1), if k.1 + 1 = r.1 then -((k.1 + 1 : ℕ) : ℤ) else 0) =
        if 0 < r.1 then -(r.1 : ℤ) else 0 := by
      by_cases h0 : 0 < r.1
      · simp only [h0, ite_true]
        rw [Finset.sum_eq_single ⟨r.1 - 1, by omega⟩]
        · simp [show r.1 - 1 + 1 = r.1 by omega]
        · intro k _ hk
          have hne : k.1 + 1 ≠ r.1 := fun h => hk (Fin.ext (by dsimp; omega))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [h0, ite_false]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : k.1 + 1 ≠ r.1 := by omega
        simp [hne]
    have hnext : (∑ k : Fin (n - 1), if r.1 + 1 = k.1 then -((k.1 + 1 : ℕ) : ℤ) else 0) =
        if r.1 + 1 < n - 1 then -((r.1 + 2 : ℕ) : ℤ) else 0 := by
      by_cases h1 : r.1 + 1 < n - 1
      · simp only [h1, ite_true]
        rw [Finset.sum_eq_single ⟨r.1 + 1, h1⟩]
        · simp; omega
        · intro k _ hk
          have hne : r.1 + 1 ≠ k.1 := fun h => hk (Fin.ext (by dsimp; omega))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [h1, ite_false]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hk := k.isLt
        have hne : r.1 + 1 ≠ k.1 := by omega
        simp [hne]
    rw [hprev, hnext]
    split_ifs <;> push_cast <;> omega
  show (n : ℤ) ∣ ∑ k : Fin (n - 1), f k
  rw [hsum]
  split_ifs
  · exact dvd_refl _
  · exact dvd_zero _

/-- The explicit integer matrix `G_{i,k} = min(i+1, k+1) · (n - max(i+1, k+1))` satisfying
`G * cartanMatrixA (n - 1) = n • I`, used to prove `cartanLattice n` is generated over `ℤ` by
the rows of `cartanMatrixA (n - 1)` inline. -/
def cartanAdjA (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ :=
  Matrix.of fun i k =>
    ((min (i.1 + 1) (k.1 + 1) * (n - max (i.1 + 1) (k.1 + 1)) : ℕ) : ℤ)

/-- `cartanAdjA n * cartanMatrixA (n - 1) = n • 1` for all `n ≥ 2`. -/
theorem cartanAdjA_mul_cartanMatrixA {n : ℕ} (hn : 2 ≤ n) :
    cartanAdjA n * cartanMatrixA (n - 1) = (n : ℤ) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ) := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  let g : ℕ → ℤ := fun a => ((min (i.1 + 1) a * (n - max (i.1 + 1) a) : ℕ) : ℤ)
  have hg0 : g 0 = 0 := by
    simp only [g, Nat.min_eq_right (Nat.zero_le _), zero_mul, Nat.cast_zero]
  have hgn : g n = 0 := by
    have hmax : max (i.1 + 1) n = n := max_eq_right (by omega)
    simp [g, hmax]
  have hmul : (cartanAdjA n * cartanMatrixA (n - 1)) i j =
      2 * g (j.1 + 1) - g j.1 - g (j.1 + 2) := by
    rw [Matrix.mul_apply]
    have hsplit : ∀ k : Fin (n - 1),
        cartanAdjA n i k * cartanMatrixA (n - 1) k j =
          (if k = j then 2 * g (j.1 + 1) else 0) +
          (if k.1 + 1 = j.1 then -g (k.1 + 1) else 0) +
          (if j.1 + 1 = k.1 then -g (k.1 + 1) else 0) := by
      intro k
      simp only [cartanAdjA, cartanMatrixA, Matrix.of_apply, g]
      by_cases hkj : k = j
      · subst hkj
        simp; ring
      · by_cases h1 : k.1 + 1 = j.1
        · have h2 : ¬ j.1 + 1 = k.1 := by omega
          simp [hkj, h1, h2]
        · by_cases h2 : j.1 + 1 = k.1
          · simp [hkj, h1, h2]
          · simp [hkj, h1, h2]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hprev : (∑ k : Fin (n - 1), if k.1 + 1 = j.1 then -g (k.1 + 1) else 0) = -g j.1 := by
      by_cases h0 : 0 < j.1
      · rw [Finset.sum_eq_single ⟨j.1 - 1, by omega⟩]
        · simp [show j.1 - 1 + 1 = j.1 by omega]
        · intro k _ hk
          have hne : k.1 + 1 ≠ j.1 := fun h => hk (Fin.ext (by dsimp; omega))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hj0 : j.1 = 0 := by omega
        rw [hj0, hg0, neg_zero]
        refine Finset.sum_eq_zero fun k _ => ?_
        simp
    have hnext : (∑ k : Fin (n - 1), if j.1 + 1 = k.1 then -g (k.1 + 1) else 0) = -g (j.1 + 2) := by
      by_cases h1 : j.1 + 1 < n - 1
      · rw [Finset.sum_eq_single ⟨j.1 + 1, h1⟩]
        · simp
        · intro k _ hk
          have hne : j.1 + 1 ≠ k.1 := fun h => hk (Fin.ext (by dsimp; omega))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hjtop : j.1 + 2 = n := by omega
        rw [hjtop, hgn, neg_zero]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hk := k.isLt
        have hne : j.1 + 1 ≠ k.1 := by omega
        simp [hne]
    rw [hprev, hnext]
    ring
  rw [hmul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hij : i = j
  · subst hij
    have h1 : g (i.1 + 1) = ((i.1 + 1 : ℕ) : ℤ) * ((n - (i.1 + 1) : ℕ) : ℤ) := by
      simp [g]
    have h2 : g i.1 = (i.1 : ℤ) * ((n - (i.1 + 1) : ℕ) : ℤ) := by
      simp [g]
    have h3 : g (i.1 + 2) = ((i.1 + 1 : ℕ) : ℤ) * ((n - (i.1 + 2) : ℕ) : ℤ) := by
      simp [g]
    simp only [ite_true]
    rw [h1, h2, h3]
    have hsub1 : ((n - (i.1 + 1) : ℕ) : ℤ) = (n : ℤ) - ((i.1 + 1 : ℕ) : ℤ) :=
      Nat.cast_sub (by omega)
    have hsub2 : ((n - (i.1 + 2) : ℕ) : ℤ) = (n : ℤ) - ((i.1 + 2 : ℕ) : ℤ) :=
      Nat.cast_sub (by omega)
    rw [hsub1, hsub2]
    push_cast
    ring
  · simp only [hij, ite_false]
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
    · -- `i < j`: all three arguments `j, j + 1, j + 2` are `≥ i + 1`.
      have h1 : ∀ a : ℕ, i.1 + 1 ≤ a → a ≤ n →
          g a = ((i.1 + 1 : ℕ) : ℤ) * ((n : ℤ) - (a : ℤ)) := by
        intro a ha1 ha2
        have hm1 : min (i.1 + 1) a = i.1 + 1 := min_eq_left ha1
        have hm2 : max (i.1 + 1) a = a := max_eq_right ha1
        simp only [g, hm1, hm2, Nat.cast_mul, Nat.cast_sub ha2]
      rw [h1 (j.1 + 1) (by omega) (by omega), h1 j.1 (by omega) (by omega),
        h1 (j.1 + 2) (by omega) (by omega)]
      push_cast
      ring
    · -- `j < i`: all three arguments `j, j + 1, j + 2` are `≤ i + 1`.
      have h1 : ∀ a : ℕ, a ≤ i.1 + 1 →
          g a = (a : ℤ) * ((n : ℤ) - ((i.1 + 1 : ℕ) : ℤ)) := by
        intro a ha1
        have hm1 : min (i.1 + 1) a = a := min_eq_right ha1
        have hm2 : max (i.1 + 1) a = i.1 + 1 := max_eq_left ha1
        simp only [g, hm1, hm2, Nat.cast_mul, Nat.cast_sub (show i.1 + 1 ≤ n by omega)]
      rw [h1 (j.1 + 1) (by omega), h1 j.1 (by omega), h1 (j.1 + 2) (by omega)]
      push_cast
      ring

/-- **Inline `0`-BB `A_{n-1}` root lattice characterization (`[BDDHP17-E5]`).**  For `n ≥ 2`, a
vector `v ∈ ℤ^{n-1}` lies in `cartanLattice n` if and only if it is an integer combination of the
rows of `cartanMatrixA (n - 1)`. -/
theorem cartanLattice_iff_rowSpan {n : ℕ} (hn : 2 ≤ n) (v : Fin (n - 1) → ℤ) :
    v ∈ cartanLattice n ↔ ∃ c : Fin (n - 1) → ℤ, Matrix.vecMul c (cartanMatrixA (n - 1)) = v := by
  constructor
  · intro hv
    have hdvd : ∀ j : Fin (n - 1), (n : ℤ) ∣ ∑ k : Fin (n - 1), v k * cartanAdjA n k j := by
      intro j
      have hcongr : ∀ k : Fin (n - 1),
          (n : ℤ) ∣ cartanAdjA n k j + ((j.1 + 1 : ℕ) : ℤ) * ((k.1 + 1 : ℕ) : ℤ) := by
        intro k
        have hk := k.isLt
        have hj := j.isLt
        by_cases hkj : k.1 ≤ j.1
        · have hm1 : min (k.1 + 1) (j.1 + 1) = k.1 + 1 := min_eq_left (by omega)
          have hm2 : max (k.1 + 1) (j.1 + 1) = j.1 + 1 := max_eq_right (by omega)
          refine ⟨((k.1 + 1 : ℕ) : ℤ), ?_⟩
          simp only [cartanAdjA, Matrix.of_apply, hm1, hm2, Nat.cast_mul,
            Nat.cast_sub (show j.1 + 1 ≤ n by omega)]
          ring
        · have hm1 : min (k.1 + 1) (j.1 + 1) = j.1 + 1 := min_eq_right (by omega)
          have hm2 : max (k.1 + 1) (j.1 + 1) = k.1 + 1 := max_eq_left (by omega)
          refine ⟨((j.1 + 1 : ℕ) : ℤ), ?_⟩
          simp only [cartanAdjA, Matrix.of_apply, hm1, hm2, Nat.cast_mul,
            Nat.cast_sub (show k.1 + 1 ≤ n by omega)]
          ring
      have hsum_dvd : (n : ℤ) ∣
          ∑ k : Fin (n - 1), v k * (cartanAdjA n k j + ((j.1 + 1 : ℕ) : ℤ) * ((k.1 + 1 : ℕ) : ℤ)) :=
        Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (hcongr k) _
      have hsplit : (∑ k : Fin (n - 1),
            v k * (cartanAdjA n k j + ((j.1 + 1 : ℕ) : ℤ) * ((k.1 + 1 : ℕ) : ℤ))) =
          (∑ k : Fin (n - 1), v k * cartanAdjA n k j) +
            ((j.1 + 1 : ℕ) : ℤ) * (∑ k : Fin (n - 1), ((k.1 + 1 : ℕ) : ℤ) * v k) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsplit] at hsum_dvd
      exact (Int.dvd_add_left (dvd_mul_of_dvd_right hv _)).mp hsum_dvd
    refine ⟨fun j => (∑ k : Fin (n - 1), v k * cartanAdjA n k j) / (n : ℤ), ?_⟩
    funext i
    have hn0 : (n : ℤ) ≠ 0 := by omega
    apply mul_left_cancel₀ hn0
    have hmul : (n : ℤ) * Matrix.vecMul (fun j => (∑ k, v k * cartanAdjA n k j) / (n : ℤ))
        (cartanMatrixA (n - 1)) i =
        Matrix.vecMul (Matrix.vecMul v (cartanAdjA n)) (cartanMatrixA (n - 1)) i := by
      simp only [Matrix.vecMul, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, Int.mul_ediv_cancel' (hdvd j)]
    rw [hmul, Matrix.vecMul_vecMul, cartanAdjA_mul_cartanMatrixA hn]
    simp [Matrix.vecMul, dotProduct, Matrix.one_apply, mul_comm]
  · rintro ⟨c, rfl⟩
    change (n : ℤ) ∣ ∑ k : Fin (n - 1), ((k.1 + 1 : ℕ) : ℤ) * ∑ r, c r * cartanMatrixA (n - 1) r k
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.dvd_sum fun r _ => ?_
    have hpull : (∑ k : Fin (n - 1), ((k.1 + 1 : ℕ) : ℤ) * (c r * cartanMatrixA (n - 1) r k)) =
        c r * ∑ k : Fin (n - 1), ((k.1 + 1 : ℕ) : ℤ) * cartanMatrixA (n - 1) r k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hpull]
    exact dvd_mul_of_dvd_right (cartanMatrixA_row_mem hn r) _

/-- **Index-`n` coset partition of `ℤ^{n-1}` by `cartanLattice n`.**  Every vector `v ∈ ℤ^{n-1}`
lies in a unique coset `e_r + Λ` (`r = 0` for `Λ`, `1 ≤ r < n` for `e_{r-1} + Λ`). -/
theorem cartanLattice_coset_unique {n : ℕ} (hn : 2 ≤ n) (v : Fin (n - 1) → ℤ) :
    ∃! r : Fin n,
      (if h : r.1 = 0 then v else v - Pi.single ⟨r.1 - 1, by omega⟩ 1) ∈ cartanLattice n := by
  let s : ℤ := ∑ k : Fin (n - 1), ((k.1 + 1 : ℕ) : ℤ) * v k
  have hmod_lt : (s % (n : ℤ)).toNat < n := by
    have h1 := Int.emod_nonneg s (by omega : (n : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos s (by omega : (0 : ℤ) < n)
    omega
  refine ⟨⟨(s % (n : ℤ)).toNat, hmod_lt⟩, ?_, ?_⟩
  · have h1 := Int.emod_nonneg s (by omega : (n : ℤ) ≠ 0)
    by_cases h0 : (s % (n : ℤ)).toNat = 0
    · simp only [h0, dite_true]
      change (n : ℤ) ∣ s
      exact Int.dvd_iff_emod_eq_zero.mpr (by omega)
    · simp only [h0, dite_false]
      change (n : ℤ) ∣ ∑ k : Fin (n - 1), ((k.1 + 1 : ℕ) : ℤ) *
        (v - Pi.single (⟨(s % (n : ℤ)).toNat - 1, by omega⟩ : Fin (n - 1)) (1 : ℤ) :
          Fin (n - 1) → ℤ) k
      have hsub : (∑ k : Fin (n - 1), ((k.1 + 1 : ℕ) : ℤ) *
            (v - Pi.single (⟨(s % (n : ℤ)).toNat - 1, by omega⟩ : Fin (n - 1)) (1 : ℤ) :
              Fin (n - 1) → ℤ) k) =
          s - (s % (n : ℤ)) := by
        simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        change s - _ = s - _
        congr 1
        rw [Finset.sum_eq_single (⟨(s % (n : ℤ)).toNat - 1, by omega⟩ : Fin (n - 1))]
        · simp only [Pi.single_eq_same, mul_one]
          omega
        · intro k _ hk
          simp [Pi.single_eq_of_ne hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsub]
      exact ⟨s / (n : ℤ), by have := Int.emod_add_mul_ediv s (n : ℤ); omega⟩
  · intro r hr
    have h1 := Int.emod_nonneg s (by omega : (n : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos s (by omega : (0 : ℤ) < n)
    have hrlt := r.isLt
    ext
    dsimp only
    by_cases h0 : r.1 = 0
    · simp only [h0, dite_true] at hr
      have hrem : s % (n : ℤ) = 0 := Int.dvd_iff_emod_eq_zero.mp hr
      omega
    · simp only [h0, dite_false] at hr
      change (n : ℤ) ∣ ∑ k : Fin (n - 1), ((k.1 + 1 : ℕ) : ℤ) *
        (v - Pi.single (⟨r.1 - 1, by omega⟩ : Fin (n - 1)) (1 : ℤ) : Fin (n - 1) → ℤ) k at hr
      have hsub : (∑ k : Fin (n - 1), ((k.1 + 1 : ℕ) : ℤ) *
            (v - Pi.single (⟨r.1 - 1, by omega⟩ : Fin (n - 1)) (1 : ℤ) : Fin (n - 1) → ℤ) k) =
          s - (r.1 : ℤ) := by
        simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, s]
        congr 1
        rw [Finset.sum_eq_single (⟨r.1 - 1, by omega⟩ : Fin (n - 1))]
        · simp only [Pi.single_eq_same, mul_one]
          omega
        · intro k _ hk
          simp [Pi.single_eq_of_ne hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsub] at hr
      obtain ⟨q, hq⟩ := hr
      have hs : s = (n : ℤ) * q + (r.1 : ℤ) := by omega
      have hmod : s % (n : ℤ) = (r.1 : ℤ) := by
        rw [hs, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      omega

/-- The `A_{n-1}` modular weight of an exponent vector `α ∈ ℕⁿ`:
`∑_{k=0}^{n-2} (k + 1) · α_{k+1} mod n`. -/
def cartanWeight {n : ℕ} (a : Fin n → ℕ) : ℕ :=
  (∑ k : Fin (n - 1), (k.1 + 1) * a ⟨k.1 + 1, by omega⟩) % n

/-- The `A_{n-1}` simplex subset `S = S₀ ∪ S₁ ∪ … ∪ Sₙ ⊆ Δ_d` of Theorem 4.5. -/
def cartanSimplexSet (n d : ℕ) : Finset (Fin n → ℕ) :=
  (simplex n d).filter fun a => (∃ i : Fin n, a i = 0) ∨ cartanWeight a = 0

/-- `cartanSimplexSet n d` is connected to `0` for all `n ≥ 2`. -/
theorem cartanSimplexSet_connectedToZero {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    ConnectedToZero (cartanSimplexSet n d) := by
  refine ⟨?_, ?_⟩
  · simp only [cartanSimplexSet, Finset.mem_filter, zero_mem_simplex, true_and]
    exact Or.inl ⟨⟨0, by omega⟩, rfl⟩
  · intro a ha hne
    rw [cartanSimplexSet, Finset.mem_filter] at ha
    rcases ha.2 with ⟨i, hi0⟩ | hwt0
    · have hex : ∃ j : Fin n, a j ≠ 0 := by
        by_contra h
        push Not at h
        exact hne (funext h)
      obtain ⟨j, hj⟩ := hex
      have hji : j ≠ i := fun h => hj (h ▸ hi0)
      let β : Fin n → ℕ := Function.update a j (a j - 1)
      refine ⟨β, ?_, j, ?_⟩
      · rw [cartanSimplexSet, Finset.mem_filter, mem_simplex]
        refine ⟨?_, Or.inl ⟨i, by simp [β, Ne.symm hji, hi0]⟩⟩
        have hle : ∑ t, β t ≤ ∑ t, a t := Finset.sum_le_sum fun t _ => by
          by_cases ht : t = j
          · subst ht; simp [β]
          · simp [β, ht]
        exact hle.trans (mem_simplex.mp ha.1)
      · funext t
        by_cases ht : t = j
        · subst ht; simp [β, Pi.single_eq_same]; omega
        · simp [β, ht]
    · by_cases ha0 : a ⟨0, by omega⟩ = 0
      · -- Already on boundary face `S₁`; decrement any nonzero coordinate `j ≠ 0`.
        have hex : ∃ j : Fin n, a j ≠ 0 := by
          by_contra h; push Not at h; exact hne (funext h)
        obtain ⟨j, hj⟩ := hex
        have hj0 : j ≠ ⟨0, by omega⟩ := fun h => hj (h ▸ ha0)
        let β : Fin n → ℕ := Function.update a j (a j - 1)
        refine ⟨β, ?_, j, ?_⟩
        · rw [cartanSimplexSet, Finset.mem_filter, mem_simplex]
          refine ⟨?_, Or.inl ⟨⟨0, by omega⟩, by simp [β, Ne.symm hj0, ha0]⟩⟩
          have hle : ∑ t, β t ≤ ∑ t, a t := Finset.sum_le_sum fun t _ => by
            by_cases ht : t = j
            · subst ht; simp [β]
            · simp [β, ht]
          exact hle.trans (mem_simplex.mp ha.1)
        · funext t
          by_cases ht : t = j
          · subst ht; simp [β, Pi.single_eq_same]; omega
          · simp [β, ht]
      · -- Decrement coordinate `0`: `cartanWeight` is invariant!
        let β : Fin n → ℕ := Function.update a ⟨0, by omega⟩ (a ⟨0, by omega⟩ - 1)
        refine ⟨β, ?_, ⟨0, by omega⟩, ?_⟩
        · rw [cartanSimplexSet, Finset.mem_filter, mem_simplex]
          refine ⟨?_, Or.inr ?_⟩
          · have hle : ∑ t, β t ≤ ∑ t, a t := Finset.sum_le_sum fun t _ => by
              by_cases ht : t = ⟨0, by omega⟩
              · subst ht; simp [β]
              · simp [β, ht]
            exact hle.trans (mem_simplex.mp ha.1)
          · have hweq : cartanWeight β = cartanWeight a := by
              refine congrArg (· % n) (Finset.sum_congr rfl fun k _ => ?_)
              have hkne : (⟨k.1 + 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
                intro h; have := congrArg Fin.val h; simp at this
              simp [β, hkne]
            rw [hweq, hwt0]
        · funext t
          by_cases ht : t = ⟨0, by omega⟩
          · subst ht; simp [β, Pi.single_eq_same]; omega
          · simp [β, ht]

/-- Every exponent `α ∈ Δ_d` equals `β` or `β + e_k` for some `β ∈ cartanSimplexSet n d`. -/
theorem cartanSimplexSet_covers {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    ∀ a ∈ simplex n d, ∃ β ∈ cartanSimplexSet n d,
      a = β ∨ ∃ i : Fin n, a = β + Pi.single i 1 := by
  intro a ha
  by_cases hwt0 : cartanWeight a = 0
  · exact ⟨a, Finset.mem_filter.mpr ⟨ha, Or.inr hwt0⟩, Or.inl rfl⟩
  · have hlt : cartanWeight a < n := Nat.mod_lt _ (by omega)
    let r : Fin n := ⟨cartanWeight a, hlt⟩
    by_cases har : a r = 0
    · exact ⟨a, Finset.mem_filter.mpr ⟨ha, Or.inl ⟨r, har⟩⟩, Or.inl rfl⟩
    · let β : Fin n → ℕ := Function.update a r (a r - 1)
      have haeq : a = β + Pi.single r 1 := by
        funext t
        by_cases ht : t = r
        · subst ht; simp [β, Pi.single_eq_same]; omega
        · simp [β, ht]
      refine ⟨β, ?_, Or.inr ⟨r, haeq⟩⟩
      rw [cartanSimplexSet, Finset.mem_filter, mem_simplex]
      refine ⟨?_, Or.inr ?_⟩
      · have hle : ∑ t, β t ≤ ∑ t, a t := Finset.sum_le_sum fun t _ => by
          by_cases ht : t = r
          · subst ht; simp [β]
          · simp [β, ht]
        exact hle.trans (mem_simplex.mp ha)
      · have hsum : (∑ k : Fin (n - 1), (k.1 + 1) * a ⟨k.1 + 1, by omega⟩) =
            (∑ k : Fin (n - 1), (k.1 + 1) * β ⟨k.1 + 1, by omega⟩) + cartanWeight a := by
          have hterm : ∀ k : Fin (n - 1),
              (k.1 + 1) * a ⟨k.1 + 1, by omega⟩ =
                (k.1 + 1) * β ⟨k.1 + 1, by omega⟩ +
                  if k.1 + 1 = cartanWeight a then cartanWeight a else 0 := by
            intro k
            by_cases hk : k.1 + 1 = cartanWeight a
            · have hreq : (⟨k.1 + 1, by omega⟩ : Fin n) = r := Fin.ext hk
              rw [hreq]
              simp only [β, Function.update_self, hk, ite_true]
              have : 1 ≤ a r := Nat.one_le_iff_ne_zero.mpr har
              zify [this]
              ring
            · have hreq : (⟨k.1 + 1, by omega⟩ : Fin n) ≠ r := fun h =>
                hk (congrArg Fin.val h)
              simp [β, hreq, hk]
          simp only [hterm, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single ⟨cartanWeight a - 1, by omega⟩]
          · simp [show cartanWeight a - 1 + 1 = cartanWeight a by omega]
          · intro k _ hk
            have hne : k.1 + 1 ≠ cartanWeight a := fun h => hk (Fin.ext (by dsimp; omega))
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hrem : (∑ k : Fin (n - 1), (k.1 + 1) * a ⟨k.1 + 1, by omega⟩) % n = cartanWeight a :=
          rfl
        rw [hsum, Nat.add_mod, Nat.mod_eq_of_lt hlt] at hrem
        have hlt2 : (∑ k : Fin (n - 1), (k.1 + 1) * β ⟨k.1 + 1, by omega⟩) % n < n :=
          Nat.mod_lt _ (by omega)
        change (∑ k : Fin (n - 1), (k.1 + 1) * β ⟨k.1 + 1, by omega⟩) % n = 0
        rcases lt_or_ge ((∑ k : Fin (n - 1), (k.1 + 1) * β ⟨k.1 + 1, by omega⟩) % n +
            cartanWeight a) n with hlt3 | hge3
        · rw [Nat.mod_eq_of_lt hlt3] at hrem; omega
        · rw [Nat.mod_eq_sub_mod hge3, Nat.mod_eq_of_lt (by omega)] at hrem; omega

/-- **Cardinality bound for the `A_{n-1}` simplex subset.**  For all `n ≥ 2` and `d : ℕ`,
`n · |S| ≤ C(n + d, n) + n (n + 1) C(n - 1 + d, n - 1)`. -/
theorem card_cartanSimplexSet_le {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    n * (cartanSimplexSet n d).card ≤
      (n + d).choose n + n * (n + 1) * (n - 1 + d).choose (n - 1) := by
  classical
  let Sint : Finset (Fin n → ℕ) :=
    (simplex n d).filter fun a => (∑ i, a i < d) ∧ cartanWeight a = 0
  let Stop : Finset (Fin n → ℕ) := (simplex n d).filter fun a => ∑ i, a i = d
  let Sface (i : Fin n) : Finset (Fin n → ℕ) := (simplex n d).filter fun a => a i = 0
  have hsub : cartanSimplexSet n d ⊆ Sint ∪ Stop ∪ Finset.univ.biUnion Sface := by
    intro a ha
    rw [cartanSimplexSet, Finset.mem_filter] at ha
    rcases ha.2 with ⟨i, hi⟩ | hwt
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨ha.1, hi⟩⟩)
    · have hle : ∑ i, a i ≤ d := mem_simplex.mp ha.1
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨ha.1, hlt, hwt⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨ha.1, heq⟩))
  -- 1. `n * |Sint| ≤ C(n + d, n)` via injective coset shift `Sint × Fin n → simplex n d`.
  have hSint : n * Sint.card ≤ (n + d).choose n := by
    have hcp : (Sint ×ˢ (Finset.univ : Finset (Fin n))).card = n * Sint.card := by
      simp [mul_comm]
    rw [← card_simplex n d, ← hcp]
    let f : (Fin n → ℕ) × Fin n → (Fin n → ℕ) := fun p =>
      if p.2.1 = 0 then p.1 else p.1 + Pi.single p.2 1
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro p hp
      obtain ⟨hp1, _⟩ := Finset.mem_product.mp hp
      obtain ⟨_, hlt, _⟩ := Finset.mem_filter.mp hp1
      simp only [Finset.mem_coe, mem_simplex, f]
      split_ifs
      · omega
      · simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
          ite_true]
        omega
    · intro p hp q hq hpq
      obtain ⟨hp1, _⟩ := Finset.mem_product.mp hp
      obtain ⟨hq1, _⟩ := Finset.mem_product.mp hq
      have hwt_p : cartanWeight p.1 = 0 := (Finset.mem_filter.mp hp1).2.2
      have hwt_q : cartanWeight q.1 = 0 := (Finset.mem_filter.mp hq1).2.2
      have hwt_f : ∀ (a : Fin n → ℕ) (r : Fin n), cartanWeight a = 0 →
          cartanWeight (if r.1 = 0 then a else a + Pi.single r 1) = r.1 := by
        intro a r ha0
        by_cases hr0 : r.1 = 0
        · simp [hr0, ha0]
        · simp only [hr0, ite_false]
          have hrlt := r.isLt
          have hsum : (∑ k : Fin (n - 1), (k.1 + 1) *
                (a + Pi.single r 1 : Fin n → ℕ) ⟨k.1 + 1, by omega⟩) =
              (∑ k : Fin (n - 1), (k.1 + 1) * a ⟨k.1 + 1, by omega⟩) + r.1 := by
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single ⟨r.1 - 1, by omega⟩]
            · have hreq : (⟨r.1 - 1 + 1, by omega⟩ : Fin n) = r := Fin.ext (by dsimp; omega)
              rw [hreq, Pi.single_eq_same, mul_one]
              dsimp; omega
            · intro k _ hk
              have hne : (⟨k.1 + 1, by omega⟩ : Fin n) ≠ r := fun h =>
                hk (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega))
              simp [Pi.single_eq_of_ne hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          unfold cartanWeight at ha0 ⊢
          rw [hsum, Nat.add_mod, ha0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hrlt]
      have h2 : p.2 = q.2 := by
        have h := congrArg cartanWeight hpq
        dsimp only [f] at h
        rw [hwt_f p.1 p.2 hwt_p, hwt_f q.1 q.2 hwt_q] at h
        exact Fin.ext h
      have h1 : p.1 = q.1 := by
        dsimp only [f] at hpq
        rw [h2] at hpq
        split_ifs at hpq
        · exact hpq
        · exact add_right_cancel hpq
      exact Prod.ext h1 h2
  -- 2. `|Stop| ≤ C(n - 1 + d, n - 1)` by dropping coordinate `0`.
  have hStop : Stop.card ≤ (n - 1 + d).choose (n - 1) := by
    rw [← card_simplex (n - 1) d]
    let drop0 : (Fin n → ℕ) → (Fin (n - 1) → ℕ) := fun a k => a ⟨k.1 + 1, by omega⟩
    refine Finset.card_le_card_of_injOn drop0 ?_ ?_
    · intro a ha
      obtain ⟨haS, _⟩ := Finset.mem_filter.mp ha
      simp only [Finset.mem_coe, mem_simplex, drop0]
      have hsum : ∑ k : Fin (n - 1), a ⟨k.1 + 1, by omega⟩ ≤ ∑ i : Fin n, a i := by
        have hsplit := Fin.sum_univ_succ (f := fun i : Fin (n - 1 + 1) =>
          a ⟨i.1, by have := i.isLt; omega⟩)
        have htot : (∑ i : Fin (n - 1 + 1), a ⟨i.1, by have := i.isLt; omega⟩) =
            ∑ i : Fin n, a i := by
          refine Finset.sum_equiv (finCongr (by omega)) (fun _ => by simp) (fun _ _ => rfl)
        rw [htot] at hsplit
        have htail : (∑ k : Fin (n - 1), a ⟨k.1 + 1, by omega⟩) =
            ∑ i : Fin (n - 1), a ⟨i.succ.1, by omega⟩ := rfl
        rw [htail]
        omega
      exact hsum.trans (mem_simplex.mp haS)
    · intro a ha b hb hab
      have hda : ∑ i, a i = d := (Finset.mem_filter.mp ha).2
      have hdb : ∑ i, b i = d := (Finset.mem_filter.mp hb).2
      have htail : ∀ k : Fin (n - 1), a ⟨k.1 + 1, by omega⟩ = b ⟨k.1 + 1, by omega⟩ :=
        fun k => congrFun hab k
      have htot : ∀ c : Fin n → ℕ,
          ∑ i, c i = c ⟨0, by omega⟩ + ∑ k : Fin (n - 1), c ⟨k.1 + 1, by omega⟩ := by
        intro c
        have h1 := Fin.sum_univ_succ (f := fun i : Fin (n - 1 + 1) =>
          c ⟨i.1, by have := i.isLt; omega⟩)
        have h2 : (∑ i : Fin (n - 1 + 1), c ⟨i.1, by have := i.isLt; omega⟩) =
            ∑ i : Fin n, c i :=
          Finset.sum_equiv (finCongr (by omega)) (fun _ => by simp) (fun _ _ => rfl)
        rw [h2] at h1
        exact h1
      have h0 : a ⟨0, by omega⟩ = b ⟨0, by omega⟩ := by
        have ha' := htot a; have hb' := htot b
        have hts : (∑ k : Fin (n - 1), a ⟨k.1 + 1, by omega⟩) =
            ∑ k : Fin (n - 1), b ⟨k.1 + 1, by omega⟩ :=
          Finset.sum_congr rfl fun k _ => htail k
        omega
      funext i
      by_cases hi : i.1 = 0
      · exact (show i = ⟨0, by omega⟩ from Fin.ext hi) ▸ h0
      · exact (show i = ⟨(i.1 - 1) + 1, by omega⟩ from Fin.ext (by dsimp; omega)) ▸
          htail ⟨i.1 - 1, by omega⟩
  -- 3. `|Sface i| ≤ C(n - 1 + d, n - 1)` by deleting coordinate `i`.
  have hSface : ∀ i : Fin n, (Sface i).card ≤ (n - 1 + d).choose (n - 1) := by
    intro i
    rw [← card_simplex (n - 1) d]
    let e : Fin (n - 1 + 1) ≃ Fin n := finCongr (by omega)
    let i' : Fin (n - 1 + 1) := e.symm i
    let dropi : (Fin n → ℕ) → (Fin (n - 1) → ℕ) := fun a k => a (e (i'.succAbove k))
    refine Finset.card_le_card_of_injOn dropi ?_ ?_
    · intro a ha
      obtain ⟨haS, _⟩ := Finset.mem_filter.mp ha
      simp only [Finset.mem_coe, mem_simplex, dropi]
      have hsum := Fin.sum_univ_succAbove (fun j : Fin (n - 1 + 1) => a (e j)) i'
      have htot : (∑ j : Fin (n - 1 + 1), a (e j)) = ∑ j : Fin n, a j :=
        Finset.sum_equiv e (fun _ => by simp) (fun _ _ => rfl)
      rw [htot] at hsum
      have := mem_simplex.mp haS
      omega
    · intro a ha b hb hab
      have hai : a i = 0 := (Finset.mem_filter.mp ha).2
      have hbi : b i = 0 := (Finset.mem_filter.mp hb).2
      funext j
      by_cases hji : j = i
      · subst hji; rw [hai, hbi]
      · have hne : e.symm j ≠ i' := fun h => hji (e.symm.injective h)
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
        have hjeq : j = e (i'.succAbove k) := by rw [hk, Equiv.apply_symm_apply]
        rw [hjeq]
        exact congrFun hab k
  have hbd : (Finset.univ.biUnion Sface).card ≤ n * (n - 1 + d).choose (n - 1) := by
    calc (Finset.univ.biUnion Sface).card
        ≤ ∑ i : Fin n, (Sface i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin n, (n - 1 + d).choose (n - 1) := Finset.sum_le_sum fun i _ => hSface i
      _ = n * (n - 1 + d).choose (n - 1) := by simp
  have hcard : (cartanSimplexSet n d).card ≤
      Sint.card + Stop.card + (Finset.univ.biUnion Sface).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  nlinarith [hSint, hStop, hbd, hcard]

/-- **Theorem 4.5 (existence and sharpness of 1D-witness uniform representations).**  Over any
field `K`, for all `n ≥ 2` and `d : ℕ`:
1. There exists a uniform determinantal representation of size `N` whose `M₀` has a zero row
   (a compression space with a one-dimensional witness) satisfying
   `n · N ≤ C(n + d, n) + n (n + 1) C(n - 1 + d, n - 1)` (i.e. `N = dⁿ / (n · n!) + O(d^{n-1})`).
2. Conversely, every uniform determinantal representation of size `N'` whose `M₀` has a zero row
   satisfies `C(n + d, n) ≤ N' · n + 1` (sharpness of the leading constant `1 / (n · n!)`). -/
theorem theorem_4_5 (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    (∃ (N : ℕ) (rep : UniformDetRep K n d (Fin N)) (i0 : Fin N),
      (∀ j, rep.A0 i0 j = 0) ∧ (∀ i j, rep.A i i0 j = 0) ∧
      n * N ≤ (n + d).choose n + n * (n + 1) * (n - 1 + d).choose (n - 1)) ∧
    (∀ (N' : ℕ) (rep : UniformDetRep K n d (Fin N')) (i0 : Fin N'),
      (∀ j, rep.A0 i0 j = 0) → (∀ i j, rep.A i i0 j = 0) →
      (n + d).choose n ≤ N' * n + 1) := by
  refine ⟨?_, fun _ rep i0 h0 h1 => rep.choose_le_of_zero_row i0 h0 h1⟩
  obtain ⟨rep, i0, h0, h1⟩ := prop43_of_connectedToZero (K := K)
    (cartanSimplexSet_connectedToZero hn d) (cartanSimplexSet_covers hn d)
  exact ⟨(cartanSimplexSet n d).card, rep, i0, h0, h1, card_cartanSimplexSet_le hn d⟩

/-- **Example 4.4 (bivariate 1D-witness bound).**  Specializing Theorem 4.5 to `n = 2` yields a
uniform representation of the generic bivariate polynomial of degree `d` of size `N` with
`2 N ≤ C(d + 2, 2) + 6 (d + 1)`, i.e. `N = d² / 4 + O(d)`. -/
theorem example_4_4_bivariate (K : Type*) [Field K] (d : ℕ) :
    ∃ N : ℕ, HasUniformDetRep K 2 d N ∧ 2 * N ≤ (2 + d).choose 2 + 6 * (d + 1) := by
  obtain ⟨⟨N, rep, _, _, _, hle⟩, _⟩ := theorem_4_5 K (n := 2) (by omega) d
  exact ⟨N, ⟨rep⟩, by simpa [Nat.choose_one_right, add_comm] using hle⟩

/-! ## Section 3: Bivariate `2d + 1` and repaired `2d - 1` representations (Examples 5.1 & 5.3) -/

/-- Univariate power chain `1, x_t, x_t², …, x_t^m` in `K[x₀, x₁]` for variable `t : Fin 2`. -/
noncomputable def bivPowChain (K : Type*) [CommRing K] (t : Fin 2) (m : ℕ) :
    ConnectedChain K 2 m where
  f := fun k => (X t : MvPolynomial (Fin 2) K) ^ k.1
  c0 := fun _ _ => 0
  c1 := fun r k i => if k.1 = r.1 ∧ i = t then 1 else 0
  f_zero := by simp
  c0_eq_zero := fun _ _ _ => rfl
  c1_eq_zero := fun r k i hk => by
    have hne : k.1 ≠ r.1 := by omega
    simp [hne]
  f_succ := fun r => by
    rw [Finset.sum_eq_single ⟨r.1, by omega⟩]
    · rw [Finset.sum_eq_single t]
      · simp [pow_succ']
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk
      have hne : k.1 ≠ r.1 := fun h => hk (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Example 5.1 (`2d + 1` bivariate representation, chain form).**  With
`V = ⟨1, x, …, x^d⟩` and `W = ⟨1, y, …, y^d⟩`, Proposition 5.2 constructs a `(2d + 1) × (2d + 1)`
uniform determinantal representation of `p_{2,d}` over any commutative ring `K` (together with
its unimodular triangularization `toTwoFactorRep_triangular` for Example 7.2). -/
noncomputable def example_5_1_chainRep (K : Type*) [CommRing K] (d : ℕ) :
    UniformDetRep K 2 d (Fin (d + 1 + d)) :=
  ConnectedChain.toTwoFactorRep (bivPowChain K 0 d) (bivPowChain K 1 d)
    (fun a r c => if a 0 = c.1 ∧ a 1 = r.1 then 1 else 0)
    (fun _ _ _ _ => 0)
    (by
      intro a ha
      have hdeg : a 0 + a 1 ≤ d := by
        have := mem_simplex.mp ha
        simpa [Fin.sum_univ_two] using this
      rw [Finset.sum_eq_single ⟨a 1, by omega⟩]
      · rw [Finset.sum_eq_single ⟨a 0, by omega⟩]
        · simp only [true_and, ite_true, map_one, map_zero, zero_mul, Finset.sum_const_zero,
            add_zero, one_mul, bivPowChain]
          rw [xpow, Fin.prod_univ_two, mul_comm]
        · intro c _ hc
          have hne : a 0 ≠ c.1 := fun h => hc (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r _ hr
        refine Finset.sum_eq_zero fun c _ => ?_
        have hne : a 1 ≠ r.1 := fun h => hr (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h)

/-- **Example 5.1.**  For every `d : ℕ` and every commutative ring `K`,
`HasUniformDetRep K 2 d (2 * d + 1)` and `N*(2, d) ≤ 2 d + 1`. -/
theorem example_5_1_hasUniformDetRep (K : Type*) [CommRing K] (d : ℕ) :
    HasUniformDetRep K 2 d (2 * d + 1) :=
  ⟨(example_5_1_chainRep K d).reindex (finCongr (by omega))⟩

/-- **Example 5.3 (repaired `2d - 1` bivariate representation, `[BDDHP17-E1]`, chain form).**
Taking `V = ⟨1, x, …, x^{d-1}⟩` and `W = ⟨1, y, …, y^{d-1}⟩` with `F₁ · V · W ⊇ F_d` yields a
`(2d - 1) × (2d - 1)` uniform determinantal representation of `p_{2,d}` for every `d ≥ 1` over
any commutative ring `K` (correcting the `(3, 4) = -1` sign error in Eq. (5.2) via the uniform
`(-1)^{d-1}` scaling in `toTwoFactorRep`, and carrying the unimodular triangularization for
Example 7.2). -/
noncomputable def example_5_3_chainRep (K : Type*) [CommRing K] {d : ℕ} (hd : 1 ≤ d) :
    UniformDetRep K 2 d (Fin (d - 1 + 1 + (d - 1))) :=
  ConnectedChain.toTwoFactorRep (bivPowChain K 0 (d - 1)) (bivPowChain K 1 (d - 1))
    (fun a r c => if a 0 = c.1 ∧ a 1 = r.1 then 1 else 0)
    (fun a r c t =>
      if a 0 = d ∧ a 1 = 0 ∧ r.1 = 0 ∧ c.1 = d - 1 ∧ t = 0 then 1
      else if a 0 = 0 ∧ a 1 = d ∧ r.1 = d - 1 ∧ c.1 = 0 ∧ t = 1 then 1
      else 0)
    (by
      intro a ha
      have hdeg : a 0 + a 1 ≤ d := by
        have := mem_simplex.mp ha
        simpa [Fin.sum_univ_two] using this
      by_cases ha0 : a 0 = d
      · have ha1 : a 1 = 0 := by omega
        rw [Finset.sum_eq_single (0 : Fin (d - 1 + 1))]
        · rw [Finset.sum_eq_single ⟨d - 1, by omega⟩]
          · have hne0 : d ≠ d - 1 := by omega
            have hd0 : d ≠ 0 := by omega
            simp [ha0, ha1, hne0, hd0, bivPowChain]
            rw [xpow, Fin.prod_univ_two, ha0, ha1, pow_zero, mul_one, ← pow_succ']
            congr 1; omega
          · intro c _ hc
            have hne0 : a 0 ≠ c.1 := by have := c.isLt; omega
            have hnec : c.1 ≠ d - 1 := fun h => hc (Fin.ext h)
            have hne1 : a 1 ≠ d := by omega
            simp [hne0, hnec, hne1]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro r _ hr
          refine Finset.sum_eq_zero fun c _ => ?_
          have hner : r.1 ≠ 0 := fun h => hr (Fin.ext h)
          have hne0 : a 0 ≠ c.1 := by have := c.isLt; omega
          have hne1 : a 1 ≠ d := by omega
          simp [hner, hne0, hne1]
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases ha1 : a 1 = d
        · have ha0' : a 0 = 0 := by omega
          rw [Finset.sum_eq_single ⟨d - 1, by omega⟩]
          · rw [Finset.sum_eq_single (0 : Fin (d - 1 + 1))]
            · have hne1 : d ≠ d - 1 := by omega
              have hd0 : d ≠ 0 := by omega
              simp [ha0', ha1, hne1, hd0, bivPowChain]
              rw [xpow, Fin.prod_univ_two, ha0', ha1, pow_zero, one_mul, ← pow_succ']
              congr 1; omega
            · intro c _ hc
              have hne1 : a 1 ≠ d - 1 := by omega
              have hnec : c.1 ≠ 0 := fun h => hc (Fin.ext h)
              simp [hne1, ha0, hnec]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro r _ hr
            refine Finset.sum_eq_zero fun c _ => ?_
            have hne1 : a 1 ≠ r.1 := by have := r.isLt; omega
            have hner : r.1 ≠ d - 1 := fun h => hr (Fin.ext h)
            simp [hne1, ha0, hner]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_single ⟨a 1, by omega⟩]
          · rw [Finset.sum_eq_single ⟨a 0, by omega⟩]
            · simp only [ha0, ha1, false_and, and_false, ite_false, true_and, ite_true, map_one,
                map_zero, zero_mul, Finset.sum_const_zero, add_zero, one_mul, bivPowChain]
              rw [xpow, Fin.prod_univ_two, mul_comm]
            · intro c _ hc
              have hne : a 0 ≠ c.1 := fun h => hc (Fin.ext h.symm)
              simp [hne, ha0, ha1]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro r _ hr
            refine Finset.sum_eq_zero fun c _ => ?_
            have hne : a 1 ≠ r.1 := fun h => hr (Fin.ext h.symm)
            simp [hne, ha0, ha1]
          · intro h; exact absurd (Finset.mem_univ _) h)

/-- **Example 5.3 (repaired `[BDDHP17-E1]`).**  For every `d ≥ 1` and every commutative ring `K`,
`HasUniformDetRep K 2 d (2 * d - 1)`, and hence `N*(2, d) ≤ 2 d - 1`. -/
theorem example_5_3_hasUniformDetRep (K : Type*) [CommRing K] {d : ℕ} (hd : 1 ≤ d) :
    HasUniformDetRep K 2 d (2 * d - 1) :=
  ⟨(example_5_3_chainRep K hd).reindex (finCongr (by omega))⟩

/-- `N*(2, d) ≤ 2 d - 1` for every `d ≥ 1` over any commutative ring `K`. -/
theorem minUniformDetSize_two_le (K : Type*) [CommRing K] {d : ℕ} (hd : 1 ≤ d) :
    minUniformDetSize K 2 d ≤ 2 * d - 1 :=
  minUniformDetSize_le (example_5_3_hasUniformDetRep K hd)

/-- The repaired `7 × 7` matrix of Example 5.3 Eq. (5.2) (`d = 4`): keeps `+1` at entry `(3, 4)`
(0-indexed `(2, 3)`) and scales row `1` (0-indexed row `0`) by `(-1)^{4 - 1} = -1`. -/
noncomputable def ex53Repaired7x7 {R : Type*} [CommRing R] (c : ℕ → ℕ → R) :
    Matrix (Fin 7) (Fin 7) (MvPolynomial (Fin 2) R) :=
  (PNP.Plestenjak17MinimalDetRepTheorem.sec5MatM7 c).updateRow 0
    (-(PNP.Plestenjak17MinimalDetRepTheorem.sec5MatM7 c 0))

private theorem det_updateRow_neg {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (i : ι) : (M.updateRow i (-M i)).det = -M.det := by
  have h : -M i = (-1 : R) • M i := by ext j; simp
  rw [h, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, neg_one_mul]

private theorem det_updateCol_neg {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (j : ι) : (M.updateCol j (fun r => -M r j)).det = -M.det := by
  have h : (fun r => -M r j) = (-1 : R) • fun r => M r j := by funext r; simp
  rw [h, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self, neg_one_mul]

/-- **Bridge to `Plestenjak17MinimalDetRepTheorem` & Repaired Example 5.3 (`d = 4`).**  Over any
commutative ring `R`, `det (ex53Repaired7x7 c)` equals the full generic degree-`≤ 4` bivariate
polynomial `p_{2,4}`. -/
theorem ex53Repaired7x7_det {R : Type*} [CommRing R] (c : ℕ → ℕ → R) :
    (ex53Repaired7x7 c).det =
      ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range (5 - i),
        C (c i j) * PNP.Plestenjak17BivDetTransformCore.bivX ^ i *
          PNP.Plestenjak17BivDetTransformCore.bivY ^ j := by
  have h1 : (ex53Repaired7x7 c).det =
      -(PNP.Plestenjak17MinimalDetRepTheorem.sec5MatM7 c).det :=
    det_updateRow_neg (PNP.Plestenjak17MinimalDetRepTheorem.sec5MatM7 c) 0
  have h2 : (PNP.Plestenjak17MinimalDetRepTheorem.sec5Uniform7x7 c).det =
      -(PNP.Plestenjak17MinimalDetRepTheorem.sec5MatM7 c).det := by
    rw [PNP.Plestenjak17MinimalDetRepTheorem.sec5Uniform7x7, Matrix.det_neg, Fintype.card_fin]
    norm_num
  rw [h1, ← h2]
  exact PNP.Plestenjak17MinimalDetRepTheorem.sec5Uniform7x7_det_eq c

/-- The literal printed `7 × 7` matrix of Example 5.3 Eq. (5.2), with `-1` at 1-indexed `(3, 4)`
(0-indexed `(2, 3)`) and unscaled row `1`. -/
noncomputable def ex53Printed7x7 {R : Type*} [CommRing R] (c : ℕ → ℕ → R) :
    Matrix (Fin 7) (Fin 7) (MvPolynomial (Fin 2) R) :=
  (PNP.Plestenjak17MinimalDetRepTheorem.sec5MatM7 c).updateCol 3
    (fun r =>
      if r = 2 then -1
      else if r = 3 then C (c 3 0) + C (c 4 0) * PNP.Plestenjak17BivDetTransformCore.bivX
      else 0)

/-- **Formal Refutation of the Printed Eq. (5.2) Sign Error (`[BDDHP17-E1]`).**  Over any
commutative ring `R`, the printed matrix `ex53Printed7x7 c` with `(3, 4) = -1` has determinant
`p_{2,4} - 2 (c_{3,0} x³ + c_{4,0} x⁴)`, rather than `p_{2,4}`: the sign flip negates the
`c_{3,0} x³ + c_{4,0} x⁴` minor relative to the rest of the polynomial. -/
theorem ex53Printed7x7_erratum {R : Type*} [CommRing R] (c : ℕ → ℕ → R) :
    (ex53Printed7x7 c).det =
      (∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range (5 - i),
        C (c i j) * PNP.Plestenjak17BivDetTransformCore.bivX ^ i *
          PNP.Plestenjak17BivDetTransformCore.bivY ^ j) -
      2 * (C (c 3 0) * PNP.Plestenjak17BivDetTransformCore.bivX ^ 3 +
        C (c 4 0) * PNP.Plestenjak17BivDetTransformCore.bivX ^ 4) := by
  let M := PNP.Plestenjak17MinimalDetRepTheorem.sec5MatM7 c
  let u : Fin 7 → MvPolynomial (Fin 2) R := fun r => -M r 3
  let v : Fin 7 → MvPolynomial (Fin 2) R :=
    Pi.single (3 : Fin 7) (2 * (C (c 3 0) + C (c 4 0) * PNP.Plestenjak17BivDetTransformCore.bivX))
  have hcol : ex53Printed7x7 c = M.updateCol 3 (u + v) := by
    refine Matrix.ext fun r j => ?_
    by_cases hj : j = 3
    · subst hj
      fin_cases r <;>
        (simp [ex53Printed7x7, M, u, v, PNP.Plestenjak17MinimalDetRepTheorem.sec5MatM7]; try ring)
    · simp [ex53Printed7x7, M, hj]
  have hdet_u : (M.updateCol 3 u).det = -M.det :=
    det_updateCol_neg M 3
  have hdet_v : (M.updateCol 3 v).det =
      -(2 * (C (c 3 0) + C (c 4 0) * PNP.Plestenjak17BivDetTransformCore.bivX)) *
        PNP.Plestenjak17BivDetTransformCore.bivX ^ 3 := by
    let e3 : Fin 7 → MvPolynomial (Fin 2) R := Pi.single (3 : Fin 7) 1
    have hv_smul : v = (2 * (C (c 3 0) + C (c 4 0) * PNP.Plestenjak17BivDetTransformCore.bivX)) •
        e3 := by
      funext r
      by_cases hr : r = 3
      · subst hr; simp [v, e3]
      · simp [v, e3, hr]
    rw [hv_smul, Matrix.det_updateCol_smul]
    have he3 : (M.updateCol 3 e3).det = -PNP.Plestenjak17BivDetTransformCore.bivX ^ 3 := by
      -- Permute row/col 3 to 0, expand along col 0, and use upper-triangularity of the `6 × 6` minor.
      have htri : (M.updateCol 3 e3).det =
          ((M.updateCol 3 e3).submatrix (3 : Fin 7).succAbove (3 : Fin 7).succAbove).det := by
        let σ : Equiv.Perm (Fin 7) := Equiv.swap 0 3
        have hswap : (M.updateCol 3 e3).det = ((M.updateCol 3 e3).submatrix σ σ).det :=
          (Matrix.det_submatrix_equiv_self σ _).symm
        rw [hswap, Matrix.det_succ_column_zero]
        rw [Finset.sum_eq_single (0 : Fin 7)]
        · have h00 : ((M.updateCol 3 e3).submatrix σ σ) 0 0 = 1 := by
            simp [σ, e3]
          simp only [Fin.val_zero, pow_zero, one_mul, h00, Fin.succAbove_zero]
          let τ : Fin 6 ≃ Fin 6 :=
            { toFun := fun k =>
                if k = 0 then 1 else if k = 1 then 2 else if k = 2 then 0 else k
              invFun := fun k =>
                if k = 0 then 2 else if k = 1 then 0 else if k = 2 then 1 else k
              left_inv := fun k => by fin_cases k <;> rfl
              right_inv := fun k => by fin_cases k <;> rfl }
          have hsub : ((M.updateCol 3 e3).submatrix σ σ).submatrix Fin.succ Fin.succ =
              ((M.updateCol 3 e3).submatrix (3 : Fin 7).succAbove (3 : Fin 7).succAbove).submatrix
                τ τ := by
            refine Matrix.ext fun i j => ?_
            fin_cases i <;> fin_cases j <;> rfl
          rw [hsub, Matrix.det_submatrix_equiv_self]
        · intro r _ hr
          have hr3 : σ r ≠ 3 := by
            intro h
            exact hr (σ.injective (by simp [σ, h]))
          have hz : ((M.updateCol 3 e3).submatrix σ σ) r 0 = 0 := by
            simp [σ, e3, hr3]
          rw [hz, mul_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [htri]
      -- The `6 × 6` minor is block lower-triangular with upper-triangular `3 × 3` blocks.
      let B := (M.updateCol 3 e3).submatrix (3 : Fin 7).succAbove (3 : Fin 7).succAbove
      have hB : B.BlockTriangular (fun i : Fin 6 => if i.1 < 3 then (1 : Fin 2) else 0) := by
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp_all [B, M, PNP.Plestenjak17MinimalDetRepTheorem.sec5MatM7, Fin.succAbove]
      rw [hB.det]
      have himg : Finset.univ.image (fun i : Fin 6 => if i.1 < 3 then (1 : Fin 2) else 0) =
          {(0 : Fin 2), 1} := by decide
      rw [himg, Finset.prod_pair (by decide)]
      have hs0 : (3 : Fin 7).succAbove 0 = 0 := rfl
      have hs1 : (3 : Fin 7).succAbove 1 = 1 := rfl
      have hs2 : (3 : Fin 7).succAbove 2 = 2 := rfl
      have hs3 : (3 : Fin 7).succAbove 3 = 4 := rfl
      have hs4 : (3 : Fin 7).succAbove 4 = 5 := rfl
      have hs5 : (3 : Fin 7).succAbove 5 = 6 := rfl
      have hblk0 : (B.toSquareBlock (fun i : Fin 6 => if i.1 < 3 then (1 : Fin 2) else 0) 0).det =
          1 := by
        let e0 : Fin 3 ≃ {i : Fin 6 // (if i.1 < 3 then (1 : Fin 2) else 0) = 0} :=
          { toFun := fun k => ⟨⟨k.1 + 3, by omega⟩, by simp⟩
            invFun := fun k => ⟨k.1.1 - 3, by have := k.1.isLt; have := k.2; simp at this; omega⟩
            left_inv := fun k => by ext; simp
            right_inv := fun k => by
              ext; dsimp; have := k.2; simp at this; omega }
        rw [← Matrix.det_submatrix_equiv_self e0, Matrix.det_fin_three]
        simp [B, M, e0, Matrix.toSquareBlock, Matrix.toSquareBlockProp,
          PNP.Plestenjak17MinimalDetRepTheorem.sec5MatM7, hs3, hs4, hs5]
      have hblk1 : (B.toSquareBlock (fun i : Fin 6 => if i.1 < 3 then (1 : Fin 2) else 0) 1).det =
          -PNP.Plestenjak17BivDetTransformCore.bivX ^ 3 := by
        let e1 : Fin 3 ≃ {i : Fin 6 // (if i.1 < 3 then (1 : Fin 2) else 0) = 1} :=
          { toFun := fun k => ⟨⟨k.1, by omega⟩, by simp⟩
            invFun := fun k => ⟨k.1.1, by have := k.2; simp at this; exact this⟩
            left_inv := fun k => by ext; simp
            right_inv := fun k => by ext; simp }
        rw [← Matrix.det_submatrix_equiv_self e1, Matrix.det_fin_three]
        simp [B, M, e1, Matrix.toSquareBlock, Matrix.toSquareBlockProp,
          PNP.Plestenjak17MinimalDetRepTheorem.sec5MatM7, hs0, hs1, hs2]
        ring
      rw [hblk0, hblk1, one_mul]
    rw [he3]
    ring
  have hnegM : -M.det =
      ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range (5 - i),
        C (c i j) * PNP.Plestenjak17BivDetTransformCore.bivX ^ i *
          PNP.Plestenjak17BivDetTransformCore.bivY ^ j := by
    have h1 := ex53Repaired7x7_det c
    have h2 : (ex53Repaired7x7 c).det = -M.det := det_updateRow_neg M 0
    exact h2.symm.trans h1
  rw [hcol, Matrix.det_updateCol_add, hdet_u, hdet_v, hnegM]
  ring

/-- Concrete integer witness for `[BDDHP17-E1]`: with all `c_{ij} = 1` over `ℤ` at
`(x, y) = (2, 5)`, the printed Eq. (5.2) determinant evaluates to `1233 ≠ 1281 = p(2, 5)`. -/
theorem ex53Printed7x7_concrete_counterexample :
    MvPolynomial.eval (![2, 5] : Fin 2 → ℤ) (ex53Printed7x7 (fun _ _ => (1 : ℤ))).det = 1233 ∧
    MvPolynomial.eval (![2, 5] : Fin 2 → ℤ) (ex53Repaired7x7 (fun _ _ => (1 : ℤ))).det = 1281 := by
  rw [ex53Printed7x7_erratum, ex53Repaired7x7_det]
  simp [PNP.Plestenjak17BivDetTransformCore.bivX, PNP.Plestenjak17BivDetTransformCore.bivY,
    Finset.sum_range_succ]

/-! ## Section 4: Even-`n` Variable Split, Blokhuis 2-Adic Fractal, and Theorem 1.3 -/

/-- For `n = 2m`, exponents supported on the first `m` coordinates (`Δ_d` in `x₁,…,xₘ`). -/
def leftSimplex (m d : ℕ) : Finset (Fin (2 * m) → ℕ) :=
  (simplex (2 * m) d).filter fun a => ∀ i : Fin (2 * m), m ≤ i.1 → a i = 0

/-- For `n = 2m`, exponents supported on the last `m` coordinates (`Δ_d` in `x_{m+1},…,x_{2m}`). -/
def rightSimplex (m d : ℕ) : Finset (Fin (2 * m) → ℕ) :=
  (simplex (2 * m) d).filter fun a => ∀ i : Fin (2 * m), i.1 < m → a i = 0

private theorem halfSimplex_connectedToZero {n d : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    ConnectedToZero ((simplex n d).filter fun a => ∀ i, p i → a i = 0) := by
  refine ⟨Finset.mem_filter.mpr ⟨zero_mem_simplex n d, fun _ _ => rfl⟩, fun a ha hne => ?_⟩
  rw [Finset.mem_filter] at ha
  have hex : ∃ j : Fin n, a j ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨j, hj⟩ := hex
  let β : Fin n → ℕ := Function.update a j (a j - 1)
  refine ⟨β, Finset.mem_filter.mpr ⟨mem_simplex.mpr ?_, fun i hi => ?_⟩, j, ?_⟩
  · exact (Finset.sum_le_sum fun t _ => by
      by_cases ht : t = j
      · subst ht; simp [β]
      · simp [β, ht]).trans (mem_simplex.mp ha.1)
  · have hji : i ≠ j := fun h => hj (h ▸ ha.2 i hi)
    simp [β, hji, ha.2 i hi]
  · funext t
    by_cases ht : t = j
    · subst ht; simp [β, Pi.single_eq_same]; omega
    · simp [β, ht]

/-- `|leftSimplex m d| = C(m + d, m)`. -/
theorem card_leftSimplex (m d : ℕ) : (leftSimplex m d).card = (m + d).choose m := by
  rw [← card_simplex m d]
  refine Finset.card_bij (fun a _ => fun j : Fin m => a ⟨j.1, by omega⟩) ?_ ?_ ?_
  · intro a ha
    rw [mem_simplex]
    have hsum : (∑ j : Fin m, a ⟨j.1, by omega⟩) ≤ ∑ i : Fin (2 * m), a i := by
      let f : Fin m ↪ Fin (2 * m) := ⟨fun j => ⟨j.1, by omega⟩, fun _ _ h => Fin.ext (by simpa using h)⟩
      calc (∑ j : Fin m, a ⟨j.1, by omega⟩) = ∑ i ∈ Finset.univ.map f, a i := by
            rw [Finset.sum_map]; rfl
        _ ≤ ∑ i : Fin (2 * m), a i := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    exact hsum.trans (mem_simplex.mp (Finset.mem_filter.mp ha).1)
  · intro a ha b hb hab
    funext i
    by_cases hi : i.1 < m
    · exact congrFun hab ⟨i.1, hi⟩
    · rw [(Finset.mem_filter.mp ha).2 i (by omega), (Finset.mem_filter.mp hb).2 i (by omega)]
  · intro b hb
    refine ⟨fun i => if h : i.1 < m then b ⟨i.1, h⟩ else 0, ?_, by funext j; simp⟩
    rw [leftSimplex, Finset.mem_filter, mem_simplex]
    refine ⟨?_, fun i hi => by simp [show ¬i.1 < m by omega]⟩
    have hsum : (∑ i : Fin (2 * m), if h : i.1 < m then b ⟨i.1, h⟩ else 0) = ∑ j : Fin m, b j := by
      refine Finset.sum_bij_ne_zero (fun i _ hne => ⟨i.1, by by_contra h; simp [h] at hne⟩)
        (fun _ _ _ => Finset.mem_univ _) (fun _ _ _ _ _ _ h => Fin.ext (by simpa using h))
        (fun j _ hj => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, by simpa using hj, by ext; rfl⟩)
        (fun i _ hne => by
          have hi : i.1 < m := by by_contra h; simp [h] at hne
          simp [hi])
    rw [hsum]; exact mem_simplex.mp hb

/-- `|rightSimplex m d| = C(m + d, m)`. -/
theorem card_rightSimplex (m d : ℕ) : (rightSimplex m d).card = (m + d).choose m := by
  rw [← card_leftSimplex m d]
  let σ : Equiv.Perm (Fin (2 * m)) :=
    { toFun := fun i =>
        if h : i.1 < m then ⟨i.1 + m, by omega⟩ else ⟨i.1 - m, by have := i.isLt; omega⟩
      invFun := fun i =>
        if h : i.1 < m then ⟨i.1 + m, by omega⟩ else ⟨i.1 - m, by have := i.isLt; omega⟩
      left_inv := fun i => by
        ext; dsimp; have := i.isLt
        by_cases hi : i.1 < m
        · simp [hi, show ¬(i.1 + m < m) by omega]
        · simp [hi, show i.1 - m < m by omega]; omega
      right_inv := fun i => by
        ext; dsimp; have := i.isLt
        by_cases hi : i.1 < m
        · simp [hi, show ¬(i.1 + m < m) by omega]
        · simp [hi, show i.1 - m < m by omega]; omega }
  refine Finset.card_bij (fun a _ => a ∘ σ) ?_ ?_ ?_
  · intro a ha
    rw [rightSimplex, Finset.mem_filter] at ha
    rw [leftSimplex, Finset.mem_filter, mem_simplex]
    refine ⟨?_, fun i hi => ?_⟩
    · have hsum : (∑ i : Fin (2 * m), a (σ i)) = ∑ i : Fin (2 * m), a i :=
        Equiv.sum_comp σ a
      change (∑ i : Fin (2 * m), a (σ i)) ≤ d
      rw [hsum]; exact mem_simplex.mp ha.1
    · exact ha.2 (σ i) (by
        have := i.isLt
        simp only [σ, Equiv.coe_fn_mk, show ¬i.1 < m by omega, dite_false]; omega)
  · intro a _ b _ hab
    funext i
    simpa using congrFun hab (σ.symm i)
  · intro b hb
    rw [leftSimplex, Finset.mem_filter] at hb
    refine ⟨b ∘ σ, ?_, by funext i; exact congrArg b (σ.left_inv i)⟩
    rw [rightSimplex, Finset.mem_filter, mem_simplex]
    refine ⟨?_, fun i hi => ?_⟩
    · have hsum : (∑ i : Fin (2 * m), b (σ i)) = ∑ i : Fin (2 * m), b i :=
        Equiv.sum_comp σ b
      change (∑ i : Fin (2 * m), b (σ i)) ≤ d
      rw [hsum]; exact mem_simplex.mp hb.1
    · exact hb.2 (σ i) (by simp only [σ, Equiv.coe_fn_mk, hi, dite_true]; omega)

/-- **Even-`n` Variable Split (Section 5).**  Splitting `2m` variables into two halves of `m`
variables gives `HasUniformDetRep K (2 * m) d (2 * C(m + d, m) - 1)` over any commutative ring. -/
theorem evenVarSplit_hasUniformDetRep (K : Type*) [CommRing K] (m d : ℕ) :
    HasUniformDetRep K (2 * m) d (2 * (m + d).choose m - 1) := by
  have hrep := prop52_of_connectedToZero (K := K) (d := d)
    (halfSimplex_connectedToZero (n := 2 * m) (d := d) (fun i => m ≤ i.1))
    (halfSimplex_connectedToZero (n := 2 * m) (d := d) (fun i => i.1 < m))
    (by
      intro a ha
      refine ⟨fun i => if i.1 < m then a i else 0, ?_,
        fun i => if i.1 < m then 0 else a i, ?_, Or.inl ?_⟩
      · rw [Finset.mem_filter, mem_simplex]
        refine ⟨(Finset.sum_le_sum fun i _ => by split_ifs <;> omega).trans (mem_simplex.mp ha),
          fun i hi => by simp [show ¬i.1 < m by omega]⟩
      · rw [Finset.mem_filter, mem_simplex]
        refine ⟨(Finset.sum_le_sum fun i _ => by split_ifs <;> omega).trans (mem_simplex.mp ha),
          fun i hi => by simp [hi]⟩
      · funext i; dsimp; split_ifs <;> omega)
  have hcard : (leftSimplex m d).card + (rightSimplex m d).card - 1 =
      2 * (m + d).choose m - 1 := by
    rw [card_leftSimplex, card_rightSimplex]; omega
  rwa [← hcard]

/-- Even-`n` upper bound: `N*(2m, d) ≤ 2 C(m + d, m) - 1` over any commutative ring `K`. -/
theorem minUniformDetSize_even_le (K : Type*) [CommRing K] (m d : ℕ) :
    minUniformDetSize K (2 * m) d ≤ 2 * (m + d).choose m - 1 :=
  minUniformDetSize_le (evenVarSplit_hasUniformDetRep K m d)

/-- Evaluates a `k`-bit vector in base `4`: `∑_{j=0}^{k-1} b_j · 4^j`. -/
def evalEven : ∀ k, (Fin k → Bool) → ℕ
  | 0, _ => 0
  | k + 1, b => (if b 0 then 1 else 0) + 4 * evalEven k (Fin.tail b)

/-- The all-`false` bit vector evaluates to `0`. -/
theorem evalEven_false : ∀ k, evalEven k (fun _ => false) = 0
  | 0 => rfl
  | k + 1 => by
    change 0 + 4 * evalEven k (fun _ => false) = 0
    rw [evalEven_false k]

/-- Clearing a `true` bit `m` reduces `evalEven k b` by `4 ^ m`. -/
theorem evalEven_eq_add_pow : ∀ {k : ℕ} (b : Fin k → Bool) (m : Fin k),
    b m = true → evalEven k b = evalEven k (Function.update b m false) + 4 ^ m.1
  | 0, _, m, _ => Fin.elim0 m
  | k + 1, b, m, hm => by
    refine Fin.cases (motive := fun m => b m = true →
      evalEven (k + 1) b = evalEven (k + 1) (Function.update b m false) + 4 ^ m.1) ?_ ?_ m hm
    · intro h0
      have htail : Fin.tail (Function.update b 0 false) = Fin.tail b := by
        funext j; simp [Fin.tail]
      simp [evalEven, h0, htail]; omega
    · intro m' hm'
      have h0 : Function.update b m'.succ false 0 = b 0 :=
        Function.update_of_ne (Fin.succ_ne_zero m').symm _ _
      have htail : Fin.tail (Function.update b m'.succ false) =
          Function.update (Fin.tail b) m' false := by
        funext j
        by_cases hj : j = m'
        · subst hj; simp [Fin.tail]
        · simp [Fin.tail, Function.update_of_ne hj,
            Function.update_of_ne ((Fin.succ_injective _).ne hj)]
      have ih := evalEven_eq_add_pow (Fin.tail b) m' hm'
      simp only [evalEven, h0, htail, ih, Fin.val_succ, pow_succ']
      ring

/-- Even-positioned binary digits of `x` (`2^{2j}` places). -/
def evenBits (k x : ℕ) : Fin k → Bool := fun j => (x / 4 ^ j.1) % 2 == 1

/-- Odd-positioned binary digits of `x` (`2^{2j+1}` places). -/
def oddBits (k x : ℕ) : Fin k → Bool := fun j => ((x / 4 ^ j.1) / 2) % 2 == 1

/-- Every `x < 4^k` splits into its even-index and odd-index binary digits. -/
theorem evalEven_add_two_mul : ∀ k x, x < 4 ^ k →
    evalEven k (evenBits k x) + 2 * evalEven k (oddBits k x) = x
  | 0, x, hx => by simp [evalEven]; omega
  | k + 1, x, hx => by
    have hx' : x / 4 < 4 ^ k := by rw [pow_succ'] at hx; omega
    have he : Fin.tail (evenBits (k + 1) x) = evenBits k (x / 4) := by
      funext j; simp [Fin.tail, evenBits, pow_succ', Nat.div_div_eq_div_mul]
    have ho : Fin.tail (oddBits (k + 1) x) = oddBits k (x / 4) := by
      funext j; simp [Fin.tail, oddBits, pow_succ', Nat.div_div_eq_div_mul]
    have ih := evalEven_add_two_mul k (x / 4) hx'
    simp only [evalEven, he, ho, evenBits, oddBits, Fin.val_zero, pow_zero, Nat.div_one,
      beq_iff_eq]
    split_ifs <;> omega

/-- Pure-`ℕ` geometric-series bound for Blokhuis's construction (`n ≥ 3`):
`∑_{m=0}^{k-1} 4^m · 2^{(k - m) n} ≤ 2 · 2^{k n}`. -/
theorem blokhuisGeomSum {n : ℕ} (hn : 3 ≤ n) : ∀ k,
    ∑ m ∈ Finset.range k, 4 ^ m * 2 ^ ((k - m) * n) ≤ 2 * 2 ^ (k * n)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ']
    have hshift : (∑ m ∈ Finset.range k, 4 ^ (m + 1) * 2 ^ ((k + 1 - (m + 1)) * n)) =
        4 * ∑ m ∈ Finset.range k, 4 ^ m * 2 ^ ((k - m) * n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [pow_succ', mul_assoc]
    have h8 : 8 ≤ 2 ^ n :=
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have ih := blokhuisGeomSum hn k
    calc (∑ m ∈ Finset.range k, 4 ^ (m + 1) * 2 ^ ((k + 1 - (m + 1)) * n)) +
            4 ^ 0 * 2 ^ ((k + 1 - 0) * n)
        = 4 * (∑ m ∈ Finset.range k, 4 ^ m * 2 ^ ((k - m) * n)) + 2 ^ ((k + 1) * n) := by
            rw [hshift]; simp
      _ ≤ 4 * (2 * 2 ^ (k * n)) + 2 ^ ((k + 1) * n) := by gcongr
      _ = 8 * 2 ^ (k * n) + 2 ^ ((k + 1) * n) := by ring
      _ ≤ 2 ^ n * 2 ^ (k * n) + 2 ^ ((k + 1) * n) := by gcongr
      _ = 2 * 2 ^ ((k + 1) * n) := by
            rw [← pow_add, show n + k * n = (k + 1) * n by ring]; ring

/-- Scaled Blokhuis base exponent vector `j ↦ s · evalEven k (B j)` (`s = 1` for `A₀`, `s = 2`
for `A₁`). -/
def blokhuisBase (s k n : ℕ) (B : Fin n → Fin k → Bool) : Fin n → ℕ :=
  fun j => s * evalEven k (B j)

private def blokhuisFirstBit {k n : ℕ} (B : Fin n → Fin k → Bool)
    (hB : ∃ j m, B j m = true) : Fin k :=
  Finset.min' (Finset.univ.filter fun m : Fin k => ∃ j : Fin n, B j m = true)
    (by obtain ⟨j, m, hm⟩ := hB; exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hm⟩⟩)

private theorem blokhuisFirstBit_spec {k n : ℕ} (B : Fin n → Fin k → Bool)
    (hB : ∃ j m, B j m = true) : ∃ j : Fin n, B j (blokhuisFirstBit B hB) = true :=
  (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter fun m : Fin k => ∃ j : Fin n, B j m = true)
    (by obtain ⟨j, m, hm⟩ := hB; exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hm⟩⟩))).2

private def blokhuisFirstCoord {k n : ℕ} (B : Fin n → Fin k → Bool)
    (hB : ∃ j m, B j m = true) : Fin n :=
  Finset.min' (Finset.univ.filter fun j : Fin n => B j (blokhuisFirstBit B hB) = true)
    (by
      obtain ⟨j, hj⟩ := blokhuisFirstBit_spec B hB
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)

private theorem blokhuisFirstCoord_spec {k n : ℕ} (B : Fin n → Fin k → Bool)
    (hB : ∃ j m, B j m = true) :
    B (blokhuisFirstCoord B hB) (blokhuisFirstBit B hB) = true :=
  (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter fun j : Fin n => B j (blokhuisFirstBit B hB) = true)
    (by
      obtain ⟨j, hj⟩ := blokhuisFirstBit_spec B hB
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩))).2

private def blokhuisSeg (s k n : ℕ) (B : Fin n → Fin k → Bool)
    (hB : ∃ j m, B j m = true) : Finset (Fin n → ℕ) :=
  (Finset.range (s * 4 ^ (blokhuisFirstBit B hB).1)).image fun t =>
    Function.update (blokhuisBase s k n B) (blokhuisFirstCoord B hB)
      (blokhuisBase s k n B (blokhuisFirstCoord B hB) - t)

/-- Blokhuis's connected-to-zero fractal set `A₀*` (`s = 1`) and `A₁*` (`s = 2`) at bit-depth `k`
in `n` variables. -/
def blokhuisStar (s k n : ℕ) : Finset (Fin n → ℕ) :=
  insert 0 (Finset.univ.biUnion fun B : Fin n → Fin k → Bool =>
    if h : ∃ j m, B j m = true then blokhuisSeg s k n B h else ∅)

private theorem blokhuisBase_mem_blokhuisStar {s k n : ℕ} (hs : 1 ≤ s)
    (B : Fin n → Fin k → Bool) : blokhuisBase s k n B ∈ blokhuisStar s k n := by
  by_cases hB : ∃ j m, B j m = true
  · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨B, Finset.mem_univ _, ?_⟩)
    simp only [hB, dite_true]
    refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by positivity), ?_⟩
    simp
  · have h0 : blokhuisBase s k n B = 0 := by
      funext j
      have hfalse : B j = fun _ => false := by
        funext m
        cases h : B j m
        · rfl
        · exact absurd ⟨j, m, h⟩ hB
      simp [blokhuisBase, hfalse, evalEven_false]
    rw [h0]
    exact Finset.mem_insert_self _ _

/-- Both `A₀* = blokhuisStar 1 k n` and `A₁* = blokhuisStar 2 k n` are connected to `0`. -/
theorem blokhuisStar_connectedToZero {s : ℕ} (hs : 1 ≤ s) (k n : ℕ) :
    ConnectedToZero (blokhuisStar s k n) := by
  refine ⟨Finset.mem_insert_self _ _, fun a ha hne => ?_⟩
  rcases Finset.mem_insert.mp ha with rfl | hmem
  · exact absurd rfl hne
  · obtain ⟨B, _, hseg⟩ := Finset.mem_biUnion.mp hmem
    by_cases hB : ∃ j m, B j m = true
    · simp only [hB, dite_true] at hseg
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hseg
      rw [Finset.mem_range] at ht
      have hBj : B (blokhuisFirstCoord B hB) (blokhuisFirstBit B hB) = true :=
        blokhuisFirstCoord_spec B hB
      have hdecomp : blokhuisBase s k n B (blokhuisFirstCoord B hB) =
          s * evalEven k (Function.update (B (blokhuisFirstCoord B hB)) (blokhuisFirstBit B hB)
            false) + s * 4 ^ (blokhuisFirstBit B hB).1 := by
        simp only [blokhuisBase, evalEven_eq_add_pow _ _ hBj, mul_add]
      by_cases ht1 : t + 1 < s * 4 ^ (blokhuisFirstBit B hB).1
      · refine ⟨Function.update (blokhuisBase s k n B) (blokhuisFirstCoord B hB)
            (blokhuisBase s k n B (blokhuisFirstCoord B hB) - (t + 1)),
          Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨B, Finset.mem_univ _, by
            simp only [hB, dite_true]
            exact Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr ht1, rfl⟩⟩),
          blokhuisFirstCoord B hB, ?_⟩
        funext i
        by_cases hi : i = blokhuisFirstCoord B hB
        · subst hi; simp [Pi.single_eq_same]; omega
        · simp [hi]
      · let B' : Fin n → Fin k → Bool :=
          Function.update B (blokhuisFirstCoord B hB)
            (Function.update (B (blokhuisFirstCoord B hB)) (blokhuisFirstBit B hB) false)
        refine ⟨blokhuisBase s k n B', blokhuisBase_mem_blokhuisStar hs B',
          blokhuisFirstCoord B hB, ?_⟩
        funext i
        by_cases hi : i = blokhuisFirstCoord B hB
        · subst hi
          simp only [Function.update_self, Pi.add_apply, Pi.single_eq_same]
          have hB' : blokhuisBase s k n B' (blokhuisFirstCoord B hB) =
              s * evalEven k (Function.update (B (blokhuisFirstCoord B hB))
                (blokhuisFirstBit B hB) false) := by
            simp [B', blokhuisBase]
          rw [hB']
          omega
        · simp [B', blokhuisBase, hi]
    · simp only [hB, dite_false] at hseg; exact absurd hseg (Finset.notMem_empty _)

/-- **Blokhuis Cardinality Bound (Section 5).**  For `n ≥ 3`, `s ≥ 1`, and any `k : ℕ`,
`|blokhuisStar s k n| ≤ 2 · s · 2^{k n}`. -/
theorem card_blokhuisStar_le {s n : ℕ} (hs : 1 ≤ s) (hn : 3 ≤ n) (k : ℕ) :
    (blokhuisStar s k n).card ≤ 2 * s * 2 ^ (k * n) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hsub : blokhuisStar s 0 n ⊆ {0} := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | hmem
      · exact Finset.mem_singleton_self _
      · obtain ⟨B, _, hseg⟩ := Finset.mem_biUnion.mp hmem
        have hno : ¬∃ (j : Fin n) (m : Fin 0), B j m = true := fun ⟨_, m, _⟩ => Fin.elim0 m
        simp only [hno, dite_false] at hseg; exact absurd hseg (Finset.notMem_empty _)
    calc (blokhuisStar s 0 n).card ≤ ({0} : Finset (Fin n → ℕ)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
      _ ≤ 2 * s * 2 ^ (0 * n) := by simp; omega
  · let P (m : Fin k) : Finset (Fin n → Fin k → Bool) :=
      Finset.univ.filter fun B => ∃ h : ∃ j m', B j m' = true, blokhuisFirstBit B h = m
    have hcard_le : (blokhuisStar s k n).card ≤
        1 + ∑ m : Fin k, (P m).card * (s * 4 ^ m.1) := by
      calc (blokhuisStar s k n).card
          ≤ 1 + (Finset.univ.biUnion fun B : Fin n → Fin k → Bool =>
              if h : ∃ j m, B j m = true then blokhuisSeg s k n B h else ∅).card := by
              simpa [blokhuisStar, add_comm] using Finset.card_insert_le (0 : Fin n → ℕ)
                (Finset.univ.biUnion fun B : Fin n → Fin k → Bool =>
                  if h : ∃ j m, B j m = true then blokhuisSeg s k n B h else ∅)
        _ ≤ 1 + ∑ B : Fin n → Fin k → Bool,
              (if h : ∃ j m, B j m = true then blokhuisSeg s k n B h else ∅).card := by
              gcongr; exact Finset.card_biUnion_le
        _ ≤ 1 + ∑ B : Fin n → Fin k → Bool,
              if h : ∃ j m, B j m = true then s * 4 ^ (blokhuisFirstBit B h).1 else 0 := by
              gcongr with B _
              split_ifs with h
              · exact Finset.card_image_le.trans (by simp)
              · simp
        _ = 1 + ∑ m : Fin k, (P m).card * (s * 4 ^ m.1) := by
              congr 1
              have hpart : ∀ B : Fin n → Fin k → Bool,
                  (if h : ∃ j m, B j m = true then s * 4 ^ (blokhuisFirstBit B h).1 else 0) =
                    ∑ m : Fin k, if B ∈ P m then s * 4 ^ m.1 else 0 := by
                intro B
                by_cases h : ∃ j m, B j m = true
                · simp only [h, dite_true]
                  rw [Finset.sum_eq_single (blokhuisFirstBit B h)]
                  · simp [P, h]
                  · intro m _ hm; simp [P, h, Ne.symm hm]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                · simp only [h, dite_false]
                  exact (Finset.sum_eq_zero fun m _ => by simp [P, h]).symm
              simp_rw [hpart]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => by simp [Finset.sum_ite_mem]
    have hPm : ∀ m : Fin k, (P m).card ≤ 2 ^ ((k - m.1) * n) := by
      intro m
      have hcard_fun : Fintype.card (Fin n → Fin (k - m.1) → Bool) = 2 ^ ((k - m.1) * n) := by
        simp [← pow_mul, mul_comm]
      rw [← hcard_fun]
      refine Finset.card_le_card_of_injOn (fun B j r => B j ⟨m.1 + r.1, by omega⟩)
        (fun _ _ => Finset.mem_univ _) ?_
      intro B₁ h₁ B₂ h₂ heq
      obtain ⟨hB₁, hm₁⟩ := (Finset.mem_filter.mp h₁).2
      obtain ⟨hB₂, hm₂⟩ := (Finset.mem_filter.mp h₂).2
      funext j r
      by_cases hr : r.1 < m.1
      · have hf : ∀ (B : Fin n → Fin k → Bool) (hB : ∃ j m', B j m' = true),
            blokhuisFirstBit B hB = m → B j r = false := by
          intro B hB hm
          cases hval : B j r
          · rfl
          · have hle : m ≤ r := hm ▸ Finset.min'_le _ r
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hval⟩)
            exact absurd (Fin.le_def.mp hle) (by omega)
        rw [hf B₁ hB₁ hm₁, hf B₂ hB₂ hm₂]
      · have h := congrFun (congrFun heq j) ⟨r.1 - m.1, by omega⟩
        have hr_eq : (⟨m.1 + (r.1 - m.1), by omega⟩ : Fin k) = r := Fin.ext (by dsimp; omega)
        simpa [hr_eq] using h
    have hP0 : (P ⟨0, hk⟩).card ≤ 2 ^ (k * n) - 1 := by
      have hsub : P ⟨0, hk⟩ ⊆ Finset.univ.erase (fun _ _ => false) := by
        intro B hB
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h0
        obtain ⟨⟨j, m, hm⟩, _⟩ := (Finset.mem_filter.mp hB).2
        rw [h0] at hm; cases hm
      have hcard_all : Fintype.card (Fin n → Fin k → Bool) = 2 ^ (k * n) := by
        simp [← pow_mul, mul_comm]
      exact (Finset.card_le_card hsub).trans (by simp [hcard_all])
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun m : Fin k => (P m).card * (s * 4 ^ m.1)) (Finset.mem_univ ⟨0, hk⟩)
    have hsplit2 := Finset.add_sum_erase Finset.univ
      (fun m : Fin k => 2 ^ ((k - m.1) * n) * (s * 4 ^ m.1)) (Finset.mem_univ ⟨0, hk⟩)
    have hpos2 : 1 ≤ 2 ^ (k * n) := Nat.one_le_pow _ _ (by norm_num)
    have h0term : 1 + (P ⟨0, hk⟩).card * (s * 4 ^ (⟨0, hk⟩ : Fin k).1) ≤
        2 ^ ((k - (⟨0, hk⟩ : Fin k).1) * n) * (s * 4 ^ (⟨0, hk⟩ : Fin k).1) := by
      simp only [Nat.sub_zero, pow_zero, mul_one]
      have : (P ⟨0, hk⟩).card * s ≤ (2 ^ (k * n) - 1) * s := Nat.mul_le_mul_right s hP0
      have hsub : (2 ^ (k * n) - 1) * s + s = 2 ^ (k * n) * s := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hpos2]
      omega
    have hrest : ∑ m ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k), (P m).card * (s * 4 ^ m.1) ≤
        ∑ m ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k), 2 ^ ((k - m.1) * n) * (s * 4 ^ m.1) :=
      Finset.sum_le_sum fun m _ => Nat.mul_le_mul_right _ (hPm m)
    have hsum_eq : (∑ m : Fin k, 2 ^ ((k - m.1) * n) * (s * 4 ^ m.1)) =
        s * ∑ m ∈ Finset.range k, 4 ^ m * 2 ^ ((k - m) * n) := by
      rw [Fin.sum_univ_eq_sum_range (fun m => 2 ^ ((k - m) * n) * (s * 4 ^ m)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    calc (blokhuisStar s k n).card
        ≤ 1 + ∑ m : Fin k, (P m).card * (s * 4 ^ m.1) := hcard_le
      _ = (1 + (P ⟨0, hk⟩).card * (s * 4 ^ (⟨0, hk⟩ : Fin k).1)) +
            ∑ m ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k), (P m).card * (s * 4 ^ m.1) := by
            rw [← hsplit, add_assoc]
      _ ≤ 2 ^ ((k - (⟨0, hk⟩ : Fin k).1) * n) * (s * 4 ^ (⟨0, hk⟩ : Fin k).1) +
            ∑ m ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k), 2 ^ ((k - m.1) * n) * (s * 4 ^ m.1) :=
            Nat.add_le_add h0term hrest
      _ = ∑ m : Fin k, 2 ^ ((k - m.1) * n) * (s * 4 ^ m.1) := hsplit2
      _ = s * ∑ m ∈ Finset.range k, 4 ^ m * 2 ^ ((k - m) * n) := hsum_eq
      _ ≤ s * (2 * 2 ^ (k * n)) := Nat.mul_le_mul_left s (blokhuisGeomSum hn k)
      _ = 2 * s * 2 ^ (k * n) := by ring

/-- **Blokhuis Upper Bound (Section 5).**  For every commutative ring `K`, every `n ≥ 3`, and
every `d ≥ 1`, `N*(n, d)² ≤ 36 · 4^n · d^n` (so `N*(n, d) ≤ 6 · (2 √d)^n = O_n(d^{n/2})`). -/
theorem blokhuis_upper_bound (K : Type*) [CommRing K] {n d : ℕ} (hn : 3 ≤ n) (hd : 1 ≤ d) :
    (minUniformDetSize K n d) ^ 2 ≤ 36 * 4 ^ n * d ^ n := by
  let k := Nat.log 4 d + 1
  have hlt : d < 4 ^ k := Nat.lt_pow_succ_log_self (by norm_num) d
  have hle : 4 ^ k ≤ 4 * d := by
    have hpow : 4 ^ Nat.log 4 d ≤ d := Nat.pow_log_le_self 4 (by omega)
    calc 4 ^ k = 4 * 4 ^ Nat.log 4 d := by simp [k, pow_succ']
      _ ≤ 4 * d := Nat.mul_le_mul_left 4 hpow
  have hrep : HasUniformDetRep K n d ((blokhuisStar 1 k n).card + (blokhuisStar 2 k n).card - 1) :=
    prop52_of_connectedToZero (K := K) (blokhuisStar_connectedToZero (by norm_num) k n)
      (blokhuisStar_connectedToZero (by norm_num) k n) fun a ha => by
        refine ⟨blokhuisBase 1 k n (fun j => evenBits k (a j)),
          blokhuisBase_mem_blokhuisStar (by norm_num) _,
          blokhuisBase 2 k n (fun j => oddBits k (a j)),
          blokhuisBase_mem_blokhuisStar (by norm_num) _, Or.inl ?_⟩
        funext j
        have haj : a j < 4 ^ k :=
          lt_of_le_of_lt ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ j)).trans (mem_simplex.mp ha)) hlt
        simpa [blokhuisBase] using (evalEven_add_two_mul k (a j) haj).symm
  have hN : minUniformDetSize K n d ≤ 6 * 2 ^ (k * n) :=
    calc minUniformDetSize K n d
        ≤ (blokhuisStar 1 k n).card + (blokhuisStar 2 k n).card - 1 := minUniformDetSize_le hrep
      _ ≤ (blokhuisStar 1 k n).card + (blokhuisStar 2 k n).card := Nat.sub_le _ _
      _ ≤ 2 * 1 * 2 ^ (k * n) + 2 * 2 * 2 ^ (k * n) :=
            Nat.add_le_add (card_blokhuisStar_le (by norm_num) hn k)
              (card_blokhuisStar_le (by norm_num) hn k)
      _ = 6 * 2 ^ (k * n) := by ring
  calc (minUniformDetSize K n d) ^ 2
      ≤ (6 * 2 ^ (k * n)) ^ 2 := Nat.pow_le_pow_left hN 2
    _ = 36 * (4 ^ k) ^ n := by
          rw [mul_pow, ← pow_mul, show k * n * 2 = 2 * k * n by ring, pow_mul, pow_mul]
          norm_num
    _ ≤ 36 * (4 * d) ^ n := Nat.mul_le_mul_left 36 (Nat.pow_le_pow_left hle n)
    _ = 36 * 4 ^ n * d ^ n := by rw [mul_pow]; ring

/-- Every `(n, d)` admits some uniform determinantal representation over any commutative ring `K`
(via Proposition 4.3 applied to the entire simplex `Δ_d`). -/
theorem exists_uniformDetRep (K : Type*) [CommRing K] (n d : ℕ) :
    HasUniformDetRep K n d ((n + d).choose n) := by
  have hconn : ConnectedToZero (simplex n d) := by
    have h := halfSimplex_connectedToZero (n := n) (d := d) (fun _ => False)
    simpa using h
  have hrep := prop43_of_connectedToZero (K := K) hconn (fun a ha => ⟨a, ha, Or.inl rfl⟩)
  rw [card_simplex] at hrep
  obtain ⟨rep, _, _⟩ := hrep
  exact ⟨rep⟩

/-- Exact degree-`0` uniform determinantal complexity: `N*(n, 0) = 1` over any nontrivial
commutative ring `K`. -/
theorem minUniformDetSize_deg0 (K : Type*) [CommRing K] [Nontrivial K] (n : ℕ) :
    minUniformDetSize K n 0 = 1 := by
  have h1 : HasUniformDetRep K n 0 1 := by
    simpa using exists_uniformDetRep K n 0
  refine le_antisymm (minUniformDetSize_le h1) (le_minUniformDetSize h1 fun N ⟨rep⟩ => ?_)
  by_contra hlt
  have hN0 : N = 0 := by omega
  subst hN0
  have hdet := rep.det_specialize (MvPolynomial.eval (fun _ : Fin n => (0 : K))) (fun _ => (0 : K))
  have h01 : (1 : K) = 0 := by
    have hLHS : (Matrix.of fun r s : Fin 0 =>
        MvPolynomial.eval (fun _ : Fin n => (0 : K)) (rep.M0 r s) +
          ∑ a ∈ simplex n 0, (0 : K) *
            MvPolynomial.eval (fun _ : Fin n => (0 : K)) (rep.Mc a r s)).det = 1 :=
      Matrix.det_isEmpty
    rw [hLHS] at hdet
    simp at hdet
  exact one_ne_zero h01

/-- **Theorem 1.3 (Asymptotic `Θ_n(d^{n/2})` Law).**  For every field `K`, every `n ≥ 2`, and
every `d ≥ 1`, the minimal uniform determinantal size `N = N*(n, d)` satisfies both the universal
lower bound `C(n + d, n) ≤ N² · n + N` and the Blokhuis / bivariate upper bound
`N² ≤ 36 · 4^n · d^n`. -/
theorem theorem_1_3 (K : Type*) [Field K] {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    (n + d).choose n ≤ (minUniformDetSize K n d) ^ 2 * n + minUniformDetSize K n d ∧
    (minUniformDetSize K n d) ^ 2 ≤ 36 * 4 ^ n * d ^ n := by
  refine ⟨?_, ?_⟩
  · obtain ⟨rep⟩ := hasUniformDetRep_minUniformDetSize (exists_uniformDetRep K n d)
    simpa [Fintype.card_fin] using rep.choose_le
  · rcases eq_or_lt_of_le hn with rfl | hgt
    · have h2 : minUniformDetSize K 2 d ≤ 2 * d :=
        (minUniformDetSize_two_le K hd).trans (Nat.sub_le _ _)
      calc (minUniformDetSize K 2 d) ^ 2 ≤ (2 * d) ^ 2 := Nat.pow_le_pow_left h2 2
        _ = 4 * d ^ 2 := by ring
        _ ≤ 36 * 4 ^ 2 * d ^ 2 := by nlinarith
    · exact blokhuis_upper_bound K hgt hd

end PNP.BDDHP17CartanAndBlokhuisBounds
