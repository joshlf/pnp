/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.Ring
import PNP.IdealProofSystemAndValiant

/-!
# MacMahon Master Theorem and the `VP → VNP` Diagonal Chasm (`Malod–Portier '08`)

This module formalizes MacMahon's Master Theorem as an unconditional separation mechanism between
easy algebraic polynomial families (`VP`) and hard multilinear coefficient extraction (`VNP` / `#P`):

1. **`macMahonFamily R ∈ VP` (`macMahon_in_vp`):**
   The bilinear matrix-vector product family `∏_{i < n} ∑_{j < n} A_{i, j} x_j` over `n^2 + n`
   inputs is computed unconditionally by polynomial-size algebraic circuits (`≤ 5(n+2)^2`, degree
   `≤ 2n`) over every commutative ring `R`.
2. **Product & Determinant–Inverse Coefficient Extraction:**
   - `macMahon_coeff_prod_eq_perm`: extracting `[x_0 ⋯ x_{n-1}]` from `∏_i ∑_j A_{ij} x_j`
     yields `Matrix.permanent A` over every `[CommRing R]`.
   - `macMahon_det_inv_diag_coeff_eq_perm`: extracting `[x_0 ⋯ x_{n-1}]` from
     `det(I - diag(x) A)^{-1}` in `MvPowerSeries (Fin n) R` yields `Matrix.permanent A` via a
     sign-reversing cycle-toggling involution (`macMahon_conv_zero`).
   - `permanentFamily_eval_eq_matrix_permanent`: connects `PNP.IdealProofSystem.permanentFamily R`
     directly to `Matrix.permanent`.
3. **Choice-Free `decide` Witnesses (`witness_macMahon_decide`):**
   Verifies MacMahon product inclusion-exclusion (`Ryser`) and multilinear `det(I - XA) * perm_S(A) = 1`
   on concrete `2×2` (`perm = 29`) and `3×3` (`perm = 79`) integer matrices without `Classical.choice`.

## References
- P. A. MacMahon, *Combinatory Analysis*, Vol. 1, Cambridge University Press (1915).
- G. Malod and N. Portier, *Characterizing Valiant's algebraic complexity classes*, J. Complexity
  24 (2008), 16–38, `doi:10.1016/j.jco.2006.09.006`.
-/

namespace PNP.MacMahonMasterVNPChasmCore

open PNP.IdealProofSystem
open scoped Matrix BigOperators

/-! ## Section 3: MacMahon Master Theorem `VP → VNP` Diagonal Chasm (`Malod–Portier '08`) -/

private theorem evalHom_algExpr_sum {R S : Type} [CommRing R] [CommRing S] {K : Nat}
    (ι : R →+* S) (x : Fin K → S) :
    ∀ es : List (AlgExpr R K), (AlgExpr.sum es).evalHom ι x = (es.map (·.evalHom ι x)).sum
  | [] => by simp [AlgExpr.sum, AlgExpr.evalHom]
  | e :: es => by simp [AlgExpr.sum, AlgExpr.evalHom, evalHom_algExpr_sum ι x es]

private theorem evalHom_algExpr_prod {R S : Type} [CommRing R] [CommRing S] {K : Nat}
    (ι : R →+* S) (x : Fin K → S) :
    ∀ es : List (AlgExpr R K), (AlgExpr.prod es).evalHom ι x = (es.map (·.evalHom ι x)).prod
  | [] => by simp [AlgExpr.prod, AlgExpr.evalHom]
  | e :: es => by simp [AlgExpr.prod, AlgExpr.evalHom, evalHom_algExpr_prod ι x es]

private theorem algExpr_sum_le {R : Type} [CommRing R] {K : Nat} :
    ∀ (es : List (AlgExpr R K)) (G D : Nat), (∀ e ∈ es, e.numGates ≤ G ∧ e.deg ≤ D) →
      (AlgExpr.sum es).numGates ≤ es.length * (G + 1) + 1 ∧ (AlgExpr.sum es).deg ≤ D
  | [], _, _, _ => by simp [AlgExpr.sum, AlgExpr.numGates, AlgExpr.deg]
  | e :: es, G, D, h => by
      have he := h e List.mem_cons_self
      have htl := algExpr_sum_le es G D fun a ha => h a (List.mem_cons_of_mem e ha)
      simp only [AlgExpr.sum, AlgExpr.numGates, AlgExpr.deg, List.length_cons, Nat.add_mul,
        Nat.one_mul]
      exact ⟨by omega, Nat.max_le.mpr ⟨he.2, htl.2⟩⟩

private theorem algExpr_prod_le {R : Type} [CommRing R] {K : Nat} :
    ∀ (es : List (AlgExpr R K)) (G D : Nat), (∀ e ∈ es, e.numGates ≤ G ∧ e.deg ≤ D) →
      (AlgExpr.prod es).numGates ≤ es.length * (G + 1) + 1 ∧ (AlgExpr.prod es).deg ≤ es.length * D
  | [], _, _, _ => by simp [AlgExpr.prod, AlgExpr.numGates, AlgExpr.deg]
  | e :: es, G, D, h => by
      have he := h e List.mem_cons_self
      have htl := algExpr_prod_le es G D fun a ha => h a (List.mem_cons_of_mem e ha)
      simp only [AlgExpr.prod, AlgExpr.numGates, AlgExpr.deg, List.length_cons, Nat.add_mul,
        Nat.one_mul]; omega

/-- Syntactic algebraic circuit expression computing `∏_{i < n} ∑_{j < n} A_{i, j} x_j`. -/
def macMahonExpr (R : Type) [CommRing R] (n : Nat) : AlgExpr R (n * n + n) :=
  AlgExpr.prod ((List.finRange n).map fun i => AlgExpr.sum ((List.finRange n).map fun j =>
    AlgExpr.mul (.var ⟨i.val * n + j.val, by
      have hi : i.val + 1 ≤ n := i.isLt
      have hj : j.val < n := j.isLt
      have hmul : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega⟩)
      (.var ⟨n * n + j.val, by have := j.isLt; omega⟩)))

private theorem map_list_sum {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) {α : Type} :
    ∀ (xs : List α) (f : α → S), φ (xs.map f).sum = (xs.map fun a => φ (f a)).sum
  | [], _ => map_zero φ
  | x :: xs, f => by simp [map_add, map_list_sum φ xs f]

private theorem map_list_prod {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) {α : Type} :
    ∀ (xs : List α) (f : α → S), φ (xs.map f).prod = (xs.map fun a => φ (f a)).prod
  | [], _ => map_one φ
  | x :: xs, f => by simp [map_mul, map_list_prod φ xs f]

/-- Polynomial family `∏_{i < n} ∑_{j < n} A_{i, j} x_j` over `n^2 + n` inputs (`InVP R`). -/
def macMahonFamily (R : Type) [CommRing R] : PolyFamily R where
  numVars n := n * n + n
  evalHom := fun _ n v =>
    ((List.finRange n).map fun i => ((List.finRange n).map fun j =>
      v ⟨i.val * n + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩ *
      v ⟨n * n + j.val, by have := j.isLt; omega⟩).sum).prod
  map_evalHom := fun _ φ n v => by
    rw [map_list_prod]; congr 1; apply List.map_congr_left; intro i _
    rw [map_list_sum]; simp [map_mul]

private theorem macMahonExpr_bounds (R : Type) [CommRing R] (n : Nat) :
    (macMahonExpr R n).numGates ≤ n * (4 * n + 2) + 1 ∧ (macMahonExpr R n).deg ≤ 2 * n := by
  have hb := algExpr_prod_le (R := R) (K := n * n + n) ((List.finRange n).map fun i =>
    AlgExpr.sum ((List.finRange n).map fun j =>
      AlgExpr.mul (.var ⟨i.val * n + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩)
        (.var ⟨n * n + j.val, by have := j.isLt; omega⟩))) (4 * n + 1) 2 (fun e he => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    have hs := algExpr_sum_le (R := R) (K := n * n + n) ((List.finRange n).map fun j =>
      AlgExpr.mul (.var ⟨i.val * n + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩)
        (.var ⟨n * n + j.val, by have := j.isLt; omega⟩)) 3 2 (fun t ht => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht; simp [AlgExpr.numGates, AlgExpr.deg])
    rw [List.length_map, List.length_finRange] at hs; exact ⟨by omega, hs.2⟩)
  rw [List.length_map, List.length_finRange] at hb; rw [Nat.mul_comm n 2] at hb; exact hb

/-- **`macMahonFamily R ∈ VP` (`macMahon_in_vp`):** the MacMahon linear-product family lies
unconditionally in `InVP R` over every commutative ring `R` (size `≤ 5(n+2)^2`, degree `≤ 2n`). -/
theorem macMahon_in_vp (R : Type) [CommRing R] : InVP R (macMahonFamily R) := by
  refine ⟨⟨2, 2, fun n => by
      dsimp only [macMahonFamily]; have hsq : 2 * (n + 2) ^ 2 = 2 * (n * n) + 8 * n + 8 := by ring
      omega⟩,
    fun n => (macMahonExpr R n).toCircuit, 5, 2, 2, 1, fun n => ?_, fun n => ?_, fun n S _ ι v => ?_⟩
  · have hsp := (macMahonExpr R n).toCircuit_spec; have hb := macMahonExpr_bounds R n
    dsimp only [macMahonFamily]; rw [hsp.1]
    have hsq : 5 * (n + 2) ^ 2 = 5 * (n * n) + 20 * n + 20 := by ring
    have h4 : n * (4 * n + 2) = 4 * (n * n) + 2 * n := by ring
    omega
  · have hsp := (macMahonExpr R n).toCircuit_spec; have hb := macMahonExpr_bounds R n
    dsimp only [macMahonFamily]; rw [hsp.2.1, Nat.pow_one]; omega
  · dsimp only [macMahonFamily] at v ⊢; rw [(macMahonExpr R n).toCircuit_spec.2.2]
    dsimp only [macMahonExpr]; rw [evalHom_algExpr_prod, List.map_map]; congr 1
    apply List.map_congr_left; intro i _; dsimp only [Function.comp_def]
    rw [evalHom_algExpr_sum, List.map_map]; rfl

/-- Indicator multidegree `∑_{i ∈ S} e_i` for a finite subset `S : Finset (Fin n)`. -/
noncomputable def diagMask {n : ℕ} (S : Finset (Fin n)) : Fin n →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single i 1

private theorem diagMask_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    diagMask S i = if i ∈ S then 1 else 0 := by
  simp only [diagMask, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (fun h => absurd hi h)]
    simp
  · simp only [hi, ↓reduceIte]
    exact Finset.sum_eq_zero fun j hj => by simp [show j ≠ i from fun h => hi (h ▸ hj)]

private theorem mvPoly_prod_X_eq_monomial {n : ℕ} {R : Type*} [CommRing R] (g : Fin n → Fin n) :
    ∀ s : Finset (Fin n),
      (∏ i ∈ s, (MvPolynomial.X (g i) : MvPolynomial (Fin n) R)) =
        MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (g i) 1) 1 := by
  intro s; induction s using Finset.induction with
  | empty => simp [MvPolynomial.monomial_zero']
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]

/-- **MacMahon Product Coefficient Extraction (`macMahon_coeff_prod_eq_perm`):**
Over any `[CommRing R]`, extracting `[x_0 ⋯ x_{n-1}]` from `∏_{i < n} ∑_{j < n} A_{i, j} x_j`
produces `Matrix.permanent A`. -/
theorem macMahon_coeff_prod_eq_perm {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    (∏ i : Fin n, ∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j).coeff
        (diagMask (Finset.univ : Finset (Fin n))) =
      Matrix.permanent A := by
  classical
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, MvPolynomial.coeff_sum]
  have hterm : ∀ g : Fin n → Fin n,
      (∏ i : Fin n, MvPolynomial.C (A i (g i)) * MvPolynomial.X (g i)).coeff
          (diagMask (Finset.univ : Finset (Fin n))) =
        if Function.Bijective g then ∏ i : Fin n, A i (g i) else 0 := by
    intro g
    rw [Finset.prod_mul_distrib, ← map_prod MvPolynomial.C, mvPoly_prod_X_eq_monomial,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    have hiff : (∑ i : Fin n, Finsupp.single (g i) 1) = diagMask Finset.univ ↔
        Function.Bijective g := by
      constructor
      · intro heq
        refine (Fintype.bijective_iff_surjective_and_card g).mpr ⟨fun j => ?_, rfl⟩
        by_contra hnone
        have h0 := congrArg (fun f : Fin n →₀ ℕ => f j) heq
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
          diagMask_apply, Finset.mem_univ, ↓reduceIte] at h0
        rw [Finset.sum_eq_zero fun i _ => by
          simp [show g i ≠ j from fun h => hnone ⟨i, h⟩]] at h0
        omega
      · intro hg; exact Fintype.sum_bijective g hg _ _ (fun _ => rfl)
    by_cases hg : Function.Bijective g
    · simp only [hg, ↓reduceIte, hiff.mpr hg]
    · have hne : (∑ i : Fin n, Finsupp.single (g i) 1) ≠ diagMask Finset.univ :=
        fun h => hg (hiff.mp h)
      simp only [hg, ↓reduceIte, hne]
  simp_rw [hterm]
  rw [← Finset.sum_filter, ← Matrix.permanent_transpose, Matrix.permanent]
  refine (Finset.sum_bij (fun (σ : Equiv.Perm (Fin n)) _ => (σ : Fin n → Fin n)) ?_ ?_ ?_ ?_).symm
  · intro σ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩
  · intro σ₁ _ σ₂ _ h; exact DFunLike.coe_injective h
  · intro g hg; obtain ⟨_, hb⟩ := Finset.mem_filter.mp hg
    exact ⟨Equiv.ofBijective g hb, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

private noncomputable def permFix {n : ℕ} (U : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π => ∀ i, i ∉ U → π i = i

private theorem diagMask_injective {n : ℕ} : Function.Injective (diagMask (n := n)) := by
  intro S₁ S₂ h; ext i
  have hi := congrArg (fun f : Fin n →₀ ℕ => f i) h
  rw [diagMask_apply, diagMask_apply] at hi
  by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp_all

private theorem coeff_det_one_sub_diag_mul {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n)) :
    MvPowerSeries.coeff (diagMask S)
      (1 - Matrix.diagonal (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin n) R)) *
        A.map MvPowerSeries.C).det =
      (-1 : R) ^ S.card *
        ∑ π ∈ permFix S, ((π.sign : ℤ) : R) * ∏ j ∈ S, A j (π j) := by
  classical
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) :=
    1 - Matrix.diagonal MvPolynomial.X * A.map MvPolynomial.C
  have hcoe : (M.det : MvPowerSeries (Fin n) R) =
      (1 - Matrix.diagonal (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin n) R)) *
        A.map MvPowerSeries.C).det := by
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, RingHom.map_det]
    congr 1; funext i j
    change MvPolynomial.coeToMvPowerSeries.ringHom (M i j) = _
    simp only [M, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.map_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      map_sub]
    by_cases hij : i = j <;> simp [hij]
  rw [← hcoe, MvPolynomial.coeff_coe, M.det_apply]
  simp_rw [Units.smul_def, zsmul_eq_mul, MvPolynomial.coeff_sum,
    show ∀ (z : ℤ) (p : MvPolynomial (Fin n) R),
      ((z : MvPolynomial (Fin n) R) * p).coeff (diagMask S) = (z : R) * p.coeff (diagMask S) from
      fun z p => by rw [← map_intCast (MvPolynomial.C : R →+* MvPolynomial (Fin n) R),
        MvPolynomial.coeff_C_mul]]
  have hinv_sum :
      (∑ σ : Equiv.Perm (Fin n),
        ((σ.sign : ℤ) : R) * (∏ i : Fin n, M (σ i) i).coeff (diagMask S)) =
      ∑ π : Equiv.Perm (Fin n),
        ((π⁻¹.sign : ℤ) : R) * (∏ i : Fin n, M (π⁻¹ i) i).coeff (diagMask S) :=
    (Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun _ => rfl).symm
  rw [hinv_sum]
  have hpi : ∀ π : Equiv.Perm (Fin n),
      (∏ i : Fin n, M (π⁻¹ i) i).coeff (diagMask S) =
        if π ∈ permFix S then (-1 : R) ^ S.card * ∏ j ∈ S, A j (π j) else 0 := by
    intro π
    have hprod : (∏ i : Fin n, M (π⁻¹ i) i) =
        ∏ j : Fin n, ((if j = π j then (1 : MvPolynomial (Fin n) R) else 0) +
          MvPolynomial.C (-A j (π j)) * MvPolynomial.X j) := by
      refine (Fintype.prod_equiv π _ _ fun i => ?_).symm
      simp [M, Matrix.one_apply, Matrix.mul_apply, Matrix.diagonal_apply, sub_eq_add_neg, mul_comm]
    rw [hprod, Finset.prod_add, MvPolynomial.coeff_sum]
    have hU : ∀ U ∈ (Finset.univ : Finset (Fin n)).powerset,
        ((∏ j ∈ U, (if j = π j then (1 : MvPolynomial (Fin n) R) else 0)) *
          ∏ j ∈ Finset.univ \ U, MvPolynomial.C (-A j (π j)) * MvPolynomial.X j).coeff
            (diagMask S) =
          if U = Finset.univ \ S ∧ π ∈ permFix S then
            (-1 : R) ^ S.card * ∏ j ∈ S, A j (π j)
          else 0 := by
      intro U _
      have h1 : (∏ j ∈ U, (if j = π j then (1 : MvPolynomial (Fin n) R) else 0)) =
          MvPolynomial.C (if ∀ j ∈ U, j = π j then (1 : R) else 0) := by
        split_ifs with hall
        · rw [map_one]; exact Finset.prod_eq_one fun j hj => by
            split_ifs with hij <;> [rfl; exact absurd (hall j hj) hij]
        · rw [map_zero]; push Not at hall; obtain ⟨j, hj, hne⟩ := hall
          exact Finset.prod_eq_zero hj (by simp [hne])
      have h2 : (∏ j ∈ Finset.univ \ U, MvPolynomial.C (-A j (π j)) * MvPolynomial.X j) =
          MvPolynomial.monomial (diagMask (Finset.univ \ U))
            ((-1 : R) ^ (Finset.univ \ U).card * ∏ j ∈ Finset.univ \ U, A j (π j)) := by
        rw [Finset.prod_mul_distrib, ← map_prod MvPolynomial.C, mvPoly_prod_X_eq_monomial,
          MvPolynomial.C_mul_monomial, mul_one]
        congr 2; simp_rw [show ∀ j, -A j (π j) = (-1 : R) * A j (π j) from fun j => by ring,
          Finset.prod_mul_distrib, Finset.prod_const]
      rw [h1, h2, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
      have hU_eq : diagMask (Finset.univ \ U) = diagMask S ↔ U = Finset.univ \ S := by
        constructor
        · intro he; have := diagMask_injective he
          ext x; have hx := Finset.ext_iff.mp this x; simp at hx ⊢; tauto
        · rintro rfl; congr 1; ext x; simp
      rw [if_congr hU_eq rfl rfl]
      by_cases hU' : U = Finset.univ \ S
      · subst hU'
        have hsdiff : Finset.univ \ (Finset.univ \ S) = S :=
          Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)
        have hfix : (∀ j ∈ Finset.univ \ S, j = π j) ↔ π ∈ permFix S := by
          simp [permFix, eq_comm]
        simp only [↓reduceIte, true_and]
        by_cases hp : π ∈ permFix S
        · simp only [hp, ↓reduceIte]
          split_ifs with hall'
          · rw [one_mul, hsdiff]
          · exact absurd (hfix.mpr hp) hall'
        · simp only [hp, ↓reduceIte]
          split_ifs with hall'
          · exact absurd (hfix.mp hall') hp
          · rw [zero_mul]
      · simp only [hU', ↓reduceIte, false_and]
    rw [Finset.sum_congr rfl hU]
    by_cases hp : π ∈ permFix S
    · simp only [hp, and_true, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_powerset,
        Finset.subset_univ]
    · simp only [hp, and_false, ↓reduceIte, Finset.sum_const_zero]
  simp_rw [hpi, Equiv.Perm.sign_inv, mul_ite, mul_zero, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun π _ => by ring

private theorem permFix_inv_mem {n : ℕ} {U : Finset (Fin n)} {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ permFix U) : π⁻¹ ∈ permFix U := by
  rw [permFix, Finset.mem_filter] at hπ ⊢
  refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
  have h1 : π⁻¹ (π i) = i := π.symm_apply_apply i
  rwa [hπ.2 i hi] at h1

private theorem permFix_mapsTo {n : ℕ} {U : Finset (Fin n)} {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ permFix U) {x : Fin n} (hx : x ∈ U) : π x ∈ U := by
  by_contra hnx
  have hfix := (Finset.mem_filter.mp hπ).2 (π x) hnx
  exact hnx ((π.injective hfix).symm ▸ hx)

private theorem zpow_mem_of_mapsTo {n : ℕ} {σ : Equiv.Perm (Fin n)} {U : Finset (Fin n)}
    (h1 : ∀ y ∈ U, σ y ∈ U) (h2 : ∀ y ∈ U, σ⁻¹ y ∈ U) {x : Fin n} (hx : x ∈ U) :
    ∀ k : ℤ, (σ ^ k) x ∈ U := by
  intro k; induction k using Int.induction_on with
  | zero => simpa using hx
  | succ k ih => rw [add_comm, zpow_add, zpow_one]; exact h1 _ ih
  | pred k ih => rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]; exact h2 _ ih

private theorem cycleOf_sign_mul_neg_one_pow {n : ℕ} {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin n)) (x₀ : Fin n) :
    (((σ.cycleOf x₀).sign : ℤ) : R) =
      -((-1 : R) ^ (Finset.univ.filter (σ.SameCycle x₀)).card) := by
  classical
  by_cases hx : σ x₀ = x₀
  · have hfilt : Finset.univ.filter (σ.SameCycle x₀) = {x₀} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨k, hk⟩ => by
        rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hx] at hk; exact hk.symm,
        fun hy => hy ▸ Equiv.Perm.SameCycle.rfl⟩
    rw [(Equiv.Perm.cycleOf_eq_one_iff σ).mpr hx, Equiv.Perm.sign_one, hfilt, Finset.card_singleton]
    simp
  · have hsup : (σ.cycleOf x₀).support = Finset.univ.filter (σ.SameCycle x₀) := by
      ext y; simp [Equiv.Perm.mem_support_cycleOf_iff' hx]
    rw [(Equiv.Perm.isCycle_cycleOf σ hx).sign, hsup]; simp

private theorem macMahon_conv_zero {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) {T : Finset (Fin n)} (hT : T.Nonempty) :
    ∑ S ∈ T.powerset, (-1 : R) ^ S.card *
      (∑ π ∈ permFix S, ((π.sign : ℤ) : R) * ∏ j ∈ S, A j (π j)) *
      (∑ τ ∈ permFix (T \ S), ∏ j ∈ T \ S, A j (τ j)) = 0 := by
  classical
  let Good : Finset (Finset (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
    (T.powerset ×ˢ (Finset.univ ×ˢ Finset.univ)).filter
      fun p => p.2.1 ∈ permFix p.1 ∧ p.2.2 ∈ permFix (T \ p.1)
  let f : Finset (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → R := fun p =>
    (-1 : R) ^ p.1.card * ((p.2.1.sign : ℤ) : R) *
      (∏ j ∈ p.1, A j (p.2.1 j)) * (∏ j ∈ T \ p.1, A j (p.2.2 j))
  have hsum_eq : (∑ S ∈ T.powerset, (-1 : R) ^ S.card *
      (∑ π ∈ permFix S, ((π.sign : ℤ) : R) * ∏ j ∈ S, A j (π j)) *
      (∑ τ ∈ permFix (T \ S), ∏ j ∈ T \ S, A j (τ j))) = ∑ p ∈ Good, f p := by
    have hsplit : ∀ S ∈ T.powerset, (-1 : R) ^ S.card *
        (∑ π ∈ permFix S, ((π.sign : ℤ) : R) * ∏ j ∈ S, A j (π j)) *
        (∑ τ ∈ permFix (T \ S), ∏ j ∈ T \ S, A j (τ j)) =
        ∑ π ∈ permFix S, ∑ τ ∈ permFix (T \ S), f (S, π, τ) := by
      intro S _
      calc (-1 : R) ^ S.card *
            (∑ π ∈ permFix S, ((π.sign : ℤ) : R) * ∏ j ∈ S, A j (π j)) *
            (∑ τ ∈ permFix (T \ S), ∏ j ∈ T \ S, A j (τ j))
          = (∑ π ∈ permFix S, (-1 : R) ^ S.card * (((π.sign : ℤ) : R) * ∏ j ∈ S, A j (π j))) *
              (∑ τ ∈ permFix (T \ S), ∏ j ∈ T \ S, A j (τ j)) := by congr 1; rw [Finset.mul_sum]
        _ = ∑ π ∈ permFix S, ∑ τ ∈ permFix (T \ S), f (S, π, τ) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun π _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ => by dsimp [f]; ring
    rw [Finset.sum_congr rfl hsplit]
    have hGood : Good = T.powerset.biUnion fun S =>
        (permFix S ×ˢ permFix (T \ S)).map
          ⟨fun q => (S, q.1, q.2), fun _ _ h => congrArg Prod.snd h⟩ := by
      ext ⟨S, π, τ⟩; simp [Good]
    rw [hGood, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_map, Finset.sum_product]; rfl
    · intro S₁ _ S₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
      rcases Finset.mem_map.mp hp1 with ⟨q₁, _, h1⟩
      rcases Finset.mem_map.mp hp2 with ⟨q₂, _, h2⟩
      exact hne (congrArg Prod.fst (h1.trans h2.symm))
  rw [hsum_eq]
  let x₀ := hT.choose
  have hx₀ : x₀ ∈ T := hT.choose_spec
  let cyc : Finset (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → Equiv.Perm (Fin n) :=
    fun p => (p.2.1 * p.2.2).cycleOf x₀
  let cycSet : Finset (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → Finset (Fin n) :=
    fun p => Finset.univ.filter ((p.2.1 * p.2.2).SameCycle x₀)
  let g : Finset (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n) →
      Finset (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n) := fun p =>
    if x₀ ∈ p.1 then (p.1 \ cycSet p, p.2.1 * (cyc p)⁻¹, cyc p * p.2.2)
    else (p.1 ∪ cycSet p, p.2.1 * cyc p, (cyc p)⁻¹ * p.2.2)
  have hg_prop : ∀ p ∈ Good, g p ∈ Good ∧ g (g p) = p ∧ f p + f (g p) = 0 ∧ g p ≠ p := by
    intro ⟨S, π, τ⟩ hp
    simp only [Good, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      Finset.mem_powerset, and_true] at hp
    rcases hp with ⟨hST, hπ, hτ⟩
    have hπ_out : ∀ y ∉ S, π y = y := fun y hy => (Finset.mem_filter.mp hπ).2 y hy
    have hτ_out : ∀ y ∉ T \ S, τ y = y := fun y hy => (Finset.mem_filter.mp hτ).2 y hy
    have hπinv_out : ∀ y ∉ S, π⁻¹ y = y :=
      fun y hy => (Finset.mem_filter.mp (permFix_inv_mem hπ)).2 y hy
    have hτinv_out : ∀ y ∉ T \ S, τ⁻¹ y = y :=
      fun y hy => (Finset.mem_filter.mp (permFix_inv_mem hτ)).2 y hy
    let σ := π * τ
    let γ := σ.cycleOf x₀
    let C := Finset.univ.filter (σ.SameCycle x₀)
    have hx₀C : x₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.rfl⟩
    have hγ_out : ∀ y ∉ C, γ y = y := fun y hy =>
      Equiv.Perm.cycleOf_apply_of_not_sameCycle (by simpa [C] using hy)
    have hγinv_out : ∀ y ∉ C, γ⁻¹ y = y := fun y hy => by
      have h1 : γ⁻¹ (γ y) = y := γ.symm_apply_apply y
      rwa [hγ_out y hy] at h1
    have hγ_in : ∀ y ∈ C, γ y = σ y := fun y hy =>
      Equiv.Perm.SameCycle.cycleOf_apply (Finset.mem_filter.mp hy).2
    have hγinv_mem : ∀ y ∈ C, γ⁻¹ y ∈ C := fun y hy => by
      by_contra hny
      have h1 : γ (γ⁻¹ y) = γ⁻¹ y := hγ_out (γ⁻¹ y) hny
      have h2 : γ (γ⁻¹ y) = y := γ.apply_symm_apply y
      exact hny ((h2.symm.trans h1) ▸ hy)
    have hσ_S : ∀ y ∈ S, σ y = π y ∧ σ y ∈ S ∧ σ⁻¹ y ∈ S := by
      intro y hy
      have hyT : y ∉ T \ S := fun h => (Finset.mem_sdiff.mp h).2 hy
      have hpy : π y ∈ S := permFix_mapsTo hπ hy
      have hpiv : π⁻¹ y ∈ S := permFix_mapsTo (permFix_inv_mem hπ) hy
      have hpivT : π⁻¹ y ∉ T \ S := fun h => (Finset.mem_sdiff.mp h).2 hpiv
      refine ⟨by simp [σ, Equiv.Perm.mul_apply, hτ_out y hyT], ?_, ?_⟩
      · simpa [σ, Equiv.Perm.mul_apply, hτ_out y hyT] using hpy
      · change (π * τ)⁻¹ y ∈ S; rw [mul_inv_rev, Equiv.Perm.mul_apply, hτinv_out (π⁻¹ y) hpivT]
        exact hpiv
    have hσ_TS : ∀ y ∈ T \ S, σ y = τ y ∧ σ y ∈ T \ S ∧ σ⁻¹ y ∈ T \ S := by
      intro y hy
      have hty : τ y ∈ T \ S := permFix_mapsTo hτ hy
      have htyS : τ y ∉ S := (Finset.mem_sdiff.mp hty).2
      have hyS : y ∉ S := (Finset.mem_sdiff.mp hy).2
      have htiv : τ⁻¹ y ∈ T \ S := permFix_mapsTo (permFix_inv_mem hτ) hy
      refine ⟨by simp [σ, Equiv.Perm.mul_apply, hπ_out (τ y) htyS], ?_, ?_⟩
      · simpa [σ, Equiv.Perm.mul_apply, hπ_out (τ y) htyS] using hty
      · change (π * τ)⁻¹ y ∈ T \ S; rw [mul_inv_rev, Equiv.Perm.mul_apply, hπinv_out y hyS]
        exact htiv
    have hmul_eq : ∀ p' : Finset (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        (x₀ ∈ S → p' = (S \ C, π * γ⁻¹, γ * τ)) →
        (x₀ ∉ S → p' = (S ∪ C, π * γ, γ⁻¹ * τ)) → p'.2.1 * p'.2.2 = σ := by
      intro p' h1 h2; by_cases hxs : x₀ ∈ S
      · rw [h1 hxs]; simp [σ, mul_assoc]
      · rw [h2 hxs]; simp [σ, mul_assoc]
    have hg_def : g (S, π, τ) =
        if x₀ ∈ S then (S \ C, π * γ⁻¹, γ * τ) else (S ∪ C, π * γ, γ⁻¹ * τ) := rfl
    by_cases hxs : x₀ ∈ S
    · have hCS : C ⊆ S := fun y hy => by
        obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hy).2
        exact zpow_mem_of_mapsTo (fun z hz => (hσ_S z hz).2.1) (fun z hz => (hσ_S z hz).2.2) hxs k
      have hS'T : S \ C ⊆ T := Finset.Subset.trans Finset.sdiff_subset hST
      have hπ' : π * γ⁻¹ ∈ permFix (S \ C) := by
        rw [permFix, Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun y hy => ?_⟩
        by_cases hyC : y ∈ C
        · have hy1 : γ⁻¹ y ∈ C := hγinv_mem y hyC
          have hy1S : γ⁻¹ y ∈ S := hCS hy1
          rw [Equiv.Perm.mul_apply, ← (hσ_S _ hy1S).1, ← hγ_in _ hy1]
          exact γ.apply_symm_apply y
        · have hyS : y ∉ S := fun h => hy (Finset.mem_sdiff.mpr ⟨h, hyC⟩)
          rw [Equiv.Perm.mul_apply, hγinv_out y hyC, hπ_out y hyS]
      have hτ' : γ * τ ∈ permFix (T \ (S \ C)) := by
        rw [permFix, Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun y hy => ?_⟩
        have hyTS : y ∉ T \ S := fun h => hy (Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp h).1, fun h1 => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp h1).1⟩)
        have hyC : y ∉ C := fun h => hy (Finset.mem_sdiff.mpr
          ⟨hST (hCS h), fun h1 => (Finset.mem_sdiff.mp h1).2 h⟩)
        rw [Equiv.Perm.mul_apply, hτ_out y hyTS, hγ_out y hyC]
      have hg_in : g (S, π, τ) ∈ Good := by
        simp only [hg_def, hxs, ↓reduceIte, Good, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, Finset.mem_powerset, and_true]
        exact ⟨hS'T, hπ', hτ'⟩
      have hgg : g (g (S, π, τ)) = (S, π, τ) := by
        let q := g (S, π, τ)
        have hq : q = (S \ C, π * γ⁻¹, γ * τ) := by simp only [q, hg_def, hxs, ↓reduceIte]
        have hm : q.2.1 * q.2.2 = σ := hmul_eq q (fun _ => hq) (fun h => absurd hxs h)
        have hx' : x₀ ∉ q.1 := by rw [hq]; simp [hx₀C]
        have hcyc : cyc q = γ := by dsimp only [cyc]; rw [hm]
        have hcycSet : cycSet q = C := by dsimp only [cycSet]; rw [hm]
        have hstep : g q = (q.1 ∪ cycSet q, q.2.1 * cyc q, (cyc q)⁻¹ * q.2.2) := by
          dsimp only [g]; simp only [hx', ↓reduceIte]
        change g q = (S, π, τ)
        rw [hstep, hcyc, hcycSet, hq]
        refine Prod.ext (Finset.sdiff_union_of_subset hCS) (Prod.ext ?_ ?_)
        · dsimp only; rw [mul_assoc, inv_mul_cancel, mul_one]
        · dsimp only; rw [← mul_assoc, inv_mul_cancel, one_mul]
      have hf_neg : f (S, π, τ) + f (g (S, π, τ)) = 0 := by
        simp only [hg_def, hxs, ↓reduceIte]; dsimp only [f]
        have hcard : (S \ C).card + C.card = S.card := Finset.card_sdiff_add_card_eq_card hCS
        have hsign : (-1 : R) ^ (S \ C).card * (((π * γ⁻¹).sign : ℤ) : R) =
            -((-1 : R) ^ S.card * ((π.sign : ℤ) : R)) := by
          rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul,
            cycleOf_sign_mul_neg_one_pow, ← hcard, pow_add]
          ring
        have hprod1 : ∏ j ∈ S \ C, A j ((π * γ⁻¹) j) = ∏ j ∈ S \ C, A j (π j) :=
          Finset.prod_congr rfl fun j hj => by
            rw [Equiv.Perm.mul_apply, hγinv_out j (Finset.mem_sdiff.mp hj).2]
        have hTS' : T \ (S \ C) = (T \ S) ∪ C := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hyT, hnot⟩
            by_cases hyS : y ∈ S
            · right; by_contra hyC; exact hnot ⟨hyS, hyC⟩
            · left; exact ⟨hyT, hyS⟩
          · rintro (⟨hyT, hyS⟩ | hyC)
            · exact ⟨hyT, fun h => hyS h.1⟩
            · exact ⟨hST (hCS hyC), fun h => h.2 hyC⟩
        have hdisj_TSC : Disjoint (T \ S) C := Finset.disjoint_left.mpr
          fun y hy hyC => (Finset.mem_sdiff.mp hy).2 (hCS hyC)
        have hprod2 : ∏ j ∈ T \ (S \ C), A j ((γ * τ) j) =
            (∏ j ∈ T \ S, A j (τ j)) * (∏ j ∈ C, A j (π j)) := by
          rw [hTS', Finset.prod_union hdisj_TSC]; congr 1
          · refine Finset.prod_congr rfl fun j hj => ?_
            have htjC : τ j ∉ C := fun hc => (Finset.mem_sdiff.mp (permFix_mapsTo hτ hj)).2 (hCS hc)
            rw [Equiv.Perm.mul_apply, hγ_out _ htjC]
          · refine Finset.prod_congr rfl fun j hj => ?_
            have hjTS : j ∉ T \ S := fun h => (Finset.mem_sdiff.mp h).2 (hCS hj)
            rw [Equiv.Perm.mul_apply, hτ_out j hjTS, hγ_in j hj, (hσ_S j (hCS hj)).1]
        have hS_split : ∏ j ∈ S, A j (π j) =
            (∏ j ∈ S \ C, A j (π j)) * (∏ j ∈ C, A j (π j)) :=
          (Finset.prod_sdiff hCS).symm
        rw [hsign, hprod1, hprod2, hS_split]; ring
      have hne : g (S, π, τ) ≠ (S, π, τ) := fun h => by
        have h1 : (g (S, π, τ)).1 = S := congrArg Prod.fst h
        simp only [hg_def, hxs, ↓reduceIte] at h1
        exact (Finset.mem_sdiff.mp (h1 ▸ hxs)).2 hx₀C
      exact ⟨hg_in, hgg, hf_neg, hne⟩
    · have hx₀TS : x₀ ∈ T \ S := Finset.mem_sdiff.mpr ⟨hx₀, hxs⟩
      have hCTS : C ⊆ T \ S := fun y hy => by
        obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hy).2
        exact zpow_mem_of_mapsTo (fun z hz => (hσ_TS z hz).2.1) (fun z hz => (hσ_TS z hz).2.2) hx₀TS k
      have hdisj_SC : Disjoint S C := Finset.disjoint_left.mpr
        fun y hy hyC => (Finset.mem_sdiff.mp (hCTS hyC)).2 hy
      have hS'T : S ∪ C ⊆ T := Finset.union_subset hST
        (Finset.Subset.trans hCTS Finset.sdiff_subset)
      have hπ' : π * γ ∈ permFix (S ∪ C) := by
        rw [permFix, Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun y hy => ?_⟩
        rw [Finset.mem_union, not_or] at hy
        rw [Equiv.Perm.mul_apply, hγ_out y hy.2, hπ_out y hy.1]
      have hτ' : γ⁻¹ * τ ∈ permFix (T \ (S ∪ C)) := by
        rw [permFix, Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun y hy => ?_⟩
        by_cases hyC : y ∈ C
        · rw [Equiv.Perm.mul_apply, ← (hσ_TS y (hCTS hyC)).1, ← hγ_in y hyC]
          exact γ.symm_apply_apply y
        · have hyTS : y ∉ T \ S := fun h => hy (Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp h).1, fun h1 => by
              rcases Finset.mem_union.mp h1 with hS | hC
              · exact (Finset.mem_sdiff.mp h).2 hS
              · exact hyC hC⟩)
          rw [Equiv.Perm.mul_apply, hτ_out y hyTS, hγinv_out y hyC]
      have hg_in : g (S, π, τ) ∈ Good := by
        simp only [hg_def, hxs, ↓reduceIte, Good, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, Finset.mem_powerset, and_true]
        exact ⟨hS'T, hπ', hτ'⟩
      have hgg : g (g (S, π, τ)) = (S, π, τ) := by
        let q := g (S, π, τ)
        have hq : q = (S ∪ C, π * γ, γ⁻¹ * τ) := by simp only [q, hg_def, hxs, ↓reduceIte]
        have hm : q.2.1 * q.2.2 = σ := hmul_eq q (fun h => absurd h hxs) (fun _ => hq)
        have hx' : x₀ ∈ q.1 := by rw [hq]; simp [hx₀C]
        have hcyc : cyc q = γ := by dsimp only [cyc]; rw [hm]
        have hcycSet : cycSet q = C := by dsimp only [cycSet]; rw [hm]
        have hstep : g q = (q.1 \ cycSet q, q.2.1 * (cyc q)⁻¹, cyc q * q.2.2) := by
          dsimp only [g]; simp only [hx', ↓reduceIte]
        change g q = (S, π, τ)
        rw [hstep, hcyc, hcycSet, hq]
        refine Prod.ext (Finset.union_sdiff_cancel_right hdisj_SC) (Prod.ext ?_ ?_)
        · dsimp only; rw [mul_assoc, mul_inv_cancel, mul_one]
        · dsimp only; rw [← mul_assoc, mul_inv_cancel, one_mul]
      have hf_neg : f (S, π, τ) + f (g (S, π, τ)) = 0 := by
        simp only [hg_def, hxs, ↓reduceIte]; dsimp only [f]
        have hcard : (S ∪ C).card = S.card + C.card := Finset.card_union_of_disjoint hdisj_SC
        have hsign : (-1 : R) ^ (S ∪ C).card * (((π * γ).sign : ℤ) : R) =
            -((-1 : R) ^ S.card * ((π.sign : ℤ) : R)) := by
          rw [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, cycleOf_sign_mul_neg_one_pow,
            hcard, pow_add]
          have hsq : (-1 : R) ^ C.card * (-1 : R) ^ C.card = 1 := by
            rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
          calc (-1 : R) ^ S.card * (-1 : R) ^ C.card *
                (((π.sign : ℤ) : R) * -((-1 : R) ^ C.card))
              = -((-1 : R) ^ S.card * ((π.sign : ℤ) : R) *
                  ((-1 : R) ^ C.card * (-1 : R) ^ C.card)) := by ring
            _ = -((-1 : R) ^ S.card * ((π.sign : ℤ) : R)) := by rw [hsq, mul_one]
        have hprod1 : ∏ j ∈ S ∪ C, A j ((π * γ) j) =
            (∏ j ∈ S, A j (π j)) * (∏ j ∈ C, A j (τ j)) := by
          rw [Finset.prod_union hdisj_SC]; congr 1
          · refine Finset.prod_congr rfl fun j hj => ?_
            have hjC : j ∉ C := Finset.disjoint_left.mp hdisj_SC hj
            rw [Equiv.Perm.mul_apply, hγ_out j hjC]
          · refine Finset.prod_congr rfl fun j hj => ?_
            have hτjS : τ j ∉ S := (Finset.mem_sdiff.mp (permFix_mapsTo hτ (hCTS hj))).2
            rw [Equiv.Perm.mul_apply, hγ_in j hj, (hσ_TS j (hCTS hj)).1, hπ_out (τ j) hτjS]
        have hTS' : T \ (S ∪ C) = (T \ S) \ C := by ext y; simp [and_assoc, not_or]
        have hprod2 : ∏ j ∈ T \ (S ∪ C), A j ((γ⁻¹ * τ) j) =
            ∏ j ∈ (T \ S) \ C, A j (τ j) := by
          rw [hTS']; refine Finset.prod_congr rfl fun j hj => ?_
          have hjTS : j ∈ T \ S := (Finset.mem_sdiff.mp hj).1
          have htjC : τ j ∉ C := fun hc => by
            have heq := (hσ_TS j hjTS).1
            have hmem : j ∈ C := by
              rw [Finset.mem_filter] at hc ⊢
              refine ⟨Finset.mem_univ _, hc.2.trans ⟨-1, ?_⟩⟩
              rw [zpow_neg_one, ← heq]; exact σ.symm_apply_apply j
            exact (Finset.mem_sdiff.mp hj).2 hmem
          rw [Equiv.Perm.mul_apply, hγinv_out _ htjC]
        have hTS_split : ∏ j ∈ T \ S, A j (τ j) =
            (∏ j ∈ (T \ S) \ C, A j (τ j)) * (∏ j ∈ C, A j (τ j)) :=
          (Finset.prod_sdiff hCTS).symm
        rw [hsign, hprod1, hprod2, hTS_split]; ring
      have hne : g (S, π, τ) ≠ (S, π, τ) := fun h => by
        have h1 : (g (S, π, τ)).1 = S := congrArg Prod.fst h
        simp only [hg_def, hxs, ↓reduceIte] at h1
        exact hxs (h1 ▸ Finset.mem_union_right S hx₀C)
      exact ⟨hg_in, hgg, hf_neg, hne⟩
  exact Finset.sum_involution (fun p _ => g p) (fun p hp => (hg_prop p hp).2.2.1)
    (fun p hp _ => (hg_prop p hp).2.2.2) (fun p hp => (hg_prop p hp).1) (fun p hp => (hg_prop p hp).2.1)

private theorem diagMask_antidiagonal_bij {n : ℕ} {R : Type*} [CommRing R]
    (T : Finset (Fin n)) (F : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → R) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (diagMask T), F p.1 p.2) =
      ∑ S ∈ T.powerset, F (diagMask S) (diagMask (T \ S)) := by
  classical
  refine (Finset.sum_bij (fun S _ => (diagMask S, diagMask (T \ S))) ?_ ?_ ?_ fun _ _ => rfl).symm
  · intro S hS; rw [Finset.mem_powerset] at hS; rw [Finset.HasAntidiagonal.mem_antidiagonal]
    ext i; rw [Finsupp.add_apply, diagMask_apply, diagMask_apply, diagMask_apply]
    by_cases hs : i ∈ S
    · simp [hs, hS hs]
    · by_cases hi : i ∈ T <;> simp [hs, hi]
  · intro S₁ _ S₂ _ h; exact diagMask_injective (Prod.mk.inj h).1
  · intro ⟨α, β⟩ hmem; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
    let S : Finset (Fin n) := Finset.univ.filter fun i => α i = 1
    have hST : S ⊆ T := fun i hi => by
      have ha : α i = 1 := (Finset.mem_filter.mp hi).2
      have h0 := congrArg (fun f : Fin n →₀ ℕ => f i) hmem
      rw [Finsupp.add_apply, diagMask_apply] at h0
      by_contra hni; simp [hni] at h0; omega
    have hα : diagMask S = α := by
      ext i; rw [diagMask_apply]; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have h0 := congrArg (fun f : Fin n →₀ ℕ => f i) hmem
      rw [Finsupp.add_apply, diagMask_apply] at h0
      by_cases hi : i ∈ T
      · simp [hi] at h0; by_cases ha : α i = 1 <;> [simp [ha]; (simp [ha]; omega)]
      · simp [hi] at h0; have : α i = 0 := by omega
        simp [this]
    have hSsum : diagMask S + diagMask (T \ S) = diagMask T := by
      ext i; rw [Finsupp.add_apply, diagMask_apply, diagMask_apply, diagMask_apply]
      by_cases hs : i ∈ S
      · simp [hs, hST hs]
      · by_cases hi : i ∈ T <;> simp [hs, hi]
    have hβ : diagMask (T \ S) = β := add_left_cancel (hα ▸ hSsum.trans hmem.symm)
    exact ⟨S, Finset.mem_powerset.mpr hST, Prod.ext hα hβ⟩

/-- **MacMahon Master Determinant–Inverse Theorem (`macMahon_det_inv_diag_coeff_eq_perm`):**
Over every commutative ring `R` and every `n × n` matrix `A : Matrix (Fin n) (Fin n) R`,
extracting the multilinear diagonal monomial `[x_0 ⋯ x_{n-1}]` from
`det(I - diag(x) A)^{-1}` yields `Matrix.permanent A`. -/
theorem macMahon_det_inv_diag_coeff_eq_perm {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    MvPowerSeries.coeff (diagMask (Finset.univ : Finset (Fin n)))
      (MvPowerSeries.invOfUnit
        (1 - Matrix.diagonal (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin n) R)) *
          A.map MvPowerSeries.C).det 1) =
      Matrix.permanent A := by
  classical
  let D : MvPowerSeries (Fin n) R :=
    (1 - Matrix.diagonal (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin n) R)) *
      A.map MvPowerSeries.C).det
  let G : MvPowerSeries (Fin n) R := MvPowerSeries.invOfUnit D 1
  have hD0 : MvPowerSeries.constantCoeff D = ((1 : Rˣ) : R) := by
    change MvPowerSeries.constantCoeff D = 1
    dsimp only [D]
    rw [RingHom.map_det]
    have hm : (1 - Matrix.diagonal (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin n) R)) *
        A.map MvPowerSeries.C).map MvPowerSeries.constantCoeff = 1 := by
      ext i j
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        map_sub, map_mul, MvPowerSeries.constantCoeff_X, MvPowerSeries.constantCoeff_C]
      by_cases hij : i = j <;> simp [hij]
    change ((1 - Matrix.diagonal (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin n) R)) *
        A.map MvPowerSeries.C).map MvPowerSeries.constantCoeff).det = 1
    rw [hm, Matrix.det_one]
  have hDG : D * G = 1 := MvPowerSeries.mul_invOfUnit D 1 hD0
  have hrec : ∀ k : ℕ, ∀ T : Finset (Fin n), T.card = k →
      G.coeff (diagMask T) = ∑ τ ∈ permFix T, ∏ j ∈ T, A j (τ j) := by
    intro k; induction k using Nat.strong_induction_on with | h k ih =>
    intro T hk
    rcases T.eq_empty_or_nonempty with rfl | hT
    · have h0 : diagMask (∅ : Finset (Fin n)) = 0 := by simp [diagMask]
      have hpf : permFix (∅ : Finset (Fin n)) = {1} := by
        ext π; simp [permFix, Equiv.Perm.ext_iff]
      rw [h0, MvPowerSeries.coeff_zero_eq_constantCoeff, hpf, Finset.sum_singleton]
      simp [G, MvPowerSeries.constantCoeff_invOfUnit]
    · have hne0 : diagMask T ≠ 0 := by
        obtain ⟨x, hx⟩ := hT; intro h0
        have hx0 := congrArg (fun f : Fin n →₀ ℕ => f x) h0
        simp [diagMask_apply, hx] at hx0
      have hcoeff0 : (D * G).coeff (diagMask T) = 0 := by
        rw [hDG, MvPowerSeries.coeff_one, ite_eq_right hne0]
      rw [MvPowerSeries.coeff_mul,
        diagMask_antidiagonal_bij T (fun α β => D.coeff α * G.coeff β)] at hcoeff0
      have hsplit : ∑ S ∈ T.powerset, D.coeff (diagMask S) * G.coeff (diagMask (T \ S)) =
          G.coeff (diagMask T) +
            ∑ S ∈ T.powerset.erase ∅, D.coeff (diagMask S) * G.coeff (diagMask (T \ S)) := by
        rw [← Finset.add_sum_erase T.powerset _ (Finset.empty_mem_powerset T)]
        have hdm0 : diagMask (∅ : Finset (Fin n)) = 0 := by simp [diagMask]
        rw [hdm0, MvPowerSeries.coeff_zero_eq_constantCoeff, hD0, Units.val_one, one_mul,
          Finset.sdiff_empty]
      have hconv := macMahon_conv_zero A hT
      have hsplit2 : (∑ S ∈ T.powerset, (-1 : R) ^ S.card *
          (∑ π ∈ permFix S, ((π.sign : ℤ) : R) * ∏ j ∈ S, A j (π j)) *
          (∑ τ ∈ permFix (T \ S), ∏ j ∈ T \ S, A j (τ j))) =
          (∑ τ ∈ permFix T, ∏ j ∈ T, A j (τ j)) +
            ∑ S ∈ T.powerset.erase ∅, D.coeff (diagMask S) * G.coeff (diagMask (T \ S)) := by
        rw [← Finset.add_sum_erase T.powerset _ (Finset.empty_mem_powerset T)]
        congr 1
        · have hpf0 : permFix (∅ : Finset (Fin n)) = {1} := by
            ext π; simp [permFix, Equiv.Perm.ext_iff]
          simp [hpf0]
        · refine Finset.sum_congr rfl fun S hS => ?_
          have hSne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
          have hST : S ⊆ T := Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2
          have hScard : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
          have hlt : (T \ S).card < k := by
            have hcard : (T \ S).card + S.card = T.card := Finset.card_sdiff_add_card_eq_card hST
            omega
          rw [coeff_det_one_sub_diag_mul, ih _ hlt (T \ S) rfl]
      rw [hsplit] at hcoeff0; rw [hsplit2] at hconv
      exact (eq_neg_of_add_eq_zero_left hcoeff0).trans (eq_neg_of_add_eq_zero_left hconv).symm
  have hfin := hrec Finset.univ.card Finset.univ rfl
  have hpfu : permFix (Finset.univ : Finset (Fin n)) = Finset.univ := by ext π; simp [permFix]
  rw [hpfu] at hfin
  change G.coeff (diagMask Finset.univ) = Matrix.permanent A
  rw [hfin, ← Matrix.permanent_transpose, Matrix.permanent]
  exact Finset.sum_congr rfl fun π _ => Finset.prod_congr rfl fun j _ => rfl

/-- Exact equality between `(permanentFamily R).evalHom ι n v` and Mathlib's `Matrix.permanent`
of `Matrix.of (fun i j => v (matEntryIdx n i j))` over every commutative `R`-algebra `S`. -/
theorem permanentFamily_eval_eq_matrix_permanent {R S : Type} [CommRing R] [CommRing S]
    (ι : R →+* S) (n : Nat) (v : Fin (n * n) → S) :
    (permanentFamily R).evalHom ι n v =
      Matrix.permanent (Matrix.of fun i j : Fin n => v (matEntryIdx n i j)) := by
  classical
  dsimp only [permanentFamily]
  have hnd : (allPermFns n).Nodup := (mem_allPermFns_iff_bijective (n := n) id).2
  rw [← List.sum_toFinset _ hnd, ← Matrix.permanent_transpose, Matrix.permanent]
  refine Finset.sum_bij
    (fun (σ : Fin n → Fin n) (hσ : σ ∈ (allPermFns n).toFinset) =>
      Equiv.ofBijective σ ((mem_allPermFns_iff_bijective σ).1.mp (List.mem_toFinset.mp hσ)))
    (fun _ _ => Finset.mem_univ _)
    (fun σ₁ _ σ₂ _ h => funext fun i => congrArg (fun e : Equiv.Perm (Fin n) => e i) h)
    (fun π _ => ⟨π.toFun, List.mem_toFinset.mpr
      ((mem_allPermFns_iff_bijective π.toFun).1.mpr π.bijective), by ext i; rfl⟩)
    (fun σ _ => ?_)
  have hfin : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by ext i; simp
  rw [← hfin, ← List.prod_toFinset _ (List.nodup_finRange n)]
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rfl

private def evalMacMahonFlat (n : Nat) (A : Fin (n * n) → ℤ) (x : Fin n → ℤ) : ℤ :=
  (macMahonExpr ℤ n).evalHom (RingHom.id ℤ) fun k =>
    if h : k.val < n * n then A ⟨k.val, h⟩
    else x ⟨k.val - n * n, by have := k.isLt; omega⟩

private def permInvCount {n : Nat} (σ : Fin n → Fin n) : Nat :=
  ((List.finRange n).map fun i =>
    ((List.finRange n).filter fun j => i.val < j.val ∧ σ j < σ i).length).sum

private def sqPermSub (n : Nat) (A : Fin n → Fin n → ℤ) (s : Fin (2 ^ n)) : ℤ :=
  ((allPermFns n).map fun σ =>
    if (List.finRange n).all (fun i =>
        if ((s.val >>> i.val) &&& 1 == 1) then true else σ i == i)
    then ((List.finRange n).map fun i =>
        if ((s.val >>> i.val) &&& 1 == 1) then A i (σ i) else 1).prod
    else 0).sum

private def sqDetOneSub (n : Nat) (A : Fin n → Fin n → ℤ) (s : Fin (2 ^ n)) : ℤ :=
  ((allPermFns n).map fun σ =>
    if (List.finRange n).all (fun i =>
        if ((s.val >>> i.val) &&& 1 == 1) then true else σ i == i)
    then (if (permInvCount σ) % 2 == 1 then (-1 : ℤ) else 1) *
      ((List.finRange n).map fun i =>
        if ((s.val >>> i.val) &&& 1 == 1) then -A i (σ i) else 1).prod
    else 0).sum

private def sqMul {n : Nat} (p q : Fin (2 ^ n) → ℤ) (s : Fin (2 ^ n)) : ℤ :=
  ((List.finRange (2 ^ n)).map fun a =>
    ((List.finRange (2 ^ n)).map fun b =>
      if (a.val &&& b.val == 0) && (a.val ||| b.val == s.val) then p a * q b else 0).sum).sum

private def macMat2 : Fin 2 → Fin 2 → ℤ := fun i j =>
  match i.val, j.val with | 0, 0 => 2 | 0, 1 => 3 | 1, 0 => 5 | _, _ => 7

private def macMat2Flat : Fin 4 → ℤ := fun k => macMat2 ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩

private def macMat3 : Fin 3 → Fin 3 → ℤ := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 4
  | _, 0 => 5 | _, 1 => 6 | _, _ => 0

private def macMat3Flat : Fin 9 → ℤ := fun k => macMat3 ⟨k.val / 3, by omega⟩ ⟨k.val % 3, by omega⟩

/-- Choice-free `decide` witness verifying MacMahon's multilinear product extraction (`Ryser`
alternating hypercube difference on `macMahonExpr ℤ`) and the squarefree matrix identity
`det(I - X A) · perm_S(A) = 1` on `2×2` (`perm = 29`) and `3×3` (`perm = 79`) integer matrices. -/
theorem witness_macMahon_decide :
    let e2 := evalMacMahonFlat 2 macMat2Flat
    let e3 := evalMacMahonFlat 3 macMat3Flat
    (e2 ![1, 1] - e2 ![1, 0] - e2 ![0, 1] + e2 ![0, 0] = 29) ∧
    ((List.finRange 4).all fun s =>
      decide (sqMul (sqDetOneSub 2 macMat2) (sqPermSub 2 macMat2) s =
        if s.val = 0 then 1 else 0)) = true ∧
    (sqPermSub 2 macMat2 ⟨3, by decide⟩ = 29) ∧
    (e3 ![1, 1, 1] - e3 ![1, 1, 0] - e3 ![1, 0, 1] - e3 ![0, 1, 1] +
      e3 ![1, 0, 0] + e3 ![0, 1, 0] + e3 ![0, 0, 1] - e3 ![0, 0, 0] = 79) ∧
    ((List.finRange 8).all fun s =>
      decide (sqMul (sqDetOneSub 3 macMat3) (sqPermSub 3 macMat3) s =
        if s.val = 0 then 1 else 0)) = true ∧
    (sqPermSub 3 macMat3 ⟨7, by decide⟩ = 79) := by
  decide

/-- Bridges the `2×2` (`29`) and `3×3` (`79`) witness evaluations directly to
`(permanentFamily ℤ).evalHom` and `(macMahonFamily ℤ).evalHom`. -/
theorem witness_macMahon_permanentFamily_eval :
    (29 = (permanentFamily ℤ).evalHom (RingHom.id ℤ) 2 macMat2Flat) ∧
    (79 = (permanentFamily ℤ).evalHom (RingHom.id ℤ) 3 macMat3Flat) := by
  decide

end PNP.MacMahonMasterVNPChasmCore
