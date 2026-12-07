/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Depth3HomogeneousCircuitAndPDCore
import PNP.MultilinearCircuitVsFormulaAtlas

/-!
# Nisan–Wigderson Exponential Homogeneous Depth-3 Lower Bounds for Determinant & Permanent

This module formalizes the Nisan–Wigderson (*FOCS* 1995, pp. 16–25,
`doi:10.1109/SFCS.1995.492458`; *Comput. Complex.* 6(3):217–234, 1997) exact partial-derivative
dimension theory for the `n × n` formal Determinant `detPoly F n` and formal Permanent
`permPoly F n`, its exponential `2^{Ω(n)}` homogeneous depth-3 (`ΣΠΣ`) circuit lower bounds,
and the resulting **Plain Partial-Derivative Barrier** against separating `Det` from `Perm`:

1. **Matrix Coordinates & Weighted Permutation Polynomials (`Section 1`):**
   - Establishes the bijective row-major coordinate decomposition `flatMatRow` / `flatMatCol`
     inverse to `flatMatIdx` and the unified weighted permutation polynomial
     `weightedPermPoly n w = ∑ σ ∈ S_n, C (w σ) * ∏_i X_{i, σ(i)}`, specializing to `permPoly F n`
     (`w = 1`) and `detPoly F n` (`w = sign σ`).
   - Proves exact closed forms for arbitrary list, tuple, and subset partial derivatives of
     squarefree variable products (`listPDeriv_prod_X`, `tuplePDeriv_prod_X`, `subsetPDeriv_prod_X`).
2. **Exact Partial-Derivative Dimensions `pdDimEq = C(n, k)²` (`Section 2`):**
   - **Lower bound (`weightedPermPoly_pdDimEq_ge`):** For every non-vanishing weight
     `∀ σ, w σ ≠ 0` and every `[Field F]` of **arbitrary characteristic** (including characteristic
     `2`), pairs `(R, C)` of `k`-subsets of `Fin n` yield an exact diagonal witness matrix via
     order-preserving `k`-matchings `matchSet R C` and complementary `(n - k)`-matchings
     `complMatchSet R C`, proving `Nat.choose n k ^ 2 ≤ pdDimEq F k (weightedPermPoly n w)`.
   - **Matching upper bound (`detPoly_pdDimEq_le`, `permPoly_pdDimEq_le`):** Every `k`-th partial
     derivative of `detPoly F n` or `permPoly F n` either vanishes (on repeated variables or
     non-matchings) or equals a scalar multiple (`±1` for `detPoly`, `1` for `permPoly`, via
     column-conjugation `τ ∈ S_n`) of the canonical `(R, C)` minor/sub-permanent, proving
     `pdDimEq F k (detPoly F n) = Nat.choose n k ^ 2` and
     `pdDimEq F k (permPoly F n) = Nat.choose n k ^ 2` for **all** `n, k : Nat` and **every**
     `[Field F]`.
   - **Cumulative equality (`detPoly_pdDim_eq`, `permPoly_pdDim_eq`):** By homogeneity direct-sum
     decomposition (`pdDim_eq_sum_pdDimEq_of_isHomogeneous`),
     `pdDim F k (detPoly F n) = pdDim F k (permPoly F n) = ∑ r ∈ Finset.range (k + 1), C(n, r)²`.
3. **Unconditional `2^{Ω(n)}` Homogeneous `ΣΠΣ` Lower Bounds (`Section 3`):**
   - Combines `pdDimEq = C(n, k)²` with `homogSigmaPiSigma_pdDimEq_le` (`≤ C.size * C(n, k)`) to
     prove `Nat.choose n k ≤ C.size` for every `HomogSigmaPiSigma F (n * n) n` (and every
     degree-`n` `Depth3SPS F (n * n)`) computing `detPoly F n` or `permPoly F n` over **every**
     field `[Field F]`.
   - At `k = n / 2`, proves `Nat.choose n (n / 2) ≤ C.size` and `2 ^ n ≤ (n + 1) * C.size`,
     together with the explicit asymptotic super-polynomial bound against any `c * (n * n + 1) ^ p`.
4. **The Plain Partial-Derivative Barrier (`Section 4`):**
   - Proves `plain_pdDim_cannot_separate_det_perm`: over every `[Field F]`, `detFamily F ∈ VP`
     and `permanentFamily F ∈ VNP`, yet `detPoly F n` and `permPoly F n` have identical
     partial-derivative dimension profiles (`pdDimEq` and `pdDim`) at every order `k` and size `n`.
     Hence no invariant factoring through `(pdDimEq, pdDim)` can separate `Det` from `Perm` (or
     `VP` from `VNP`), motivating shifted partial derivatives and projected/multilinear variants.
-/

namespace PNP.NisanWigdersonDetPermDepth3LB

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.PartialDerivMatrixRankBounds
open PNP.MultilinearFormulaAndLogProdCore
open PNP.MultilinearCircuitVsFormulaAtlas
open PNP.Depth3HomogeneousCircuitAndPDCore

/-! ## Section 1: Matrix Coordinates, Squarefree Derivatives, & `weightedPermPoly` -/

/-- Row coordinate `idx / n : Fin n` of a flattened `n × n` matrix index `idx : Fin (n * n)`. -/
def flatMatRow {n : Nat} (idx : Fin (n * n)) : Fin n :=
  ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩

/-- Column coordinate `idx % n : Fin n` of a flattened `n × n` matrix index `idx : Fin (n * n)`. -/
def flatMatCol {n : Nat} (idx : Fin (n * n)) : Fin n :=
  ⟨idx.val % n, Nat.mod_lt _ (by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd idx.isLt (by simp)
    · exact hn)⟩

/-- `flatMatRow (flatMatIdx i j) = i`. -/
@[simp] theorem flatMatRow_flatMatIdx {n : Nat} (i j : Fin n) :
    flatMatRow (flatMatIdx i j) = i := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  apply Fin.ext
  change (i.val * n + j.val) / n = i.val
  rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

/-- `flatMatCol (flatMatIdx i j) = j`. -/
@[simp] theorem flatMatCol_flatMatIdx {n : Nat} (i j : Fin n) :
    flatMatCol (flatMatIdx i j) = j := by
  apply Fin.ext
  change (i.val * n + j.val) % n = j.val
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]

/-- `flatMatIdx (flatMatRow idx) (flatMatCol idx) = idx`. -/
@[simp] theorem flatMatIdx_row_col {n : Nat} (idx : Fin (n * n)) :
    flatMatIdx (flatMatRow idx) (flatMatCol idx) = idx := by
  apply Fin.ext
  change (idx.val / n) * n + idx.val % n = idx.val
  rw [Nat.mul_comm, Nat.div_add_mod]

/-- `flatMatIdx` is jointly injective in `(i, j)`. -/
theorem flatMatIdx_injective {n : Nat} {i₁ j₁ i₂ j₂ : Fin n}
    (h : flatMatIdx i₁ j₁ = flatMatIdx i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  constructor
  · have := congrArg flatMatRow h; simpa using this
  · have := congrArg flatMatCol h; simpa using this

/-- The `n`-element graph of a permutation `σ : Equiv.Perm (Fin n)` inside `Fin (n * n)`:
`permGraph σ = { flatMatIdx i (σ i) | i : Fin n }`. -/
def permGraph {n : Nat} (σ : Equiv.Perm (Fin n)) : Finset (Fin (n * n)) :=
  Finset.univ.image fun i : Fin n => flatMatIdx i (σ i)

/-- Membership criterion for `permGraph σ`: `flatMatIdx i j ∈ permGraph σ ↔ σ i = j`. -/
theorem mem_permGraph_iff {n : Nat} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    flatMatIdx i j ∈ permGraph σ ↔ σ i = j := by
  unfold permGraph
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i', _, hEq⟩
    obtain ⟨rfl, rfl⟩ := flatMatIdx_injective hEq
    rfl
  · rintro rfl
    exact ⟨i, Finset.mem_univ i, rfl⟩

/-- `permGraph σ` has exact cardinality `n`. -/
theorem permGraph_card {n : Nat} (σ : Equiv.Perm (Fin n)) :
    (permGraph σ).card = n := by
  unfold permGraph
  rw [Finset.card_image_of_injective _ fun i₁ i₂ h => (flatMatIdx_injective h).1,
    Finset.card_univ, Fintype.card_fin]

/-- `permGraph` is injective on `Equiv.Perm (Fin n)`. -/
theorem permGraph_injective {n : Nat} : Function.Injective (permGraph (n := n)) := by
  intro σ₁ σ₂ hEq
  apply Equiv.ext
  intro i
  have hmem : flatMatIdx i (σ₁ i) ∈ permGraph σ₂ := hEq ▸ (mem_permGraph_iff σ₁ i (σ₁ i)).mpr rfl
  exact ((mem_permGraph_iff σ₂ i (σ₁ i)).mp hmem).symm

/-- Rewriting the variable product over `i : Fin n` as a product over `permGraph σ`. -/
theorem prod_X_permGraph {n : Nat} {F : Type} [CommSemiring F] (σ : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, (MvPolynomial.X (flatMatIdx i (σ i)) : MvPolynomial (Fin (n * n)) F)) =
      ∏ x ∈ permGraph σ, MvPolynomial.X x := by
  unfold permGraph
  rw [Finset.prod_image]
  intro i₁ _ i₂ _ h
  exact (flatMatIdx_injective h).1

/-- General weighted permutation polynomial
`∑ σ ∈ S_n, C (w σ) * ∏ i : Fin n, X (flatMatIdx i (σ i))` over any `[CommRing F]`. -/
noncomputable def weightedPermPoly {F : Type} [CommRing F] (n : Nat)
    (w : Equiv.Perm (Fin n) → F) : MvPolynomial (Fin (n * n)) F :=
  ∑ σ : Equiv.Perm (Fin n),
    MvPolynomial.C (w σ) * ∏ i : Fin n, MvPolynomial.X (flatMatIdx i (σ i))

/-- `weightedPermPoly` with constant weight `1` equals `permPoly F n`. -/
theorem weightedPermPoly_one (F : Type) [CommRing F] (n : Nat) :
    weightedPermPoly (F := F) n (fun _ => 1) = permPoly F n := by
  unfold weightedPermPoly permPoly
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp

/-- `weightedPermPoly` with sign weight `((Equiv.Perm.sign σ : Int) : F)` equals `detPoly F n`. -/
theorem weightedPermPoly_sign (F : Type) [CommRing F] (n : Nat) :
    weightedPermPoly (F := F) n (fun σ => ((Equiv.Perm.sign σ : Int) : F)) = detPoly F n := by
  rw [detPoly_eq_sum_perm]
  unfold weightedPermPoly
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [zsmul_eq_mul, map_intCast]

/-- `permPoly F n` is homogeneous of degree `n`. -/
theorem permPoly_isHomogeneous (F : Type) [CommSemiring F] (n : Nat) :
    (permPoly F n).IsHomogeneous n := by
  unfold permPoly
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have hprod := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin n))
    (fun i : Fin n => (MvPolynomial.X (flatMatIdx i (σ i)) : MvPolynomial (Fin (n * n)) F))
    (fun _ => 1) fun i _ => MvPolynomial.isHomogeneous_X F (flatMatIdx i (σ i))
  simpa using hprod

/-- `detPoly F n` is homogeneous of degree `n`. -/
theorem detPoly_isHomogeneous (F : Type) [CommRing F] (n : Nat) :
    (detPoly F n).IsHomogeneous n := by
  rw [← weightedPermPoly_sign]
  unfold weightedPermPoly
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have hprod := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin n))
    (fun i : Fin n => (MvPolynomial.X (flatMatIdx i (σ i)) : MvPolynomial (Fin (n * n)) F))
    (fun _ => 1) fun i _ => MvPolynomial.isHomogeneous_X F (flatMatIdx i (σ i))
  have hC : (MvPolynomial.C (((Equiv.Perm.sign σ : Int) : F)) :
      MvPolynomial (Fin (n * n)) F).IsHomogeneous 0 := MvPolynomial.isHomogeneous_C _ _
  simpa using hC.mul hprod

/-- Product of `MvPolynomial.X x` over a finite set `T` equals `MvPolynomial.monomial (subsetMono T) 1`. -/
private theorem prod_X_eq_monomial_subsetMono {N : Nat} {F : Type} [CommSemiring F]
    (T : Finset (Fin N)) :
    (∏ x ∈ T, (MvPolynomial.X x : MvPolynomial (Fin N) F)) =
      MvPolynomial.monomial (subsetMono T) (1 : F) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      have h0 : subsetMono (∅ : Finset (Fin N)) = 0 := by
        ext x; simp
      simp [h0]
  | @insert a S ha ih =>
      rw [Finset.prod_insert ha, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      apply congrArg (fun d => MvPolynomial.monomial d (1 : F))
      ext x
      rw [Finsupp.add_apply, Finsupp.single_apply, subsetMono_apply, subsetMono_apply]
      by_cases hxa : x = a
      · subst hxa; simp [ha]
      · have hax : a ≠ x := Ne.symm hxa
        simp [hxa, hax]

/-- Leibniz product rule for `MvPolynomial.pderiv` over a `Finset`. -/
private theorem pderiv_finset_prod {N : Nat} {ι : Type*} [DecidableEq ι] {F : Type} [CommSemiring F]
    (a : Fin N) (s : Finset ι) (f : ι → MvPolynomial (Fin N) F) :
    MvPolynomial.pderiv a (∏ i ∈ s, f i) =
      ∑ i ∈ s, MvPolynomial.pderiv a (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
      rw [Finset.prod_insert hx, Derivation.leibniz, ih, Finset.sum_insert hx,
        Finset.erase_insert hx, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
        mul_comm (∏ y ∈ t, f y), add_comm]
      congr 1
      refine Finset.sum_congr rfl fun y hy => ?_
      have hyx : y ≠ x := fun h => hx (h ▸ hy)
      have hxt : x ∉ t.erase y := fun h => hx (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne hyx.symm, Finset.prod_insert hxt]
      ring

/-- First-order partial derivative of a squarefree product of variables `∏ x ∈ T, X x`. -/
private theorem pderiv_prod_X {N : Nat} {F : Type} [CommSemiring F]
    (a : Fin N) (T : Finset (Fin N)) :
    MvPolynomial.pderiv a (∏ x ∈ T, (MvPolynomial.X x : MvPolynomial (Fin N) F)) =
      if a ∈ T then ∏ x ∈ T.erase a, MvPolynomial.X x else 0 := by
  classical
  rw [pderiv_finset_prod]
  by_cases ha : a ∈ T
  · simp only [ha, ↓reduceIte]
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hxa; simp [MvPolynomial.pderiv_X_of_ne hxa]
    · intro hnot; exact absurd ha hnot
  · simp only [ha, ↓reduceIte]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxa : x ≠ a := fun h => ha (h ▸ hx)
    simp [MvPolynomial.pderiv_X_of_ne hxa]

/-- Exact formula for `listPDeriv l (∏ x ∈ T, X x)`: nonzero (and equal to `∏_{T \ l} X`)
iff `l` has no duplicates and all its elements lie in `T`. -/
private theorem listPDeriv_prod_X {N : Nat} {F : Type} [CommSemiring F] :
    ∀ (l : List (Fin N)) (T : Finset (Fin N)),
      listPDeriv l (∏ x ∈ T, (MvPolynomial.X x : MvPolynomial (Fin N) F)) =
        if l.Nodup ∧ l.toFinset ⊆ T then ∏ x ∈ T \ l.toFinset, MvPolynomial.X x else 0
  | [], T => by simp [listPDeriv]
  | a :: tl, T => by
      classical
      change MvPolynomial.pderiv a (listPDeriv tl (∏ x ∈ T, MvPolynomial.X x)) = _
      rw [listPDeriv_prod_X tl T]
      by_cases htl : tl.Nodup ∧ tl.toFinset ⊆ T
      · simp only [htl.1, htl.2, and_self, ↓reduceIte, pderiv_prod_X]
        by_cases ha : a ∈ T \ tl.toFinset
        · have haT : a ∈ T := (Finset.mem_sdiff.mp ha).1
          have hatl : a ∉ tl := by
            have := (Finset.mem_sdiff.mp ha).2
            simpa [List.mem_toFinset] using this
          have hcond : (a :: tl).Nodup ∧ (a :: tl).toFinset ⊆ T := by
            refine ⟨List.nodup_cons.mpr ⟨hatl, htl.1⟩, ?_⟩
            rw [List.toFinset_cons]
            exact Finset.insert_subset haT htl.2
          simp only [ha, hcond.1, hcond.2, and_self, ↓reduceIte]
          congr 1
          rw [List.toFinset_cons, Finset.sdiff_insert]
        · have hnot : ¬ ((a :: tl).Nodup ∧ (a :: tl).toFinset ⊆ T) := by
            rintro ⟨hnd, hsub⟩
            have hatl : a ∉ tl := (List.nodup_cons.mp hnd).1
            have haT : a ∈ T := hsub (by simp)
            exact ha (Finset.mem_sdiff.mpr ⟨haT, by simpa [List.mem_toFinset] using hatl⟩)
          simp only [ha, hnot, ↓reduceIte]
      · simp only [htl, ↓reduceIte, map_zero]
        have hnot : ¬ ((a :: tl).Nodup ∧ (a :: tl).toFinset ⊆ T) := by
          rintro ⟨hnd, hsub⟩
          apply htl
          refine ⟨(List.nodup_cons.mp hnd).2, ?_⟩
          intro x hx
          exact hsub (by simp [List.mem_toFinset] at hx ⊢; exact Or.inr hx)
        simp only [hnot, ↓reduceIte]

private theorem tuplePDeriv_eq_listPDeriv_ofFn {N : Nat} {F : Type} [CommSemiring F] :
    ∀ {k : Nat} (v : Fin k → Fin N) (f : MvPolynomial (Fin N) F),
      tuplePDeriv v f = listPDeriv (List.ofFn v) f
  | 0, _, _ => rfl
  | k + 1, v, f => by
      simp only [tuplePDeriv_succ, List.ofFn_succ, listPDeriv, List.foldr_cons]
      rw [tuplePDeriv_eq_listPDeriv_ofFn]
      rfl

/-- Exact formula for `tuplePDeriv v (∏ x ∈ T, X x)`. -/
theorem tuplePDeriv_prod_X {N k : Nat} {F : Type} [CommSemiring F]
    (v : Fin k → Fin N) (T : Finset (Fin N)) :
    tuplePDeriv v (∏ x ∈ T, (MvPolynomial.X x : MvPolynomial (Fin N) F)) =
      if Function.Injective v ∧ Finset.univ.image v ⊆ T then
        ∏ x ∈ T \ Finset.univ.image v, MvPolynomial.X x
      else 0 := by
  classical
  rw [tuplePDeriv_eq_listPDeriv_ofFn, listPDeriv_prod_X]
  have htoFin : (List.ofFn v).toFinset = Finset.univ.image v := by
    ext x
    simp [List.mem_toFinset, List.mem_ofFn]
  have hnd : (List.ofFn v).Nodup ↔ Function.Injective v := by
    rw [List.nodup_iff_injective_get]
    constructor
    · intro h i j hij
      have h' := @h ⟨i.val, by simp⟩ ⟨j.val, by simp⟩ (by simpa using hij)
      exact Fin.ext (by simpa using congrArg Fin.val h')
    · intro h i j hij
      have h' := h (by simpa using hij)
      exact Fin.ext (by simpa using congrArg Fin.val h')
  simp only [htoFin, hnd]

/-- Exact formula for `subsetPDeriv S (∏ x ∈ T, X x)`. -/
theorem subsetPDeriv_prod_X {N : Nat} {F : Type} [CommSemiring F]
    (S T : Finset (Fin N)) :
    subsetPDeriv S (∏ x ∈ T, (MvPolynomial.X x : MvPolynomial (Fin N) F)) =
      if S ⊆ T then ∏ x ∈ T \ S, MvPolynomial.X x else 0 := by
  classical
  unfold subsetPDeriv
  rw [listPDeriv_prod_X]
  have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
  have hto : (S.sort (· ≤ ·)).toFinset = S := by ext x; simp
  rw [hto]
  simp only [hnd, true_and]

/-- Exact formula for `subsetPDeriv S (weightedPermPoly n w)`. -/
theorem subsetPDeriv_weightedPermPoly {F : Type} [CommRing F] {n : Nat}
    (w : Equiv.Perm (Fin n) → F) (S : Finset (Fin (n * n))) :
    subsetPDeriv S (weightedPermPoly n w) =
      ∑ σ : Equiv.Perm (Fin n),
        if S ⊆ permGraph σ then
          MvPolynomial.C (w σ) * ∏ x ∈ permGraph σ \ S, MvPolynomial.X x
        else 0 := by
  classical
  unfold weightedPermPoly
  rw [subsetPDeriv_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← MvPolynomial.smul_eq_C_mul, subsetPDeriv_smul, MvPolynomial.smul_eq_C_mul,
    prod_X_permGraph, subsetPDeriv_prod_X]
  split_ifs <;> simp

/-- Exact formula for `tuplePDeriv v (weightedPermPoly n w)`: vanishes whenever `v` is not
injective, and equals `subsetPDeriv (univ.image v) (weightedPermPoly n w)` when `v` is injective. -/
theorem tuplePDeriv_weightedPermPoly {F : Type} [CommRing F] {n k : Nat}
    (w : Equiv.Perm (Fin n) → F) (v : Fin k → Fin (n * n)) :
    tuplePDeriv v (weightedPermPoly n w) =
      if Function.Injective v then
        subsetPDeriv (Finset.univ.image v) (weightedPermPoly n w)
      else 0 := by
  classical
  have hsum : ∀ (f : Equiv.Perm (Fin n) → MvPolynomial (Fin (n * n)) F),
      tuplePDeriv v (∑ σ : Equiv.Perm (Fin n), f σ) =
        ∑ σ : Equiv.Perm (Fin n), tuplePDeriv v (f σ) := by
    intro f
    have hrec : ∀ (s : Finset (Equiv.Perm (Fin n))),
        tuplePDeriv v (∑ σ ∈ s, f σ) = ∑ σ ∈ s, tuplePDeriv v (f σ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
          rw [Finset.sum_insert ha, tuplePDeriv_add, ih, Finset.sum_insert ha]
    exact hrec Finset.univ
  conv_lhs => unfold weightedPermPoly
  rw [hsum]
  by_cases hinj : Function.Injective v
  · simp only [hinj, ↓reduceIte]
    rw [subsetPDeriv_weightedPermPoly]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [tuplePDeriv_C_mul, prod_X_permGraph, tuplePDeriv_prod_X]
    simp only [hinj, true_and]
    split_ifs <;> simp
  · simp only [hinj, ↓reduceIte]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [tuplePDeriv_C_mul, prod_X_permGraph, tuplePDeriv_prod_X]
    simp [hinj]

/-! ## Section 2: Exact Partial-Derivative Dimensions `pdDimEq = C(n, k)²` -/

private theorem exists_orderEmbOfFin_eq {α : Type*} [LinearOrder α] (s : Finset α) {k : Nat}
    (h : s.card = k) {x : α} (hx : x ∈ s) : ∃ t : Fin k, s.orderEmbOfFin h t = x := by
  have hx' : x ∈ Set.range (s.orderEmbOfFin h) := by
    rw [Finset.range_orderEmbOfFin]; exact hx
  exact hx'

-- Order-preserving `k`-matching between two `k`-subsets `R, C ⊆ Fin n` inside `Fin (n * n)`:
-- pairs the `t`-th smallest element of `R` with the `t`-th smallest element of `C`.
private noncomputable def matchSet {n k : Nat}
    (R C : ↥((Finset.univ : Finset (Fin n)).powersetCard k)) : Finset (Fin (n * n)) :=
  let rEmb := R.1.orderEmbOfFin (Finset.mem_powersetCard.mp R.2).2
  let cEmb := C.1.orderEmbOfFin (Finset.mem_powersetCard.mp C.2).2
  Finset.univ.image fun t : Fin k => flatMatIdx (rEmb t) (cEmb t)

-- Order-preserving complementary `(n - k)`-matching between `Finset.univ \ R` and
-- `Finset.univ \ C` inside `Fin (n * n)`.
private noncomputable def complMatchSet {n k : Nat}
    (R C : ↥((Finset.univ : Finset (Fin n)).powersetCard k)) : Finset (Fin (n * n)) :=
  have hRc : (Finset.univ \ R.1).card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      (Finset.mem_powersetCard.mp R.2).2]
  have hCc : (Finset.univ \ C.1).card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      (Finset.mem_powersetCard.mp C.2).2]
  let rEmb := (Finset.univ \ R.1).orderEmbOfFin hRc
  let cEmb := (Finset.univ \ C.1).orderEmbOfFin hCc
  Finset.univ.image fun s : Fin (n - k) => flatMatIdx (rEmb s) (cEmb s)

/-- Exact cardinality `(matchSet R C).card = k`. -/
private theorem matchSet_card {n k : Nat}
    (R C : ↥((Finset.univ : Finset (Fin n)).powersetCard k)) :
    (matchSet R C).card = k := by
  unfold matchSet
  dsimp only
  rw [Finset.card_image_of_injective _ fun t₁ t₂ h =>
    (R.1.orderEmbOfFin _).injective (flatMatIdx_injective h).1,
    Finset.card_univ, Fintype.card_fin]

/-- Row image of `matchSet R C` equals `R.1`. -/
private theorem matchSet_rows {n k : Nat}
    (R C : ↥((Finset.univ : Finset (Fin n)).powersetCard k)) :
    (matchSet R C).image flatMatRow = R.1 := by
  ext i
  simp only [matchSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    rw [flatMatRow_flatMatIdx]
    exact Finset.orderEmbOfFin_mem R.1 _ t
  · intro hi
    obtain ⟨t, ht⟩ := exists_orderEmbOfFin_eq R.1 (Finset.mem_powersetCard.mp R.2).2 hi
    refine ⟨flatMatIdx ((R.1.orderEmbOfFin _) t) ((C.1.orderEmbOfFin _) t), ⟨t, rfl⟩, ?_⟩
    rw [flatMatRow_flatMatIdx, ht]

/-- Column image of `matchSet R C` equals `C.1`. -/
private theorem matchSet_cols {n k : Nat}
    (R C : ↥((Finset.univ : Finset (Fin n)).powersetCard k)) :
    (matchSet R C).image flatMatCol = C.1 := by
  ext j
  simp only [matchSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    rw [flatMatCol_flatMatIdx]
    exact Finset.orderEmbOfFin_mem C.1 _ t
  · intro hj
    obtain ⟨t, ht⟩ := exists_orderEmbOfFin_eq C.1 (Finset.mem_powersetCard.mp C.2).2 hj
    refine ⟨flatMatIdx ((R.1.orderEmbOfFin _) t) ((C.1.orderEmbOfFin _) t), ⟨t, rfl⟩, ?_⟩
    rw [flatMatCol_flatMatIdx, ht]

/-- Row image of `complMatchSet R C` equals `Finset.univ \ R.1`. -/
private theorem complMatchSet_rows {n k : Nat}
    (R C : ↥((Finset.univ : Finset (Fin n)).powersetCard k)) :
    (complMatchSet R C).image flatMatRow = Finset.univ \ R.1 := by
  have hRc : (Finset.univ \ R.1).card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      (Finset.mem_powersetCard.mp R.2).2]
  ext i
  simp only [complMatchSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    rw [flatMatRow_flatMatIdx]
    exact Finset.orderEmbOfFin_mem (Finset.univ \ R.1) _ s
  · intro hi
    obtain ⟨s, hs⟩ := exists_orderEmbOfFin_eq (Finset.univ \ R.1) hRc hi
    refine ⟨flatMatIdx (((Finset.univ \ R.1).orderEmbOfFin _) s)
      (((Finset.univ \ C.1).orderEmbOfFin _) s), ⟨s, rfl⟩, ?_⟩
    rw [flatMatRow_flatMatIdx, hs]

/-- Column image of `complMatchSet R C` equals `Finset.univ \ C.1`. -/
private theorem complMatchSet_cols {n k : Nat}
    (R C : ↥((Finset.univ : Finset (Fin n)).powersetCard k)) :
    (complMatchSet R C).image flatMatCol = Finset.univ \ C.1 := by
  have hCc : (Finset.univ \ C.1).card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      (Finset.mem_powersetCard.mp C.2).2]
  ext j
  simp only [complMatchSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    rw [flatMatCol_flatMatIdx]
    exact Finset.orderEmbOfFin_mem (Finset.univ \ C.1) _ s
  · intro hj
    obtain ⟨s, hs⟩ := exists_orderEmbOfFin_eq (Finset.univ \ C.1) hCc hj
    refine ⟨flatMatIdx (((Finset.univ \ R.1).orderEmbOfFin _) s)
      (((Finset.univ \ C.1).orderEmbOfFin _) s), ⟨s, rfl⟩, ?_⟩
    rw [flatMatCol_flatMatIdx, hs]

/-- Existence of the canonical permutation `σ : Equiv.Perm (Fin n)` whose graph is the disjoint
union `matchSet R C ∪ complMatchSet R C`. -/
private theorem exists_pairingPerm {n k : Nat}
    (R C : ↥((Finset.univ : Finset (Fin n)).powersetCard k)) :
    ∃ σ : Equiv.Perm (Fin n),
      matchSet R C ⊆ permGraph σ ∧ permGraph σ \ matchSet R C = complMatchSet R C := by
  classical
  have hRcard : R.1.card = k := (Finset.mem_powersetCard.mp R.2).2
  have hCcard : C.1.card = k := (Finset.mem_powersetCard.mp C.2).2
  have hRc : (Finset.univ \ R.1).card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hRcard]
  have hCc : (Finset.univ \ C.1).card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hCcard]
  let rEmb := R.1.orderEmbOfFin hRcard
  let cEmb := C.1.orderEmbOfFin hCcard
  let rcEmb := (Finset.univ \ R.1).orderEmbOfFin hRc
  let ccEmb := (Finset.univ \ C.1).orderEmbOfFin hCc
  let f : Fin n → Fin n := fun i =>
    if hi : i ∈ R.1 then
      cEmb (Classical.choose (exists_orderEmbOfFin_eq R.1 hRcard hi))
    else
      ccEmb (Classical.choose (exists_orderEmbOfFin_eq (Finset.univ \ R.1) hRc
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)))
  have hf_r : ∀ t : Fin k, f (rEmb t) = cEmb t := by
    intro t
    have hmem : rEmb t ∈ R.1 := Finset.orderEmbOfFin_mem R.1 hRcard t
    dsimp only [f]
    simp only [hmem, ↓reduceDIte]
    have hspec : rEmb (Classical.choose (exists_orderEmbOfFin_eq R.1 hRcard hmem)) = rEmb t :=
      Classical.choose_spec (exists_orderEmbOfFin_eq R.1 hRcard hmem)
    rw [rEmb.injective hspec]
  have hf_rc : ∀ s : Fin (n - k), f (rcEmb s) = ccEmb s := by
    intro s
    have hmem : rcEmb s ∈ Finset.univ \ R.1 := Finset.orderEmbOfFin_mem (Finset.univ \ R.1) hRc s
    have hnot : rcEmb s ∉ R.1 := (Finset.mem_sdiff.mp hmem).2
    dsimp only [f]
    simp only [hnot, ↓reduceDIte]
    have hspec : rcEmb (Classical.choose (exists_orderEmbOfFin_eq (Finset.univ \ R.1) hRc
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ (rcEmb s), hnot⟩))) = rcEmb s :=
      Classical.choose_spec (exists_orderEmbOfFin_eq (Finset.univ \ R.1) hRc
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ (rcEmb s), hnot⟩))
    rw [rcEmb.injective hspec]
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ hEq
    by_cases h1 : i₁ ∈ R.1 <;> by_cases h2 : i₂ ∈ R.1
    · obtain ⟨t₁, rfl⟩ := exists_orderEmbOfFin_eq R.1 hRcard h1
      obtain ⟨t₂, rfl⟩ := exists_orderEmbOfFin_eq R.1 hRcard h2
      rw [hf_r, hf_r] at hEq
      rw [cEmb.injective hEq]
    · obtain ⟨t₁, rfl⟩ := exists_orderEmbOfFin_eq R.1 hRcard h1
      obtain ⟨s₂, rfl⟩ := exists_orderEmbOfFin_eq (Finset.univ \ R.1) hRc
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₂, h2⟩)
      rw [hf_r, hf_rc] at hEq
      have hm1 : cEmb t₁ ∈ C.1 := Finset.orderEmbOfFin_mem C.1 hCcard t₁
      have hm2 : ccEmb s₂ ∉ C.1 :=
        (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem (Finset.univ \ C.1) hCc s₂)).2
      exact absurd (hEq ▸ hm1) hm2
    · obtain ⟨s₁, rfl⟩ := exists_orderEmbOfFin_eq (Finset.univ \ R.1) hRc
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₁, h1⟩)
      obtain ⟨t₂, rfl⟩ := exists_orderEmbOfFin_eq R.1 hRcard h2
      rw [hf_rc, hf_r] at hEq
      have hm2 : cEmb t₂ ∈ C.1 := Finset.orderEmbOfFin_mem C.1 hCcard t₂
      have hm1 : ccEmb s₁ ∉ C.1 :=
        (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem (Finset.univ \ C.1) hCc s₁)).2
      exact absurd (hEq.symm ▸ hm2) hm1
    · obtain ⟨s₁, rfl⟩ := exists_orderEmbOfFin_eq (Finset.univ \ R.1) hRc
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₁, h1⟩)
      obtain ⟨s₂, rfl⟩ := exists_orderEmbOfFin_eq (Finset.univ \ R.1) hRc
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₂, h2⟩)
      rw [hf_rc, hf_rc] at hEq
      rw [ccEmb.injective hEq]
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hsub : matchSet R C ⊆ permGraph σ := by
    intro x hx
    simp only [matchSet, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨t, rfl⟩ := hx
    exact (mem_permGraph_iff σ _ _).mpr (hf_r t)
  have hsdiff : permGraph σ \ matchSet R C = complMatchSet R C := by
    ext x
    rw [Finset.mem_sdiff]
    constructor
    · rintro ⟨hxG, hxnot⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxG
      by_cases hi : i ∈ R.1
      · exfalso
        obtain ⟨t, rfl⟩ := exists_orderEmbOfFin_eq R.1 hRcard hi
        apply hxnot
        simp only [matchSet, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨t, by change flatMatIdx (rEmb t) (cEmb t) = flatMatIdx (rEmb t) (f (rEmb t)); rw [hf_r]⟩
      · obtain ⟨s, rfl⟩ := exists_orderEmbOfFin_eq (Finset.univ \ R.1) hRc
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)
        simp only [complMatchSet, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨s, by change flatMatIdx (rcEmb s) (ccEmb s) = flatMatIdx (rcEmb s) (f (rcEmb s)); rw [hf_rc]⟩
    · intro hxC
      simp only [complMatchSet, Finset.mem_image, Finset.mem_univ, true_and] at hxC
      obtain ⟨s, rfl⟩ := hxC
      refine ⟨(mem_permGraph_iff σ _ _).mpr (hf_rc s), ?_⟩
      intro hmem
      have hrow : rcEmb s ∈ R.1 := by
        have := Finset.mem_image_of_mem flatMatRow hmem
        rw [flatMatRow_flatMatIdx, matchSet_rows] at this
        exact this
      exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem (Finset.univ \ R.1) hRc s)).2 hrow
  exact ⟨σ, hsub, hsdiff⟩

/-- **Universal Lower Bound `C(n, k)² ≤ pdDimEq F k (weightedPermPoly n w)`:**
Over **every** field `[Field F]` of **arbitrary characteristic** and every non-vanishing weight
`w : Equiv.Perm (Fin n) → F`, the space of `k`-th partial derivatives of `weightedPermPoly n w`
has dimension at least `Nat.choose n k ^ 2`. -/
theorem weightedPermPoly_pdDimEq_ge {F : Type} [Field F] {n : Nat}
    (w : Equiv.Perm (Fin n) → F) (hw : ∀ σ : Equiv.Perm (Fin n), w σ ≠ 0) (k : Nat) :
    Nat.choose n k ^ 2 ≤ pdDimEq F k (weightedPermPoly n w) := by
  classical
  let PSet := ↥((Finset.univ : Finset (Fin n)).powersetCard k)
  let g : PSet × PSet → MvPolynomial (Fin (n * n)) F :=
    fun p => subsetPDeriv (matchSet p.1 p.2) (weightedPermPoly n w)
  let witness : PSet × PSet → (Fin (n * n) →₀ Nat) :=
    fun p => subsetMono (complMatchSet p.1 p.2)
  have hmem : ∀ p : PSet × PSet, g p ∈ pdSpaceEq F k (weightedPermPoly n w) := fun p =>
    subsetPDeriv_mem_pdSpaceEq (matchSet_card p.1 p.2) (weightedPermPoly n w)
  have hcoeff : ∀ (p q : PSet × PSet),
      (g q).coeff (witness p) =
        ∑ σ : Equiv.Perm (Fin n),
          if matchSet q.1 q.2 ⊆ permGraph σ ∧ permGraph σ \ matchSet q.1 q.2 = complMatchSet p.1 p.2
          then w σ else 0 := by
    intro p q
    simp only [g, subsetPDeriv_weightedPermPoly, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hsub : matchSet q.1 q.2 ⊆ permGraph σ
    · simp only [hsub, true_and, ↓reduceIte, MvPolynomial.coeff_C_mul,
        prod_X_eq_monomial_subsetMono, MvPolynomial.coeff_monomial]
      have hiff : subsetMono (permGraph σ \ matchSet q.1 q.2) = witness p ↔
          permGraph σ \ matchSet q.1 q.2 = complMatchSet p.1 p.2 :=
        ⟨fun h => subsetMono_injective _ h, fun h => by simp [witness, h]⟩
      simp only [hiff]
      split_ifs <;> simp
    · simp [hsub]
  have huniq : ∀ (p q : PSet × PSet) (σ : Equiv.Perm (Fin n)),
      matchSet q.1 q.2 ⊆ permGraph σ →
      permGraph σ \ matchSet q.1 q.2 = complMatchSet p.1 p.2 →
      q = p := by
    intro p q σ hsub hsdiff
    have hdisj : Disjoint (matchSet q.1 q.2) (complMatchSet p.1 p.2) := by
      rw [← hsdiff]
      exact disjoint_sdiff_self_right
    have hunion : matchSet q.1 q.2 ∪ complMatchSet p.1 p.2 = permGraph σ := by
      rw [← hsdiff, Finset.union_sdiff_of_subset hsub]
    have hrow_G : (permGraph σ).image flatMatRow = Finset.univ := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, iff_true]
      exact ⟨flatMatIdx i (σ i), (mem_permGraph_iff σ i (σ i)).mpr rfl, flatMatRow_flatMatIdx i _⟩
    have hcol_G : (permGraph σ).image flatMatCol = Finset.univ := by
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, iff_true]
      exact ⟨flatMatIdx (σ.symm j) j,
        (mem_permGraph_iff σ (σ.symm j) j).mpr (by simp), flatMatCol_flatMatIdx _ j⟩
    have hrow_disj : Disjoint q.1.1 (Finset.univ \ p.1.1) := by
      rw [Finset.disjoint_left]
      intro i hiq hip
      rw [← matchSet_rows q.1 q.2] at hiq
      rw [← complMatchSet_rows p.1 p.2] at hip
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hiq
      obtain ⟨x₂, hx₂, hrow_eq⟩ := Finset.mem_image.mp hip
      have hx₁G : x₁ ∈ permGraph σ := hsub hx₁
      have hx₂G : x₂ ∈ permGraph σ := by rw [← hunion]; exact Finset.mem_union_right _ hx₂
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hx₁G
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hx₂G
      simp only [flatMatRow_flatMatIdx] at hrow_eq
      subst hrow_eq
      exact Finset.disjoint_left.mp hdisj hx₁ hx₂
    have hcol_disj : Disjoint q.2.1 (Finset.univ \ p.2.1) := by
      rw [Finset.disjoint_left]
      intro j hjq hjp
      rw [← matchSet_cols q.1 q.2] at hjq
      rw [← complMatchSet_cols p.1 p.2] at hjp
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hjq
      obtain ⟨x₂, hx₂, hcol_eq⟩ := Finset.mem_image.mp hjp
      have hx₁G : x₁ ∈ permGraph σ := hsub hx₁
      have hx₂G : x₂ ∈ permGraph σ := by rw [← hunion]; exact Finset.mem_union_right _ hx₂
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hx₁G
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hx₂G
      simp only [flatMatCol_flatMatIdx] at hcol_eq
      have hi_eq : i₂ = i₁ := σ.injective hcol_eq
      subst hi_eq
      exact Finset.disjoint_left.mp hdisj hx₁ hx₂
    have hq1_sub : q.1.1 ⊆ p.1.1 := by
      intro i hi
      by_contra hnot
      exact Finset.disjoint_left.mp hrow_disj hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩)
    have hq2_sub : q.2.1 ⊆ p.2.1 := by
      intro j hj
      by_contra hnot
      exact Finset.disjoint_left.mp hcol_disj hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnot⟩)
    have hq1 : q.1 = p.1 := Subtype.ext (Finset.eq_of_subset_of_card_le hq1_sub (by
      rw [(Finset.mem_powersetCard.mp q.1.2).2, (Finset.mem_powersetCard.mp p.1.2).2]))
    have hq2 : q.2 = p.2 := Subtype.ext (Finset.eq_of_subset_of_card_le hq2_sub (by
      rw [(Finset.mem_powersetCard.mp q.2.2).2, (Finset.mem_powersetCard.mp p.2.2).2]))
    exact Prod.ext hq1 hq2
  have hdiag : ∀ p : PSet × PSet, (g p).coeff (witness p) ≠ 0 := by
    intro p
    rw [hcoeff]
    obtain ⟨σ₀, hsub₀, hsdiff₀⟩ := exists_pairingPerm p.1 p.2
    rw [Finset.sum_eq_single σ₀]
    · simp only [hsub₀, hsdiff₀, and_self, ↓reduceIte]
      exact hw σ₀
    · intro σ _ hne
      have hnot : ¬ (matchSet p.1 p.2 ⊆ permGraph σ ∧
          permGraph σ \ matchSet p.1 p.2 = complMatchSet p.1 p.2) := by
        rintro ⟨hsub, hsdiff⟩
        have hG : permGraph σ = permGraph σ₀ := by
          calc permGraph σ = matchSet p.1 p.2 ∪ (permGraph σ \ matchSet p.1 p.2) :=
                (Finset.union_sdiff_of_subset hsub).symm
            _ = matchSet p.1 p.2 ∪ complMatchSet p.1 p.2 := by rw [hsdiff]
            _ = matchSet p.1 p.2 ∪ (permGraph σ₀ \ matchSet p.1 p.2) := by rw [hsdiff₀]
            _ = permGraph σ₀ := Finset.union_sdiff_of_subset hsub₀
        exact hne (permGraph_injective hG)
      simp [hnot]
    · intro hnot; exact absurd (Finset.mem_univ σ₀) hnot
  have hoff : ∀ p q : PSet × PSet, p ≠ q → (g q).coeff (witness p) = 0 := by
    intro p q hpq
    rw [hcoeff]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hnot : ¬ (matchSet q.1 q.2 ⊆ permGraph σ ∧
        permGraph σ \ matchSet q.1 q.2 = complMatchSet p.1 p.2) :=
      fun ⟨hsub, hsdiff⟩ => hpq (huniq p q σ hsub hsdiff).symm
    simp [hnot]
  have hlb := pdDimEq_ge_of_diag_coeff g hmem witness hdiag hoff
  have hcard : Fintype.card (PSet × PSet) = Nat.choose n k ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, sq]
  rwa [hcard] at hlb

/-- **Lower Bound `C(n, k)² ≤ pdDimEq F k (detPoly F n)` over Every Field:**
Holds for all `n, k : Nat` and every `[Field F]` of arbitrary characteristic (including `char 2`). -/
theorem detPoly_pdDimEq_ge (F : Type) [Field F] (n k : Nat) :
    Nat.choose n k ^ 2 ≤ pdDimEq F k (detPoly F n) := by
  rw [← weightedPermPoly_sign]
  refine weightedPermPoly_pdDimEq_ge _ (fun σ => ?_) k
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- **Lower Bound `C(n, k)² ≤ pdDimEq F k (permPoly F n)` over Every Field:**
Holds for all `n, k : Nat` and every `[Field F]` of arbitrary characteristic. -/
theorem permPoly_pdDimEq_ge (F : Type) [Field F] (n k : Nat) :
    Nat.choose n k ^ 2 ≤ pdDimEq F k (permPoly F n) := by
  rw [← weightedPermPoly_one]
  exact weightedPermPoly_pdDimEq_ge _ (fun _ => one_ne_zero) k

/-- Helper: given any `S : Finset (Fin (n * n))` of cardinality `k` that is contained in at least
one `permGraph σ₀`, its row-projection `R` and column-projection `C` both have cardinality `k`,
and there exists a permutation `τ : Equiv.Perm (Fin n)` fixing every column outside `C` such that
`σ ↦ τ⁻¹ * σ` bijects `{ σ | S ⊆ permGraph σ }` onto `{ σ' | matchSet R C ⊆ permGraph σ' }`
while preserving `permGraph σ \ S = permGraph (τ⁻¹ * σ) \ matchSet R C` identically! -/
private theorem exists_col_conj_of_subset_permGraph {n k : Nat}
    (S : Finset (Fin (n * n))) (hScard : S.card = k)
    (σ₀ : Equiv.Perm (Fin n)) (hSσ₀ : S ⊆ permGraph σ₀) :
    ∃ (R C : ↥((Finset.univ : Finset (Fin n)).powersetCard k)) (τ : Equiv.Perm (Fin n)),
      ∀ σ : Equiv.Perm (Fin n),
        (S ⊆ permGraph σ ↔ matchSet R C ⊆ permGraph (τ⁻¹ * σ)) ∧
        (S ⊆ permGraph σ → permGraph σ \ S = permGraph (τ⁻¹ * σ) \ matchSet R C) := by
  classical
  let Rset : Finset (Fin n) := S.image flatMatRow
  let Cset : Finset (Fin n) := S.image flatMatCol
  have hrow_inj : Set.InjOn flatMatRow (S : Set (Fin (n * n))) := by
    intro x₁ hx₁ x₂ hx₂ hrow
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (hSσ₀ hx₁)
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp (hSσ₀ hx₂)
    simp only [flatMatRow_flatMatIdx] at hrow
    subst hrow; rfl
  have hcol_inj : Set.InjOn flatMatCol (S : Set (Fin (n * n))) := by
    intro x₁ hx₁ x₂ hx₂ hcol
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (hSσ₀ hx₁)
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp (hSσ₀ hx₂)
    simp only [flatMatCol_flatMatIdx] at hcol
    have hi : i₁ = i₂ := σ₀.injective hcol
    subst hi; rfl
  have hRcard : Rset.card = k := by
    rw [Finset.card_image_of_injOn hrow_inj, hScard]
  have hCcard : Cset.card = k := by
    rw [Finset.card_image_of_injOn hcol_inj, hScard]
  let R : ↥((Finset.univ : Finset (Fin n)).powersetCard k) :=
    ⟨Rset, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hRcard⟩⟩
  let C : ↥((Finset.univ : Finset (Fin n)).powersetCard k) :=
    ⟨Cset, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hCcard⟩⟩
  have hS_eq_img : S = Rset.image fun i => flatMatIdx i (σ₀ i) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hSσ₀ hx)
      refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
      have := Finset.mem_image_of_mem flatMatRow hx
      simpa [Rset] using this
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y, hyS, hyrow⟩ := Finset.mem_image.mp hi
      obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp (hSσ₀ hyS)
      simp only [flatMatRow_flatMatIdx] at hyrow
      subst hyrow
      exact hyS
  have hC_eq_img : Cset = Rset.image σ₀ := by
    ext j
    simp only [Cset, Rset, Finset.mem_image]
    constructor
    · rintro ⟨x, hxS, rfl⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hSσ₀ hxS)
      exact ⟨i, ⟨flatMatIdx i (σ₀ i), hxS, flatMatRow_flatMatIdx _ _⟩,
        (flatMatCol_flatMatIdx _ _).symm⟩
    · rintro ⟨i, ⟨x, hxS, hrow⟩, rfl⟩
      obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp (hSσ₀ hxS)
      simp only [flatMatRow_flatMatIdx] at hrow
      subst hrow
      exact ⟨flatMatIdx i' (σ₀ i'), hxS, flatMatCol_flatMatIdx _ _⟩
  let rEmb := R.1.orderEmbOfFin hRcard
  let cEmb := C.1.orderEmbOfFin hCcard
  let τfn : Fin n → Fin n := fun j =>
    if hj : j ∈ C.1 then
      σ₀ (rEmb (Classical.choose (exists_orderEmbOfFin_eq C.1 hCcard hj)))
    else j
  have hτ_c : ∀ t : Fin k, τfn (cEmb t) = σ₀ (rEmb t) := by
    intro t
    have hmem : cEmb t ∈ C.1 := Finset.orderEmbOfFin_mem C.1 hCcard t
    dsimp only [τfn]
    simp only [hmem, ↓reduceDIte]
    have hspec : cEmb (Classical.choose (exists_orderEmbOfFin_eq C.1 hCcard hmem)) = cEmb t :=
      Classical.choose_spec (exists_orderEmbOfFin_eq C.1 hCcard hmem)
    rw [cEmb.injective hspec]
  have hτ_out : ∀ j : Fin n, j ∉ C.1 → τfn j = j := fun j hj => by simp [τfn, hj]
  have hτ_memC : ∀ t : Fin k, σ₀ (rEmb t) ∈ C.1 := by
    intro t
    change σ₀ (rEmb t) ∈ Cset
    rw [hC_eq_img]
    exact Finset.mem_image_of_mem σ₀ (Finset.orderEmbOfFin_mem R.1 hRcard t)
  have hτ_inj : Function.Injective τfn := by
    intro j₁ j₂ hEq
    by_cases h1 : j₁ ∈ C.1 <;> by_cases h2 : j₂ ∈ C.1
    · obtain ⟨t₁, rfl⟩ := exists_orderEmbOfFin_eq C.1 hCcard h1
      obtain ⟨t₂, rfl⟩ := exists_orderEmbOfFin_eq C.1 hCcard h2
      rw [hτ_c, hτ_c] at hEq
      rw [rEmb.injective (σ₀.injective hEq)]
    · obtain ⟨t₁, rfl⟩ := exists_orderEmbOfFin_eq C.1 hCcard h1
      rw [hτ_c, hτ_out j₂ h2] at hEq
      exact absurd (hEq ▸ hτ_memC t₁) h2
    · obtain ⟨t₂, rfl⟩ := exists_orderEmbOfFin_eq C.1 hCcard h2
      rw [hτ_out j₁ h1, hτ_c] at hEq
      exact absurd (hEq.symm ▸ hτ_memC t₂) h1
    · rw [hτ_out j₁ h1, hτ_out j₂ h2] at hEq
      exact hEq
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective τfn (Finite.injective_iff_bijective.mp hτ_inj)
  have hτ_inv_c : ∀ t : Fin k, τ⁻¹ (σ₀ (rEmb t)) = cEmb t := by
    intro t
    apply τ.injective
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    exact (hτ_c t).symm
  have hτ_inv_out : ∀ j : Fin n, j ∉ C.1 → τ⁻¹ j = j := by
    intro j hj
    apply τ.injective
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    exact (hτ_out j hj).symm
  refine ⟨R, C, τ, fun σ => ?_⟩
  have hiff : S ⊆ permGraph σ ↔ matchSet R C ⊆ permGraph (τ⁻¹ * σ) := by
    constructor
    · intro hSσ x hx
      simp only [matchSet, Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨t, rfl⟩ := hx
      rw [mem_permGraph_iff, Equiv.Perm.mul_apply]
      have hxS : flatMatIdx (rEmb t) (σ₀ (rEmb t)) ∈ S := by
        rw [hS_eq_img]
        exact Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem R.1 hRcard t)
      have hσt : σ (rEmb t) = σ₀ (rEmb t) := (mem_permGraph_iff σ _ _).mp (hSσ hxS)
      rw [hσt]
      exact hτ_inv_c t
    · intro hMσ x hxS
      rw [hS_eq_img] at hxS
      obtain ⟨i, hiR, rfl⟩ := Finset.mem_image.mp hxS
      obtain ⟨t, rfl⟩ := exists_orderEmbOfFin_eq R.1 hRcard hiR
      have hxM : flatMatIdx (rEmb t) (cEmb t) ∈ matchSet R C := by
        simp only [matchSet, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨t, rfl⟩
      have h1 : τ⁻¹ (σ (rEmb t)) = cEmb t := (mem_permGraph_iff (τ⁻¹ * σ) _ _).mp (hMσ hxM)
      rw [mem_permGraph_iff]
      apply τ⁻¹.injective
      rw [h1, hτ_inv_c t]
  refine ⟨hiff, fun hSσ => ?_⟩
  have hMσ : matchSet R C ⊆ permGraph (τ⁻¹ * σ) := hiff.mp hSσ
  ext x
  rw [Finset.mem_sdiff, Finset.mem_sdiff]
  constructor
  · rintro ⟨hxG, hxnotS⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxG
    have hi_notR : i ∉ R.1 := by
      intro hiR
      have hxS : flatMatIdx i (σ₀ i) ∈ S := by
        rw [hS_eq_img]; exact Finset.mem_image_of_mem _ hiR
      have hσi : σ i = σ₀ i := (mem_permGraph_iff σ _ _).mp (hSσ hxS)
      exact hxnotS (hσi ▸ hxS)
    have hσi_notC : σ i ∉ C.1 := by
      intro hmemC
      change σ i ∈ Cset at hmemC
      rw [hC_eq_img] at hmemC
      obtain ⟨i', hi'R, hEq⟩ := Finset.mem_image.mp hmemC
      have hx'S : flatMatIdx i' (σ₀ i') ∈ S := by
        rw [hS_eq_img]; exact Finset.mem_image_of_mem _ hi'R
      have hσi' : σ i' = σ₀ i' := (mem_permGraph_iff σ _ _).mp (hSσ hx'S)
      have hi_eq : i' = i := σ.injective (hσi'.trans hEq)
      exact hi_notR (hi_eq ▸ hi'R)
    refine ⟨?_, ?_⟩
    · rw [mem_permGraph_iff, Equiv.Perm.mul_apply, hτ_inv_out (σ i) hσi_notC]
    · intro hmemM
      have hrow : i ∈ R.1 := by
        have := Finset.mem_image_of_mem flatMatRow hmemM
        rw [flatMatRow_flatMatIdx, matchSet_rows] at this
        exact this
      exact hi_notR hrow
  · rintro ⟨hxG', hxnotM⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxG'
    have hi_notR : i ∉ R.1 := by
      intro hiR
      obtain ⟨t, rfl⟩ := exists_orderEmbOfFin_eq R.1 hRcard hiR
      have hxM : flatMatIdx (rEmb t) (cEmb t) ∈ matchSet R C := by
        simp only [matchSet, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨t, rfl⟩
      have h1 : (τ⁻¹ * σ) (rEmb t) = cEmb t := (mem_permGraph_iff (τ⁻¹ * σ) _ _).mp (hMσ hxM)
      exact hxnotM (h1 ▸ hxM)
    have hσi_notC : σ i ∉ C.1 := by
      intro hmemC
      change σ i ∈ Cset at hmemC
      rw [hC_eq_img] at hmemC
      obtain ⟨i', hi'R, hEq⟩ := Finset.mem_image.mp hmemC
      have hx'S : flatMatIdx i' (σ₀ i') ∈ S := by
        rw [hS_eq_img]; exact Finset.mem_image_of_mem _ hi'R
      have hσi' : σ i' = σ₀ i' := (mem_permGraph_iff σ _ _).mp (hSσ hx'S)
      have hi_eq : i' = i := σ.injective (hσi'.trans hEq)
      exact hi_notR (hi_eq ▸ hi'R)
    have hfix : (τ⁻¹ * σ) i = σ i := by
      rw [Equiv.Perm.mul_apply, hτ_inv_out (σ i) hσi_notC]
    rw [hfix]
    refine ⟨(mem_permGraph_iff σ i (σ i)).mpr rfl, ?_⟩
    intro hmemS
    have hrow : i ∈ R.1 := by
      have := Finset.mem_image_of_mem flatMatRow hmemS
      simpa [R, Rset] using this
    exact hi_notR hrow

/-- Upper bound `pdDimEq F k (weightedPermPoly n w) ≤ Nat.choose n k ^ 2` for any multiplicative
weight `w : Equiv.Perm (Fin n) → F` satisfying `w (τ * σ) = w τ * w σ` (covering both `permPoly`
with `w = 1` and `detPoly` with `w = sign`). -/
private theorem weightedPermPoly_pdDimEq_le_of_mul {F : Type} [Field F] {n : Nat}
    (w : Equiv.Perm (Fin n) → F)
    (hmul : ∀ τ σ : Equiv.Perm (Fin n), w (τ * σ) = w τ * w σ) (k : Nat) :
    pdDimEq F k (weightedPermPoly n w) ≤ Nat.choose n k ^ 2 := by
  classical
  let PSet := ↥((Finset.univ : Finset (Fin n)).powersetCard k)
  let gens : Finset (MvPolynomial (Fin (n * n)) F) :=
    Finset.univ.image fun p : PSet × PSet =>
      subsetPDeriv (matchSet p.1 p.2) (weightedPermPoly n w)
  have hsub_span : pdSpaceEq F k (weightedPermPoly n w) ≤
      Submodule.span F (gens : Set (MvPolynomial (Fin (n * n)) F)) := by
    unfold pdSpaceEq
    refine Submodule.span_le.mpr ?_
    rintro q ⟨v, rfl⟩
    change tuplePDeriv v (weightedPermPoly n w) ∈
      Submodule.span F (gens : Set (MvPolynomial (Fin (n * n)) F))
    rw [tuplePDeriv_weightedPermPoly]
    split_ifs with hinj
    · set S : Finset (Fin (n * n)) := Finset.univ.image v
      have hScard : S.card = k := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      by_cases hex : ∃ σ₀ : Equiv.Perm (Fin n), S ⊆ permGraph σ₀
      · obtain ⟨σ₀, hSσ₀⟩ := hex
        obtain ⟨R, C, τ, hτ⟩ := exists_col_conj_of_subset_permGraph S hScard σ₀ hSσ₀
        have hrel : subsetPDeriv S (weightedPermPoly n w) =
            w τ • subsetPDeriv (matchSet R C) (weightedPermPoly n w) := by
          rw [subsetPDeriv_weightedPermPoly, subsetPDeriv_weightedPermPoly, Finset.smul_sum]
          refine Finset.sum_bij (fun σ _ => τ⁻¹ * σ)
            (fun _ _ => Finset.mem_univ _)
            (fun σ₁ _ σ₂ _ h => mul_left_cancel h)
            (fun σ' _ => ⟨τ * σ', Finset.mem_univ _, by simp⟩)
            (fun σ _ => ?_)
          have h1 := (hτ σ).1
          by_cases hSσ : S ⊆ permGraph σ
          · have hMσ : matchSet R C ⊆ permGraph (τ⁻¹ * σ) := h1.mp hSσ
            simp only [hSσ, hMσ, ↓reduceIte, (hτ σ).2 hSσ, MvPolynomial.smul_eq_C_mul, ← mul_assoc,
              ← map_mul]
            congr 2
            have hσ_eq : σ = τ * (τ⁻¹ * σ) := by simp
            conv_lhs => rw [hσ_eq, hmul]
          · have hMσ : ¬ matchSet R C ⊆ permGraph (τ⁻¹ * σ) := fun h => hSσ (h1.mpr h)
            simp [hSσ, hMσ]
        rw [hrel]
        exact Submodule.smul_mem _ _ (Submodule.subset_span
          (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(R, C), Finset.mem_univ _, rfl⟩)))
      · have hzero : subsetPDeriv S (weightedPermPoly n w) = 0 := by
          rw [subsetPDeriv_weightedPermPoly]
          refine Finset.sum_eq_zero fun σ _ => ?_
          have hnot : ¬ S ⊆ permGraph σ := fun h => hex ⟨σ, h⟩
          simp [hnot]
        rw [hzero]
        exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
  have : Module.Finite F (↥(Submodule.span F (gens : Set (MvPolynomial (Fin (n * n)) F)))) :=
    Module.Finite.span_of_finite F (Finset.finite_toSet gens)
  have hmono := Submodule.finrank_mono hsub_span
  have hle_card : Module.finrank F
      (Submodule.span F (gens : Set (MvPolynomial (Fin (n * n)) F))) ≤ gens.card := by
    simpa [Set.ncard_coe_finset] using
      finrank_span_le_card (R := F) (s := (gens : Set (MvPolynomial (Fin (n * n)) F)))
  have hgens_card : gens.card ≤ Nat.choose n k ^ 2 := by
    calc gens.card
        ≤ (Finset.univ : Finset (PSet × PSet)).card := Finset.card_image_le
      _ = Fintype.card (PSet × PSet) := Finset.card_univ
      _ = Nat.choose n k ^ 2 := by
          rw [Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin, sq]
  exact hmono.trans (hle_card.trans hgens_card)

/-- **Exact Upper Bound `pdDimEq F k (detPoly F n) ≤ C(n, k)²` over Every Field.** -/
theorem detPoly_pdDimEq_le (F : Type) [Field F] (n k : Nat) :
    pdDimEq F k (detPoly F n) ≤ Nat.choose n k ^ 2 := by
  rw [← weightedPermPoly_sign]
  exact weightedPermPoly_pdDimEq_le_of_mul _
    (fun τ σ => by simp [map_mul]) k

/-- **Exact Upper Bound `pdDimEq F k (permPoly F n) ≤ C(n, k)²` over Every Field.** -/
theorem permPoly_pdDimEq_le (F : Type) [Field F] (n k : Nat) :
    pdDimEq F k (permPoly F n) ≤ Nat.choose n k ^ 2 := by
  rw [← weightedPermPoly_one]
  exact weightedPermPoly_pdDimEq_le_of_mul _ (fun _ _ => by simp) k

/-- **Exact Partial-Derivative Dimension of the Determinant (`detPoly_pdDimEq_eq`):**
For every `[Field F]` of **arbitrary characteristic** and all `n, k : Nat`,
`pdDimEq F k (detPoly F n) = Nat.choose n k ^ 2`. -/
theorem detPoly_pdDimEq_eq (F : Type) [Field F] (n k : Nat) :
    pdDimEq F k (detPoly F n) = Nat.choose n k ^ 2 :=
  le_antisymm (detPoly_pdDimEq_le F n k) (detPoly_pdDimEq_ge F n k)

/-- **Exact Partial-Derivative Dimension of the Permanent (`permPoly_pdDimEq_eq`):**
For every `[Field F]` of **arbitrary characteristic** and all `n, k : Nat`,
`pdDimEq F k (permPoly F n) = Nat.choose n k ^ 2`. -/
theorem permPoly_pdDimEq_eq (F : Type) [Field F] (n k : Nat) :
    pdDimEq F k (permPoly F n) = Nat.choose n k ^ 2 :=
  le_antisymm (permPoly_pdDimEq_le F n k) (permPoly_pdDimEq_ge F n k)

/-- **Exact Cumulative Partial-Derivative Dimension of the Determinant (`detPoly_pdDim_eq`):**
For every `[Field F]` and all `n, k : Nat`,
`pdDim F k (detPoly F n) = ∑ r ∈ Finset.range (k + 1), Nat.choose n r ^ 2`. -/
theorem detPoly_pdDim_eq (F : Type) [Field F] (n k : Nat) :
    pdDim F k (detPoly F n) = ∑ r ∈ Finset.range (k + 1), Nat.choose n r ^ 2 := by
  rw [pdDim_eq_sum_pdDimEq_of_isHomogeneous (detPoly_isHomogeneous F n) k]
  refine Finset.sum_congr rfl fun r _ => detPoly_pdDimEq_eq F n r

/-- **Exact Cumulative Partial-Derivative Dimension of the Permanent (`permPoly_pdDim_eq`):**
For every `[Field F]` and all `n, k : Nat`,
`pdDim F k (permPoly F n) = ∑ r ∈ Finset.range (k + 1), Nat.choose n r ^ 2`. -/
theorem permPoly_pdDim_eq (F : Type) [Field F] (n k : Nat) :
    pdDim F k (permPoly F n) = ∑ r ∈ Finset.range (k + 1), Nat.choose n r ^ 2 := by
  rw [pdDim_eq_sum_pdDimEq_of_isHomogeneous (permPoly_isHomogeneous F n) k]
  refine Finset.sum_congr rfl fun r _ => permPoly_pdDimEq_eq F n r

/-- Exact equality of exact-order partial-derivative dimensions of `detPoly F n` and
`permPoly F n` over every field `F` and every order `k`. -/
theorem detPoly_pdDimEq_eq_permPoly (F : Type) [Field F] (n k : Nat) :
    pdDimEq F k (detPoly F n) = pdDimEq F k (permPoly F n) := by
  rw [detPoly_pdDimEq_eq, permPoly_pdDimEq_eq]

/-- Exact equality of cumulative partial-derivative dimensions of `detPoly F n` and
`permPoly F n` over every field `F` and every order `k`. -/
theorem detPoly_pdDim_eq_permPoly (F : Type) [Field F] (n k : Nat) :
    pdDim F k (detPoly F n) = pdDim F k (permPoly F n) := by
  rw [detPoly_pdDim_eq, permPoly_pdDim_eq]

/-! ## Section 3: Nisan–Wigderson `2^{Ω(n)}` Homogeneous `ΣΠΣ` Lower Bounds -/

/-- **Nisan–Wigderson Homogeneous Depth-3 Lower Bound for the Determinant (All Orders):**
Over **every** field `[Field F]`, every homogeneous `ΣΠΣ` circuit `C : HomogSigmaPiSigma F (n * n) n`
computing `detPoly F n` satisfies `Nat.choose n k ≤ C.size` for every `k ≤ n`. -/
theorem nisan_wigderson_det_homog_depth3_lb (F : Type) [Field F] {n k : Nat} (hk : k ≤ n)
    (C : HomogSigmaPiSigma F (n * n) n) (hC : C.eval = detPoly F n) :
    Nat.choose n k ≤ C.size := by
  have hlb := detPoly_pdDimEq_ge F n k
  have hub := homogSigmaPiSigma_pdDimEq_le F C k
  rw [hC] at hub
  have hcomb : Nat.choose n k * Nat.choose n k ≤ C.size * Nat.choose n k := by
    simpa [sq] using hlb.trans hub
  exact Nat.le_of_mul_le_mul_right hcomb (Nat.choose_pos hk)

/-- **Nisan–Wigderson Degree-Bounded Depth-3 Lower Bound for the Determinant:**
Extends `nisan_wigderson_det_homog_depth3_lb` to any `Depth3SPS F (n * n)` circuit whose product
gates have fan-in at most `n`. -/
theorem nisan_wigderson_det_depth3_degBound_lb (F : Type) [Field F] {n k : Nat} (hk : k ≤ n)
    (C : Depth3SPS F (n * n)) (hdeg : C.HasProdDegreeBound n) (hC : C.toMvPoly = detPoly F n) :
    Nat.choose n k ≤ C.size := by
  have hlb := detPoly_pdDimEq_ge F n k
  have hub := depth3SPS_pdDimEq_le_of_degBound F C hdeg k
  rw [hC] at hub
  have hcomb : Nat.choose n k * Nat.choose n k ≤ C.size * Nat.choose n k := by
    simpa [sq] using hlb.trans hub
  exact Nat.le_of_mul_le_mul_right hcomb (Nat.choose_pos hk)

/-- **Nisan–Wigderson Homogeneous Depth-3 Lower Bound for the Permanent (All Orders):**
Over **every** field `[Field F]`, every homogeneous `ΣΠΣ` circuit `C : HomogSigmaPiSigma F (n * n) n`
computing `permPoly F n` satisfies `Nat.choose n k ≤ C.size` for every `k ≤ n`. -/
theorem nisan_wigderson_perm_homog_depth3_lb (F : Type) [Field F] {n k : Nat} (hk : k ≤ n)
    (C : HomogSigmaPiSigma F (n * n) n) (hC : C.eval = permPoly F n) :
    Nat.choose n k ≤ C.size := by
  have hlb := permPoly_pdDimEq_ge F n k
  have hub := homogSigmaPiSigma_pdDimEq_le F C k
  rw [hC] at hub
  have hcomb : Nat.choose n k * Nat.choose n k ≤ C.size * Nat.choose n k := by
    simpa [sq] using hlb.trans hub
  exact Nat.le_of_mul_le_mul_right hcomb (Nat.choose_pos hk)

/-- **Nisan–Wigderson Degree-Bounded Depth-3 Lower Bound for the Permanent:**
Extends `nisan_wigderson_perm_homog_depth3_lb` to any `Depth3SPS F (n * n)` circuit whose product
gates have fan-in at most `n`. -/
theorem nisan_wigderson_perm_depth3_degBound_lb (F : Type) [Field F] {n k : Nat} (hk : k ≤ n)
    (C : Depth3SPS F (n * n)) (hdeg : C.HasProdDegreeBound n) (hC : C.toMvPoly = permPoly F n) :
    Nat.choose n k ≤ C.size := by
  have hlb := permPoly_pdDimEq_ge F n k
  have hub := depth3SPS_pdDimEq_le_of_degBound F C hdeg k
  rw [hC] at hub
  have hcomb : Nat.choose n k * Nat.choose n k ≤ C.size * Nat.choose n k := by
    simpa [sq] using hlb.trans hub
  exact Nat.le_of_mul_le_mul_right hcomb (Nat.choose_pos hk)

/-- Elementary central binomial lower bound: `2 ^ n ≤ (n + 1) * Nat.choose n (n / 2)`. -/
theorem two_pow_le_mul_central_choose (n : Nat) :
    2 ^ n ≤ (n + 1) * Nat.choose n (n / 2) := by
  have hsum : ∑ r ∈ Finset.range (n + 1), Nat.choose n r = 2 ^ n := Nat.sum_range_choose n
  have hle : ∑ r ∈ Finset.range (n + 1), Nat.choose n r ≤
      ∑ _r ∈ Finset.range (n + 1), Nat.choose n (n / 2) :=
    Finset.sum_le_sum fun r _ => Nat.choose_le_middle r n
  rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
  exact hle

/-- **Exponential `2^{Ω(n)}` Homogeneous `ΣΠΣ` Lower Bound for the Determinant:**
Over **every** field `[Field F]`, every homogeneous `ΣΠΣ` circuit `C : HomogSigmaPiSigma F (n * n) n`
computing `detPoly F n` satisfies both `Nat.choose n (n / 2) ≤ C.size` and
`2 ^ n ≤ (n + 1) * C.size` (hence `Ω(2^n / n)` top fan-in). -/
theorem nisan_wigderson_det_homog_depth3_exp_lb (F : Type) [Field F] (n : Nat)
    (C : HomogSigmaPiSigma F (n * n) n) (hC : C.eval = detPoly F n) :
    Nat.choose n (n / 2) ≤ C.size ∧ 2 ^ n ≤ (n + 1) * C.size := by
  have hmid : Nat.choose n (n / 2) ≤ C.size :=
    nisan_wigderson_det_homog_depth3_lb F (Nat.div_le_self n 2) C hC
  exact ⟨hmid, (two_pow_le_mul_central_choose n).trans (Nat.mul_le_mul_left (n + 1) hmid)⟩

/-- **Exponential `2^{Ω(n)}` Homogeneous `ΣΠΣ` Lower Bound for the Permanent:**
Over **every** field `[Field F]`, every homogeneous `ΣΠΣ` circuit `C : HomogSigmaPiSigma F (n * n) n`
computing `permPoly F n` satisfies both `Nat.choose n (n / 2) ≤ C.size` and
`2 ^ n ≤ (n + 1) * C.size` (hence `Ω(2^n / n)` top fan-in). -/
theorem nisan_wigderson_perm_homog_depth3_exp_lb (F : Type) [Field F] (n : Nat)
    (C : HomogSigmaPiSigma F (n * n) n) (hC : C.eval = permPoly F n) :
    Nat.choose n (n / 2) ≤ C.size ∧ 2 ^ n ≤ (n + 1) * C.size := by
  have hmid : Nat.choose n (n / 2) ≤ C.size :=
    nisan_wigderson_perm_homog_depth3_lb F (Nat.div_le_self n 2) C hC
  exact ⟨hmid, (two_pow_le_mul_central_choose n).trans (Nat.mul_le_mul_left (n + 1) hmid)⟩

/-- Elementary exponential-beats-polynomial helper: for every `q : Nat`, `(n + 1) ^ q < 2 ^ n`
for all sufficiently large `n`. -/
private theorem poly_lt_two_pow (q : Nat) : ∃ N₀ : Nat, ∀ n ≥ N₀, (n + 1) ^ q < 2 ^ n := by
  induction q with
  | zero =>
      exact ⟨1, fun n hn => by
        have h : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
        simp only [Nat.pow_zero, Nat.pow_one] at h ⊢
        omega⟩
  | succ q _ =>
      have hsq : ∀ t : Nat, 5 ≤ t → t * t < 2 ^ t := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => decide
        | succ t ht ih =>
            rw [Nat.pow_succ]
            nlinarith
      refine ⟨(q + 1) * (q + 7) + (q + 1), fun n hn => ?_⟩
      set b : Nat := q + 1
      set t : Nat := n / b
      have hbn : (b + 6) * b ≤ n := by dsimp only [b] at hn ⊢; nlinarith
      have ht_ge : b + 6 ≤ t :=
        (Nat.le_div_iff_mul_le (by omega)).mpr hbn
      have hn_lt : n < b * (t + 1) := by
        have hdiv := Nat.lt_div_mul_add (a := n) (b := b) (by omega)
        change n < t * b + b at hdiv
        nlinarith
      have h1 : n + 1 < 2 ^ t := by
        have hlin : n + 1 < t * t := by nlinarith
        exact hlin.trans (hsq t (by omega))
      calc (n + 1) ^ (q + 1)
          < (2 ^ t) ^ b := Nat.pow_lt_pow_left h1 (by omega)
        _ = 2 ^ (t * b) := (Nat.pow_mul 2 t b).symm
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self n b)

/-- **Asymptotic Super-Polynomial Homogeneous Depth-3 Lower Bound for `Det` and `Perm`:**
Over **every** field `[Field F]`, for any polynomial size bound `c * (n * n + 1) ^ p`, there
exists `n₀` such that for all `n ≥ n₀`, every homogeneous `ΣΠΣ` circuit computing `detPoly F n`
or `permPoly F n` has top fan-in strictly exceeding `c * (n * n + 1) ^ p`. -/
theorem nisan_wigderson_det_perm_superpoly_homog_depth3_lb (F : Type) [Field F] (c p : Nat) :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      (∀ C : HomogSigmaPiSigma F (n * n) n, C.eval = detPoly F n →
        c * (n * n + 1) ^ p < C.size) ∧
      (∀ C : HomogSigmaPiSigma F (n * n) n, C.eval = permPoly F n →
        c * (n * n + 1) ^ p < C.size) := by
  obtain ⟨N₀, hN₀⟩ := poly_lt_two_pow (2 * p + 2)
  refine ⟨max N₀ c, fun n hn => ?_⟩
  have hstep : c * (n * n + 1) ^ p * (n + 1) < 2 ^ n := by
    have h1 : (n + 1) ^ (2 * p + 2) < 2 ^ n := hN₀ n (le_trans (le_max_left _ _) hn)
    have hc_le : c ≤ n + 1 := (le_trans (le_max_right _ _) hn).trans (Nat.le_succ n)
    have hquad : n * n + 1 ≤ (n + 1) ^ 2 := by nlinarith
    have hpow : c * (n * n + 1) ^ p * (n + 1) ≤ (n + 1) ^ (2 * p + 2) := by
      calc c * (n * n + 1) ^ p * (n + 1)
          ≤ (n + 1) * ((n + 1) ^ 2) ^ p * (n + 1) :=
            Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul hc_le (Nat.pow_le_pow_left hquad p))
        _ = (n + 1) * (n + 1) ^ (2 * p) * (n + 1) := by rw [← Nat.pow_mul]
        _ = (n + 1) ^ (2 * p + 2) := by ring
    exact hpow.trans_lt h1
  exact ⟨fun C hC => by
      have hlb := (nisan_wigderson_det_homog_depth3_exp_lb F n C hC).2
      have : c * (n * n + 1) ^ p * (n + 1) < C.size * (n + 1) := by
        calc c * (n * n + 1) ^ p * (n + 1) < 2 ^ n := hstep
          _ ≤ (n + 1) * C.size := hlb
          _ = C.size * (n + 1) := Nat.mul_comm _ _
      exact Nat.lt_of_mul_lt_mul_right this,
    fun C hC => by
      have hlb := (nisan_wigderson_perm_homog_depth3_exp_lb F n C hC).2
      have : c * (n * n + 1) ^ p * (n + 1) < C.size * (n + 1) := by
        calc c * (n * n + 1) ^ p * (n + 1) < 2 ^ n := hstep
          _ ≤ (n + 1) * C.size := hlb
          _ = C.size * (n + 1) := Nat.mul_comm _ _
      exact Nat.lt_of_mul_lt_mul_right this⟩

/-! ## Section 4: The Plain Partial-Derivative Barrier (`Det` vs. `Perm`) -/

/-- **Plain Partial-Derivative Barrier (`plain_pdDim_cannot_separate_det_perm`):**
Over **every** field `[Field F]`:
1. `detFamily F ∈ VP` (`detFamily_inVP F`) and `permanentFamily F ∈ VNP` (`permanent_in_vnp F`).
2. Yet at **every** matrix size `n` and **every** differentiation order `k`, `detPoly F n` and
   `permPoly F n` have the **exact same** partial-derivative dimensions:
   `pdDimEq F k (detPoly F n) = pdDimEq F k (permPoly F n) = Nat.choose n k ^ 2` and
   `pdDim F k (detPoly F n) = pdDim F k (permPoly F n) = ∑ r < k + 1, Nat.choose n r ^ 2`.
3. Consequently, **every** property or separation criterion `Φ : (Nat → Nat) → (Nat → Nat) → Prop`
   that inspects a polynomial solely through its exact-order and cumulative partial-derivative
   dimension profiles `(pdDimEq F · f, pdDim F · f)` assigns the exact same truth value to
   `detFamily F` and `permanentFamily F` at every `n`.

This formally captures why the plain Nisan–Wigderson partial-derivative measure yields strong
exponential lower bounds against homogeneous depth-3 circuits (and hence is blind to the
`VP` vs. `VNP` distinction between `Det` and `Perm`), motivating shifted partial derivatives
(Kayal 2012; GKKS 2013) and projected / multilinear variants (Raz 2004/2009). -/
theorem plain_pdDim_cannot_separate_det_perm (F : Type) [Field F] :
    PNP.IdealProofSystem.InVP F (detFamily F) ∧
    PNP.IdealProofSystem.InVNP F (PNP.IdealProofSystem.permanentFamily F) ∧
    (∀ n k : Nat,
      pdDimEq F k ((detFamily F).evalHom MvPolynomial.C n MvPolynomial.X) =
        Nat.choose n k ^ 2 ∧
      pdDimEq F k ((PNP.IdealProofSystem.permanentFamily F).evalHom MvPolynomial.C n MvPolynomial.X) =
        Nat.choose n k ^ 2 ∧
      pdDim F k ((detFamily F).evalHom MvPolynomial.C n MvPolynomial.X) =
        ∑ r ∈ Finset.range (k + 1), Nat.choose n r ^ 2 ∧
      pdDim F k ((PNP.IdealProofSystem.permanentFamily F).evalHom MvPolynomial.C n MvPolynomial.X) =
        ∑ r ∈ Finset.range (k + 1), Nat.choose n r ^ 2) ∧
    (∀ (Φ : (Nat → Nat) → (Nat → Nat) → Prop) (n : Nat),
      Φ (fun k => pdDimEq F k ((detFamily F).evalHom MvPolynomial.C n MvPolynomial.X))
        (fun k => pdDim F k ((detFamily F).evalHom MvPolynomial.C n MvPolynomial.X)) ↔
      Φ (fun k => pdDimEq F k ((PNP.IdealProofSystem.permanentFamily F).evalHom
            MvPolynomial.C n MvPolynomial.X))
        (fun k => pdDim F k ((PNP.IdealProofSystem.permanentFamily F).evalHom
            MvPolynomial.C n MvPolynomial.X))) := by
  refine ⟨detFamily_inVP F, PNP.IdealProofSystem.permanent_in_vnp F, ?_, ?_⟩
  · intro n k
    rw [detFamily_toMvPoly, permanentFamily_toMvPoly_eq_permPoly]
    exact ⟨detPoly_pdDimEq_eq F n k, permPoly_pdDimEq_eq F n k,
      detPoly_pdDim_eq F n k, permPoly_pdDim_eq F n k⟩
  · intro Φ n
    have h1 : (fun k => pdDimEq F k ((detFamily F).evalHom MvPolynomial.C n MvPolynomial.X)) =
        (fun k => pdDimEq F k ((PNP.IdealProofSystem.permanentFamily F).evalHom
          MvPolynomial.C n MvPolynomial.X)) := by
      funext k
      rw [detFamily_toMvPoly, permanentFamily_toMvPoly_eq_permPoly]
      exact detPoly_pdDimEq_eq_permPoly F n k
    have h2 : (fun k => pdDim F k ((detFamily F).evalHom MvPolynomial.C n MvPolynomial.X)) =
        (fun k => pdDim F k ((PNP.IdealProofSystem.permanentFamily F).evalHom
          MvPolynomial.C n MvPolynomial.X)) := by
      funext k
      rw [detFamily_toMvPoly, permanentFamily_toMvPoly_eq_permPoly]
      exact detPoly_pdDim_eq_permPoly F n k
    rw [h1, h2]

end PNP.NisanWigdersonDetPermDepth3LB
