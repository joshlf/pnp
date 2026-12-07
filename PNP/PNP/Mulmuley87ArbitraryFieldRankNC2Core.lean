/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BerkowitzNC2DeterminantCore
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Mulmuley's Arbitrary-Field Rank Formula and `Rank_F` from Berkowitz Circuits

Over an ordered field such as `ℚ`, `rank(Aᵀ A) = rank A`, so rank reduces to the characteristic
polynomial of a symmetric matrix. Over fields of positive characteristic this shortcut fails:
isotropic vectors (`v ≠ 0` with `vᵀ v = 0`) make `rank(Aᵀ A) < rank A`. Mulmuley (1987) repaired
this for **every** field by weighting the symmetric block matrix `B = [[0, A], [Aᵀ, 0]]` with a
diagonal of distinct powers of a fresh indeterminate `t`.

## Main results

* `mulmuley_rank_formula`: for every field `K`, every `A : Matrix m n K`, and every injective
  weighting `w` of the `m + n` block indices,
  `2 · rank A + ord_y det(y I - diag(t^w) · B) = m + n`.
* `mulmuley_symmetric_trailing`: the symmetric form, `ord_y χ(diag(t^w) B) = |ι| - rank B` for
  every symmetric `B`.
* `minorWeightPoly_rank_ne_zero`: the key no-cancellation lemma. The coefficient of
  `y^{|ι| - rank B}` is `± ∑_{|S| = rank B} det(B_S) t^{w(S)}`; for symmetric `B` the index sets
  with `det(B_S) ≠ 0` are exactly the bases of the row matroid (`minor_ne_zero_of_spanning`,
  `exists_exchange`), and with injective weights the minimum-weight basis is unique
  (`minorBasis_min_unique`, a Rado–Edmonds greedy argument), so the lowest `t`-power survives in
  every characteristic.
* `isotropic_gram_failure_healed_f2`, `isotropic_gram_failure_healed_f5`: kernel-checked witnesses
  `[1; 1]` over `𝔽₂` and `[1; 2]` over `𝔽₅` with `rank(Aᵀ A) = 0 < 1 = rank A`, on which Mulmuley's
  polynomial still recovers `2 · rank A`; `gram_shortcut_ordered_field` records that the shortcut
  is sound over ordered fields.
* `mulmuley_rank_via_berkowitz_circuit`: every coefficient of Mulmuley's characteristic polynomial
  (weights `1, t, …, t^{m+n-1}`) is the output of the single division-free integer circuit
  `berkowitzCharPolyCirc ℤ (m + n) k` from `PNP.BerkowitzNC2DeterminantCore`, of size
  `≤ 17 (N + 2)^5` and depth `≤ 9 (log₂ (N + 2) + 1)^2`, evaluated over `K[t]`;
  `le_rank_iff_mulmuleyFinMat_coeff` turns rank thresholds into zero-tests of those outputs.

## Scope

The formula and the circuit identities are proved in full generality. The final step of the
classical `Rank_F ∈ NC²` statement, namely performing the zero-tests of the `t`-polynomials (of
degree at most `(m + n)²`) inside `NC²`, is standard but is not formalized as a Boolean circuit
here; the theorems state exactly which algebraic outputs the rank depends on.

## References

* K. Mulmuley, *A fast parallel algorithm to compute the rank of a matrix over an arbitrary
  field*, Combinatorica 7 (1987), `doi:10.1007/BF02579205`.
* A. L. Chistov, *Fast parallel calculation of the rank of matrices over a field of arbitrary
  characteristic*, FCT 1985, `doi:10.1007/BFb0028792`.
* S. J. Berkowitz, *On computing the determinant in small parallel time using a small number of
  processors*, Inf. Process. Lett. 18 (1984), `doi:10.1016/0020-0190(84)90018-8`.
* Prior Lean 4 work credited: https://github.com/cslib-community/cslib-frontier
  (`MinIsolation/Generator.lean`, `Complexity/Classes/{SPP,WPP}.lean`,
  `PolyTime/LinearAlgebra/{RationalElimination,Bareiss}.lean`).
-/

set_option autoImplicit false

namespace PNP.Mulmuley87ArbitraryFieldRankNC2

open Matrix Polynomial Module

section CommRingCore

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The principal minor of `B` indexed by the finite set `S`. -/
def principalMinor (B : Matrix ι ι R) (S : Finset ι) : R :=
  (B.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).det

/-- The additive weight `∑_{i ∈ S} w i` of a finite set. -/
def setWeight (w : ι → ℕ) (S : Finset ι) : ℕ := ∑ i ∈ S, w i

/-- `∑_{|S| = k} det(B_S) · t^{w(S)}`: the `k`-th weighted principal-minor polynomial. -/
noncomputable def minorWeightPoly (B : Matrix ι ι R) (w : ι → ℕ) (k : ℕ) : R[X] :=
  ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, C (principalMinor B S) * X ^ setWeight w S

/-- Mulmuley's matrix `diag(t^{w i}) · B` over `R[t]`. -/
noncomputable def mulmuleyMat (B : Matrix ι ι R) (w : ι → ℕ) : Matrix ι ι R[X] :=
  diagonal (fun i => (X : R[X]) ^ w i) * B.map C

/-- Principal minors of `diag(t^{w}) · B` factor as `det(B_S) · t^{w(S)}`. -/
theorem mulmuleyMat_minor (B : Matrix ι ι R) (w : ι → ℕ) (S : Finset ι) :
    ((mulmuleyMat B w).submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).det =
      C (principalMinor B S) * X ^ setWeight w S := by
  have h : (mulmuleyMat B w).submatrix (Subtype.val : S → ι) (Subtype.val : S → ι) =
      diagonal (fun s : S => (X : R[X]) ^ w s) *
        (B.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).map C := by
    ext i j
    simp [mulmuleyMat, diagonal_mul]
  rw [h, det_mul, det_diagonal, principalMinor, setWeight, mul_comm]
  congr 1
  · rw [RingHom.map_det]; rfl
  · rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_coe_sort S w

/-- Characteristic-polynomial coefficients of Mulmuley's matrix are the signed weighted
principal-minor polynomials. -/
theorem mulmuleyMat_charpoly_coeff (B : Matrix ι ι R) (w : ι → ℕ) (k : ℕ)
    (hk : k ≤ Fintype.card ι) :
    (mulmuleyMat B w).charpoly.coeff (Fintype.card ι - k) = (-1) ^ k * minorWeightPoly B w k := by
  rw [charpoly_coeff_eq_sum_minors _ k hk, minorWeightPoly]
  congr 1
  exact Finset.sum_congr rfl fun S _ => mulmuleyMat_minor B w S

end CommRingCore

section BlockCore

variable {R : Type*} [CommRing R] {m n : Type*}

/-- Mulmuley's symmetric block matrix `[[0, A], [Aᵀ, 0]]`. -/
def mulmuleyBlock (A : Matrix m n R) : Matrix (m ⊕ n) (m ⊕ n) R :=
  fromBlocks 0 A Aᵀ 0

/-- The block matrix `[[0, A], [Aᵀ, 0]]` is symmetric. -/
theorem mulmuleyBlock_transpose (A : Matrix m n R) : (mulmuleyBlock A)ᵀ = mulmuleyBlock A := by
  simp [mulmuleyBlock, fromBlocks_transpose]

end BlockCore

section RowMatroid

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The rows of `B` indexed by `S` are linearly independent. -/
def RowIndep (B : Matrix ι ι K) (S : Finset ι) : Prop :=
  LinearIndepOn K (B.row) (S : Set ι)

/-- The rows of `B` indexed by `S` span the whole row space of `B`. -/
def RowSpanning (B : Matrix ι ι K) (S : Finset ι) : Prop :=
  Submodule.span K (B.row '' (S : Set ι)) = Submodule.span K (Set.range (B.row))

omit [Fintype ι] [DecidableEq ι] in
/-- Rank never increases when passing to an arbitrary submatrix. -/
theorem rank_submatrix_le_general {m n m₀ n₀ : Type*} [Fintype m] [Fintype n] [Fintype n₀]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n K) (f : m₀ → m) (g : n₀ → n) :
    (A.submatrix f g).rank ≤ A.rank := by
  have h : A.submatrix f g =
      (1 : Matrix m m K).submatrix f id * A * (1 : Matrix n n K).submatrix id g := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [h]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- A nonzero principal minor certifies a lower bound on the rank. -/
theorem card_le_rank_of_minor_ne_zero (B : Matrix ι ι K) (S : Finset ι)
    (h : principalMinor B S ≠ 0) : S.card ≤ B.rank := by
  have hr := rank_of_det_ne_zero h
  rw [Fintype.card_coe] at hr
  rw [← hr]
  exact rank_submatrix_le_general B _ _

omit [Fintype ι] in
/-- A nonzero principal minor forces the corresponding rows to be linearly independent. -/
theorem rowIndep_of_minor_ne_zero (B : Matrix ι ι K) (S : Finset ι)
    (h : principalMinor B S ≠ 0) : RowIndep B S := by
  unfold RowIndep LinearIndepOn
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  apply h
  rw [principalMinor, ← Matrix.exists_vecMul_eq_zero_iff]
  refine ⟨fun s => g s, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hne
    intro h0
    exact hi (congrFun h0 i)
  · funext j
    have := congrFun hg (j : ι)
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using this

omit [DecidableEq ι] in
/-- An independent family of `rank B` rows spans the full row space. -/
theorem rowSpanning_of_indep_card (B : Matrix ι ι K) (S : Finset ι) (hI : RowIndep B S)
    (hc : S.card = B.rank) : RowSpanning B S := by
  unfold RowSpanning
  apply Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (Set.image_subset_range _ _))
  have h1 := linearIndependent_iff_card_eq_finrank_span.mp hI
  rw [Set.finrank, ← Set.image_eq_range] at h1
  rw [← h1, ← rank_eq_finrank_span_row, ← hc]
  simp

omit [Fintype ι] in
/-- **Symmetric principal-minor lemma.** For a symmetric matrix over an arbitrary field, a set of
rows that is independent and spans the row space indexes a nonsingular principal submatrix. -/
theorem minor_ne_zero_of_spanning (B : Matrix ι ι K) (hB : Bᵀ = B) (S : Finset ι)
    (hI : RowIndep B S) (hS : RowSpanning B S) : principalMinor B S ≠ 0 := by
  intro hdet
  rw [principalMinor, ← Matrix.exists_vecMul_eq_zero_iff] at hdet
  obtain ⟨v, hv0, hv⟩ := hdet
  have hsymm : ∀ i j, B i j = B j i := fun i j => by
    have := congrFun (congrFun hB j) i
    simpa using this
  have hzero : ∑ s : S, v s • B.row s = 0 := by
    funext j
    have hj : B.row j ∈ Submodule.span K (B.row '' (S : Set ι)) := by
      rw [hS]; exact Submodule.subset_span (Set.mem_range_self j)
    rw [Set.image_eq_range] at hj
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hj
    have hrow : ∀ s : S, B j s = ∑ s' : S, c s' * B s' s := fun s => by
      have := congrFun hc (s : ι)
      simpa [Finset.sum_apply] using this.symm
    have hvs : ∀ s' : S, ∑ s : S, v s * B s' s = 0 := fun s' => by
      have := congrFun hv s'
      simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, Pi.zero_apply] at this
      rw [← this]
      exact Finset.sum_congr rfl fun s _ => by rw [hsymm]
    calc (∑ s : S, v s • B.row s) j = ∑ s : S, v s * B j s := by
          simp [Finset.sum_apply, hsymm]
      _ = ∑ s : S, v s * ∑ s' : S, c s' * B s' s := by
          exact Finset.sum_congr rfl fun s _ => by rw [hrow]
      _ = ∑ s' : S, c s' * ∑ s : S, v s * B s' s := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := Finset.sum_eq_zero fun s' _ => by rw [hvs s', mul_zero]
  apply hv0
  have hI' : LinearIndependent K (fun s : S => B.row s) := hI
  rw [Fintype.linearIndependent_iff] at hI'
  funext s
  exact hI' v hzero s

/-- Every matrix has an independent set of exactly `rank B` rows. -/
theorem exists_rowIndep_card_eq_rank (B : Matrix ι ι K) :
    ∃ S : Finset ι, RowIndep B S ∧ S.card = B.rank := by
  classical
  let 𝓘 := (Finset.univ : Finset (Finset ι)).filter (fun S => RowIndep B S)
  have hne : 𝓘.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    simp only [RowIndep, Finset.coe_empty]; exact linearIndepOn_empty K _⟩⟩
  obtain ⟨S, hS𝓘, hmax⟩ := 𝓘.exists_max_image Finset.card hne
  have hSI : RowIndep B S := (Finset.mem_filter.mp hS𝓘).2
  have hspan : RowSpanning B S := by
    unfold RowSpanning
    apply le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_contra hj
    have hjS : j ∉ S := fun hjS => hj (Submodule.subset_span ⟨j, hjS, rfl⟩)
    have hins : RowIndep B (insert j S) := by
      unfold RowIndep
      rw [Finset.coe_insert]
      exact hSI.insert hj
    have := hmax (insert j S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hins⟩)
    rw [Finset.card_insert_of_notMem hjS] at this
    omega
  refine ⟨S, hSI, ?_⟩
  have h1 := linearIndependent_iff_card_eq_finrank_span.mp hSI
  rw [Set.finrank, ← Set.image_eq_range] at h1
  unfold RowSpanning at hspan
  rw [hspan, ← rank_eq_finrank_span_row] at h1
  simpa using h1

omit [Fintype ι] in
/-- **Basis exchange for row independence.** If `T` is an independent spanning set of rows and
`x ∈ S \ T` for an independent `S`, then some `y ∈ T \ S` can be traded for `x`. -/
theorem exists_exchange (B : Matrix ι ι K) (S T : Finset ι) (hS : RowIndep B S)
    (hT : RowIndep B T) (hTs : RowSpanning B T) (x : ι) (hxS : x ∈ S) (hxT : x ∉ T) :
    ∃ y ∈ T, y ∉ S ∧ RowIndep B (insert x (T.erase y)) := by
  classical
  have hx : B.row x ∈ Submodule.span K (B.row '' (T : Set ι)) := by
    rw [hTs]; exact Submodule.subset_span (Set.mem_range_self x)
  obtain ⟨l, hlT, hl⟩ := Finsupp.mem_span_image_iff_linearCombination K |>.mp hx
  by_cases hex : ∃ y ∈ T, y ∉ S ∧ l y ≠ 0
  · obtain ⟨y, hyT, hyS, hly⟩ := hex
    refine ⟨y, hyT, hyS, ?_⟩
    have hnot : B.row x ∉ Submodule.span K (B.row '' ((T.erase y : Finset ι) : Set ι)) := by
      intro hmem
      obtain ⟨l', hl'T, hl'⟩ := Finsupp.mem_span_image_iff_linearCombination K |>.mp hmem
      have hsub : l - l' ∈ Finsupp.supported K K (T : Set ι) := by
        refine Submodule.sub_mem _ hlT (Finsupp.supported_mono ?_ hl'T)
        exact Finset.coe_subset.mpr (Finset.erase_subset _ _)
      have hzero : Finsupp.linearCombination K (B.row) (l - l') = 0 := by
        rw [map_sub, hl, hl', sub_self]
      have := (linearIndepOn_iff.mp hT) _ hsub hzero
      have hy' : l' y = 0 := by
        by_contra hne
        have := hl'T (Finsupp.mem_support_iff.mpr hne)
        simp at this
      have := congrArg (fun f => f y) this
      simp [hy'] at this
      exact hly this
    unfold RowIndep
    rw [Finset.coe_insert]
    exact (hT.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))).insert hnot
  · push Not at hex
    exfalso
    have hsupp : l ∈ Finsupp.supported K K ((S.erase x : Finset ι) : Set ι) := by
      intro z hz
      have hzT : z ∈ T := hlT hz
      have hzS : z ∈ S := by
        by_contra hzS
        exact (Finsupp.mem_support_iff.mp hz) (hex z hzT hzS)
      have hzx : z ≠ x := fun h => hxT (h ▸ hzT)
      simp [hzS, hzx]
    have hmem : B.row x ∈ Submodule.span K (B.row '' ((S.erase x : Finset ι) : Set ι)) :=
      Finsupp.mem_span_image_iff_linearCombination K |>.mpr ⟨l, hsupp, hl⟩
    have hS' : LinearIndepOn K (B.row) (insert x ((S.erase x : Finset ι) : Set ι)) := by
      rw [← Finset.coe_insert, Finset.insert_erase hxS]; exact hS
    rw [linearIndepOn_insert (by simp)] at hS'
    exact hS'.2 hmem

/-! ## Minimum-weight basis uniqueness (Rado–Edmonds greedy uniqueness) -/

/-- `S` is a *minor basis* of `B`: it has `rank B` elements and a nonzero principal minor. -/
def IsMinorBasis (B : Matrix ι ι K) (S : Finset ι) : Prop :=
  S.card = B.rank ∧ principalMinor B S ≠ 0

/-- For symmetric `B`, minor bases are exactly the independent row sets of size `rank B`. -/
theorem isMinorBasis_iff (B : Matrix ι ι K) (hB : Bᵀ = B) (S : Finset ι) :
    IsMinorBasis B S ↔ RowIndep B S ∧ S.card = B.rank :=
  ⟨fun h => ⟨rowIndep_of_minor_ne_zero B S h.2, h.1⟩,
   fun h => ⟨h.2, minor_ne_zero_of_spanning B hB S h.1 (rowSpanning_of_indep_card B S h.1 h.2)⟩⟩

/-- One exchange step strictly lowers the weight of a non-minimal minor basis. -/
theorem exists_lighter_minorBasis (B : Matrix ι ι K) (hB : Bᵀ = B) (w : ι → ℕ)
    (hw : Function.Injective w) (S T : Finset ι) (hS : IsMinorBasis B S) (hT : IsMinorBasis B T)
    (x : ι) (hxS : x ∈ S) (hxT : x ∉ T) (hmin : ∀ z ∈ T, z ∉ S → w x ≤ w z) :
    ∃ T' : Finset ι, IsMinorBasis B T' ∧ setWeight w T' < setWeight w T := by
  rw [isMinorBasis_iff B hB] at hS hT
  obtain ⟨y, hyT, hyS, hind⟩ := exists_exchange B S T hS.1 hT.1
    (rowSpanning_of_indep_card B T hT.1 hT.2) x hxS hxT
  have hxy : x ≠ y := fun h => hyS (h ▸ hxS)
  have hlt : w x < w y := lt_of_le_of_ne (hmin y hyT hyS) (fun h => hxy (hw h))
  have hx' : x ∉ T.erase y := fun h => hxT (Finset.mem_of_mem_erase h)
  refine ⟨insert x (T.erase y), (isMinorBasis_iff B hB _).mpr ⟨hind, ?_⟩, ?_⟩
  · rw [Finset.card_insert_of_notMem hx', Finset.card_erase_of_mem hyT, ← hT.2]
    have := Finset.card_pos.mpr ⟨y, hyT⟩
    omega
  · unfold setWeight
    rw [Finset.sum_insert hx']
    have := Finset.add_sum_erase T w hyT
    omega

/-- **Unique minimum-weight minor basis.** For symmetric `B` over any field and injective
weights, two minimum-weight minor bases coincide. -/
theorem minorBasis_min_unique (B : Matrix ι ι K) (hB : Bᵀ = B) (w : ι → ℕ)
    (hw : Function.Injective w) (S T : Finset ι) (hS : IsMinorBasis B S) (hT : IsMinorBasis B T)
    (hSmin : ∀ U, IsMinorBasis B U → setWeight w S ≤ setWeight w U)
    (hTmin : ∀ U, IsMinorBasis B U → setWeight w T ≤ setWeight w U) : S = T := by
  classical
  by_contra hne
  have hD : (S \ T ∪ T \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [Finset.union_eq_empty, Finset.sdiff_eq_empty_iff_subset,
      Finset.sdiff_eq_empty_iff_subset] at h
    exact hne (Finset.Subset.antisymm h.1 h.2)
  obtain ⟨x, hxD, hxmin⟩ := (S \ T ∪ T \ S).exists_min_image w hD
  rcases Finset.mem_union.mp hxD with hx | hx
  · rw [Finset.mem_sdiff] at hx
    obtain ⟨T', hT', hlt⟩ := exists_lighter_minorBasis B hB w hw S T hS hT x hx.1 hx.2
      (fun z hzT hzS => hxmin z (by simp [hzT, hzS]))
    exact absurd (hTmin T' hT') (not_le.mpr hlt)
  · rw [Finset.mem_sdiff] at hx
    obtain ⟨S', hS', hlt⟩ := exists_lighter_minorBasis B hB w hw T S hT hS x hx.1 hx.2
      (fun z hzS hzT => hxmin z (by simp [hzT, hzS]))
    exact absurd (hSmin S' hS') (not_le.mpr hlt)

/-! ## The weighted principal-minor polynomial -/

/-- Above the rank, every weighted principal-minor polynomial vanishes. -/
theorem minorWeightPoly_eq_zero_of_rank_lt (B : Matrix ι ι K) (w : ι → ℕ) (k : ℕ)
    (hk : B.rank < k) : minorWeightPoly B w k = 0 :=
  Finset.sum_eq_zero fun S hS => by
    have hc := (Finset.mem_powersetCard.mp hS).2
    have h0 : principalMinor B S = 0 := by
      by_contra h
      have := card_le_rank_of_minor_ne_zero B S h
      omega
    simp [h0]

/-- **No cancellation in any characteristic.** For symmetric `B` and injective weights, the
rank-level weighted principal-minor polynomial is nonzero: its lowest-weight coefficient is the
single nonzero minor of the unique minimum-weight minor basis. -/
theorem minorWeightPoly_rank_ne_zero (B : Matrix ι ι K) (hB : Bᵀ = B) (w : ι → ℕ)
    (hw : Function.Injective w) : minorWeightPoly B w B.rank ≠ 0 := by
  classical
  obtain ⟨S0, hI, hc⟩ := exists_rowIndep_card_eq_rank B
  have hS0 : IsMinorBasis B S0 := (isMinorBasis_iff B hB S0).mpr ⟨hI, hc⟩
  let 𝓑 := ((Finset.univ : Finset ι).powersetCard B.rank).filter
    (fun S => principalMinor B S ≠ 0)
  have hmem : ∀ S, S ∈ 𝓑 ↔ IsMinorBasis B S := fun S => by
    simp [𝓑, IsMinorBasis, Finset.mem_powersetCard]
  obtain ⟨Sm, hSm, hmin⟩ := 𝓑.exists_min_image (setWeight w) ⟨S0, (hmem S0).mpr hS0⟩
  have hSmB := (hmem Sm).mp hSm
  have hglob : ∀ U, IsMinorBasis B U → setWeight w Sm ≤ setWeight w U :=
    fun U hU => hmin U ((hmem U).mpr hU)
  intro h0
  have hcoeff := congrArg (fun p => Polynomial.coeff p (setWeight w Sm)) h0
  simp only [minorWeightPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single Sm] at hcoeff
  · simp only [ite_true] at hcoeff
    exact hSmB.2 hcoeff
  · intro U hU hUne
    by_cases hUm : principalMinor B U = 0
    · simp [hUm]
    · have hUB : IsMinorBasis B U := ⟨(Finset.mem_powersetCard.mp hU).2, hUm⟩
      have hne : setWeight w Sm ≠ setWeight w U := by
        intro heq
        exact hUne (minorBasis_min_unique B hB w hw Sm U hSmB hUB hglob
          (fun V hV => heq ▸ hglob V hV)).symm
      simp [hne]
  · intro h
    exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSmB.1⟩) h

/-! ## Mulmuley's matrix `X(t) · B` and the exact rank formula -/

/-- **Mulmuley's exact rank formula, symmetric form.** For every symmetric `B` over an arbitrary
field and injective weights `w`, `ord_y det(y I - diag(t^w) B) = |ι| - rank B`. -/
theorem mulmuley_symmetric_trailing (B : Matrix ι ι K) (hB : Bᵀ = B) (w : ι → ℕ)
    (hw : Function.Injective w) :
    (mulmuleyMat B w).charpoly.natTrailingDegree = Fintype.card ι - B.rank := by
  have hr : B.rank ≤ Fintype.card ι := rank_le_card_width B
  apply le_antisymm
  · apply natTrailingDegree_le_of_ne_zero
    rw [mulmuleyMat_charpoly_coeff B w _ hr]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (by simpa using minorWeightPoly_rank_ne_zero B hB w hw)
  · apply le_natTrailingDegree (Matrix.charpoly_monic _).ne_zero
    intro m hm
    have hk : Fintype.card ι - m ≤ Fintype.card ι := Nat.sub_le _ _
    have h := mulmuleyMat_charpoly_coeff B w (Fintype.card ι - m) hk
    rw [Nat.sub_sub_self (by omega)] at h
    rw [h, minorWeightPoly_eq_zero_of_rank_lt B w _ (by omega), mul_zero]

end RowMatroid

section Block

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]

omit [DecidableEq m] [DecidableEq n] in
/-- **`rank [[0, A], [Aᵀ, 0]] = 2 · rank A` over every field.** -/
theorem rank_mulmuleyBlock (A : Matrix m n K) : (mulmuleyBlock A).rank = 2 * A.rank := by
  classical
  let e := LinearEquiv.sumArrowLequivProdArrow m n K K
  have hmap : (LinearMap.range (mulmuleyBlock A).mulVecLin).map
      (e : (m ⊕ n → K) →ₗ[K] (m → K) × (n → K)) =
      (LinearMap.range A.mulVecLin).prod (LinearMap.range Aᵀ.mulVecLin) := by
    ext ⟨y, z⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_prod,
      Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, hx⟩
      have h1 := congrArg Prod.fst hx
      have h2 := congrArg Prod.snd hx
      refine ⟨⟨x ∘ Sum.inr, ?_⟩, ⟨x ∘ Sum.inl, ?_⟩⟩
      · change _ = (y, z).1
        rw [← h1]; funext i
        simp [e, mulmuleyBlock, fromBlocks_mulVec]
      · change _ = (y, z).2
        rw [← h2]; funext i
        simp [e, mulmuleyBlock, fromBlocks_mulVec]
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      refine ⟨_, ⟨Sum.elim b a, rfl⟩, ?_⟩
      rw [← ha, ← hb]
      ext i <;> simp [e, mulmuleyBlock, fromBlocks_mulVec]
  have hr : (mulmuleyBlock A).rank =
      finrank K ((LinearMap.range A.mulVecLin).prod (LinearMap.range Aᵀ.mulVecLin)) := by
    rw [← hmap, LinearEquiv.finrank_map_eq]
    rfl
  rw [hr, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]
  change A.rank + Aᵀ.rank = 2 * A.rank
  rw [rank_transpose]
  ring

/-- **Mulmuley's exact rank formula over an arbitrary field.** For every matrix `A` over every
field `K` (of any characteristic) and every injective weighting `w` of the `m + n` block
indices, `2 · rank A + ord_y det(y I - diag(t^w) · [[0, A], [Aᵀ, 0]]) = m + n`. -/
theorem mulmuley_rank_formula (A : Matrix m n K) (w : m ⊕ n → ℕ) (hw : Function.Injective w) :
    2 * A.rank + (mulmuleyMat (mulmuleyBlock A) w).charpoly.natTrailingDegree =
      Fintype.card m + Fintype.card n := by
  rw [mulmuley_symmetric_trailing _ (mulmuleyBlock_transpose A) w hw, rank_mulmuleyBlock,
    Fintype.card_sum]
  have h := rank_le_card_width (mulmuleyBlock A)
  rw [rank_mulmuleyBlock, Fintype.card_sum] at h
  omega

end Block

section Thresholds

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Rank thresholds as coefficient zero-tests.** For symmetric `B` and injective weights,
`k ≤ rank B` holds exactly when some characteristic-polynomial coefficient of index
`≤ |ι| - k` of Mulmuley's matrix is nonzero. -/
theorem le_rank_iff_exists_coeff_ne_zero (B : Matrix ι ι K) (hB : Bᵀ = B) (w : ι → ℕ)
    (hw : Function.Injective w) (k : ℕ) (hk : k ≤ Fintype.card ι) :
    k ≤ B.rank ↔ ∃ j ≤ Fintype.card ι - k, (mulmuleyMat B w).charpoly.coeff j ≠ 0 := by
  have ht := mulmuley_symmetric_trailing B hB w hw
  have hr : B.rank ≤ Fintype.card ι := rank_le_card_width B
  have hne : (mulmuleyMat B w).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  constructor
  · intro hkr
    refine ⟨(mulmuleyMat B w).charpoly.natTrailingDegree, by omega, ?_⟩
    have := mt trailingCoeff_eq_zero.mp hne
    exact this
  · rintro ⟨j, hj, hc⟩
    have := natTrailingDegree_le_of_ne_zero hc
    omega

/-- A square matrix with vanishing determinant has rank strictly below its size. -/
theorem rank_lt_card_of_det_eq_zero [Nonempty ι] (M : Matrix ι ι K) (h : M.det = 0) :
    M.rank < Fintype.card ι := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hker : 0 < finrank K (LinearMap.ker M.mulVecLin) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨v, by simpa using hv⟩, by simpa using hv0⟩
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  change M.rank + _ = _ at hrn
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- A column vector with a nonzero entry has rank exactly one. -/
theorem rank_col_eq_one {k : ℕ} (A : Matrix (Fin k) (Fin 1) K) (i : Fin k) (h : A i 0 ≠ 0) :
    A.rank = 1 := by
  apply le_antisymm (rank_le_width A)
  have hsub := rank_submatrix_le_general A (fun _ : Fin 1 => i) id
  have hdet : (A.submatrix (fun _ : Fin 1 => i) id).det ≠ 0 := by
    rw [Matrix.det_unique]
    simpa using h
  rw [rank_of_det_ne_zero hdet, Fintype.card_fin] at hsub
  exact hsub

end Thresholds

/-! ## Isotropic sharpness witnesses over `𝔽₂` and `𝔽₅` -/

/-- The column `[1; 1]` over `𝔽₂`: an isotropic vector (`1² + 1² = 0`). -/
def isoColF2 : Matrix (Fin 2) (Fin 1) (ZMod 2) := Matrix.of ![![1], ![1]]

/-- `5` is prime, so `ZMod 5` is the field `𝔽₅`. -/
instance fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The column `[1; 2]` over `𝔽₅`: an isotropic vector (`1² + 2² = 5 = 0`). -/
def isoColF5 : Matrix (Fin 2) (Fin 1) (ZMod 5) := Matrix.of ![![1], ![2]]

/-- Kernel-checked Gram vanishing over `𝔽₂`: `isoColF2ᵀ · isoColF2 = 0`. -/
theorem isoColF2_gram_eq_zero : isoColF2ᵀ * isoColF2 = 0 := by
  ext i j
  fin_cases i; fin_cases j
  simp [isoColF2, Matrix.mul_apply, Fin.sum_univ_two]
  decide

/-- Kernel-checked Gram vanishing over `𝔽₅`: `isoColF5ᵀ · isoColF5 = 0`. -/
theorem isoColF5_gram_eq_zero : isoColF5ᵀ * isoColF5 = 0 := by
  ext i j
  fin_cases i; fin_cases j
  simp [isoColF5, Matrix.mul_apply, Fin.sum_univ_two]
  decide

/-- **Isotropic failure of the Gram shortcut, healed by Mulmuley (`𝔽₂`).** Over `𝔽₂`,
`rank(Aᵀ A) = 0 < 1 = rank A` for `A = [1; 1]`, while for *every* injective weighting Mulmuley's
polynomial has `y`-order `3 - 2 · 1 = 1`, recovering `2 · rank A` exactly. -/
theorem isotropic_gram_failure_healed_f2 :
    (isoColF2ᵀ * isoColF2).rank = 0 ∧ isoColF2.rank = 1 ∧
      ∀ w : Fin 2 ⊕ Fin 1 → ℕ, Function.Injective w →
        (mulmuleyMat (mulmuleyBlock isoColF2) w).charpoly.natTrailingDegree = 1 := by
  have hr : isoColF2.rank = 1 := rank_col_eq_one isoColF2 0
    (by rw [show isoColF2 0 0 = 1 from rfl]; exact one_ne_zero)
  refine ⟨by rw [isoColF2_gram_eq_zero, rank_zero], hr, fun w hw => ?_⟩
  have := mulmuley_rank_formula isoColF2 w hw
  simp only [hr, Fintype.card_fin] at this
  omega

/-- **Isotropic failure of the Gram shortcut, healed by Mulmuley (`𝔽₅`).** Over `𝔽₅`,
`rank(Aᵀ A) = 0 < 1 = rank A` for `A = [1; 2]`, while Mulmuley's polynomial still has
`y`-order `1` for every injective weighting. -/
theorem isotropic_gram_failure_healed_f5 :
    (isoColF5ᵀ * isoColF5).rank = 0 ∧ isoColF5.rank = 1 ∧
      ∀ w : Fin 2 ⊕ Fin 1 → ℕ, Function.Injective w →
        (mulmuleyMat (mulmuleyBlock isoColF5) w).charpoly.natTrailingDegree = 1 := by
  have hr : isoColF5.rank = 1 := rank_col_eq_one isoColF5 0
    (by rw [show isoColF5 0 0 = 1 from rfl]; exact one_ne_zero)
  refine ⟨by rw [isoColF5_gram_eq_zero, rank_zero], hr, fun w hw => ?_⟩
  have := mulmuley_rank_formula isoColF5 w hw
  simp only [hr, Fintype.card_fin] at this
  omega

/-- **The Gram shortcut is sound exactly over ordered fields.** Over every linearly ordered field
(for instance `ℚ`), `rank(Aᵀ A) = rank A`; the isotropic witnesses above show this fails over
`𝔽₂` and `𝔽₅`, which is why Mulmuley's construction avoids `Aᵀ A` altogether. -/
theorem gram_shortcut_ordered_field {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n F) : (Aᵀ * A).rank = A.rank :=
  rank_transpose_mul_self A

/-! ## Lifting Berkowitz `O(log² N)`-depth characteristic polynomials to `Rank_F` -/

section BerkowitzBridge

open PNP.BerkowitzNC2Determinant PNP.AlgebraicNaturalProofsCore

/-- Mulmuley's matrix for `A : Matrix (Fin m) (Fin n) K`, reindexed to `Fin (m + n)` with the
weights `t^0, t^1, …, t^{m+n-1}`. -/
noncomputable def mulmuleyFinMat {K : Type} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) : Matrix (Fin (m + n)) (Fin (m + n)) K[X] :=
  mulmuleyMat (reindex finSumFinEquiv finSumFinEquiv (mulmuleyBlock A)) Fin.val

/-- **Mulmuley's rank formula with weights `diag(1, t, …, t^{m+n-1})`.** -/
theorem mulmuleyFinMat_rank_formula {K : Type} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) :
    2 * A.rank + (mulmuleyFinMat A).charpoly.natTrailingDegree = m + n := by
  have hsym : (reindex finSumFinEquiv finSumFinEquiv (mulmuleyBlock A))ᵀ =
      reindex finSumFinEquiv finSumFinEquiv (mulmuleyBlock A) := by
    rw [transpose_reindex, mulmuleyBlock_transpose]
  have h := mulmuley_symmetric_trailing _ hsym Fin.val Fin.val_injective
  rw [rank_reindex, rank_mulmuleyBlock, Fintype.card_fin] at h
  have hle := rank_le_card_width (mulmuleyBlock A)
  rw [rank_mulmuleyBlock, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hle
  unfold mulmuleyFinMat
  omega

/-- **Rank thresholds over an arbitrary field via Mulmuley.** For `2k ≤ m + n`,
`k ≤ rank A` iff some coefficient of index `≤ m + n - 2k` of `χ(mulmuleyFinMat A)` is nonzero. -/
theorem le_rank_iff_mulmuleyFinMat_coeff {K : Type} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (k : ℕ) (hk : 2 * k ≤ m + n) :
    k ≤ A.rank ↔ ∃ j ≤ m + n - 2 * k, (mulmuleyFinMat A).charpoly.coeff j ≠ 0 := by
  have hf := mulmuleyFinMat_rank_formula A
  have hne : (mulmuleyFinMat A).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  constructor
  · intro hkr
    refine ⟨(mulmuleyFinMat A).charpoly.natTrailingDegree, by omega, ?_⟩
    exact mt trailingCoeff_eq_zero.mp hne
  · rintro ⟨j, hj, hc⟩
    have := natTrailingDegree_le_of_ne_zero hc
    omega

/-- **`Rank_F` from one `O(log² N)`-depth integer circuit family, over every field.** For every
field `K` and `A : Matrix (Fin m) (Fin n) K` with `N = m + n`: Mulmuley's formula holds, and every
coefficient of `χ(mulmuleyFinMat A)` is the output of the single division-free integer circuit
`berkowitzCharPolyCirc ℤ N k` (size `≤ 17 (N + 2)^5`, depth `≤ 9 (log₂ (N + 2) + 1)^2`)
evaluated over `K[t]`. Rank is thus read off from zero-tests of `VNC²` outputs. -/
theorem mulmuley_rank_via_berkowitz_circuit {K : Type} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) :
    2 * A.rank + (mulmuleyFinMat A).charpoly.natTrailingDegree = m + n ∧
    ∀ k : Fin (m + n + 1),
      (berkowitzCharPolyCirc ℤ (m + n) k).size ≤ 17 * (m + n + 2) ^ 5 ∧
      (berkowitzCharPolyCirc ℤ (m + n) k).depth ≤ 9 * (Nat.log2 (m + n + 2) + 1) ^ 2 ∧
      (berkowitzCharPolyCirc ℤ (m + n) k).evalHom (Int.castRingHom K[X])
          (flatMat (mulmuleyFinMat A)) = (mulmuleyFinMat A).charpoly.coeff k.val := by
  refine ⟨mulmuleyFinMat_rank_formula A, fun k => ?_⟩
  obtain ⟨hs, hd, _, hev⟩ := berkowitzCharPolyCirc_computes_charpoly ℤ (m + n) k
  refine ⟨hs, hd, ?_⟩
  have hM : (Matrix.of fun i j => flatMat (mulmuleyFinMat A) (flatMatIdx i j)) =
      mulmuleyFinMat A := by
    ext i j
    simp
  rw [hev, hM]

end BerkowitzBridge

end PNP.Mulmuley87ArbitraryFieldRankNC2
