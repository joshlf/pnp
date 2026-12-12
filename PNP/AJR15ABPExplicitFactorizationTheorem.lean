/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import PNP.AJR15NoncommPartialDerivPITCore
import PNP.Nisan91ExactRankCharCore
import PNP.BDHM92ModpLAndABO99CeqLRankCore
import PNP.AO96GapLAndDeterminantEquivCore
import PNP.GapLPLDetAllenderOgihara96Atlas
/-!
# Explicit Noncommutative ABP Factor Extraction, `SOP` Rank, & `C_=L` / `Mod_p L` (`AJR '15/'18`)
Formalizes Section 4 (`Claim 4.3` with `[AJR15-E5]`, `Theorem 4.2(a)–(c)`) of V. Arvind, Pushkar S.
Joglekar, and Gaurav Rattan, *"On the Complexity of Noncommutative Polynomial Factorization"*,
*MFCS 2015* (`doi:10.1007/978-3-662-48054-0_4`) / *Information and Computation* 262 (2018):252–263
(`doi:10.1016/j.ic.2018.05.009`; `arXiv:1501.00671v1`, `doi:10.48550/arXiv.1501.00671`; *ECCC* `TR15-004`):
1. **`SOP` Rank & Repaired `Claim 4.3` (`[AJR15-E5]`, `Section 1`):** `nisanSplitMat`, `HasSOP`,
   `hasSOP_iff_nisanMat_rank_le`, `claim4_3_repaired_schur_sop` (`g_i = ∂^r_{m'_i} f`,
   `h_i = ∑_j (K^{-1})_{i,j} ∂^l_{m_j} f` with `r ≤ k`), and `claim4_3_e5_index_swap_falsification`.
2. **`Theorem 4.2(a)` & `Theorem 4.2(b)` Width-`W` ABP Extraction (`Section 2`):** `NCCircuit` with
   inline `[AMS10]` subword DP (`dpSubwordCoeff_eq_ncCoeff`, `doi:10.1007/s00037-010-0299-8`),
   `theorem4_2a_circuit_sop_ma_conp_certificates`, and constructive width-`W` factor extraction
   (`theorem4_2b_explicit_abp_sop_extraction`) running `razShpilkaLayerBases`
   (`doi:10.1007/s00037-005-0188-8`) on `A` and `abpReverse A`, division-free `pivotBasisRightInv`,
   and computable echelon rank factorization `B_L B_Rᵀ = U V`.
3. **`Theorem 4.2(c)` Zero-Black-Box `C_=L` & `Mod_p L` Bilinear `SOP` (`Section 3`):** Anchors
   `matToBilinearNCPoly` directly into `BDHM92ModpLAndABO99CeqLRank` (`abo99_rank_threshold_coCeqL`,
   `abo99_exact_rank_ceqL_and_coCeqL`, `bdhm92_rank_threshold_modpL`),
   `AO96GapLAndDeterminantEquiv.InCeqL`, and `GapLPLDetAllenderOgihara96Atlas.squareDet_in_gapL`.
-/
set_option autoImplicit false
namespace PNP.AJR15ABPExplicitFactorizationTheorem
open scoped BigOperators
open Matrix
open PNP.Nisan91NonCommABPCore
open PNP.NonCommutativeFormulaAndABP hiding NCPoly NCMonomial
open PNP.RazShpilkaDeterministicNCPIT
open PNP.AJR15NoncommUniqueFactAndDerivCore
open PNP.AJR15NoncommPartialDerivPITCore
/-! ## Section 1: `SOP` Decomposition, Nisan Matrix Rank, & Repaired `Claim 4.3` (`[AJR15-E5]`) -/
/-- Split communication matrix `nisanSplitMat f d₁ d₂` indexed directly by `u : Fin d₁ → Fin n`
and `v : Fin d₂ → Fin n`, avoiding dependent `(d₁ + d₂) - d₁` casts while remaining rank-isomorphic
to `nisanMat f (d₁ + d₂) d₁`. -/
def nisanSplitMat {F : Type*} [Semiring F] {n : Nat}
    (f : NCPoly F n) (d₁ d₂ : Nat) :
    Matrix (Fin d₁ → Fin n) (Fin d₂ → Fin n) F :=
  fun u v => ncCoeff (List.ofFn u ++ List.ofFn v) f
/-- Equivalence reindexing `(d₁ + d₂) - d₁`-letter suffixes to `d₂`-letter suffixes. -/
def nisanColEquiv (n d₁ d₂ : Nat) :
    (Fin ((d₁ + d₂) - d₁) → Fin n) ≃ (Fin d₂ → Fin n) :=
  Equiv.arrowCongr (finCongr (Nat.add_sub_cancel_left d₁ d₂)) (Equiv.refl _)
/-- `List.ofFn` is invariant under `nisanColEquiv`. -/
theorem list_ofFn_nisanColEquiv {n d₁ d₂ : Nat} (v : Fin ((d₁ + d₂) - d₁) → Fin n) :
    List.ofFn (nisanColEquiv n d₁ d₂ v) = List.ofFn v := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp [nisanColEquiv, finCongr]
/-- `nisanMat f (d₁ + d₂) d₁` is a column-reindexed `submatrix` of `nisanSplitMat f d₁ d₂`. -/
theorem nisanMat_eq_submatrix_nisanSplitMat {F : Type*} [Semiring F] {n : Nat}
    (f : NCPoly F n) (d₁ d₂ : Nat) :
    nisanMat f (d₁ + d₂) d₁ =
      (nisanSplitMat f d₁ d₂).submatrix (Equiv.refl _) (nisanColEquiv n d₁ d₂) := by
  ext u v
  simp only [nisanMat, nisanSplitMat, Matrix.submatrix_apply, Equiv.refl_apply,
    list_ofFn_nisanColEquiv]
/-- `nisanSplitMat f d₁ d₂` and `nisanMat f (d₁ + d₂) d₁` have identical rank over any comm ring. -/
theorem nisanSplitMat_rank_eq_nisanMat_rank {F : Type*} [CommRing F] {n : Nat}
    (f : NCPoly F n) (d₁ d₂ : Nat) :
    (nisanSplitMat f d₁ d₂).rank = (nisanMat f (d₁ + d₂) d₁).rank := by
  rw [nisanMat_eq_submatrix_nisanSplitMat, Matrix.rank_submatrix]
/-- Homogeneous degree-`d` polynomial `∑_{w : Fin d → Fin n} c(w) · w` assembled from a word table. -/
noncomputable def homogPolyOfFn {F : Type*} [Semiring F] {n : Nat} (d : Nat)
    (c : (Fin d → Fin n) → F) : NCPoly F n :=
  ∑ w : Fin d → Fin n, ncMonomial (List.ofFn w) (c w)
/-- `homogPolyOfFn d c` is homogeneous of degree `d`. -/
theorem homogPolyOfFn_isHomog {F : Type*} [Semiring F] {n : Nat} (d : Nat)
    (c : (Fin d → Fin n) → F) : IsHomogNCPoly d (homogPolyOfFn d c) := by
  refine isHomogNCPoly_sum Finset.univ _ fun w _ => ?_
  have h := isHomogNCPoly_ncMonomial (List.ofFn w) (c w); simpa using h
/-- Injective equality of `List.ofFn` on fixed-length `Fin d → α` tuples. -/
theorem list_ofFn_eq_iff {α : Type*} {d : Nat} {u v : Fin d → α} :
    List.ofFn u = List.ofFn v ↔ u = v := by
  constructor
  · intro h
    funext i
    have hi := congrArg (fun l => l[i.val]?) h
    simpa using hi
  · rintro rfl; rfl
/-- Exact coefficient lookup on `homogPolyOfFn d c` at `List.ofFn u`. -/
@[simp] theorem ncCoeff_homogPolyOfFn_ofFn {F : Type*} [Semiring F] {n d : Nat}
    (c : (Fin d → Fin n) → F) (u : Fin d → Fin n) :
    ncCoeff (List.ofFn u) (homogPolyOfFn d c) = c u := by
  unfold homogPolyOfFn; rw [ncCoeff_sum, Finset.sum_eq_single u]
  · simp
  · intro w _ hne
    rw [ncCoeff_ncMonomial]
    have hne_l : List.ofFn w ≠ List.ofFn u := fun h => hne (list_ofFn_eq_iff.mp h)
    simp [hne_l]
  · intro h; exact absurd (Finset.mem_univ u) h
/-- Splitting a length-`(d₁ + d₂)` word `List.ofFn w` into `List.ofFn u ++ List.ofFn v`. -/
theorem list_ofFn_split_add {α : Type*} {d₁ d₂ : Nat} (w : Fin (d₁ + d₂) → α) :
    List.ofFn w =
      List.ofFn (fun i : Fin d₁ => w (Fin.castAdd d₂ i)) ++
        List.ofFn (fun j : Fin d₂ => w (Fin.natAdd d₁ j)) := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    by_cases hlt : k < d₁
    · rw [List.getElem_append_left (by simp [hlt])]
      simp [Fin.castAdd]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_ofFn, List.length_ofFn, Fin.natAdd]; congr 1; ext; dsimp; omega
/-- `nisanSplitMat` of a homogeneous degree-`(d₁, d₂)` product factors as an outer product. -/
theorem nisanSplitMat_mul_homog {F : Type*} [Semiring F] {n d₁ d₂ : Nat}
    {g h : NCPoly F n} (hg : IsHomogNCPoly d₁ g) (hh : IsHomogNCPoly d₂ h)
    (u : Fin d₁ → Fin n) (v : Fin d₂ → Fin n) :
    nisanSplitMat (g * h) d₁ d₂ u v = ncCoeff (List.ofFn u) g * ncCoeff (List.ofFn v) h := by
  dsimp only [nisanSplitMat]; rw [ncCoeff_mul]
  have hlen : (List.ofFn u ++ List.ofFn v).length = d₁ + d₂ := by simp
  rw [Finset.sum_eq_single ⟨d₁, by omega⟩]
  · have htake : (List.ofFn u ++ List.ofFn v).take d₁ = List.ofFn u := by
      have hu : (List.ofFn u).length = d₁ := List.length_ofFn
      nth_rw 1 [← hu]; exact List.take_left
    have hdrop : (List.ofFn u ++ List.ofFn v).drop d₁ = List.ofFn v := by
      have hu : (List.ofFn u).length = d₁ := List.length_ofFn
      nth_rw 1 [← hu]; exact List.drop_left
    rw [htake, hdrop]
  · intro t _ ht
    have hne : t.val ≠ d₁ := fun heq => ht (Fin.ext heq)
    by_cases hlt : t.val < d₁
    · have hg0 : ncCoeff ((List.ofFn u ++ List.ofFn v).take t.val) g = 0 := by
        by_contra hnz
        have hl := hg _ hnz; simp only [List.length_take, List.length_append, List.length_ofFn] at hl; omega
      rw [hg0, zero_mul]
    · have hh0 : ncCoeff ((List.ofFn u ++ List.ofFn v).drop t.val) h = 0 := by
        by_contra hnz
        have hl := hh _ hnz; simp only [List.length_drop, List.length_append, List.length_ofFn] at hl; omega
      rw [hh0, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot
/-- **`SOP_k` Decomposition Predicate (`HasSOP f d₁ d₂ k`, `AJR '15` Sec. 4):**
`f` decomposes as `∑_{i < k} g_i * h_i` where each `g_i` is homogeneous of degree `d₁` and each
`h_i` is homogeneous of degree `d₂`. -/
def HasSOP {F : Type*} [Semiring F] {n : Nat} (f : NCPoly F n) (d₁ d₂ k : Nat) : Prop :=
  ∃ g h : Fin k → NCPoly F n,
    (∀ i, IsHomogNCPoly d₁ (g i) ∧ IsHomogNCPoly d₂ (h i)) ∧
    f = ∑ i : Fin k, g i * h i
/-- Zero-padding monotonicity of `HasSOP`: `k ≤ k' → HasSOP f d₁ d₂ k → HasSOP f d₁ d₂ k'`. -/
theorem hasSOP_mono {F : Type*} [Semiring F] {n d₁ d₂ k k' : Nat}
    (hle : k ≤ k') {f : NCPoly F n} (h : HasSOP f d₁ d₂ k) : HasSOP f d₁ d₂ k' := by
  rcases h with ⟨g, h_p, hhom, rfl⟩
  refine ⟨fun i => if hi : i.val < k then g ⟨i.val, hi⟩ else 0,
    fun i => if hi : i.val < k then h_p ⟨i.val, hi⟩ else 0, fun i => ?_, ?_⟩
  · by_cases hi : i.val < k
    · simp [hi, hhom ⟨i.val, hi⟩]
    · simp [hi, isHomogNCPoly_zero]
  · symm
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun i : Fin k' => i.val < k))
      (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
        (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hle⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
        fun i hi => ?_
      have hlt : i.val < k := (Finset.mem_filter.mp hi).2; simp [hlt]
    · intro i _ hi
      have hnot : ¬ i.val < k := by simpa using hi
      simp [hnot]
/-- **`SOP_k` ↔ Nisan Communication Matrix Rank `≤ k` (`hasSOP_iff_nisanMat_rank_le`):**
For every field `F` and homogeneous degree-`(d₁ + d₂)` polynomial `f : NCPoly F n`,
`HasSOP f d₁ d₂ k ↔ (nisanSplitMat f d₁ d₂).rank ≤ k`, and equivalently
`HasSOP f d₁ d₂ k ↔ (nisanMat f (d₁ + d₂) d₁).rank ≤ k`. -/
theorem hasSOP_iff_nisanMat_rank_le {F : Type*} [Field F] {n d₁ d₂ k : Nat}
    {f : NCPoly F n} (hf : IsHomogNCPoly (d₁ + d₂) f) :
    (HasSOP f d₁ d₂ k ↔ (nisanSplitMat f d₁ d₂).rank ≤ k) ∧
    (HasSOP f d₁ d₂ k ↔ (nisanMat f (d₁ + d₂) d₁).rank ≤ k) := by
  have hmain : HasSOP f d₁ d₂ k ↔ (nisanSplitMat f d₁ d₂).rank ≤ k := by
    constructor
    · rintro ⟨g, h, hhom, rfl⟩
      let P : Matrix (Fin d₁ → Fin n) (Fin k) F := fun u i => ncCoeff (List.ofFn u) (g i)
      let Q : Matrix (Fin k) (Fin d₂ → Fin n) F := fun i v => ncCoeff (List.ofFn v) (h i)
      have hfac : nisanSplitMat (∑ i : Fin k, g i * h i) d₁ d₂ = P * Q := by
        ext u v; simp only [nisanSplitMat, ncCoeff_sum, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact nisanSplitMat_mul_homog (hhom i).1 (hhom i).2 u v
      rw [hfac]
      exact le_trans (Matrix.rank_mul_le_left P Q)
        (by simpa using Matrix.rank_le_card_width P)
    · intro hrank
      let M := nisanSplitMat f d₁ d₂
      let V := Submodule.span F (Set.range M.row)
      have hfin : Module.finrank F V = M.rank := M.rank_eq_finrank_span_row.symm
      let b : Module.Basis (Fin M.rank) F V := Module.finBasisOfFinrankEq F V hfin
      have hSOP_r : HasSOP f d₁ d₂ M.rank := by
        let g : Fin M.rank → NCPoly F n := fun i =>
          homogPolyOfFn d₁ (fun u => b.repr ⟨M.row u, Submodule.subset_span ⟨u, rfl⟩⟩ i)
        let h : Fin M.rank → NCPoly F n := fun i =>
          homogPolyOfFn d₂ (b i : (Fin d₂ → Fin n) → F)
        refine ⟨g, h, fun i => ⟨homogPolyOfFn_isHomog _ _, homogPolyOfFn_isHomog _ _⟩, ?_⟩
        refine eq_of_isHomog_of_ncCoeff_ofFn hf
          (isHomogNCPoly_sum Finset.univ _ fun i _ =>
            isHomogNCPoly_mul (homogPolyOfFn_isHomog _ _) (homogPolyOfFn_isHomog _ _))
          fun w => ?_
        rw [list_ofFn_split_add w, ncCoeff_sum]
        set u : Fin d₁ → Fin n := fun i => w (Fin.castAdd d₂ i)
        set v : Fin d₂ → Fin n := fun j => w (Fin.natAdd d₁ j)
        have hsum := b.sum_repr ⟨M.row u, Submodule.subset_span ⟨u, rfl⟩⟩
        have hval := congrFun (congrArg Subtype.val hsum) v
        simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] at hval
        calc ncCoeff (List.ofFn u ++ List.ofFn v) f
            = M.row u v := rfl
          _ = ∑ i : Fin M.rank,
                b.repr ⟨M.row u, Submodule.subset_span ⟨u, rfl⟩⟩ i *
                  (b i : (Fin d₂ → Fin n) → F) v := hval.symm
          _ = ∑ i : Fin M.rank, ncCoeff (List.ofFn u ++ List.ofFn v) (g i * h i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hm := nisanSplitMat_mul_homog (g := g i) (h := h i)
                (homogPolyOfFn_isHomog d₁ _) (homogPolyOfFn_isHomog d₂ _) u v
              dsimp only [nisanSplitMat] at hm; rw [hm]; dsimp only [g, h]
              rw [ncCoeff_homogPolyOfFn_ofFn, ncCoeff_homogPolyOfFn_ofFn]
      exact hasSOP_mono hrank hSOP_r
  refine ⟨hmain, ?_⟩
  rw [← nisanSplitMat_rank_eq_nisanMat_rank]
  exact hmain
/-- **Repaired `Claim 4.3` Schur-Complement Partial-Derivative `SOP` Formula (`[AJR15-E5]`):**
Let `f : NCPoly F n` be homogeneous of degree `d₁ + d₂`, and let `M := nisanSplitMat f d₁ d₂` have
`M.rank ≤ r` (`r ≤ k`). Whenever `m : Fin r → (Fin d₁ → Fin n)` and `m' : Fin r → (Fin d₂ → Fin n)`
select an invertible `r × r` submatrix `K = M.submatrix m m'` with right inverse `K_inv` (`K * K_inv = 1`), setting:
- `g i := rightDeriv (List.ofFn (m' i)) f` (degree `d₁`, differentiated by **suffix** `m' i`), and
- `h i := ∑ j : Fin r, K_inv i j • leftDeriv (List.ofFn (m j)) f` (degree `d₂`, differentiated by **prefix** `m j`)
satisfies `f = ∑ i : Fin r, g i * h i` and certifies `HasSOP f d₁ d₂ k`. -/
theorem claim4_3_repaired_schur_sop {F : Type*} [Field F] {n d₁ d₂ r k : Nat}
    {f : NCPoly F n} (hf : IsHomogNCPoly (d₁ + d₂) f)
    (m : Fin r → (Fin d₁ → Fin n)) (m' : Fin r → (Fin d₂ → Fin n))
    (K_inv : Matrix (Fin r) (Fin r) F)
    (hK : (nisanSplitMat f d₁ d₂).submatrix m m' * K_inv = 1)
    (hrank : (nisanSplitMat f d₁ d₂).rank ≤ r) (hrk : r ≤ k) :
    let g : Fin r → NCPoly F n := fun i => rightDeriv (List.ofFn (m' i)) f
    let h : Fin r → NCPoly F n := fun i =>
      ∑ j : Fin r, K_inv i j • leftDeriv (List.ofFn (m j)) f
    (∀ i : Fin r, IsHomogNCPoly d₁ (g i) ∧ IsHomogNCPoly d₂ (h i)) ∧
    f = ∑ i : Fin r, g i * h i ∧
    HasSOP f d₁ d₂ k := by
  set M := nisanSplitMat f d₁ d₂; set K := M.submatrix m m'
  let g : Fin r → NCPoly F n := fun i => rightDeriv (List.ofFn (m' i)) f
  let h : Fin r → NCPoly F n := fun i =>
    ∑ j : Fin r, K_inv i j • leftDeriv (List.ofFn (m j)) f
  have hhom : ∀ i : Fin r, IsHomogNCPoly d₁ (g i) ∧ IsHomogNCPoly d₂ (h i) := fun i => by
    refine ⟨?_, isHomogNCPoly_sum Finset.univ _ fun j _ =>
      isHomogNCPoly_smul _ (by
        have hl := leftDeriv_isHomog (List.ofFn (m j)) hf
        simpa [Nat.add_sub_cancel_left] using hl)⟩
    have hr := rightDeriv_isHomog (List.ofFn (m' i)) hf; simpa [Nat.add_sub_cancel] using hr
  let V := Submodule.span F (Set.range M.row)
  have hV_dim : Module.finrank F V ≤ r := by
    rw [← M.rank_eq_finrank_span_row]; exact hrank
  let R_vec : Fin r → V := fun j => ⟨M.row (m j), Submodule.subset_span ⟨m j, rfl⟩⟩
  have hli : LinearIndependent F R_vec := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc_val : (∑ j : Fin r, c j • M.row (m j)) = 0 := by
      have := congrArg Subtype.val hc; simpa only [Submodule.coe_sum, SetLike.val_smul, Submodule.coe_zero] using this
    have hK_zero : ∀ l : Fin r, ∑ j : Fin r, c j * K j l = 0 := fun l => by
      have := congrFun hc_val (m' l); simpa [K, Matrix.submatrix_apply, Matrix.row_apply] using this
    intro i
    calc c i = ∑ j : Fin r, c j * (1 : Matrix (Fin r) (Fin r) F) j i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [Matrix.one_apply_ne hj]
          · intro h0; exact absurd (Finset.mem_univ i) h0
      _ = ∑ j : Fin r, c j * (∑ l : Fin r, K j l * K_inv l i) := by
          simp_rw [← Matrix.mul_apply, hK]
      _ = ∑ l : Fin r, (∑ j : Fin r, c j * K j l) * K_inv l i := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
      _ = 0 := by simp [hK_zero]
  have hcard_le : r ≤ Module.finrank F V := by
    simpa using hli.fintype_card_le_finrank
  have hV_eq : Module.finrank F V = r := le_antisymm hV_dim hcard_le
  have hspan_top : Submodule.span F (Set.range R_vec) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq; rw [finrank_span_eq_card hli, Fintype.card_fin, hV_eq]
  have hM_schur : ∀ (u : Fin d₁ → Fin n) (v : Fin d₂ → Fin n),
      M u v = ∑ i : Fin r, M u (m' i) * (∑ j : Fin r, K_inv i j * M (m j) v) := by
    intro u v
    have hu_mem : (⟨M.row u, Submodule.subset_span ⟨u, rfl⟩⟩ : V) ∈
        Submodule.span F (Set.range R_vec) := by
      rw [hspan_top]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hu_mem; rcases hu_mem with ⟨α, hα⟩
    have hα_val : ∀ w : Fin d₂ → Fin n, M u w = ∑ j : Fin r, α j * M (m j) w := fun w => by
      have := congrFun (congrArg Subtype.val hα) w
      simpa only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.row_apply, R_vec] using this.symm
    have hα_eq : ∀ j : Fin r, α j = ∑ i : Fin r, M u (m' i) * K_inv i j := fun j => by
      calc α j = ∑ k : Fin r, α k * (1 : Matrix (Fin r) (Fin r) F) k j := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hk; simp [Matrix.one_apply_ne hk]
            · intro h0; exact absurd (Finset.mem_univ j) h0
        _ = ∑ k : Fin r, α k * (∑ i : Fin r, K k i * K_inv i j) := by
            simp_rw [← Matrix.mul_apply, hK]
        _ = ∑ i : Fin r, (∑ k : Fin r, α k * M (m k) (m' i)) * K_inv i j := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc, K, Matrix.submatrix_apply]; exact Finset.sum_comm
        _ = ∑ i : Fin r, M u (m' i) * K_inv i j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← hα_val (m' i)]
    rw [hα_val v]; simp_rw [hα_eq, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
  have heq : f = ∑ i : Fin r, g i * h i := by
    refine eq_of_isHomog_of_ncCoeff_ofFn hf
      (isHomogNCPoly_sum Finset.univ _ fun i _ => isHomogNCPoly_mul (hhom i).1 (hhom i).2)
      fun w => ?_
    rw [list_ofFn_split_add w, ncCoeff_sum]
    set u : Fin d₁ → Fin n := fun i => w (Fin.castAdd d₂ i)
    set v : Fin d₂ → Fin n := fun j => w (Fin.natAdd d₁ j)
    change M u v = _; rw [hM_schur u v]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm_eq := nisanSplitMat_mul_homog (hhom i).1 (hhom i).2 u v; dsimp only [nisanSplitMat] at hm_eq
    rw [hm_eq]; congr 1
    · simp [g, ncCoeff_rightDeriv, M, nisanSplitMat]
    · simp only [h, ncCoeff_sum, ncCoeff_smul, ncCoeff_leftDeriv, M, nisanSplitMat]
  exact ⟨hhom, heq, hasSOP_mono hrk ⟨g, h, hhom, heq⟩⟩
/-- **Formal Falsification of Swapped `Claim 4.3` Index Formula (`[AJR15-E5]`):**
On `f = x_0 * x_1` (`n = 2`, `d₁ = d₂ = 1`, `r = 1`), the unique nonzero entry of
`nisanSplitMat f 1 1` sits at row `m 0 = fun _ => 0` (`x_0`) and column `m' 0 = fun _ => 1` (`x_1`)
with `K = !![1]` (`K * 1 = 1`). Over every field `F`:
1. The swapped `Claim 4.3` formula `g_swapped = rightDeriv [0] f`, `h_swapped = leftDeriv [1] f`
evaluates to `g_swapped * h_swapped = 0 ≠ f`;
2. The repaired formula `g_rep = rightDeriv [1] f = x_0`, `h_rep = leftDeriv [0] f = x_1`
evaluates to `g_rep * h_rep = x_0 * x_1 = f`. -/
theorem claim4_3_e5_index_swap_falsification {F : Type*} [Field F] :
    let x0 : NCPoly F 2 := ncVar F 0; let x1 : NCPoly F 2 := ncVar F 1; let f : NCPoly F 2 := x0 * x1
    let m : Fin 1 → (Fin 1 → Fin 2) := fun _ _ => 0; let m' : Fin 1 → (Fin 1 → Fin 2) := fun _ _ => 1
    ((nisanSplitMat f 1 1).submatrix m m' * (1 : Matrix (Fin 1) (Fin 1) F) = 1) ∧
    (rightDeriv (List.ofFn (m 0)) f * leftDeriv (List.ofFn (m' 0)) f = 0) ∧
    (rightDeriv (List.ofFn (m 0)) f * leftDeriv (List.ofFn (m' 0)) f ≠ f) ∧
    (rightDeriv (List.ofFn (m' 0)) f * leftDeriv (List.ofFn (m 0)) f = f) := by
  dsimp only
  have hf_coeff : ∀ w : List (Fin 2), ncCoeff w (ncVar F 0 * ncVar F 1) = if w = [0, 1] then 1 else 0 := fun w => by
    change ncCoeff w (ncMonomial [0] (1 : F) * ncMonomial [1] (1 : F)) = _
    rw [ncMonomial_mul_ncMonomial, one_mul, ncCoeff_ncMonomial]; by_cases hw : w = [0, 1] <;> simp [hw, eq_comm]
  have hf_ne : (ncVar F (0 : Fin 2) * ncVar F 1) ≠ 0 := fun h0 => by
    have hc := congrArg (ncCoeff [0, 1]) h0
    rw [hf_coeff [0, 1], ncCoeff_zero] at hc; simp only [↓reduceIte] at hc; exact (one_ne_zero (α := F)) hc
  have hK : (nisanSplitMat (ncVar F (0 : Fin 2) * ncVar F 1) 1 1).submatrix
      (fun (_ : Fin 1) (_ : Fin 1) => (0 : Fin 2)) (fun (_ : Fin 1) (_ : Fin 1) => (1 : Fin 2)) *
      (1 : Matrix (Fin 1) (Fin 1) F) = 1 := by
    rw [Matrix.mul_one]; ext i j; fin_cases i; fin_cases j
    change ncCoeff ([0] ++ [1]) (ncVar F 0 * ncVar F 1) = 1; rw [hf_coeff]; rfl
  have hbad : rightDeriv [(0 : Fin 2)] (ncVar F 0 * ncVar F 1) = 0 := by
    apply ncCoeff_ext; intro w; rw [ncCoeff_rightDeriv, ncCoeff_zero, hf_coeff]
    have hne : w ++ [(0 : Fin 2)] ≠ [0, 1] := fun h => by have hl := congrArg List.getLast? h; simp at hl
    simp [hne]
  have hgood_g : rightDeriv [(1 : Fin 2)] (ncVar F 0 * ncVar F 1) = ncVar F 0 := by
    apply ncCoeff_ext; intro w; rw [ncCoeff_rightDeriv, hf_coeff, ncCoeff_ncVar]
    by_cases hw : w = [0]
    · subst hw; rfl
    · have hne : w ++ [(1 : Fin 2)] ≠ [0, 1] := fun h => hw (by simpa using congrArg List.dropLast h)
      simp [hw, hne]
  have hgood_h : leftDeriv [(0 : Fin 2)] (ncVar F 0 * ncVar F 1) = ncVar F 1 := by
    apply ncCoeff_ext; intro w; rw [ncCoeff_leftDeriv, hf_coeff, ncCoeff_ncVar]
    by_cases hw : w = [1]
    · subst hw; rfl
    · have hne : (0 : Fin 2) :: w ≠ [0, 1] := fun h => hw (List.cons.inj h).2
      change (if (0 : Fin 2) :: w = [0, 1] then (1 : F) else 0) = _; simp [hw, hne]
  refine ⟨hK, ?_, ?_, ?_⟩
  · change rightDeriv [(0 : Fin 2)] _ * _ = 0; rw [hbad, zero_mul]
  · change rightDeriv [(0 : Fin 2)] _ * _ ≠ _; rw [hbad, zero_mul]; exact hf_ne.symm
  · change rightDeriv [(1 : Fin 2)] _ * leftDeriv [(0 : Fin 2)] _ = _; rw [hgood_g, hgood_h]
/-! ## Section 2: `Theorem 4.2(a)` Circuit DP Minors & `Theorem 4.2(b)` Width-`W` ABP Extraction -/
/-- Gate operations in a noncommutative DAG arithmetic circuit `NCCircuit F n`. -/
inductive NCGate (F : Type*) (n : Nat) where
  | const (c : F)
  | var (i : Fin n)
  | add (u v : Nat)
  | mul (u v : Nat)
  deriving DecidableEq
/-- Explicit noncommutative DAG arithmetic circuit `NCCircuit F n` as a topologically ordered
gate list (output gate is the final gate, or `0` if empty). -/
structure NCCircuit (F : Type*) (n : Nat) where
  gates : List (NCGate F n)
/-- Number of gates in `C : NCCircuit F n`. -/
def NCCircuit.size {F : Type*} {n : Nat} (C : NCCircuit F n) : Nat :=
  C.gates.length
/-- Sequential left-to-right gate evaluation accumulating evaluated gate polynomials. -/
noncomputable def evalGatesAcc {F : Type*} [Semiring F] {n : Nat}
    (acc : List (NCPoly F n)) : List (NCGate F n) → List (NCPoly F n)
  | [] => acc
  | g :: gs =>
      let val : NCPoly F n :=
        match g with
        | .const c => ncConst c
        | .var i => ncVar F i
        | .add u v => acc.getD u 0 + acc.getD v 0
        | .mul u v => acc.getD u 0 * acc.getD v 0
      evalGatesAcc (acc ++ [val]) gs
/-- Polynomial computed by `C : NCCircuit F n`. -/
noncomputable def NCCircuit.evalPoly {F : Type*} [Semiring F] {n : Nat}
    (C : NCCircuit F n) : NCPoly F n :=
  (evalGatesAcc [] C.gates).getLast?.getD 0
/-- Replace variable `x_i` by `.const 0` in every gate of `C` (`C|_{x_i = 0}` of identical size). -/
def NCCircuit.substZero {F : Type*} [Zero F] {n : Nat}
    (i : Fin n) (C : NCCircuit F n) : NCCircuit F n where
  gates := C.gates.map fun g =>
    match g with
    | .var j => if j = i then .const 0 else .var j
    | other => other
/-- `NCCircuit.substZero` preserves gate count identically. -/
@[simp] theorem NCCircuit.substZero_size {F : Type*} [Zero F] {n : Nat}
    (i : Fin n) (C : NCCircuit F n) : (C.substZero i).size = C.size := by
  simp [NCCircuit.substZero, NCCircuit.size]
/-- Subword `m[a..b) = (m.drop a).take (b - a)` of a target monomial `m`. -/
def subword {α : Type*} (m : List α) (a b : Nat) : List α :=
  (m.drop a).take (b - a)
/-- Splitting identity for `subword` when `a ≤ t ≤ b ≤ m.length`. -/
theorem subword_append_subword {α : Type*} (m : List α) {a t b : Nat}
    (hat : a ≤ t) (htb : t ≤ b) (hbm : b ≤ m.length) :
    subword m a t ++ subword m t b = subword m a b ∧
    (subword m a t).length = t - a := by
  refine ⟨?_, by simp [subword, List.length_take, List.length_drop]; omega⟩
  unfold subword
  have hdrop : m.drop t = (m.drop a).drop (t - a) := by
    rw [List.drop_drop, Nat.add_sub_of_le hat]
  rw [hdrop, ← List.take_append_drop (t - a) ((m.drop a).take (b - a))]; congr 1
  · rw [List.take_take, Nat.min_eq_left (by omega)]
  · rw [List.drop_take]; congr 1; omega
/-- **Inline `[AMS10]` Deterministic Subword Coefficient DP (`dpGatesAcc`):**
Maintains for each gate `idx` the subword table `(a, b) ↦ ncCoeff (subword m a b) gate_idx`
in `O(|C| · |m|^3)` deterministic field operations. -/
def dpGatesAcc {F : Type*} [Semiring F] {n : Nat} (m : List (Fin n))
    (acc : List (Nat → Nat → F)) : List (NCGate F n) → List (Nat → Nat → F)
  | [] => acc
  | g :: gs =>
      let tbl : Nat → Nat → F := fun a b =>
        match g with
        | .const c => if a = b then c else 0
        | .var i => if subword m a b = [i] then 1 else 0
        | .add u v => (acc.getD u (fun _ _ => 0)) a b + (acc.getD v (fun _ _ => 0)) a b
        | .mul u v =>
            ∑ t ∈ Finset.Icc a b,
              (acc.getD u (fun _ _ => 0)) a t * (acc.getD v (fun _ _ => 0)) t b
      dpGatesAcc m (acc ++ [tbl]) gs
/-- Deterministic subword coefficient extracted at the output gate of `C`. -/
def NCCircuit.dpSubwordCoeff {F : Type*} [Semiring F] {n : Nat}
    (C : NCCircuit F n) (m : List (Fin n)) (a b : Nat) : F :=
  ((dpGatesAcc m [] C.gates).getLast?.getD (fun _ _ => 0)) a b
/-- Deterministic full-monomial coefficient `ncCoeff m C.evalPoly` extracted by `[AMS10]` DP. -/
def NCCircuit.dpCoeff {F : Type*} [Semiring F] {n : Nat}
    (C : NCCircuit F n) (m : List (Fin n)) : F :=
  C.dpSubwordCoeff m 0 m.length
/-- **Soundness of Inline `[AMS10]` Subword DP (`dpSubwordCoeff_eq_ncCoeff`):**
Over every semiring `F`, `C.dpSubwordCoeff m a b = ncCoeff (subword m a b) C.evalPoly` for all
`a ≤ b ≤ m.length`, and `C.dpCoeff m = ncCoeff m C.evalPoly`. -/
theorem dpSubwordCoeff_eq_ncCoeff {F : Type*} [Semiring F] {n : Nat}
    (C : NCCircuit F n) (m : List (Fin n)) :
    (∀ {a b : Nat}, a ≤ b → b ≤ m.length →
      C.dpSubwordCoeff m a b = ncCoeff (subword m a b) C.evalPoly) ∧
    C.dpCoeff m = ncCoeff m C.evalPoly := by
  have hinv : ∀ (gs : List (NCGate F n)) (pAcc : List (NCPoly F n))
      (tAcc : List (Nat → Nat → F)),
      tAcc.length = pAcc.length →
      (∀ (idx : Nat) {a b : Nat}, a ≤ b → b ≤ m.length →
        (tAcc.getD idx (fun _ _ => 0)) a b = ncCoeff (subword m a b) (pAcc.getD idx 0)) →
      let pOut := evalGatesAcc pAcc gs
      let tOut := dpGatesAcc m tAcc gs
      tOut.length = pOut.length ∧
      ∀ (idx : Nat) {a b : Nat}, a ≤ b → b ≤ m.length →
        (tOut.getD idx (fun _ _ => 0)) a b = ncCoeff (subword m a b) (pOut.getD idx 0) := by
    intro gs; induction gs with
    | nil => intro pAcc tAcc hlen hok; exact ⟨hlen, hok⟩
    | cons g rest ih =>
      intro pAcc tAcc hlen hok; dsimp only [evalGatesAcc, dpGatesAcc]
      refine ih _ _ (by simp [hlen]) fun idx a b hab hbm => ?_
      by_cases hlt : idx < pAcc.length
      · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega), List.getElem?_append_left hlt,
          ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
        exact hok idx hab hbm
      · by_cases heq_idx : idx = pAcc.length
        · subst heq_idx
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega), List.getElem?_append_right (le_refl _)]
          simp only [hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          cases g with
          | const c =>
            dsimp only; rw [ncCoeff_ncConst]
            have hnil_iff : subword m a b = [] ↔ a = b := by
              rw [← List.length_eq_zero_iff]; simp only [subword, List.length_take, List.length_drop]; omega
            by_cases hab_eq : a = b
            · subst hab_eq
              have hnil : subword m a a = [] := by simp [subword]
              simp [hnil]
            · have hne : subword m a b ≠ [] := fun h => hab_eq (hnil_iff.mp h)
              simp [hab_eq, hne]
          | var i => dsimp only; rw [ncCoeff_ncVar]
          | add u v => dsimp only; rw [ncCoeff_add, hok u hab hbm, hok v hab hbm]
          | mul u v =>
            dsimp only; rw [ncCoeff_mul]
            have hsw_len : (subword m a b).length = b - a := by
              simp [subword, List.length_take, List.length_drop]; omega
            refine Finset.sum_bij (fun t ht => ⟨t - a, by
                have := (Finset.mem_Icc.mp ht).2; omega⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun t₁ ht₁ t₂ ht₂ h => by
                have := (Finset.mem_Icc.mp ht₁).1; have := (Finset.mem_Icc.mp ht₂).1
                have hv : t₁ - a = t₂ - a := congrArg Fin.val h; omega)
              (fun k _ => ⟨a + k.val,
                Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, by have := k.isLt; omega⟩,
                Fin.ext (Nat.add_sub_cancel_left a k.val)⟩)
              fun t ht => ?_
            obtain ⟨hat, htb⟩ := Finset.mem_Icc.mp ht; obtain ⟨hcat, hlen_at⟩ := subword_append_subword m hat htb hbm
            dsimp only
            have htake : (subword m a b).take (t - a) = subword m a t := by
              rw [← hcat, ← hlen_at, List.take_left]
            have hdrop : (subword m a b).drop (t - a) = subword m t b := by
              rw [← hcat, ← hlen_at, List.drop_left]
            rw [htake, hdrop, hok u hat (le_trans htb hbm), hok v htb hbm]
        · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by simp [hlen]; omega),
            List.getElem?_eq_none (by simp; omega)]; simp
  obtain ⟨hlen_out, hok_out⟩ := hinv C.gates [] [] rfl (fun _ _ _ _ _ => by simp)
  have hmain : ∀ {a b : Nat}, a ≤ b → b ≤ m.length →
      C.dpSubwordCoeff m a b = ncCoeff (subword m a b) C.evalPoly := by
    intro a b hab hbm; unfold NCCircuit.dpSubwordCoeff NCCircuit.evalPoly
    set pOut := evalGatesAcc [] C.gates; set tOut := dpGatesAcc m [] C.gates
    rcases Nat.eq_zero_or_pos pOut.length with hp0 | hp_pos
    · have ht0 : tOut.length = 0 := hlen_out.trans hp0
      rw [List.eq_nil_of_length_eq_zero hp0, List.eq_nil_of_length_eq_zero ht0]; simp
    · have ht_pos : 0 < tOut.length := by omega
      rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos ht_pos),
        List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos hp_pos),
        List.getLast_eq_getElem, List.getLast_eq_getElem]
      simp only [Option.getD_some, hlen_out]; have hspec := hok_out (pOut.length - 1) hab hbm
      rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hspec
  refine ⟨hmain, ?_⟩
  unfold NCCircuit.dpCoeff; rw [hmain (Nat.zero_le _) (le_refl _)]
  have hfull : subword m 0 m.length = m := by simp [subword]
  rw [hfull]
/-- Computable `(k + 1) × (k + 1)` Nisan communication minor extracted deterministically from
`C : NCCircuit F n` via `[AMS10]` subword DP (`O((k + 1)^2 · |C| · (d₁ + d₂)^3)` operations). -/
def circuitNisanMinor {F : Type*} [Semiring F] {n d₁ d₂ k : Nat}
    (C : NCCircuit F n) (rows : Fin (k + 1) → (Fin d₁ → Fin n))
    (cols : Fin (k + 1) → (Fin d₂ → Fin n)) : Matrix (Fin (k + 1)) (Fin (k + 1)) F :=
  fun a b => C.dpCoeff (List.ofFn (rows a) ++ List.ofFn (cols b))
/-- `circuitNisanMinor C rows cols` agrees identically with `(nisanSplitMat C.evalPoly d₁ d₂).submatrix`. -/
theorem circuitNisanMinor_eq_submatrix {F : Type*} [Semiring F] {n d₁ d₂ k : Nat}
    (C : NCCircuit F n) (rows : Fin (k + 1) → (Fin d₁ → Fin n))
    (cols : Fin (k + 1) → (Fin d₂ → Fin n)) :
    circuitNisanMinor C rows cols = (nisanSplitMat C.evalPoly d₁ d₂).submatrix rows cols := by
  ext a b
  simp only [circuitNisanMinor, (dpSubwordCoeff_eq_ncCoeff C _).2, nisanSplitMat,
    Matrix.submatrix_apply]
/-- Helper: extract `q` linearly independent rows from any matrix `N` with `q ≤ N.rank`. -/
theorem exists_linearIndependent_rows_of_le_rank {F : Type*} [Field F]
    {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ]
    (N : Matrix ι γ F) : ∀ (q : Nat), q ≤ N.rank →
    ∃ sel : Fin q → ι, LinearIndependent F (fun a : Fin q => N.row (sel a))
  | 0, _ => ⟨Fin.elim0, linearIndependent_empty_type⟩
  | q + 1, hq => by
    obtain ⟨sel, hli⟩ := exists_linearIndependent_rows_of_le_rank N q (by omega)
    let W := Submodule.span F (Set.range fun a : Fin q => N.row (sel a))
    have hW_dim : Module.finrank F W = q := by rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hex : ∃ i₀ : ι, N.row i₀ ∉ W := by
      by_contra hall
      have hsub : Submodule.span F (Set.range N.row) ≤ W := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        by_contra hni; exact hall ⟨i, hni⟩
      have hle := Submodule.finrank_mono hsub; rw [← N.rank_eq_finrank_span_row, hW_dim] at hle; omega
    rcases hex with ⟨i₀, hi₀⟩
    refine ⟨Fin.snoc sel i₀, ?_⟩
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_castSucc] at hc; simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
    have hlast : c (Fin.last q) = 0 := by
      by_contra hne
      apply hi₀
      have hmem : (∑ a : Fin q, (-((c (Fin.last q))⁻¹ * c a.castSucc)) • N.row (sel a)) ∈ W :=
        Submodule.sum_mem W fun a _ => Submodule.smul_mem W _ (Submodule.subset_span ⟨a, rfl⟩)
      have heq_row : N.row i₀ =
          ∑ a : Fin q, (-((c (Fin.last q))⁻¹ * c a.castSucc)) • N.row (sel a) := by
        ext j; have hj := congrFun hc j
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          neg_mul] at hj ⊢
        have hmul : (c (Fin.last q))⁻¹ * (∑ a : Fin q, c a.castSucc * N.row (sel a) j +
            c (Fin.last q) * N.row i₀ j) = 0 := by rw [hj, mul_zero]
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hne, one_mul, Finset.mul_sum] at hmul
        have hmul' : (∑ a : Fin q, (c (Fin.last q))⁻¹ * (c a.castSucc * N.row (sel a) j)) +
            N.row i₀ j = 0 := hmul
        have hneg := eq_neg_of_add_eq_zero_right hmul'; rw [hneg, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      rwa [← heq_row] at hmem
    rw [hlast, zero_smul, add_zero] at hc
    have hprev := Fintype.linearIndependent_iff.mp hli (fun a => c a.castSucc) hc
    intro a
    refine Fin.lastCases hlast hprev a
/-- Linear-algebraic minor characterization: over any field `F`, `q ≤ M.rank` iff `M` possesses
a nonsingular `q × q` submatrix. -/
theorem le_rank_iff_exists_nonsingular_submatrix {F : Type*} [Field F]
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M : Matrix α β F) (q : Nat) :
    q ≤ M.rank ↔ ∃ (rows : Fin q → α) (cols : Fin q → β), (M.submatrix rows cols).det ≠ 0 := by
  constructor
  · intro hq
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · refine ⟨Fin.elim0, Fin.elim0, ?_⟩
      simp
    · have : Nonempty (Fin q) := ⟨⟨0, hq_pos⟩⟩
      obtain ⟨rows, hrows_li⟩ := exists_linearIndependent_rows_of_le_rank M q hq
      let N : Matrix (Fin q) β F := M.submatrix rows id
      have hN_rank : q ≤ (Nᵀ).rank := by
        rw [Matrix.rank_transpose, N.rank_eq_finrank_span_row]; have hN_li : LinearIndependent F N.row := hrows_li
        rw [finrank_span_eq_card hN_li, Fintype.card_fin]
      obtain ⟨cols, hcols_li⟩ := exists_linearIndependent_rows_of_le_rank Nᵀ q hN_rank
      refine ⟨rows, cols, ?_⟩
      let S := M.submatrix rows cols
      have hS_li : LinearIndependent F Sᵀ.row := hcols_li
      by_contra hdet0
      have hlt := PNP.Mulmuley87ArbitraryFieldRankNC2.rank_lt_card_of_det_eq_zero Sᵀ
        (by rw [Matrix.det_transpose]; exact hdet0)
      rw [Sᵀ.rank_eq_finrank_span_row, finrank_span_eq_card hS_li] at hlt; exact lt_irrefl _ hlt
  · rintro ⟨rows, cols, hdet⟩
    have hsub := PNP.Mulmuley87ArbitraryFieldRankNC2.rank_submatrix_le_general M rows cols
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hsub; exact hsub
/-- **`Theorem 4.2(a)` Circuit `SOP_k` Characterization (`MA ∩ coNP` Minor & Schur Certificates):**
For every field `F` and `C : NCCircuit F n` computing a homogeneous degree-`(d₁ + d₂)` polynomial:
1. **(`coNP` Nonsingular DP-Minor Certificate):** `¬ HasSOP C.evalPoly d₁ d₂ k` iff there exist
`rows : Fin (k + 1) → (Fin d₁ → Fin n)` and `cols : Fin (k + 1) → (Fin d₂ → Fin n)` whose
polynomial-time `[AMS10]` subword-DP minor `circuitNisanMinor C rows cols` has nonzero determinant;
2. **(`MA` Repaired `Claim 4.3` Derivative Certificate):** `HasSOP C.evalPoly d₁ d₂ k` iff
`C.evalPoly` equals an `r`-term (`r ≤ k`) partial-derivative `SOP` decomposition of `C.evalPoly`. -/
theorem theorem4_2a_circuit_sop_ma_conp_certificates {F : Type*} [Field F] {n d₁ d₂ k : Nat}
    (C : NCCircuit F n) (hf : IsHomogNCPoly (d₁ + d₂) C.evalPoly) :
    (¬ HasSOP C.evalPoly d₁ d₂ k ↔
      ∃ (rows : Fin (k + 1) → (Fin d₁ → Fin n)) (cols : Fin (k + 1) → (Fin d₂ → Fin n)),
        (circuitNisanMinor C rows cols).det ≠ 0) ∧
    (HasSOP C.evalPoly d₁ d₂ k ↔
      ∃ (r : Nat) (_ : r ≤ k) (m : Fin r → (Fin d₁ → Fin n)) (m' : Fin r → (Fin d₂ → Fin n))
        (K_inv : Matrix (Fin r) (Fin r) F),
        (nisanSplitMat C.evalPoly d₁ d₂).submatrix m m' * K_inv = 1 ∧
        C.evalPoly = ∑ i : Fin r,
          rightDeriv (List.ofFn (m' i)) C.evalPoly *
            (∑ j : Fin r, K_inv i j • leftDeriv (List.ofFn (m j)) C.evalPoly)) := by
  refine ⟨?_, ?_⟩
  · rw [(hasSOP_iff_nisanMat_rank_le hf).1, not_le, Nat.lt_iff_add_one_le,
      le_rank_iff_exists_nonsingular_submatrix]
    simp_rw [circuitNisanMinor_eq_submatrix]
  · constructor
    · intro hSOP
      let M := nisanSplitMat C.evalPoly d₁ d₂
      have hrk : M.rank ≤ k := (hasSOP_iff_nisanMat_rank_le hf).1.mp hSOP
      obtain ⟨m, m', hdet⟩ :=
        (le_rank_iff_exists_nonsingular_submatrix M M.rank).mp (le_refl _)
      let K := M.submatrix m m'
      let K_inv : Matrix (Fin M.rank) (Fin M.rank) F := (K.det)⁻¹ • K.adjugate
      have hKinv : K * K_inv = 1 := by
        dsimp only [K_inv]; rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul]
      obtain ⟨_, heq, _⟩ := claim4_3_repaired_schur_sop hf m m' K_inv hKinv (le_refl _) hrk
      exact ⟨M.rank, hrk, m, m', K_inv, hKinv, heq⟩
    · rintro ⟨r, hrk, m, m', K_inv, _, heq⟩
      refine hasSOP_mono hrk ⟨fun i => rightDeriv (List.ofFn (m' i)) C.evalPoly,
        fun i => ∑ j : Fin r, K_inv i j • leftDeriv (List.ofFn (m j)) C.evalPoly,
        fun i => ⟨?_, isHomogNCPoly_sum Finset.univ _ fun j _ =>
          isHomogNCPoly_smul _ (by
            have hl := leftDeriv_isHomog (List.ofFn (m j)) hf
            simpa [Nat.add_sub_cancel_left] using hl)⟩, heq⟩
      have hr := rightDeriv_isHomog (List.ofFn (m' i)) hf; simpa [Nat.add_sub_cancel] using hr
/-- **Reversed Homogeneous ABP (`abpReverse`):**
Swaps `startVec` and `acceptVec` while transposing and reversing layer transition matrices
(`t ↦ d - 1 - t`), so forward Raz–Shpilka propagation on `abpReverse A` computes backward suffix
propagation on `A`. -/
def abpReverse {R : Type*} {n d W : Nat} (A : HomogNCABP R n d W) :
    HomogNCABP R n d W where
  startVec := A.acceptVec
  layerWeight := fun t i u v => A.layerWeight ⟨d - 1 - t.val, by omega⟩ i v u
  acceptVec := A.startVec
/-- Proof-irrelevant congruence for `abpPropagatePrefix` across equal layer offsets and words. -/
theorem abpPropagatePrefix_congr {R : Type*} [Semiring R] {n d W : Nat}
    (A : HomogNCABP R n d W) {s₁ s₂ : Nat} {w₁ w₂ : List (Fin n)}
    (h₁ : s₁ + w₁.length ≤ d) (h₂ : s₂ + w₂.length ≤ d)
    (hs : s₁ = s₂) (hw : w₁ = w₂) (vec : Fin W → R) :
    abpPropagatePrefix A s₁ w₁ h₁ vec = abpPropagatePrefix A s₂ w₂ h₂ vec := by
  subst hs hw; rfl
/-- Proof-irrelevant congruence for `abpPropagateSuffix` across equal layer offsets and words. -/
theorem abpPropagateSuffix_congr {R : Type*} [Semiring R] {n d W : Nat}
    (A : HomogNCABP R n d W) {s₁ s₂ : Nat} {w₁ w₂ : List (Fin n)}
    (h₁ : s₁ + w₁.length ≤ d) (h₂ : s₂ + w₂.length ≤ d)
    (hs : s₁ = s₂) (hw : w₁ = w₂) (acc : Fin W → R) :
    abpPropagateSuffix A s₁ w₁ h₁ acc = abpPropagateSuffix A s₂ w₂ h₂ acc := by
  subst hs hw; rfl
/-- Exact equality `layerStateVec A t ht (FreeMonoid.ofList w) = abpPropagatePrefix A 0 w _ A.startVec`. -/
theorem layerStateVec_ofList_eq {R : Type*} [CommRing R] {n d W t : Nat}
    (A : HomogNCABP R n d W) (ht : t ≤ d) (w : List (Fin n)) (hw : w.length = t) :
    layerStateVec A t ht (FreeMonoid.ofList w) =
      abpPropagatePrefix A 0 w (by omega) A.startVec := by
  subst hw; exact stateFormal_coeff_ofList A w ht
/-- Forward prefix propagation on `abpReverse A` along `w.reverse` equals backward suffix
propagation on `A` along `w`. -/
theorem abpPropagatePrefix_reverse_eq_suffix {R : Type*} [CommSemiring R] {n d W : Nat}
    (A : HomogNCABP R n d W) (w : List (Fin n)) (hw : w.length ≤ d) (acc : Fin W → R) :
    abpPropagatePrefix (abpReverse A) 0 w.reverse (by simp; exact hw) acc =
      abpPropagateSuffix A (d - w.length) w (by omega) acc := by
  induction w with
  | nil => rfl
  | cons a tl ih =>
    have htl1 : tl.length + 1 ≤ d := by simpa using hw
    have htl : tl.length ≤ d := Nat.le_of_succ_le htl1
    have h1 : abpPropagatePrefix (abpReverse A) 0 (a :: tl).reverse (by simp; exact hw) acc =
        abpPropagatePrefix (abpReverse A) (0 + tl.reverse.length) [a]
          (by simp; exact htl1)
          (abpPropagatePrefix (abpReverse A) 0 tl.reverse (by simp; exact htl) acc) := by
      calc abpPropagatePrefix (abpReverse A) 0 (a :: tl).reverse (by simp; exact hw) acc
          = abpPropagatePrefix (abpReverse A) 0 (tl.reverse ++ [a]) (by simp; exact htl1) acc :=
            abpPropagatePrefix_congr _ _ _ rfl List.reverse_cons acc
        _ = _ := abpPropagatePrefix_append (abpReverse A) tl.reverse [a] 0 (by simp; exact htl1) acc
    rw [h1, ih htl]
    have hstep := abpPropagatePrefix_congr (abpReverse A) (w₁ := [a]) (w₂ := [a])
      (h₁ := by simp; exact htl1) (h₂ := by simp; exact htl1)
      (Nat.zero_add tl.reverse.length |>.trans List.length_reverse) rfl
      (abpPropagateSuffix A (d - tl.length) tl (by omega) acc)
    rw [hstep]; simp only [abpPropagatePrefix]; ext u; simp only [HomogNCABP.stepRow, abpReverse, abpPropagateSuffix]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hidx1 : (⟨d - 1 - tl.length, by omega⟩ : Fin d) =
        ⟨d - (a :: tl).length, by simp; omega⟩ := by
      ext; simp; omega
    have hsuff_eq := congrFun (abpPropagateSuffix_congr A
      (s₁ := d - tl.length) (s₂ := d - (a :: tl).length + 1) (w₁ := tl) (w₂ := tl)
      (by omega) (by simp; omega) (by simp; omega) rfl acc) v
    rw [hidx1, hsuff_eq, mul_comm]
/-- Row matrix `basisMat B : Matrix (Fin B.length) (Fin W) F` of a `PivotBasis F W`. -/
def basisMat {F : Type*} {W : Nat} (B : PivotBasis F W) :
    Matrix (Fin B.length) (Fin W) F :=
  fun i q => (B[i]).2 q
/-- **Division-Free Computable Right-Inverse (`pivotBasisRightInv`):**
Constructs `C : Matrix (Fin W) (Fin B.length) F` supported solely on the pivot coordinates of `B`
such that `basisMat B * C = 1` for every `ValidBasis B`. -/
def pivotBasisRightInv {F : Type*} [Ring F] {W : Nat} :
    (B : PivotBasis F W) → Matrix (Fin W) (Fin B.length) F
  | [] => fun _ j => Fin.elim0 j
  | (p, b) :: bs =>
      let C_tl : Matrix (Fin W) (Fin bs.length) F := pivotBasisRightInv bs
      fun q (j : Fin (bs.length + 1)) =>
        Fin.cases (motive := fun _ => F)
          (if q = p then 1 else 0)
          (fun j' =>
            if q = p then -(∑ k : Fin W, b k * C_tl k j')
            else C_tl q j')
          j
/-- `pivotBasisRightInv B` vanishes at every coordinate `q` outside the pivot column set of `B`. -/
theorem pivotBasisRightInv_eq_zero_of_not_pivot {F : Type*} [Ring F] {W : Nat}
    (B : PivotBasis F W) {q : Fin W} (hq : ∀ r ∈ B, q ≠ r.1) (j : Fin B.length) :
    pivotBasisRightInv B q j = 0 := by
  induction B with
  | nil => exact Fin.elim0 j
  | cons hd tl ih =>
    rcases hd with ⟨p, b⟩; have hqp : q ≠ p := hq (p, b) List.mem_cons_self
    refine Fin.cases ?_ ?_ j
    · simp [pivotBasisRightInv, hqp]
    · intro j'
      have htl := ih (fun r hr => hq r (List.mem_cons_of_mem (p, b) hr)) j'
      simp [pivotBasisRightInv, hqp, htl]
/-- **Exact Right-Inverse Identity (`basisMat_mul_pivotBasisRightInv`):**
Over every ring `F`, every `ValidBasis B` satisfies `basisMat B * pivotBasisRightInv B = 1`. -/
theorem basisMat_mul_pivotBasisRightInv {F : Type*} [Ring F] {W : Nat}
    {B : PivotBasis F W} (hB : ValidBasis B) :
    basisMat B * pivotBasisRightInv B = 1 := by
  induction B with
  | nil => ext i j; exact Fin.elim0 i
  | cons hd tl ih =>
    rcases hd with ⟨p, b⟩; have hB_tl : ValidBasis tl := validBasis_tail hB
    have ih_tl := ih hB_tl; have hbp : b p = 1 := (hB.2 (p, b) List.mem_cons_self).1
    have hp_not_tl : ∀ r ∈ tl, p ≠ r.1 := fun r hr =>
      ne_of_lt ((List.pairwise_cons.mp hB.1).1 r.1 (List.mem_map_of_mem hr))
    have hCtl_p : ∀ j' : Fin tl.length, pivotBasisRightInv tl p j' = 0 :=
      pivotBasisRightInv_eq_zero_of_not_pivot tl hp_not_tl
    have hcol_0 : ∀ q : Fin W,
        pivotBasisRightInv ((p, b) :: tl) q (0 : Fin (tl.length + 1)) =
          if q = p then 1 else 0 := fun _ => rfl
    have hcol_split : ∀ (q : Fin W) (j' : Fin tl.length),
        pivotBasisRightInv ((p, b) :: tl) q j'.succ =
          pivotBasisRightInv tl q j' +
            (if q = p then -(∑ k : Fin W, b k * pivotBasisRightInv tl k j') else 0) := by
      intro q j'
      change (if q = p then -(∑ k : Fin W, b k * pivotBasisRightInv tl k j')
        else pivotBasisRightInv tl q j') = _
      by_cases hqp : q = p
      · subst hqp; simp [hCtl_p j']
      · simp [hqp]
    have hrow_0 : ∀ q : Fin W, basisMat ((p, b) :: tl) (0 : Fin (tl.length + 1)) q = b q :=
      fun _ => rfl
    have hrow_s : ∀ (i' : Fin tl.length) (q : Fin W),
        basisMat ((p, b) :: tl) i'.succ q = basisMat tl i' q := fun _ _ => rfl
    ext i j
    refine Fin.cases ?_ ?_ i
    · refine Fin.cases ?_ ?_ j
      · rw [Matrix.mul_apply, Matrix.one_apply_eq]
        simp_rw [hrow_0, hcol_0]; rw [Finset.sum_eq_single p]
        · simp [hbp]
        · intro q _ hqp; simp [hqp]
        · intro h0; exact absurd (Finset.mem_univ p) h0
      · intro j'
        have hne0 : (0 : Fin (tl.length + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
        rw [Matrix.one_apply_ne hne0, Matrix.mul_apply]; simp_rw [hrow_0, hcol_split, mul_add]
        rw [Finset.sum_add_distrib]
        have h2 : (∑ q : Fin W, b q *
            (if q = p then -(∑ k : Fin W, b k * pivotBasisRightInv tl k j') else 0)) =
            -(∑ k : Fin W, b k * pivotBasisRightInv tl k j') := by
          rw [Finset.sum_eq_single p]
          · simp [hbp]
          · intro q _ hqp; simp [hqp]
          · intro h0; exact absurd (Finset.mem_univ p) h0
        rw [h2, add_neg_cancel]
    · intro i'
      have hbi'_p : basisMat tl i' p = 0 :=
        basis_coeff_eq_zero_of_lt hB (List.getElem_mem i'.isLt)
      refine Fin.cases ?_ ?_ j
      · have hne0 : i'.succ ≠ (0 : Fin (tl.length + 1)) := Fin.succ_ne_zero i'
        rw [Matrix.one_apply_ne hne0, Matrix.mul_apply]; simp_rw [hrow_s, hcol_0]; rw [Finset.sum_eq_single p]
        · simp [hbi'_p]
        · intro q _ hqp; simp [hqp]
        · intro h0; exact absurd (Finset.mem_univ p) h0
      · intro j'
        have hone : (1 : Matrix (Fin (tl.length + 1)) (Fin (tl.length + 1)) F)
            i'.succ j'.succ = (1 : Matrix (Fin tl.length) (Fin tl.length) F) i' j' := by
          by_cases hij : i' = j'
          · subst hij; simp
          · have hij' : i'.succ ≠ j'.succ := fun h => hij (Fin.succ_inj.mp h)
            rw [Matrix.one_apply_ne hij', Matrix.one_apply_ne hij]
        rw [hone, ← ih_tl, Matrix.mul_apply, Matrix.mul_apply]; simp_rw [hrow_s, hcol_split, mul_add]
        rw [Finset.sum_add_distrib]
        have h2 : (∑ q : Fin W, basisMat tl i' q *
            (if q = p then -(∑ k : Fin W, b k * pivotBasisRightInv tl k j') else 0)) = 0 := by
          rw [Finset.sum_eq_single p]
          · simp [hbi'_p]
          · intro q _ hqp; simp [hqp]
          · intro h0; exact absurd (Finset.mem_univ p) h0
        rw [h2, add_zero]
/-- Coordinate vector `basisCoords B v : Fin B.length → F` extracted by `reduceCoeffs B v`. -/
def basisCoords {F : Type*} [Ring F] {W : Nat} (B : PivotBasis F W) (v : Fin W → F) :
    Fin B.length → F :=
  fun i => (reduceCoeffs B v).get ⟨i.val, by rw [reduceCoeffs_length]; exact i.isLt⟩
/-- `vecLinComb (zipCoeffs cs B)` evaluates entrywise to `∑ i, cs[i] * basisMat B i q`. -/
theorem vecLinComb_zipCoeffs_eq_sum {F : Type*} [Ring F] {W : Nat}
    (B : PivotBasis F W) (cs : List F) (hlen : cs.length = B.length) (q : Fin W) :
    vecLinComb (zipCoeffs cs B) q =
      ∑ i : Fin B.length, cs.get ⟨i.val, by omega⟩ * basisMat B i q := by
  induction B generalizing cs with
  | nil => simp [zipCoeffs]
  | cons hd tl ih =>
    rcases hd with ⟨p, b⟩
    cases cs with
    | nil => simp at hlen
    | cons c ctl =>
      have hctl : ctl.length = tl.length := by simpa using hlen
      simp only [zipCoeffs, vecLinComb_cons, vecAdd_apply, vecScale_apply, List.length_cons]
      rw [Fin.sum_univ_succ, ih ctl hctl]
      rfl
/-- Every vector `v ∈ InVecSpan (basisVecs B)` for a `ValidBasis B` is reconstructed both by
`basisCoords B v ᵥ* basisMat B` and by `(v ᵥ* pivotBasisRightInv B) ᵥ* basisMat B`. -/
theorem reconstruct_vec_via_basisMat {F : Type*} [Ring F] {W : Nat}
    {B : PivotBasis F W} (hB : ValidBasis B) {v : Fin W → F}
    (hv : InVecSpan (basisVecs B) v) :
    (∀ q : Fin W, ∑ i : Fin B.length, basisCoords B v i * basisMat B i q = v q) ∧
    (∀ i : Fin B.length, ∑ q : Fin W, v q * pivotBasisRightInv B q i = basisCoords B v i) := by
  have hr0 : reduceVec B v = vecZero := (reduceVec_eq_zero_iff_inVecSpan hB v).mpr hv
  have hrec := vecAdd_linComb_reduceCoeffs B v; rw [hr0, vecAdd_vecZero] at hrec
  have h1 : ∀ q : Fin W, ∑ i : Fin B.length, basisCoords B v i * basisMat B i q = v q := fun q => by
    have hq := congrFun hrec q
    rw [vecLinComb_zipCoeffs_eq_sum B (reduceCoeffs B v) (reduceCoeffs_length B v) q] at hq; exact hq
  refine ⟨h1, fun i => ?_⟩
  calc ∑ q : Fin W, v q * pivotBasisRightInv B q i
      = ∑ q : Fin W, (∑ j : Fin B.length, basisCoords B v j * basisMat B j q) *
          pivotBasisRightInv B q i := by
        refine Finset.sum_congr rfl fun q _ => by rw [h1 q]
    _ = ∑ j : Fin B.length, basisCoords B v j *
          (∑ q : Fin W, basisMat B j q * pivotBasisRightInv B q i) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
    _ = ∑ j : Fin B.length, basisCoords B v j * (1 : Matrix _ _ F) j i := by
        simp_rw [← Matrix.mul_apply, basisMat_mul_pivotBasisRightInv hB]
    _ = basisCoords B v i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [Matrix.one_apply_ne hj]
        · intro h0; exact absurd (Finset.mem_univ i) h0
/-- Computable row-echelon `PivotBasis` of an `a × b` matrix `M : Matrix (Fin a) (Fin b) F`. -/
def echelonBasisOfMat {F : Type*} [Field F] [DecidableEq F] {a b : Nat}
    (M : Matrix (Fin a) (Fin b) F) : PivotBasis F b :=
  ((List.finRange a).map fun i => M.row i).foldl insertVec []
/-- `echelonBasisOfMat M` always satisfies `ValidBasis`. -/
theorem validBasis_echelonBasisOfMat {F : Type*} [Field F] [DecidableEq F] {a b : Nat}
    (M : Matrix (Fin a) (Fin b) F) : ValidBasis (echelonBasisOfMat M) :=
  validBasis_foldl_insertVec _ validBasis_nil
/-- Left factor `U : Matrix (Fin a) (Fin (echelonBasisOfMat M).length) F` of the computable
rank factorization `M = U * V`. -/
def echelonLeftFactor {F : Type*} [Field F] [DecidableEq F] {a b : Nat}
    (M : Matrix (Fin a) (Fin b) F) :
    Matrix (Fin a) (Fin (echelonBasisOfMat M).length) F :=
  fun i k => basisCoords (echelonBasisOfMat M) (M.row i) k
/-- Right factor `V : Matrix (Fin (echelonBasisOfMat M).length) (Fin b) F` of the computable
rank factorization `M = U * V`. -/
def echelonRightFactor {F : Type*} [Field F] [DecidableEq F] {a b : Nat}
    (M : Matrix (Fin a) (Fin b) F) :
    Matrix (Fin (echelonBasisOfMat M).length) (Fin b) F :=
  basisMat (echelonBasisOfMat M)
/-- **Computable Echelon Rank Factorization (`echelon_rank_factorization_spec`):**
For every `a × b` matrix `M` over `[Field F]`, `M = echelonLeftFactor M * echelonRightFactor M`
and `(echelonBasisOfMat M).length = M.rank`. -/
theorem echelon_rank_factorization_spec {F : Type*} [Field F] [DecidableEq F] {a b : Nat}
    (M : Matrix (Fin a) (Fin b) F) :
    M = echelonLeftFactor M * echelonRightFactor M ∧
    (echelonBasisOfMat M).length = M.rank := by
  have hrow_in : ∀ i : Fin a, InVecSpan (basisVecs (echelonBasisOfMat M)) (M.row i) := fun i => by
    unfold echelonBasisOfMat; rw [inVecSpan_foldl_insertVec_iff _ validBasis_nil]
    exact inVecSpan_mem (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
  set B := echelonBasisOfMat M; have hB : ValidBasis B := validBasis_echelonBasisOfMat M
  have hfac : M = echelonLeftFactor M * echelonRightFactor M := by
    ext i q; rw [Matrix.mul_apply]; exact ((reconstruct_vec_via_basisMat hB (hrow_in i)).1 q).symm
  refine ⟨hfac, ?_⟩
  have hle1 : M.rank ≤ B.length := by
    rw [hfac]
    exact le_trans (Matrix.rank_mul_le_left _ _)
      (by simpa using Matrix.rank_le_card_width (echelonLeftFactor M))
  have hB_sub : Submodule.span F (Set.range (echelonRightFactor M).row) ≤
      Submodule.span F (Set.range M.row) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    have hk_mem : (B[k.val]).2 ∈ basisVecs (echelonBasisOfMat M) := by
      simp only [basisVecs, List.mem_map]; exact ⟨B[k.val], List.getElem_mem k.isLt, rfl⟩
    have hk_span : InVecSpan (((List.finRange a).map fun i => M.row i) ++ []) (B[k.val]).2 :=
      (inVecSpan_foldl_insertVec_iff _ validBasis_nil _).mp (inVecSpan_mem hk_mem)
    rw [List.append_nil, inVecSpan_iff_mem_submodule_span] at hk_span
    refine Submodule.span_mono ?_ hk_span
    rintro _ hmem
    rcases List.mem_map.mp hmem with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
  have hli : LinearIndependent F (echelonRightFactor M).row := hB.linearIndependent
  have hle2 : B.length ≤ M.rank := by
    rw [M.rank_eq_finrank_span_row]
    have hcard : Module.finrank F (Submodule.span F (Set.range (echelonRightFactor M).row)) =
        B.length := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    rw [← hcard]; exact Submodule.finrank_mono hB_sub
  exact le_antisymm hle2 hle1
/-- Core matrix `abpSopCoreMat A = basisMat B_L * (basisMat B_R)ᵀ` computed from
`razShpilkaLayerBases` on `A` at layer `d₁` and on `abpReverse A` at layer `d₂`. -/
def abpSopCoreMat {F : Type*} [Field F] [DecidableEq F] {n d₁ d₂ W : Nat}
    (A : HomogNCABP F n (d₁ + d₂) W) :
    Matrix (Fin (razShpilkaLayerBases A d₁ (Nat.le_add_right d₁ d₂)).length)
      (Fin (razShpilkaLayerBases (abpReverse A) d₂ (Nat.le_add_left d₂ d₁)).length) F :=
  basisMat (razShpilkaLayerBases A d₁ (Nat.le_add_right d₁ d₂)) *
    (basisMat (razShpilkaLayerBases (abpReverse A) d₂ (Nat.le_add_left d₂ d₁)))ᵀ
/-- Number of extracted `SOP` summands `abpSopRank A ≤ W`. -/
def abpSopRank {F : Type*} [Field F] [DecidableEq F] {n d₁ d₂ W : Nat}
    (A : HomogNCABP F n (d₁ + d₂) W) : Nat :=
  (echelonBasisOfMat (abpSopCoreMat A)).length
/-- **Explicit Width-`W` Prefix Factor ABP (`abpSopFactorLeft`, `Theorem 4.2(b)`):**
Keeps layers `0 .. d₁ - 1` and `startVec` of `A`, and sets `acceptVec := fun q => (C_L * U) q i` (`C_L U e_i`). -/
def abpSopFactorLeft {F : Type*} [Field F] [DecidableEq F] {n d₁ d₂ W : Nat}
    (A : HomogNCABP F n (d₁ + d₂) W) (i : Fin (abpSopRank A)) :
    HomogNCABP F n d₁ W where
  startVec := A.startVec
  layerWeight := fun t a => A.layerWeight ⟨t.val, by omega⟩ a
  acceptVec := fun q =>
    (pivotBasisRightInv (razShpilkaLayerBases A d₁ (Nat.le_add_right d₁ d₂)) *
      echelonLeftFactor (abpSopCoreMat A)) q i
/-- **Explicit Width-`W` Suffix Factor ABP (`abpSopFactorRight`, `Theorem 4.2(b)`):**
Keeps layers `d₁ .. d₁ + d₂ - 1` and `acceptVec` of `A`, and sets
`startVec := fun q => (C_R * Vᵀ) q i` (`C_R Vᵀ e_i`). -/
def abpSopFactorRight {F : Type*} [Field F] [DecidableEq F] {n d₁ d₂ W : Nat}
    (A : HomogNCABP F n (d₁ + d₂) W) (i : Fin (abpSopRank A)) :
    HomogNCABP F n d₂ W where
  startVec := fun q =>
    (pivotBasisRightInv (razShpilkaLayerBases (abpReverse A) d₂ (Nat.le_add_left d₂ d₁)) *
      (echelonRightFactor (abpSopCoreMat A))ᵀ) q i
  layerWeight := fun t a => A.layerWeight ⟨d₁ + t.val, by omega⟩ a
  acceptVec := A.acceptVec
/-- Helper: `(FreeMonoid.toList w).length = w.length`. -/
theorem freeMonoid_toList_length_eq {α : Type*} (w : FreeMonoid α) :
    (FreeMonoid.toList w).length = w.length := by
  induction w using FreeMonoid.recOn with
  | one => rfl
  | of_mul a x ih => simp [ih, Nat.add_comm]
/-- Helper: every `w : FreeMonoid (Fin n)` of length `t` equals `FreeMonoid.ofList (List.ofFn u)`
for some `u : Fin t → Fin n`. -/
theorem exists_ofFn_eq_toList_of_length {n t : Nat} (w : FreeMonoid (Fin n))
    (hw : w.length = t) :
    ∃ u : Fin t → Fin n, FreeMonoid.ofList (List.ofFn u) = w := by
  have hlen : (FreeMonoid.toList w).length = t := (freeMonoid_toList_length_eq w).trans hw
  refine ⟨fun i => (FreeMonoid.toList w).get ⟨i.val, by omega⟩, ?_⟩
  have hof : List.ofFn (fun i : Fin t => (FreeMonoid.toList w).get ⟨i.val, by omega⟩) =
      FreeMonoid.toList w := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i _ _; simp
  rw [hof, FreeMonoid.ofList_toList]
/-- **`Theorem 4.2(b)` Constructive Width-`W` ABP `SOP` & Factor Extraction
(`theorem4_2b_explicit_abp_sop_extraction`):**
Given any width-`W` homogeneous `ABP` `A : HomogNCABP F n (d₁ + d₂) W` over `[Field F]`:
1. `abpSopRank A = (abpSopCoreMat A).rank = (nisanSplitMat A.evalFormal d₁ d₂).rank =
(nisanMat A.evalFormal (d₁ + d₂) d₁).rank ≤ W`;
2. The `r := abpSopRank A` computable width-`W` prefix and suffix `ABP`s
`G_i := abpSopFactorLeft A i` (`HomogNCABP F n d₁ W`) and
`H_i := abpSopFactorRight A i` (`HomogNCABP F n d₂ W`) satisfy
`A.evalFormal = ∑ i : Fin r, G_i.evalFormal * H_i.evalFormal`;
3. For every `k : Nat`, `HasSOP A.evalFormal d₁ d₂ k ↔ abpSopRank A ≤ k`; in particular, when
`abpSopRank A = 1`, `(G_0, H_0)` are exact width-`W` homogeneous `ABP` factors of `A`. -/
theorem theorem4_2b_explicit_abp_sop_extraction {F : Type*} [Field F] [DecidableEq F]
    {n d₁ d₂ W : Nat} (A : HomogNCABP F n (d₁ + d₂) W) :
    abpSopRank A ≤ W ∧
    abpSopRank A = (abpSopCoreMat A).rank ∧
    (abpSopCoreMat A).rank = (nisanSplitMat A.evalFormal d₁ d₂).rank ∧
    (abpSopCoreMat A).rank = (nisanMat A.evalFormal (d₁ + d₂) d₁).rank ∧
    A.evalFormal = ∑ i : Fin (abpSopRank A),
      (abpSopFactorLeft A i).evalFormal * (abpSopFactorRight A i).evalFormal ∧
    (∀ k : Nat, HasSOP A.evalFormal d₁ d₂ k ↔ abpSopRank A ≤ k) := by
  set hd₁ : d₁ ≤ d₁ + d₂ := Nat.le_add_right d₁ d₂; set hd₂ : d₂ ≤ d₁ + d₂ := Nat.le_add_left d₂ d₁
  set B_L := razShpilkaLayerBases A d₁ hd₁; set B_R := razShpilkaLayerBases (abpReverse A) d₂ hd₂
  have hBL : ValidBasis B_L := validBasis_razShpilkaLayerBases A d₁ hd₁
  have hBR : ValidBasis B_R := validBasis_razShpilkaLayerBases (abpReverse A) d₂ hd₂
  set C_L := pivotBasisRightInv B_L; set C_R := pivotBasisRightInv B_R
  set M_core := abpSopCoreMat A; obtain ⟨hUV, hr_eq⟩ := echelon_rank_factorization_spec M_core
  set U := echelonLeftFactor M_core; set V := echelonRightFactor M_core
  have hr_le_W : abpSopRank A ≤ W :=
    le_trans (validBasis_echelonBasisOfMat M_core).length_le hBR.length_le
  let P_full : Matrix (Fin d₁ → Fin n) (Fin W) F :=
    fun u q => abpPropagatePrefix A 0 (List.ofFn u) (by simp) A.startVec q
  let Q_full : Matrix (Fin d₂ → Fin n) (Fin W) F :=
    fun v q => abpPropagatePrefix (abpReverse A) 0 (List.ofFn v).reverse (by simp)
      (abpReverse A).startVec q
  have hN_eq_PQ : nisanSplitMat A.evalFormal d₁ d₂ = P_full * Q_fullᵀ := by
    ext u v; simp only [nisanSplitMat, ncCoeff_homogNCABP_evalFormal]
    have hlen : (List.ofFn u ++ List.ofFn v).length = d₁ + d₂ := by simp
    simp only [hlen, ↓reduceDIte]
    rw [abpPropagatePrefix_append A (List.ofFn u) (List.ofFn v) 0 (by simp),
      dotVec_abpPropagatePrefix_eq_suffix]
    have hQ : Q_full v = abpPropagateSuffix A (0 + (List.ofFn u).length) (List.ofFn v)
        (by simp) A.acceptVec := by
      change abpPropagatePrefix (abpReverse A) 0 (List.ofFn v).reverse (by simp) A.acceptVec = _
      rw [abpPropagatePrefix_reverse_eq_suffix A (List.ofFn v) (by simp) A.acceptVec]
      exact abpPropagateSuffix_congr A _ _ (by simp) rfl A.acceptVec
    rw [← hQ]
    rfl
  have hP_span : ∀ u : Fin d₁ → Fin n, InVecSpan (basisVecs B_L) (P_full u) := fun u => by
    have hinv := (raz_shpilka_basis_invariant_elem A d₁ hd₁).1
      (FreeMonoid.ofList (List.ofFn u))
      (by rw [← freeMonoid_toList_length_eq]; simp)
    rwa [layerStateVec_ofList_eq A hd₁ (List.ofFn u) (by simp)] at hinv
  have hQ_span : ∀ v : Fin d₂ → Fin n, InVecSpan (basisVecs B_R) (Q_full v) := fun v => by
    have hinv := (raz_shpilka_basis_invariant_elem (abpReverse A) d₂ hd₂).1
      (FreeMonoid.ofList (List.ofFn v).reverse)
      (by rw [← freeMonoid_toList_length_eq]; simp)
    rwa [layerStateVec_ofList_eq (abpReverse A) hd₂ (List.ofFn v).reverse (by simp)] at hinv
  have hP_fac : P_full = (P_full * C_L) * basisMat B_L := by
    ext u q; obtain ⟨h1, h2⟩ := reconstruct_vec_via_basisMat hBL (hP_span u); rw [Matrix.mul_apply]
    symm
    calc ∑ i : Fin B_L.length, (P_full * C_L) u i * basisMat B_L i q
        = ∑ i : Fin B_L.length, basisCoords B_L (P_full u) i * basisMat B_L i q := by
          refine Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_apply, h2 i]
      _ = P_full u q := h1 q
  have hQ_fac : Q_full = (Q_full * C_R) * basisMat B_R := by
    ext v q; obtain ⟨h1, h2⟩ := reconstruct_vec_via_basisMat hBR (hQ_span v); rw [Matrix.mul_apply]
    symm
    calc ∑ j : Fin B_R.length, (Q_full * C_R) v j * basisMat B_R j q
        = ∑ j : Fin B_R.length, basisCoords B_R (Q_full v) j * basisMat B_R j q := by
          refine Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_apply, h2 j]
      _ = Q_full v q := h1 q
  have hN_core : nisanSplitMat A.evalFormal d₁ d₂ =
      (P_full * C_L) * M_core * (Q_full * C_R)ᵀ := by
    rw [hN_eq_PQ]
    nth_rw 1 [hP_fac, hQ_fac]
    simp only [M_core, abpSopCoreMat, Matrix.transpose_mul, Matrix.mul_assoc]; rfl
  have hrank_le : (nisanSplitMat A.evalFormal d₁ d₂).rank ≤ M_core.rank := by
    rw [hN_core]; exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
  have extract_D : ∀ {d_k : Nat} (A' : HomogNCABP F n (d₁ + d₂) W) (hd_k : d_k ≤ d₁ + d₂)
      (P' : Matrix (Fin d_k → Fin n) (Fin W) F)
      (_ : ∀ u : Fin d_k → Fin n,
        P' u = fun q => abpPropagatePrefix A' 0 (List.ofFn u) (by simp; omega) A'.startVec q),
      ∃ D : Matrix (Fin (razShpilkaLayerBases A' d_k hd_k).length) (Fin d_k → Fin n) F,
        basisMat (razShpilkaLayerBases A' d_k hd_k) = D * P' := by
    intro d_k A' hd_k P' hP'
    classical
    set B' := razShpilkaLayerBases A' d_k hd_k
    have hrow_span : ∀ i : Fin B'.length,
        (basisMat B').row i ∈ Submodule.span F (Set.range P'.row) := fun i => by
      have hmem : (B'[i.val]).2 ∈ basisVecs B' := by
        simp only [basisVecs, List.mem_map]; exact ⟨B'[i.val], List.getElem_mem i.isLt, rfl⟩
      obtain ⟨ws, hws_len, hspan⟩ := (raz_shpilka_basis_invariant_elem A' d_k hd_k).2 _ hmem
      rw [inVecSpan_iff_mem_submodule_span] at hspan
      refine Submodule.span_mono ?_ hspan
      rintro _ hx
      rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩; obtain ⟨u, rfl⟩ := exists_ofFn_eq_toList_of_length w (hws_len w hw)
      refine ⟨u, ?_⟩
      ext q; rw [Matrix.row_apply, hP' u]
      exact (congrFun (layerStateVec_ofList_eq A' hd_k (List.ofFn u) (by simp)) q).symm
    have hex : ∀ i : Fin B'.length, ∃ α : (Fin d_k → Fin n) → F,
        (∑ u : Fin d_k → Fin n, α u • P'.row u) = (basisMat B').row i := fun i =>
      Submodule.mem_span_range_iff_exists_fun F |>.mp (hrow_span i)
    choose D hD using hex
    refine ⟨D, ?_⟩
    ext i q; change basisMat B' i q = ∑ u : Fin d_k → Fin n, D i u * P' u q
    have hval := congrFun (hD i).symm q; simpa [Matrix.row_apply] using hval
  obtain ⟨D_L, hDL⟩ := extract_D A hd₁ P_full (fun _ => rfl)
  obtain ⟨D_R, hDR⟩ := extract_D (abpReverse A) hd₂
    (fun v q => abpPropagatePrefix (abpReverse A) 0 (List.ofFn v) (by simp)
      (abpReverse A).startVec q)
    (fun _ => rfl)
  have hQ_perm : (fun v q =>
      abpPropagatePrefix (abpReverse A) 0 (List.ofFn v) (by simp) (abpReverse A).startVec q) =
      Q_full.submatrix (fun v : Fin d₂ → Fin n => fun j : Fin d₂ =>
        v ⟨d₂ - 1 - j.val, by omega⟩) id := by
    ext v q
    have hrev_ofFn : (List.ofFn fun j : Fin d₂ => v ⟨d₂ - 1 - j.val, by omega⟩).reverse =
        List.ofFn v := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        have hk_lt : k < d₂ := by simpa using hk2
        rw [List.getElem_reverse]; simp only [List.length_ofFn, List.getElem_ofFn]; congr 1; ext; dsimp; omega
    exact congrFun (abpPropagatePrefix_congr (abpReverse A) _ _ rfl hrev_ofFn.symm _) q
  let revPerm : Matrix (Fin d₂ → Fin n) (Fin d₂ → Fin n) F :=
    fun v w => if (fun j : Fin d₂ => v ⟨d₂ - 1 - j.val, by omega⟩) = w then 1 else 0
  have hsub_mul : Q_full.submatrix (fun v : Fin d₂ → Fin n => fun j : Fin d₂ =>
      v ⟨d₂ - 1 - j.val, by omega⟩) id = revPerm * Q_full := by
    ext v q
    rw [Matrix.mul_apply, Finset.sum_eq_single (fun j : Fin d₂ => v ⟨d₂ - 1 - j.val, by omega⟩)]
    · simp [revPerm]
    · intro w _ hne
      have hne' : (fun j : Fin d₂ => v ⟨d₂ - 1 - j.val, by omega⟩) ≠ w := hne.symm
      simp [revPerm, hne']
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hM_from_N : M_core = D_L * nisanSplitMat A.evalFormal d₁ d₂ * (D_R * revPerm)ᵀ := by
    dsimp only [M_core, abpSopCoreMat]; change basisMat B_L * (basisMat B_R)ᵀ = _
    rw [hDL, hDR, hQ_perm, hsub_mul, hN_eq_PQ]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hrank_ge : M_core.rank ≤ (nisanSplitMat A.evalFormal d₁ d₂).rank := by
    rw [hM_from_N]; exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
  have hrank_eq : M_core.rank = (nisanSplitMat A.evalFormal d₁ d₂).rank :=
    le_antisymm hrank_ge hrank_le
  have hA_homog : IsHomogNCPoly (d₁ + d₂) A.evalFormal := by
    intro w hw; rw [ncCoeff_homogNCABP_evalFormal] at hw
    by_contra hne; simp [hne] at hw
  have hG_homog : ∀ i : Fin (abpSopRank A), IsHomogNCPoly d₁ (abpSopFactorLeft A i).evalFormal := by
    intro i w hw; rw [ncCoeff_homogNCABP_evalFormal] at hw
    by_contra hne; simp [hne] at hw
  have hH_homog : ∀ i : Fin (abpSopRank A), IsHomogNCPoly d₂ (abpSopFactorRight A i).evalFormal := by
    intro i w hw; rw [ncCoeff_homogNCABP_evalFormal] at hw
    by_contra hne; simp [hne] at hw
  have hG_coeff : ∀ (i : Fin (abpSopRank A)) (u : Fin d₁ → Fin n),
      ncCoeff (List.ofFn u) (abpSopFactorLeft A i).evalFormal = (P_full * (C_L * U)) u i := by
    intro i u; rw [ncCoeff_homogNCABP_evalFormal]
    have hlen : (List.ofFn u).length = d₁ := List.length_ofFn; simp only [hlen, ↓reduceDIte]
    have hpref : ∀ (w : List (Fin n)) (s : Nat) (hw : s + w.length ≤ d₁) (vec : Fin W → F),
        abpPropagatePrefix (abpSopFactorLeft A i) s w hw vec =
          abpPropagatePrefix A s w (by omega) vec := by
      intro w; induction w with
      | nil => intro _ _ _; rfl
      | cons a tl ih => intro s hw vec; simp only [abpPropagatePrefix]; exact ih (s + 1) _ _
    rw [hpref (List.ofFn u) 0 (by simp)]
    rfl
  have hH_coeff : ∀ (i : Fin (abpSopRank A)) (v : Fin d₂ → Fin n),
      ncCoeff (List.ofFn v) (abpSopFactorRight A i).evalFormal = (Q_full * (C_R * Vᵀ)) v i := by
    intro i v; rw [ncCoeff_homogNCABP_evalFormal]
    have hlen : (List.ofFn v).length = d₂ := List.length_ofFn; simp only [hlen, ↓reduceDIte]
    rw [dotVec_abpPropagatePrefix_eq_suffix]
    have hsuff : ∀ (w : List (Fin n)) (s : Nat) (hw : s + w.length ≤ d₂),
        abpPropagateSuffix (abpSopFactorRight A i) s w hw A.acceptVec =
          abpPropagateSuffix A (d₁ + s) w (by omega) A.acceptVec := by
      intro w; induction w with
      | nil => intro _ _; rfl
      | cons a tl ih =>
        intro s hw; simp only [abpPropagateSuffix]
        have ih' := ih (s + 1) (by simp at hw ⊢; omega)
        ext u
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [ih']; rfl
    change HomogNCABP.dotVec (abpSopFactorRight A i).startVec
      (abpPropagateSuffix (abpSopFactorRight A i) 0 (List.ofFn v) (by simp) A.acceptVec) = _
    rw [hsuff (List.ofFn v) 0 (by simp)]
    have hQ : Q_full v = abpPropagateSuffix A (d₁ + 0) (List.ofFn v) (by simp) A.acceptVec := by
      change abpPropagatePrefix (abpReverse A) 0 (List.ofFn v).reverse (by simp) A.acceptVec = _
      rw [abpPropagatePrefix_reverse_eq_suffix A (List.ofFn v) (by simp) A.acceptVec]
      exact abpPropagateSuffix_congr A _ _ (by simp) rfl A.acceptVec
    rw [← hQ]; simp only [HomogNCABP.dotVec, abpSopFactorRight]
    refine Finset.sum_congr rfl fun q _ => mul_comm _ _
  have heval_eq : A.evalFormal = ∑ i : Fin (abpSopRank A),
      (abpSopFactorLeft A i).evalFormal * (abpSopFactorRight A i).evalFormal := by
    refine eq_of_isHomog_of_ncCoeff_ofFn hA_homog
      (isHomogNCPoly_sum Finset.univ _ fun i _ => isHomogNCPoly_mul (hG_homog i) (hH_homog i))
      fun w => ?_
    rw [list_ofFn_split_add w, ncCoeff_sum]
    set u : Fin d₁ → Fin n := fun j => w (Fin.castAdd d₂ j)
    set v : Fin d₂ → Fin n := fun j => w (Fin.natAdd d₁ j)
    change nisanSplitMat A.evalFormal d₁ d₂ u v = _
    have hmat_uv : nisanSplitMat A.evalFormal d₁ d₂ =
        (P_full * (C_L * U)) * (Q_full * (C_R * Vᵀ))ᵀ := by
      calc nisanSplitMat A.evalFormal d₁ d₂
          = (P_full * C_L) * M_core * (Q_full * C_R)ᵀ := hN_core
        _ = (P_full * C_L) * (U * V) * (Q_full * C_R)ᵀ := by congr 2
        _ = (P_full * (C_L * U)) * (Q_full * (C_R * Vᵀ))ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hmat_uv, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm := nisanSplitMat_mul_homog (hG_homog i) (hH_homog i) u v; dsimp only [nisanSplitMat] at hm
    rw [hm, hG_coeff i u, hH_coeff i v]; rfl
  refine ⟨hr_le_W, hr_eq, hrank_eq,
    hrank_eq.trans (nisanSplitMat_rank_eq_nisanMat_rank A.evalFormal d₁ d₂),
    heval_eq, fun k => ?_⟩
  rw [(hasSOP_iff_nisanMat_rank_le hA_homog).1, ← hrank_eq, ← hr_eq]
  rfl
/-- Concrete width-`2`, degree-`2` reducible `HomogNCABP` computing `(x_0 + x_1)(x_0 + x_1)`. -/
def witnessReducibleABP2 (F : Type*) [Field F] : HomogNCABP F 2 (1 + 1) 2 where
  startVec := ![1, 0]
  layerWeight := fun t _ u v =>
    if t.val = 0 then (if u.val = 0 ∧ v.val = 1 then 1 else 0)
    else (if u.val = 1 ∧ v.val = 1 then 1 else 0)
  acceptVec := ![0, 1]
/-- Over every `[Field F]` (`ℚ`, `ZMod 2`, `ZMod 3`, `ZMod 5`), `witnessReducibleABP2 F` has
`abpSopRank = 1` and `theorem4_2b_explicit_abp_sop_extraction` extracts exact width-`2` linear
factors `(G_0, H_0)` multiplying to `(witnessReducibleABP2 F).evalFormal ≠ 0`. -/
theorem witnessReducibleABP2_extracts_rank_one_factors (F : Type*) [Field F] [DecidableEq F] :
    abpSopRank (witnessReducibleABP2 F) = 1 ∧ (witnessReducibleABP2 F).evalFormal ≠ 0 ∧
    ∃ (G H : HomogNCABP F 2 1 2), (witnessReducibleABP2 F).evalFormal = G.evalFormal * H.evalFormal := by
  obtain ⟨_, _, _, _, heval, hiff⟩ := theorem4_2b_explicit_abp_sop_extraction (witnessReducibleABP2 F)
  have hcoeff : ncCoeff [0, 0] (witnessReducibleABP2 F).evalFormal = 1 := by
    rw [ncCoeff_homogNCABP_evalFormal]; have hlen : ([0, 0] : List (Fin 2)).length = 1 + 1 := rfl
    simp only [hlen, ↓reduceDIte, abpPropagatePrefix, HomogNCABP.stepRow, HomogNCABP.dotVec,
      witnessReducibleABP2, Fin.sum_univ_two, Fin.isValue]; simp
  have hne0 : (witnessReducibleABP2 F).evalFormal ≠ 0 := fun h0 =>
    one_ne_zero (by have hc := congrArg (ncCoeff [0, 0]) h0; rwa [hcoeff, ncCoeff_zero] at hc)
  have hge1 : 1 ≤ abpSopRank (witnessReducibleABP2 F) := by
    by_contra hlt; have : IsEmpty (Fin (abpSopRank (witnessReducibleABP2 F))) := ⟨fun i => by have := i.isLt; omega⟩
    rw [Fintype.sum_empty] at heval; exact hne0 heval
  have hSOP1 : HasSOP (witnessReducibleABP2 F).evalFormal 1 1 1 := by
    let l : NCPoly F 2 := ncVar F 0 + ncVar F 1
    have hl_hom : IsHomogNCPoly 1 l := isHomogNCPoly_add
      (by simpa [ncVar] using isHomogNCPoly_ncMonomial [(0 : Fin 2)] (1 : F))
      (by simpa [ncVar] using isHomogNCPoly_ncMonomial [(1 : Fin 2)] (1 : F))
    have hl_c : ∀ x : Fin 1 → Fin 2, ncCoeff (List.ofFn x) l = 1 := fun x => by
      change ncCoeff [x 0] (ncVar F 0 + ncVar F 1) = 1; rw [ncCoeff_add, ncCoeff_ncVar, ncCoeff_ncVar]
      generalize x 0 = x0; fin_cases x0 <;> simp
    refine ⟨fun _ => l, fun _ => l, fun _ => ⟨hl_hom, hl_hom⟩, ?_⟩
    have hA_hom : IsHomogNCPoly 2 (witnessReducibleABP2 F).evalFormal := fun w hw => by
      rw [ncCoeff_homogNCABP_evalFormal] at hw; by_contra h; simp [h] at hw
    refine eq_of_isHomog_of_ncCoeff_ofFn hA_hom
      (isHomogNCPoly_sum Finset.univ _ fun _ _ => isHomogNCPoly_mul hl_hom hl_hom) fun w => ?_
    rw [Fin.sum_univ_one, list_ofFn_split_add (d₁ := 1) (d₂ := 1) w]
    set u : Fin 1 → Fin 2 := fun j => w (Fin.castAdd 1 j); set v : Fin 1 → Fin 2 := fun j => w (Fin.natAdd 1 j)
    have hm := nisanSplitMat_mul_homog hl_hom hl_hom u v; dsimp only [nisanSplitMat] at hm
    rw [hm, hl_c u, hl_c v, mul_one, ncCoeff_homogNCABP_evalFormal]
    simp only [show List.ofFn u ++ List.ofFn v = [u 0, v 0] from rfl,
      show ([u 0, v 0] : List (Fin 2)).length = 1 + 1 from rfl, ↓reduceDIte,
      abpPropagatePrefix, HomogNCABP.stepRow, HomogNCABP.dotVec, witnessReducibleABP2, Fin.sum_univ_two, Fin.isValue]
    simp
  have hr1 : abpSopRank (witnessReducibleABP2 F) = 1 := le_antisymm ((hiff 1).mp hSOP1) hge1
  refine ⟨hr1, hne0, abpSopFactorLeft (witnessReducibleABP2 F) ⟨0, by omega⟩,
    abpSopFactorRight (witnessReducibleABP2 F) ⟨0, by omega⟩, ?_⟩
  rw [heval, Finset.sum_eq_single ⟨0, by omega⟩]
  · intro j _ hne; exfalso; apply hne; ext; omega
  · intro h0; exact absurd (Finset.mem_univ _) h0
/-! ## Section 3: `Theorem 4.2(c)` `C_=L` & `Mod_p L` Bilinear `SOP`, `3`-Tensor Rank, & Sparsity -/
/-- Homogeneous degree-`2` bilinear noncommutative polynomial
`matToBilinearNCPoly A = ∑_{i < m, j < m'} A_{i, j} x_i x_j` on `max m m'` variables. -/
noncomputable def matToBilinearNCPoly {F : Type*} [Semiring F] {m m' : Nat}
    (A : Matrix (Fin m) (Fin m') F) : NCPoly F (max m m') :=
  ∑ i : Fin m, ∑ j : Fin m',
    ncMonomial [⟨i.val, lt_of_lt_of_le i.isLt (le_max_left m m')⟩,
      ⟨j.val, lt_of_lt_of_le j.isLt (le_max_right m m')⟩] (A i j)
/-- `matToBilinearNCPoly A` is homogeneous of degree `2`. -/
theorem matToBilinearNCPoly_isHomog {F : Type*} [Semiring F] {m m' : Nat}
    (A : Matrix (Fin m) (Fin m') F) : IsHomogNCPoly 2 (matToBilinearNCPoly A) := by
  refine isHomogNCPoly_sum Finset.univ _ fun i _ =>
    isHomogNCPoly_sum Finset.univ _ fun j _ => ?_
  simpa using isHomogNCPoly_ncMonomial
    [⟨i.val, lt_of_lt_of_le i.isLt (le_max_left m m')⟩,
      ⟨j.val, lt_of_lt_of_le j.isLt (le_max_right m m')⟩] (A i j)
/-- Exact coefficient lookup on `matToBilinearNCPoly A` at `[a, b]`. -/
theorem ncCoeff_matToBilinearNCPoly_pair {F : Type*} [Semiring F] {m m' : Nat}
    (A : Matrix (Fin m) (Fin m') F) (a b : Fin (max m m')) :
    ncCoeff [a, b] (matToBilinearNCPoly A) =
      if ha : a.val < m then if hb : b.val < m' then A ⟨a.val, ha⟩ ⟨b.val, hb⟩ else 0 else 0 := by
  unfold matToBilinearNCPoly; simp only [ncCoeff_sum, ncCoeff_ncMonomial]
  have hp : ∀ (i : Fin m) (j : Fin m'),
      ([⟨i.val, lt_of_lt_of_le i.isLt (le_max_left m m')⟩,
        ⟨j.val, lt_of_lt_of_le j.isLt (le_max_right m m')⟩] : List (Fin (max m m'))) = [a, b] ↔
        i.val = a.val ∧ j.val = b.val := fun i j => by simp [Fin.ext_iff]
  simp_rw [hp]
  by_cases ha : a.val < m
  · simp only [ha, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨a.val, ha⟩]
    · by_cases hb : b.val < m'
      · simp only [hb, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨b.val, hb⟩]
        · simp
        · intro j _ hj; simp; intro h; exact absurd (Fin.ext h) hj
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · simp only [hb, ↓reduceDIte]; apply Finset.sum_eq_zero; intro j _
        simp; intro h; exact absurd (h ▸ j.isLt) hb
    · intro i _ hi; apply Finset.sum_eq_zero; intro j _
      simp; intro h _; exact absurd (Fin.ext h) hi
    · intro h0; exact absurd (Finset.mem_univ _) h0
  · simp only [ha, ↓reduceDIte]; apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
    simp; intro h _; exact absurd (h ▸ i.isLt) ha
/-- Exact rank identity `(nisanSplitMat (matToBilinearNCPoly A) 1 1).rank = A.rank` and
`HasSOP (matToBilinearNCPoly A) 1 1 k ↔ A.rank ≤ k` over every field `F`. -/
theorem hasSOP_matToBilinearNCPoly_iff {F : Type*} [Field F] {m m' k : Nat}
    (A : Matrix (Fin m) (Fin m') F) :
    (nisanSplitMat (matToBilinearNCPoly A) 1 1).rank = A.rank ∧
    (HasSOP (matToBilinearNCPoly A) 1 1 k ↔ A.rank ≤ k) := by
  set M := nisanSplitMat (matToBilinearNCPoly A) 1 1
  let L_pad : Matrix (Fin 1 → Fin (max m m')) (Fin m) F :=
    fun u i => if (u 0).val = i.val then 1 else 0
  let R_pad : Matrix (Fin m') (Fin 1 → Fin (max m m')) F :=
    fun j v => if j.val = (v 0).val then 1 else 0
  have hM_eq : M = L_pad * A * R_pad := by
    ext u v; have huv : List.ofFn u ++ List.ofFn v = [u 0, v 0] := rfl
    change ncCoeff (List.ofFn u ++ List.ofFn v) (matToBilinearNCPoly A) = _
    rw [huv, ncCoeff_matToBilinearNCPoly_pair, Matrix.mul_apply]
    by_cases hu : (u 0).val < m
    · by_cases hv : (v 0).val < m'
      · simp only [hu, hv, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨(v 0).val, hv⟩]
        · simp only [R_pad, ↓reduceIte, mul_one, Matrix.mul_apply]
          rw [Finset.sum_eq_single ⟨(u 0).val, hu⟩]
          · simp [L_pad]
          · intro i _ hi
            have hne : (u 0).val ≠ i.val := fun h => hi (Fin.ext h.symm)
            simp [L_pad, hne]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro j _ hj
          have hne : j.val ≠ (v 0).val := fun h => hj (Fin.ext h)
          simp [R_pad, hne]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · simp only [hu, hv, ↓reduceDIte]
        symm; apply Finset.sum_eq_zero; intro j _
        have hne : j.val ≠ (v 0).val := fun h => hv (h ▸ j.isLt)
        simp [R_pad, hne]
    · simp only [hu, ↓reduceDIte]
      symm; apply Finset.sum_eq_zero; intro j _
      have hL0 : (L_pad * A) u j = 0 := by
        rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro i _
        have hne : (u 0).val ≠ i.val := fun h => hu (h ▸ i.isLt)
        simp [L_pad, hne]
      rw [hL0, zero_mul]
  have hle : M.rank ≤ A.rank := by
    rw [hM_eq]; exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
  let embL : Fin m → (Fin 1 → Fin (max m m')) :=
    fun i _ => ⟨i.val, lt_of_lt_of_le i.isLt (le_max_left m m')⟩
  let embR : Fin m' → (Fin 1 → Fin (max m m')) :=
    fun j _ => ⟨j.val, lt_of_lt_of_le j.isLt (le_max_right m m')⟩
  have hA_sub : M.submatrix embL embR = A := by
    ext i j; change ncCoeff [⟨i.val, _⟩, ⟨j.val, _⟩] (matToBilinearNCPoly A) = A i j
    rw [ncCoeff_matToBilinearNCPoly_pair]; simp [i.isLt, j.isLt]
  have hge : A.rank ≤ M.rank := by
    rw [← hA_sub]; exact PNP.Mulmuley87ArbitraryFieldRankNC2.rank_submatrix_le_general M embL embR
  have hrank : M.rank = A.rank := le_antisymm hle hge
  refine ⟨hrank, ?_⟩
  rw [(hasSOP_iff_nisanMat_rank_le (matToBilinearNCPoly_isHomog A)).1, hrank]
/-- **`Theorem 4.2(c)` Zero-Black-Box Rational Bilinear `SOP_k` in `C_=L` & `AC⁰(C_=L)`
(`theorem4_2c_bilinear_sop_rat_in_ceqL`):**
Anchored directly into `PNP.BDHM92ModpLAndABO99CeqLRank.abo99_rank_threshold_coCeqL` and
`abo99_exact_rank_ceqL_and_coCeqL`: for every `GapLClass G` containing Mulmuley's integer
characteristic-polynomial coefficients and `2 * (k + 1) ≤ m + m'`,
1. `HasSOP (matToBilinearNCPoly (A.map (Int.castRingHom ℚ))) 1 1 k` lies in `InCeqL G` (`C_=L`);
2. `¬ HasSOP (matToBilinearNCPoly (A.map (Int.castRingHom ℚ))) 1 1 k` lies in `InCoCeqL G`;
3. Exact minimal `SOP` width `= k` lies in `InCeqLAndCoCeqL G` (depth-two `AC⁰(C_=L)`). -/
theorem theorem4_2c_bilinear_sop_rat_in_ceqL {m m' : Nat}
    (G : PNP.BDHM92ModpLAndABO99CeqLRank.GapLClass (Matrix (Fin m) (Fin m') ℤ))
    (hG : PNP.BDHM92ModpLAndABO99CeqLRank.ContainsMulmuleyCoeffs G)
    (k : Nat) (hk : 2 * (k + 1) ≤ m + m') :
    PNP.BDHM92ModpLAndABO99CeqLRank.InCeqL G
      (fun A => HasSOP (matToBilinearNCPoly (A.map (Int.castRingHom ℚ))) 1 1 k) ∧
    PNP.BDHM92ModpLAndABO99CeqLRank.InCoCeqL G
      (fun A => ¬ HasSOP (matToBilinearNCPoly (A.map (Int.castRingHom ℚ))) 1 1 k) ∧
    PNP.BDHM92ModpLAndABO99CeqLRank.InCeqLAndCoCeqL G
      (fun A => (nisanSplitMat (matToBilinearNCPoly (A.map (Int.castRingHom ℚ))) 1 1).rank = k) := by
  obtain ⟨f, hf, hfL⟩ :=
    PNP.BDHM92ModpLAndABO99CeqLRank.abo99_rank_threshold_coCeqL G hG (k + 1) hk
  have hexact :=
    PNP.BDHM92ModpLAndABO99CeqLRank.abo99_exact_rank_ceqL_and_coCeqL G hG k hk
  refine ⟨⟨f, hf, fun A => ?_⟩, ⟨f, hf, fun A => ?_⟩, ?_⟩
  · dsimp only
    rw [(hasSOP_matToBilinearNCPoly_iff _).2]; have hA := hfL A; dsimp only at hA
    constructor
    · intro hle
      by_contra hne
      have hge := hA.mpr hne; omega
    · intro h0
      by_contra hnot
      have hge : k + 1 ≤ (A.map (Int.castRingHom ℚ)).rank := by omega
      exact (hA.mp hge) h0
  · dsimp only; rw [(hasSOP_matToBilinearNCPoly_iff _).2, not_le, Nat.lt_iff_add_one_le]; exact hfL A
  · obtain ⟨f₁, f₂, hf₁, hf₂, hL⟩ := hexact
    refine ⟨f₁, f₂, hf₁, hf₂, fun A => ?_⟩
    dsimp only; rw [(hasSOP_matToBilinearNCPoly_iff (k := k) _).1]; exact hL A
/-- **`Theorem 4.2(c)` Zero-Black-Box Prime-Field Bilinear `SOP_k` in `Mod_p L`
(`theorem4_2c_bilinear_sop_zmod_in_modpL`):**
Anchored directly into `PNP.BDHM92ModpLAndABO99CeqLRank.bdhm92_rank_threshold_modpL` and
`modpL_compl`: for every prime `p` (`[Fact p.Prime]`) and `2 * (k + 1) ≤ m + m'`, both
`HasSOP (matToBilinearNCPoly (A.map (Int.castRingHom (ZMod p)))) 1 1 k` and its negation lie in
`InModpL G p` (`Mod_p L`). -/
theorem theorem4_2c_bilinear_sop_zmod_in_modpL {m m' : Nat}
    (G : PNP.BDHM92ModpLAndABO99CeqLRank.GapLClass (Matrix (Fin m) (Fin m') ℤ))
    (hG : PNP.BDHM92ModpLAndABO99CeqLRank.ContainsMulmuleyCoeffs G)
    (p : Nat) [Fact p.Prime] (k : Nat) (hk : 2 * (k + 1) ≤ m + m') :
    PNP.BDHM92ModpLAndABO99CeqLRank.InModpL G p
      (fun A => HasSOP (matToBilinearNCPoly (A.map (Int.castRingHom (ZMod p)))) 1 1 k) ∧
    PNP.BDHM92ModpLAndABO99CeqLRank.InModpL G p
      (fun A => ¬ HasSOP (matToBilinearNCPoly (A.map (Int.castRingHom (ZMod p)))) 1 1 k) := by
  have hge :=
    PNP.BDHM92ModpLAndABO99CeqLRank.bdhm92_rank_threshold_modpL G hG p (k + 1) hk
  have hnot : PNP.BDHM92ModpLAndABO99CeqLRank.InModpL G p
      (fun A => ¬ HasSOP (matToBilinearNCPoly (A.map (Int.castRingHom (ZMod p)))) 1 1 k) := by
    obtain ⟨f, hf, hL⟩ := hge
    refine ⟨f, hf, fun A => ?_⟩
    dsimp only; rw [(hasSOP_matToBilinearNCPoly_iff _).2, not_le, Nat.lt_iff_add_one_le]; exact hL A
  obtain ⟨g, hg, hgL⟩ := PNP.BDHM92ModpLAndABO99CeqLRank.modpL_compl G p hnot
  refine ⟨⟨g, hg, fun A => ?_⟩, hnot⟩
  dsimp only; have hA := hgL A; dsimp only at hA; rw [not_not] at hA; exact hA
/-- **Concrete Bit-Encoded `AO96` `InCeqL` Bilinear `SOP` Theorem
(`theorem4_2c_bit_encoded_nontrivial_sop_in_ao96_ceqL`):**
Anchored directly into `PNP.AO96GapLAndDeterminantEquiv.InCeqL` via
`PNP.GapLPLDetAllenderOgihara96Atlas.squareDet_in_gapL`: deciding whether the bit-encoded `n × n`
rational bilinear polynomial (`n ≥ 1`) admits a nontrivial `(n - 1)`-summand `SOP` decomposition
lies unconditionally in `PNP.AO96GapLAndDeterminantEquiv.InCeqL (fun n => n * n * n)`. -/
theorem theorem4_2c_bit_encoded_nontrivial_sop_in_ao96_ceqL :
    PNP.AO96GapLAndDeterminantEquiv.InCeqL (fun n => n * n * n)
      (fun n x => 1 ≤ n ∧
        HasSOP (matToBilinearNCPoly
          ((PNP.AO96PLBooleanClosureAndHierarchy.detMatrixFromBits n n (le_refl (n * n * n)) x).map
            (Int.castRingHom ℚ))) 1 1 (n - 1)) := by
  refine ⟨fun n x =>
      (PNP.AO96PLBooleanClosureAndHierarchy.detMatrixFromBits n n (le_refl (n * n * n)) x).det,
    PNP.GapLPLDetAllenderOgihara96Atlas.squareDet_in_gapL, fun n x => ?_⟩
  set Mℤ := PNP.AO96PLBooleanClosureAndHierarchy.detMatrixFromBits n n (le_refl (n * n * n)) x
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn1 : 1 ≤ n := hn
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    change (1 ≤ n ∧ HasSOP (matToBilinearNCPoly (Mℤ.map (Int.castRingHom ℚ))) 1 1 (n - 1)) ↔
      Mℤ.det = 0
    simp only [hn1, true_and, (hasSOP_matToBilinearNCPoly_iff _).2]
    have hdet_map : (Mℤ.map (Int.castRingHom ℚ)).det = (Mℤ.det : ℚ) :=
      PNP.BDHM92ModpLAndABO99CeqLRank.det_map_int (Int.castRingHom ℚ) Mℤ
    constructor
    · intro hle
      by_contra hne0
      have hne_q : (Mℤ.map (Int.castRingHom ℚ)).det ≠ 0 := by
        rw [hdet_map]; exact Int.cast_ne_zero.mpr hne0
      have hfull := Matrix.rank_of_det_ne_zero hne_q; simp only [Fintype.card_fin] at hfull; omega
    · intro h0
      have h0_q : (Mℤ.map (Int.castRingHom ℚ)).det = 0 := by rw [hdet_map, h0]; simp
      have hlt := PNP.Mulmuley87ArbitraryFieldRankNC2.rank_lt_card_of_det_eq_zero _ h0_q
      simp only [Fintype.card_fin] at hlt; omega
/-- **Characteristic-Dependent Noncommutative Reducibility & `SOP` Rank-Drop Witnesses
(`theorem4_2c_characteristic_rank_drop_witnesses`):**
`dropMat2 = [[1, 1], [1, 3]]` (`f = x_0^2 + x_0 x_1 + x_1 x_0 + 3 x_1^2`) is irreducible over `ℚ`
(`¬ HasSOP f_ℚ 1 1 1`, `HasSOP f_ℚ 1 1 2`) yet factors as `(x_0 + x_1)^2` over `ZMod 2`
(`HasSOP f_{𝔽₂} 1 1 1`), and `dropMat3` requires `3` `SOP` summands over `ℚ` (`¬ HasSOP f_ℚ 1 1 2`)
yet collapses to `2` summands over `ZMod 3` (`HasSOP f_{𝔽₃} 1 1 2`). -/
theorem theorem4_2c_characteristic_rank_drop_witnesses :
    (¬ HasSOP (matToBilinearNCPoly
        (PNP.BDHM92ModpLAndABO99CeqLRank.dropMat2.map (Int.castRingHom ℚ))) 1 1 1 ∧
      HasSOP (matToBilinearNCPoly
        (PNP.BDHM92ModpLAndABO99CeqLRank.dropMat2.map (Int.castRingHom ℚ))) 1 1 2 ∧
      HasSOP (matToBilinearNCPoly
        (PNP.BDHM92ModpLAndABO99CeqLRank.dropMat2.map (Int.castRingHom (ZMod 2)))) 1 1 1) ∧
    (¬ HasSOP (matToBilinearNCPoly
        (PNP.BDHM92ModpLAndABO99CeqLRank.dropMat3.map (Int.castRingHom ℚ))) 1 1 2 ∧
      HasSOP (matToBilinearNCPoly
        (PNP.BDHM92ModpLAndABO99CeqLRank.dropMat3.map (Int.castRingHom ℚ))) 1 1 3 ∧
      HasSOP (matToBilinearNCPoly
        (PNP.BDHM92ModpLAndABO99CeqLRank.dropMat3.map (Int.castRingHom (ZMod 3)))) 1 1 2) := by
  obtain ⟨h2q, h2z⟩ := PNP.BDHM92ModpLAndABO99CeqLRank.dropMat2_ranks
  obtain ⟨h3q, h3z⟩ := PNP.BDHM92ModpLAndABO99CeqLRank.dropMat3_ranks
  simp only [(hasSOP_matToBilinearNCPoly_iff _).2, h2q, h2z, h3q, h3z]; omega
/-- `5` is prime, giving `[Field (ZMod 5)]`. -/
instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by decide⟩
/-- Per-field verification bundle combining `Theorem 4.2(b)` width-`2` `HomogNCABP` factor extraction
and `[AJR15-E5]` `Claim 4.3` index-swap falsification & repair over `F`. -/
def Core3FieldWitness (F : Type*) [Field F] [DecidableEq F] : Prop :=
  abpSopRank (witnessReducibleABP2 F) = 1 ∧
  (∃ G H : HomogNCABP F 2 1 2, (witnessReducibleABP2 F).evalFormal = G.evalFormal * H.evalFormal) ∧
  rightDeriv [0] (ncVar F (0 : Fin 2) * ncVar F 1) * leftDeriv [1] (ncVar F 0 * ncVar F 1) ≠
    ncVar F 0 * ncVar F 1 ∧
  rightDeriv [1] (ncVar F (0 : Fin 2) * ncVar F 1) * leftDeriv [0] (ncVar F 0 * ncVar F 1) =
    ncVar F 0 * ncVar F 1
/-- Proof of `Core3FieldWitness F` for every `[Field F] [DecidableEq F]`. -/
theorem core3FieldWitness_holds (F : Type*) [Field F] [DecidableEq F] : Core3FieldWitness F :=
  ⟨(witnessReducibleABP2_extracts_rank_one_factors F).1,
   (witnessReducibleABP2_extracts_rank_one_factors F).2.2,
   (claim4_3_e5_index_swap_falsification (F := F)).2.2.1,
   (claim4_3_e5_index_swap_falsification (F := F)).2.2.2⟩
/-- **Multi-Field Verification across `ℚ`, `ZMod 2`, `ZMod 3`, and `ZMod 5` (`ajr15_core3_multi_field_witnesses`):**
Instantiates both `[AJR15-E5]` `Claim 4.3` index-swap falsification & repair and `Theorem 4.2(b)`
explicit width-`2` `HomogNCABP` factor extraction concretely over `ℚ`, `ZMod 2`, `ZMod 3`, and `ZMod 5`. -/
theorem ajr15_core3_multi_field_witnesses :
    Core3FieldWitness ℚ ∧ Core3FieldWitness (ZMod 2) ∧
    Core3FieldWitness (ZMod 3) ∧ Core3FieldWitness (ZMod 5) :=
  ⟨core3FieldWitness_holds ℚ, core3FieldWitness_holds (ZMod 2),
   core3FieldWitness_holds (ZMod 3), core3FieldWitness_holds (ZMod 5)⟩
end PNP.AJR15ABPExplicitFactorizationTheorem
