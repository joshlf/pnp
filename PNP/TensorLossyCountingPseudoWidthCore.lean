/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import PNP.DAGResolutionWidthSize
import PNP.ExpanderOddMatchingResLB
import PNP.SparseExpanderClosureAndFilterCore

/-!
# Tensor Lossy Counting & Sparse-Graph FPHP Pseudo-Width Core

Formalizes the linear-algebraic lossy-counting engine and sparse-graph functional pigeonhole
(`FPHP(G)`) pseudo-width upper and lower bounds from de Rezende, Nordström, Risse, & Sokolov
(*TheoretiCS* 4:9, 2025, `doi:10.46298/theoretics.25.9`, Section 4):

1. **Vandermonde General-Position Vectors & Concrete Tensor Lossy Counting (`Section 1`):**
   - `vandermondeVec k x : Fin k → ℚ` and `vandermonde_span_top_of_card_ge`: any `≥ k` distinct
     hole indices span `Fin k → ℚ` (via `Matrix.det_vandermonde` and `Matrix.mul_nonsing_inv`).
   - Concrete tensor space `TensorSpace dims := ((i : Fin p) → Fin (dims i)) → ℚ`, pure tensors
     `pureTensor`, coordinate multilinearity `pureTensor_setCoord_sum`, box subspaces `boxSpan`,
     exact dimension `tensorSpace_finrank`, spanning cardinality bound `boxSpan_finrank_le`,
     single-coordinate span closure `pureTensor_mem_of_coord_span`, dimension pigeonhole
     `iSup_ne_top_of_sum_finrank_lt`, and a concrete `ℚ⁸` (`dims = ![2, 2, 2]`) tensor witness.
2. **Sparse-Graph Functional Pigeonhole CNF `graphFPHPCNF G` (`Section 2`):**
   - Bipartite edge-variable encoding `edgeVar : Fin m → Fin n → Fin (m * n)`, `graphFPHPCNF G`,
     partial matchings `PartialMatching G`, pigeon clause degrees `clauseDeg`, super-heavy and
     heavy pigeon sets, pseudo-width `proofPseudoWidth`, and `(w₀, d)`-axioms.
   - Soundness of resolution and weakening under partial-matching satisfaction
     (`not_matchingSatClause_weaken`, `not_matchingSatClause_resolve`).
3. **Filtered Pseudo-Width Upper Bound (`Section 3`, `Lemma 4.2`):**
   - `fphp_filter_to_low_pseudowidth`: transforms any `DAGResProof (graphFPHPCNF G)` of size `L`
     with `ln L < w₀` into a refutation of `graphFPHPCNF G ++ A` with `A.length ≤ L` `(w₀, d)`-
     axioms and pseudo-width `≤ 65 * α * w₀`.
4. **Pseudo-Width Lower Bound via Tensor Lossy Counting (`Section 4`, `Lemmas 4.9, 4.10, 4.3`):**
   - Axiom proper-subspace bound `fphp_axioms_proper_subspace` (Lemma 4.9).
   - Low-closure resolution span preservation `fphp_resolution_span_preservation` (Lemma 4.10),
     using `bipartiteClosure_residual_boundary_expander` and `peeling_disjoint_private_holes`.
   - `fphp_pseudowidth_lower_bound` (Lemma 4.3): every `DAGResProof (graphFPHPCNF G ++ A)` with
     `|A| ≤ (1 + ξ / 2) ^ w₀` has pseudo-width at least `r * ξ / 4`.

## References
- S. F. de Rezende, J. Nordström, K. Risse, & D. Sokolov (2025), *Exponential Resolution Lower
  Bounds for Weak Pigeonhole Principle and Perfect Matching Formulas over Sparse Graphs*,
  *TheoretiCS* 4:9, `doi:10.46298/theoretics.25.9` (prelim. *CCC* 2020,
  `doi:10.4230/LIPIcs.CCC.2020.28`).
-/

set_option autoImplicit false

namespace PNP.TensorLossyCountingPseudoWidthCore

open Finset BigOperators
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.ExpanderOddMatchingResLB
open PNP.SparseExpanderClosureAndFilterCore

/-! ## Section 1: Vandermonde General-Position Vectors & Concrete Tensor Lossy Counting -/

/-- Rational Vandermonde vector `(1, x, x^2, ..., x^{k-1}) : Fin k → ℚ`. -/
def vandermondeVec (k : Nat) (x : ℚ) : Fin k → ℚ :=
  fun t => x ^ t.val

/-- Any set `J ⊆ Fin n` of cardinality at least `k` has Vandermonde images spanning `Fin k → ℚ`. -/
theorem vandermonde_span_top_of_card_ge {n k : Nat} {J : Finset (Fin n)} (hJ : k ≤ J.card) :
    Submodule.span ℚ ((fun j : Fin n => vandermondeVec k (j.val : ℚ)) '' (J : Set (Fin n))) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro w _
  obtain ⟨J', hJ'sub, hJ'card⟩ := Finset.exists_subset_card_eq hJ
  have hcard_eq : Fintype.card {x : Fin n // x ∈ J'} = k := by
    rw [Fintype.card_coe, hJ'card]
  let e : Fin k ≃ {x : Fin n // x ∈ J'} := (Fintype.equivFinOfCardEq hcard_eq).symm
  let xs : Fin k → ℚ := fun a => ((e a).val.val : ℚ)
  have hxs_inj : Function.Injective xs := by
    intro a b hab
    have hnat : (e a).val.val = (e b).val.val := Nat.cast_injective hab
    exact e.injective (Subtype.ext (Fin.ext hnat))
  let M : Matrix (Fin k) (Fin k) ℚ := Matrix.vandermonde xs
  have hdet_ne : M.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr (fun heq => (ne_of_lt hj) (hxs_inj heq.symm))
  let MT : Matrix (Fin k) (Fin k) ℚ := M.transpose
  have hdet_MT : MT.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact hdet_ne
  let c : Fin k → ℚ := MT⁻¹.mulVec w
  have hcomb : ∑ a : Fin k, c a • vandermondeVec k (xs a) = w := by
    have hmul : MT.mulVec c = w := by
      dsimp only [c]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv MT (isUnit_iff_ne_zero.mpr hdet_MT),
        Matrix.one_mulVec]
    ext t
    have ht := congrFun hmul t
    rw [← ht]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, MT,
      Matrix.transpose_apply, M, Matrix.vandermonde_apply, vandermondeVec]
    refine Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [← hcomb]
  refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ (c a) ?_
  apply Submodule.subset_span
  exact ⟨(e a).val, hJ'sub (e a).property, rfl⟩

/-- Concrete finite-dimensional tensor product `⨂_{i : Fin p} (Fin (dims i) → ℚ)`. -/
abbrev TensorSpace {p : Nat} (dims : Fin p → Nat) : Type :=
  ((i : Fin p) → Fin (dims i)) → ℚ

/-- Pure tensor `⨂_{i : Fin p} v i` inside `TensorSpace dims`. -/
def pureTensor {p : Nat} {dims : Fin p → Nat} (v : ∀ i : Fin p, Fin (dims i) → ℚ) :
    TensorSpace dims :=
  fun α => ∏ i : Fin p, v i (α i)

/-- Replace coordinate `i₀` of a dependent vector family `v` with `w`. -/
def setCoord {p : Nat} {dims : Fin p → Nat} (v : ∀ i : Fin p, Fin (dims i) → ℚ)
    (i₀ : Fin p) (w : Fin (dims i₀) → ℚ) : ∀ i : Fin p, Fin (dims i) → ℚ :=
  fun i => if h : i = i₀ then h ▸ w else v i

/-- Evaluating `setCoord v i₀ w` at `i₀` returns `w`. -/
theorem setCoord_self {p : Nat} {dims : Fin p → Nat} (v : ∀ i : Fin p, Fin (dims i) → ℚ)
    (i₀ : Fin p) (w : Fin (dims i₀) → ℚ) :
    setCoord v i₀ w i₀ = w := by
  simp [setCoord]

/-- Evaluating `setCoord v i₀ w` at `i ≠ i₀` returns `v i`. -/
theorem setCoord_ne {p : Nat} {dims : Fin p → Nat} (v : ∀ i : Fin p, Fin (dims i) → ℚ)
    {i₀ i : Fin p} (hne : i ≠ i₀) (w : Fin (dims i₀) → ℚ) :
    setCoord v i₀ w i = v i := by
  simp [setCoord, hne]

/-- Additivity of `pureTensor` in a single coordinate `i₀`. -/
theorem pureTensor_setCoord_add {p : Nat} {dims : Fin p → Nat}
    (v : ∀ i : Fin p, Fin (dims i) → ℚ) (i₀ : Fin p) (w₁ w₂ : Fin (dims i₀) → ℚ) :
    pureTensor (setCoord v i₀ (w₁ + w₂)) =
      pureTensor (setCoord v i₀ w₁) + pureTensor (setCoord v i₀ w₂) := by
  ext α
  simp only [pureTensor, Pi.add_apply]
  have hsplit : ∀ w : Fin (dims i₀) → ℚ,
      ∏ i : Fin p, setCoord v i₀ w i (α i) =
        w (α i₀) * ∏ i ∈ Finset.univ.erase i₀, v i (α i) := by
    intro w
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), setCoord_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [setCoord_ne v (Finset.ne_of_mem_erase hi)]
  rw [hsplit (w₁ + w₂), hsplit w₁, hsplit w₂, Pi.add_apply]
  ring

/-- Scalar homogeneity of `pureTensor` in a single coordinate `i₀`. -/
theorem pureTensor_setCoord_smul {p : Nat} {dims : Fin p → Nat}
    (v : ∀ i : Fin p, Fin (dims i) → ℚ) (i₀ : Fin p) (c : ℚ) (w : Fin (dims i₀) → ℚ) :
    pureTensor (setCoord v i₀ (c • w)) = c • pureTensor (setCoord v i₀ w) := by
  ext α
  simp only [pureTensor, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    setCoord_self, setCoord_self, Pi.smul_apply, smul_eq_mul, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [setCoord_ne v (Finset.ne_of_mem_erase hi), setCoord_ne v (Finset.ne_of_mem_erase hi)]

/-- Zero in coordinate `i₀` annihilates `pureTensor`. -/
theorem pureTensor_setCoord_zero {p : Nat} {dims : Fin p → Nat}
    (v : ∀ i : Fin p, Fin (dims i) → ℚ) (i₀ : Fin p) :
    pureTensor (setCoord v i₀ 0) = 0 := by
  ext α
  simp only [pureTensor, Pi.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [setCoord_self])

/-- **Single-Coordinate Span Closure:** If `w ∈ span ℚ U` and `pureTensor (setCoord v i₀ u) ∈ M`
for every `u ∈ U`, then `pureTensor (setCoord v i₀ w) ∈ M`. -/
theorem pureTensor_mem_of_coord_span {p : Nat} {dims : Fin p → Nat}
    {M : Submodule ℚ (TensorSpace dims)} (v : ∀ i : Fin p, Fin (dims i) → ℚ) (i₀ : Fin p)
    {U : Set (Fin (dims i₀) → ℚ)} {w : Fin (dims i₀) → ℚ}
    (hw : w ∈ Submodule.span ℚ U)
    (hmem : ∀ u ∈ U, pureTensor (setCoord v i₀ u) ∈ M) :
    pureTensor (setCoord v i₀ w) ∈ M := by
  refine Submodule.span_induction (fun u hu => hmem u hu) ?_ ?_ ?_ hw
  · rw [pureTensor_setCoord_zero]; exact M.zero_mem
  · intro x y _ _ hx hy
    rw [pureTensor_setCoord_add]; exact M.add_mem hx hy
  · intro c x _ hx
    rw [pureTensor_setCoord_smul]; exact M.smul_mem c hx

/-- Tensor box subspace spanned by pure tensors with coordinate `i` drawn from `S i`. -/
def boxSpan {p : Nat} {dims : Fin p → Nat} (S : ∀ i : Fin p, Set (Fin (dims i) → ℚ)) :
    Submodule ℚ (TensorSpace dims) :=
  Submodule.span ℚ {x | ∃ v : ∀ i : Fin p, Fin (dims i) → ℚ, (∀ i, v i ∈ S i) ∧ x = pureTensor v}

/-- Monotonicity of `boxSpan` in its coordinate factor sets. -/
theorem boxSpan_mono {p : Nat} {dims : Fin p → Nat}
    {S T : ∀ i : Fin p, Set (Fin (dims i) → ℚ)} (hST : ∀ i, S i ⊆ T i) :
    boxSpan S ≤ boxSpan T := by
  refine Submodule.span_mono ?_
  rintro x ⟨v, hv, rfl⟩
  exact ⟨v, fun i => hST i (hv i), rfl⟩

/-- `boxSpan` over unrestricted factors spans the entire tensor space `TensorSpace dims`. -/
theorem boxSpan_univ_eq_top {p : Nat} {dims : Fin p → Nat} :
    boxSpan (dims := dims) (fun _ => Set.univ) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro f _
  have hf : f = ∑ α : ((i : Fin p) → Fin (dims i)),
      f α • pureTensor (fun i => Pi.single (α i) (1 : ℚ)) := by
    ext β
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, pureTensor]
    have hdelta : ∀ α : ((i : Fin p) → Fin (dims i)),
        (∏ i : Fin p, (Pi.single (α i) (1 : ℚ) : Fin (dims i) → ℚ) (β i)) =
          if α = β then 1 else 0 := by
      intro α
      by_cases hαβ : α = β
      · subst hαβ
        simp [Pi.single_eq_same]
      · simp only [hαβ, ↓reduceIte]
        have hex : ∃ i : Fin p, β i ≠ α i := by
          by_contra hall
          push Not at hall
          exact hαβ (funext fun i => (hall i).symm)
        obtain ⟨i, hi⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i) (Pi.single_eq_of_ne hi _)
    simp_rw [hdelta]
    simp
  rw [hf]
  refine Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ (f α) ?_
  exact Submodule.subset_span ⟨fun i => Pi.single (α i) (1 : ℚ), fun _ => trivial, rfl⟩

/-- Exact rational dimension of `TensorSpace dims`: `∏ i, dims i`. -/
theorem tensorSpace_finrank {p : Nat} (dims : Fin p → Nat) :
    Module.finrank ℚ (TensorSpace dims) = ∏ i : Fin p, dims i := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_pi]
  simp [Fintype.card_fin]

/-- Dimension bound for a finite-factor `boxSpan`: `finrank (boxSpan S) ≤ ∏ i, (S i).card`. -/
theorem boxSpan_finrank_le {p : Nat} {dims : Fin p → Nat}
    (S : ∀ i : Fin p, Finset (Fin (dims i) → ℚ)) :
    Module.finrank ℚ (boxSpan (fun i => (S i : Set (Fin (dims i) → ℚ)))) ≤
      ∏ i : Fin p, (S i).card := by
  classical
  let img : Finset (TensorSpace dims) := (Fintype.piFinset S).image pureTensor
  have hle : boxSpan (fun i => (S i : Set (Fin (dims i) → ℚ))) ≤
      Submodule.span ℚ (img : Set (TensorSpace dims)) := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨v, hv, rfl⟩
    apply Submodule.subset_span
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨v, Fintype.mem_piFinset.mpr fun i => hv i, rfl⟩
  calc Module.finrank ℚ (boxSpan (fun i => (S i : Set (Fin (dims i) → ℚ))))
      ≤ Module.finrank ℚ (Submodule.span ℚ (img : Set (TensorSpace dims))) :=
        Submodule.finrank_mono hle
    _ ≤ img.card := by simpa using finrank_span_le_card (img : Set (TensorSpace dims))
    _ ≤ (Fintype.piFinset S).card := Finset.card_image_le
    _ = ∏ i : Fin p, (S i).card := Fintype.card_piFinset S

/-- Dimension bound for any submodule `M ≤ boxSpan` with arbitrary factor sets bounded by a
finite spanning set on each coordinate. -/
theorem finrank_le_prod_of_le_boxSpan {p : Nat} {dims : Fin p → Nat}
    {M : Submodule ℚ (TensorSpace dims)} (S : ∀ i : Fin p, Finset (Fin (dims i) → ℚ))
    (hM : M ≤ boxSpan (fun i => (S i : Set (Fin (dims i) → ℚ)))) :
    Module.finrank ℚ M ≤ ∏ i : Fin p, (S i).card :=
  (Submodule.finrank_mono hM).trans (boxSpan_finrank_le S)

/-- Subadditivity of `Module.finrank` over finite suprema of submodules. -/
theorem finrank_biSup_le_sum {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (M : ι → Submodule ℚ V) :
    Module.finrank ℚ ↥(⨆ a ∈ s, M a) ≤ ∑ a ∈ s, Module.finrank ℚ (M a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hsup : (⨆ b ∈ insert a s, M b) = M a ⊔ (⨆ b ∈ s, M b) :=
        Finset.iSup_insert a s M
      rw [hsup]
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (M a) (⨆ b ∈ s, M b)
      omega

/-- **Dimension Pigeonhole:** If a finite family of submodules has total dimension strictly less
than `finrank ℚ V`, then their supremum is a proper subspace (`≠ ⊤`). -/
theorem biSup_ne_top_of_sum_finrank_lt {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] {ι : Type*} [DecidableEq ι] (s : Finset ι) (M : ι → Submodule ℚ V)
    (hlt : ∑ a ∈ s, Module.finrank ℚ (M a) < Module.finrank ℚ V) :
    (⨆ a ∈ s, M a) ≠ ⊤ := by
  intro heq
  have h1 := finrank_biSup_le_sum s M
  rw [heq, finrank_top] at h1
  omega

/-- Concrete `ℚ⁸` tensor-space witness (`dims = fun _ : Fin 3 => 2`): dimension `8`, any `2` holes
in `Fin 4` span `Fin 2 → ℚ`, and fixing coordinate `0` to a single Vandermonde vector restricts the
box subspace to dimension at most `4 < 8`. -/
theorem tensor_peeling_q8_witness :
    Module.finrank ℚ (TensorSpace (fun _ : Fin 3 => 2)) = 8 ∧
    (∀ J : Finset (Fin 4), 2 ≤ J.card →
      Submodule.span ℚ ((fun j : Fin 4 => vandermondeVec 2 (j.val : ℚ)) '' (J : Set (Fin 4))) =
        ⊤) ∧
    (Module.finrank ℚ (boxSpan (dims := fun _ : Fin 3 => 2)
      (fun i =>
        ((if i = 0 then {vandermondeVec 2 0}
          else {vandermondeVec 2 0, vandermondeVec 2 1} : Finset (Fin 2 → ℚ)) :
            Set (Fin 2 → ℚ)))) ≤ 4) := by
  refine ⟨by rw [tensorSpace_finrank]; decide,
    fun J hJ => vandermonde_span_top_of_card_ge hJ, ?_⟩
  let S : ∀ _ : Fin 3, Finset (Fin 2 → ℚ) := fun i =>
    if i = 0 then {vandermondeVec 2 0} else {vandermondeVec 2 0, vandermondeVec 2 1}
  have h1 := boxSpan_finrank_le (dims := fun _ : Fin 3 => 2) S
  have hprod : (∏ i : Fin 3, (S i).card) ≤ 4 := by
    rw [Fin.prod_univ_three]
    have h0 : (S 0).card = 1 := by simp [S]
    have h1c : (S 1).card ≤ 2 := by
      have hne : (1 : Fin 3) ≠ 0 := by decide
      simpa [S, hne] using
        (Finset.card_le_two (a := vandermondeVec 2 0) (b := vandermondeVec 2 1))
    have h2c : (S 2).card ≤ 2 := by
      have hne : (2 : Fin 3) ≠ 0 := by decide
      simpa [S, hne] using
        (Finset.card_le_two (a := vandermondeVec 2 0) (b := vandermondeVec 2 1))
    calc (S 0).card * (S 1).card * (S 2).card ≤ 1 * 2 * 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (le_of_eq h0) h1c) h2c
      _ = 4 := by norm_num
  exact h1.trans hprod

/-! ## Section 2: Sparse-Graph Functional Pigeonhole CNF `graphFPHPCNF G` & Pseudo-Width -/

/-- Variable index `p * n + h` for bipartite edge `(p, h) ∈ Fin m × Fin n`. -/
def edgeVar (m n : Nat) (p : Fin m) (h : Fin n) : Fin (m * n) :=
  ⟨p.val * n + h.val, by
    have hp : p.val + 1 ≤ m := p.isLt
    have hmul : (p.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n hp
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega⟩

/-- Extract pigeon index `v / n` from an edge variable `v : Fin (m * n)`. -/
def varPigeon (m n : Nat) (hn : 0 < n) (v : Fin (m * n)) : Fin m :=
  ⟨v.val / n, (Nat.div_lt_iff_lt_mul hn).mpr v.isLt⟩

/-- Extract hole index `v % n` from an edge variable `v : Fin (m * n)`. -/
def varHole (m n : Nat) (hn : 0 < n) (v : Fin (m * n)) : Fin n :=
  ⟨v.val % n, Nat.mod_lt v.val hn⟩

/-- `varPigeon` recovers `p` from `edgeVar m n p h`. -/
theorem varPigeon_edgeVar {m n : Nat} (hn : 0 < n) (p : Fin m) (h : Fin n) :
    varPigeon m n hn (edgeVar m n p h) = p := by
  apply Fin.ext
  dsimp only [varPigeon, edgeVar]
  rw [Nat.mul_comm p.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt h.isLt, Nat.add_zero]

/-- `varHole` recovers `h` from `edgeVar m n p h`. -/
theorem varHole_edgeVar {m n : Nat} (hn : 0 < n) (p : Fin m) (h : Fin n) :
    varHole m n hn (edgeVar m n p h) = h := by
  apply Fin.ext
  dsimp only [varHole, edgeVar]
  rw [Nat.mul_comm p.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt h.isLt]

/-- Reconstructing an edge variable from its pigeon and hole components. -/
theorem edgeVar_varPigeon_varHole {m n : Nat} (hn : 0 < n) (v : Fin (m * n)) :
    edgeVar m n (varPigeon m n hn v) (varHole m n hn v) = v := by
  apply Fin.ext
  dsimp only [edgeVar, varPigeon, varHole]
  rw [Nat.mul_comm, Nat.div_add_mod]

/-- Injectivity of `edgeVar`. -/
theorem edgeVar_injective {m n : Nat} (hn : 0 < n) {p₁ p₂ : Fin m} {h₁ h₂ : Fin n}
    (heq : edgeVar m n p₁ h₁ = edgeVar m n p₂ h₂) : p₁ = p₂ ∧ h₁ = h₂ := by
  refine ⟨?_, ?_⟩
  · have := congrArg (varPigeon m n hn) heq
    rwa [varPigeon_edgeVar, varPigeon_edgeVar] at this
  · have := congrArg (varHole m n hn) heq
    rwa [varHole_edgeVar, varHole_edgeVar] at this

/-- Pigeon existence clause `P_p = ⋁_{h ∈ G p} x_{p, h}` (Equation 1.1a). -/
def graphPigeonClause {m n : Nat} (G : BipartiteGraph m n) (p : Fin m) : Clause (m * n) :=
  ((List.finRange n).filter fun h => decide (h ∈ G p)).map fun h => ⟨edgeVar m n p h, true⟩

/-- Functionality clauses `¬x_{p, h} ∨ ¬x_{p, h'}` for `h < h'` in `G p` (Equation 1.1c). -/
def graphFuncClauses {m n : Nat} (G : BipartiteGraph m n) : CNF (m * n) :=
  (List.finRange m).flatMap fun p =>
    ((List.finRange n).filter fun h => decide (h ∈ G p)).flatMap fun h =>
      ((List.finRange n).filter fun h' => decide (h < h' ∧ h' ∈ G p)).map fun h' =>
        [⟨edgeVar m n p h, false⟩, ⟨edgeVar m n p h', false⟩]

/-- Hole injectivity clauses `¬x_{p, h} ∨ ¬x_{p', h}` for `p < p'` with `h ∈ G p ∩ G p'`
(Equation 1.1b). -/
def graphHoleClauses {m n : Nat} (G : BipartiteGraph m n) : CNF (m * n) :=
  (List.finRange m).flatMap fun p =>
    ((List.finRange n).filter fun h => decide (h ∈ G p)).flatMap fun h =>
      ((List.finRange m).filter fun p' => decide (p < p' ∧ h ∈ G p')).map fun p' =>
        [⟨edgeVar m n p h, false⟩, ⟨edgeVar m n p' h, false⟩]

/-- Sparse-graph functional pigeonhole CNF `FPHP(G)` on `m * n` edge variables. -/
def graphFPHPCNF {m n : Nat} (G : BipartiteGraph m n) : CNF (m * n) :=
  ((List.finRange m).map (graphPigeonClause G)) ++ graphFuncClauses G ++ graphHoleClauses G

/-- Whether assigning pigeon `p` to hole `h` (Equation 2.3: `x_{p, h} = 1`, `x_{p, h'} = 0` for
`h' ≠ h`, all other pigeons unassigned) satisfies literal `l`. -/
def pigeonMatchSatLit {m n : Nat} (hn : 0 < n) (p : Fin m) (h : Fin n) (l : Lit (m * n)) : Bool :=
  if varPigeon m n hn l.var = p then
    if varHole m n hn l.var = h then l.sign else !l.sign
  else false

/-- Whether assigning pigeon `p` to hole `h` satisfies clause `C`. -/
def pigeonMatchSatClause {m n : Nat} (hn : 0 < n) (p : Fin m) (h : Fin n) (C : Clause (m * n)) :
    Bool :=
  C.any (pigeonMatchSatLit hn p h)

/-- `pigeonMatchSatClause` holds iff some literal of `C` is satisfied by `p ↦ h`. -/
theorem pigeonMatchSatClause_eq_true {m n : Nat} {hn : 0 < n} {p : Fin m} {h : Fin n}
    {C : Clause (m * n)} :
    pigeonMatchSatClause hn p h C = true ↔ ∃ l ∈ C, pigeonMatchSatLit hn p h l = true := by
  simp [pigeonMatchSatClause]

/-- A partial matching `φ` in bipartite graph `G : BipartiteGraph m n` (`dom`, `toFun`,
`mem_graph`, and `injOn`). -/
structure PartialMatching {m n : Nat} (G : BipartiteGraph m n) where
  -- Set of matched pigeons (`dom(φ)`).
  dom : Finset (Fin m)
  -- Hole assigned to each pigeon (meaningful on `dom`).
  toFun : Fin m → Fin n
  -- Every matched edge belongs to `G`.
  mem_graph : ∀ i ∈ dom, toFun i ∈ G i
  -- Injectivity on `dom`: distinct matched pigeons fly to distinct holes.
  injOn : ∀ i ∈ dom, ∀ j ∈ dom, toFun i = toFun j → i = j

/-- The empty partial matching in `G`. -/
def PartialMatching.empty {m n : Nat} (G : BipartiteGraph m n) (h0 : Fin n) : PartialMatching G where
  dom := ∅
  toFun := fun _ => h0
  mem_graph := fun _ hi => False.elim (Finset.notMem_empty _ hi)
  injOn := fun _ hi => False.elim (Finset.notMem_empty _ hi)

/-- Restrict a partial matching `φ` to a subset `S ⊆ φ.dom`. -/
def PartialMatching.restrict {m n : Nat} {G : BipartiteGraph m n} (φ : PartialMatching G)
    (S : Finset (Fin m)) (hS : S ⊆ φ.dom) : PartialMatching G where
  dom := S
  toFun := φ.toFun
  mem_graph := fun i hi => φ.mem_graph i (hS hi)
  injOn := fun i hi j hj h => φ.injOn i (hS hi) j (hS hj) h

/-- Whether partial matching `φ` satisfies clause `C` under the Boolean assignment `ρ_φ`
(Equation 2.3). -/
def matchingSatClause {m n : Nat} {G : BipartiteGraph m n} (hn : 0 < n)
    (φ : PartialMatching G) (C : Clause (m * n)) : Prop :=
  ∃ i ∈ φ.dom, pigeonMatchSatClause hn i (φ.toFun i) C = true

/-- Monotonicity of `matchingSatClause` under matching restriction: if `φ` does not satisfy `C`,
then neither does its restriction to `S ⊆ φ.dom`. -/
theorem not_matchingSatClause_restrict {m n : Nat} {G : BipartiteGraph m n} {hn : 0 < n}
    {φ : PartialMatching G} {S : Finset (Fin m)} (hS : S ⊆ φ.dom) {C : Clause (m * n)}
    (hnot : ¬ matchingSatClause hn φ C) :
    ¬ matchingSatClause hn (φ.restrict S hS) C := by
  rintro ⟨i, hi, hsat⟩
  exact hnot ⟨i, hS hi, hsat⟩

/-- Monotonicity of `matchingSatClause` under clause strengthening (`C₀ ⊆ C`). -/
theorem not_matchingSatClause_of_subset {m n : Nat} {G : BipartiteGraph m n} {hn : 0 < n}
    {φ : PartialMatching G} {C₀ C : Clause (m * n)} (hsub : ∀ l ∈ C₀, l ∈ C)
    (hnot : ¬ matchingSatClause hn φ C) : ¬ matchingSatClause hn φ C₀ := by
  rintro ⟨i, hi, hsat⟩
  rw [pigeonMatchSatClause_eq_true] at hsat
  obtain ⟨l, hl, hsat_l⟩ := hsat
  exact hnot ⟨i, hi, pigeonMatchSatClause_eq_true.mpr ⟨l, hsub l hl, hsat_l⟩⟩

/-- **Soundness of Resolution under Partial Matchings:** If `C` is resolved from `C_L` and `C_R`
on pivot `v` and `φ` does not satisfy `C`, then `φ` fails to satisfy `C_L` or fails to satisfy
`C_R`. -/
theorem not_matchingSatClause_resolve {m n : Nat} {G : BipartiteGraph m n} {hn : 0 < n}
    {φ : PartialMatching G} {v : Fin (m * n)} {cL cR c : Clause (m * n)}
    (hcond : resolveCond v cL cR c = true) (hnot : ¬ matchingSatClause hn φ c) :
    ¬ matchingSatClause hn φ cL ∨ ¬ matchingSatClause hn φ cR := by
  simp only [resolveCond, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨⟨_, _⟩, hLall⟩, hRall⟩
  let p := varPigeon m n hn v
  let h := varHole m n hn v
  by_cases hp : p ∈ φ.dom
  · by_cases hph : φ.toFun p = h
    · -- `x_{p, h} = 1`, so `⟨v, false⟩` is falsified; hence `cR` cannot be satisfied.
      right
      rintro ⟨i, hi, hsat⟩
      rw [pigeonMatchSatClause_eq_true] at hsat
      obtain ⟨l, hl, hsat_l⟩ := hsat
      rcases hRall l hl with rfl | hmem_c
      · dsimp only [pigeonMatchSatLit] at hsat_l
        by_cases hip : varPigeon m n hn v = i
        · have heq_i : i = p := hip.symm
          subst heq_i
          simp [p, h, hph] at hsat_l
        · simp [hip] at hsat_l
      · exact hnot ⟨i, hi, pigeonMatchSatClause_eq_true.mpr ⟨l, hmem_c, hsat_l⟩⟩
    · -- `x_{p, h} = 0`, so `⟨v, true⟩` is falsified; hence `cL` cannot be satisfied.
      left
      rintro ⟨i, hi, hsat⟩
      rw [pigeonMatchSatClause_eq_true] at hsat
      obtain ⟨l, hl, hsat_l⟩ := hsat
      rcases hLall l hl with rfl | hmem_c
      · dsimp only [pigeonMatchSatLit] at hsat_l
        by_cases hip : varPigeon m n hn v = i
        · have heq_i : i = p := hip.symm
          subst heq_i
          simp only [hip, ↓reduceIte, Bool.not_true] at hsat_l
          split_ifs at hsat_l with heq_h
          · exact hph heq_h.symm
        · simp [hip] at hsat_l
      · exact hnot ⟨i, hi, pigeonMatchSatClause_eq_true.mpr ⟨l, hmem_c, hsat_l⟩⟩
  · -- `p ∉ φ.dom`, so neither `⟨v, true⟩` nor `⟨v, false⟩` is satisfied.
    left
    rintro ⟨i, hi, hsat⟩
    rw [pigeonMatchSatClause_eq_true] at hsat
    obtain ⟨l, hl, hsat_l⟩ := hsat
    rcases hLall l hl with rfl | hmem_c
    · dsimp only [pigeonMatchSatLit] at hsat_l
      have hne : varPigeon m n hn v ≠ i := fun heq =>
        hp (by change varPigeon m n hn v ∈ φ.dom; rw [heq]; exact hi)
      simp [hne] at hsat_l
    · exact hnot ⟨i, hi, pigeonMatchSatClause_eq_true.mpr ⟨l, hmem_c, hsat_l⟩⟩

/-- Clause-neighborhood `N_C(i)` of pigeon `i` in clause `C` (Equation 4.1). -/
def clauseNhbd {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n) (C : Clause (m * n))
    (i : Fin m) : Finset (Fin n) :=
  (G i).filter fun h => pigeonMatchSatClause hn i h C = true

/-- Pigeon degree `Δ_C(i) = |N_C(i)|` of pigeon `i` in clause `C` (Equation 4.2). -/
def clauseDeg {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n) (C : Clause (m * n))
    (i : Fin m) : Nat :=
  (clauseNhbd G hn C i).card

/-- `Δ_C(i) ≤ Δ_G(i)`. -/
theorem clauseDeg_le_leftDeg {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n) (C : Clause (m * n))
    (i : Fin m) : clauseDeg G hn C i ≤ (G i).card :=
  Finset.card_filter_le _ _

/-- Monotonicity of `clauseNhbd` under clause inclusion. -/
theorem clauseNhbd_mono {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n) {C₀ C : Clause (m * n)}
    (hsub : ∀ l ∈ C₀, l ∈ C) (i : Fin m) :
    clauseNhbd G hn C₀ i ⊆ clauseNhbd G hn C i := by
  intro h hh
  rw [clauseNhbd, Finset.mem_filter] at hh ⊢
  refine ⟨hh.1, ?_⟩
  rw [pigeonMatchSatClause_eq_true] at hh ⊢
  obtain ⟨l, hl, hsat⟩ := hh.2
  exact ⟨l, hsub l hl, hsat⟩

/-- Monotonicity of `clauseDeg` under clause inclusion. -/
theorem clauseDeg_mono {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n) {C₀ C : Clause (m * n)}
    (hsub : ∀ l ∈ C₀, l ∈ C) (i : Fin m) :
    clauseDeg G hn C₀ i ≤ clauseDeg G hn C i :=
  Finset.card_le_card (clauseNhbd_mono G hn hsub i)

/-- The empty clause has pigeon degree `0` for every pigeon. -/
theorem clauseDeg_nil {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n) (i : Fin m) :
    clauseDeg G hn [] i = 0 := by
  simp [clauseDeg, clauseNhbd, pigeonMatchSatClause]

/-- Super-heavy pigeons `P_d(C) = {i | Δ_C(i) ≥ d_i}` (Definition 4.1). -/
def superHeavyPigeons {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n)
    (d : Fin m → Nat) (C : Clause (m * n)) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m => d i ≤ clauseDeg G hn C i

/-- Heavy pigeons `P_{d, δ}(C) = {i | Δ_C(i) ≥ d_i - δ_i}` (Definition 4.1). -/
noncomputable def heavyPigeons {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n)
    (d : Fin m → Nat) (δ : Fin m → ℝ) (C : Clause (m * n)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i : Fin m => (d i : ℝ) - δ i ≤ (clauseDeg G hn C i : ℝ)

/-- Every super-heavy pigeon is heavy when `0 ≤ δ i`. -/
theorem superHeavy_subset_heavy {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n)
    {d : Fin m → Nat} {δ : Fin m → ℝ} (hδ : ∀ i, 0 ≤ δ i) (C : Clause (m * n)) :
    superHeavyPigeons G hn d C ⊆ heavyPigeons G hn d δ C := by
  classical
  intro i hi
  simp only [superHeavyPigeons, heavyPigeons, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have h1 : (d i : ℝ) ≤ (clauseDeg G hn C i : ℝ) := by exact_mod_cast hi
  linarith [hδ i]

/-- Monotonicity of `heavyPigeons` under clause inclusion. -/
theorem heavyPigeons_mono {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n)
    {d : Fin m → Nat} {δ : Fin m → ℝ} {C₀ C : Clause (m * n)}
    (hsub : ∀ l ∈ C₀, l ∈ C) :
    heavyPigeons G hn d δ C₀ ⊆ heavyPigeons G hn d δ C := by
  classical
  intro i hi
  simp only [heavyPigeons, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have hdeg : (clauseDeg G hn C₀ i : ℝ) ≤ (clauseDeg G hn C i : ℝ) := by
    exact_mod_cast clauseDeg_mono G hn hsub i
  linarith

/-- The empty clause has no heavy pigeons whenever `δ i < d i`. -/
theorem heavyPigeons_nil {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n)
    {d : Fin m → Nat} {δ : Fin m → ℝ} (hδd : ∀ i, δ i < (d i : ℝ)) :
    heavyPigeons G hn d δ [] = ∅ := by
  classical
  ext i
  simp only [heavyPigeons, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false, not_le, clauseDeg_nil, Nat.cast_zero]
  linarith [hδd i]

/-- Pseudo-width `w_{d, δ}(C) = |P_{d, δ}(C)|` of a single clause (Definition 4.1). -/
noncomputable def clausePseudoWidth {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n)
    (d : Fin m → Nat) (δ : Fin m → ℝ) (C : Clause (m * n)) : Nat :=
  (heavyPigeons G hn d δ C).card

/-- Pseudo-width `w_{d, δ}(π) = max_{C ∈ π} w_{d, δ}(C)` of a `DAGResProof` (Definition 4.1). -/
noncomputable def proofPseudoWidth {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n)
    (d : Fin m → Nat) (δ : Fin m → ℝ) {cnf : CNF (m * n)} (π : DAGResProof cnf) : Nat :=
  π.steps.foldl (fun acc s => max acc (clausePseudoWidth G hn d δ s.clause)) 0

/-- Every step in `π` has clause pseudo-width bounded by `proofPseudoWidth π`. -/
theorem clausePseudoWidth_le_proofPseudoWidth {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n)
    (d : Fin m → Nat) (δ : Fin m → ℝ) {cnf : CNF (m * n)} (π : DAGResProof cnf)
    {s : DAGResStep (m * n)} (hs : s ∈ π.steps) :
    clausePseudoWidth G hn d δ s.clause ≤ proofPseudoWidth G hn d δ π := by
  have haux : ∀ (steps : List (DAGResStep (m * n))) (init : Nat),
      (init ≤ steps.foldl (fun acc s => max acc (clausePseudoWidth G hn d δ s.clause)) init) ∧
      (∀ s ∈ steps, clausePseudoWidth G hn d δ s.clause ≤
        steps.foldl (fun acc s => max acc (clausePseudoWidth G hn d δ s.clause)) init) := by
    intro steps
    induction steps with
    | nil => intro init; exact ⟨le_rfl, fun _ h => nomatch h⟩
    | cons x xs ih =>
        intro init
        have hrec := ih (max init (clausePseudoWidth G hn d δ x.clause))
        refine ⟨(le_max_left _ _).trans hrec.1, fun s hs => ?_⟩
        rcases List.mem_cons.mp hs with rfl | hxs
        · exact (le_max_right _ _).trans hrec.1
        · exact hrec.2 s hxs
  exact (haux π.steps 0).2 s hs

/-- Upper bound on `proofPseudoWidth` when every step has clause pseudo-width `≤ B`. -/
theorem proofPseudoWidth_le_of_forall {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n)
    (d : Fin m → Nat) (δ : Fin m → ℝ) {cnf : CNF (m * n)} (π : DAGResProof cnf) {B : Nat}
    (hall : ∀ s ∈ π.steps, clausePseudoWidth G hn d δ s.clause ≤ B) :
    proofPseudoWidth G hn d δ π ≤ B := by
  have haux : ∀ (steps : List (DAGResStep (m * n))) (init : Nat),
      init ≤ B → (∀ s ∈ steps, clausePseudoWidth G hn d δ s.clause ≤ B) →
      steps.foldl (fun acc s => max acc (clausePseudoWidth G hn d δ s.clause)) init ≤ B := by
    intro steps
    induction steps with
    | nil => intro init hi _; exact hi
    | cons x xs ih =>
        intro init hi hall'
        exact ih _ (max_le hi (hall' x List.mem_cons_self))
          (fun s hs => hall' s (List.mem_cons_of_mem x hs))
  exact haux π.steps 0 (Nat.zero_le B) hall

/-- A `(w₀, d)`-axiom is a clause with precisely `w₀` super-heavy pigeons (Definition 4.1). -/
def IsWDAxiom {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n) (w₀ : Nat) (d : Fin m → Nat)
    (C : Clause (m * n)) : Prop :=
  (superHeavyPigeons G hn d C).card = w₀

/-! ## Section 3: Filtered Pseudo-Width Upper Bound (`Lemma 4.2`) -/

/-- Strengthen clause `C` by keeping only literals belonging to a chosen pigeon subset `W`. -/
def restrictClauseToPigeons {m n : Nat} (hn : 0 < n) (W : Finset (Fin m)) (C : Clause (m * n)) :
    Clause (m * n) :=
  C.filter fun l => decide (varPigeon m n hn l.var ∈ W)

/-- `restrictClauseToPigeons hn W C` is a subclause of `C`. -/
theorem restrictClauseToPigeons_subset {m n : Nat} (hn : 0 < n) (W : Finset (Fin m))
    (C : Clause (m * n)) : ∀ l ∈ restrictClauseToPigeons hn W C, l ∈ C := fun _ h =>
  (List.mem_filter.mp h).1

/-- For `i ∈ W`, `restrictClauseToPigeons hn W C` preserves `clauseNhbd` identically; for `i ∉ W`,
its `clauseNhbd` is empty. -/
theorem clauseNhbd_restrictClauseToPigeons {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n)
    (W : Finset (Fin m)) (C : Clause (m * n)) (i : Fin m) :
    clauseNhbd G hn (restrictClauseToPigeons hn W C) i =
      if i ∈ W then clauseNhbd G hn C i else ∅ := by
  by_cases hi : i ∈ W
  · simp only [hi, ↓reduceIte]
    apply Finset.ext; intro h
    simp only [clauseNhbd, Finset.mem_filter, pigeonMatchSatClause_eq_true]
    constructor
    · rintro ⟨hhG, l, hl, hsat⟩
      exact ⟨hhG, l, restrictClauseToPigeons_subset hn W C l hl, hsat⟩
    · rintro ⟨hhG, l, hlC, hsat⟩
      have hp : varPigeon m n hn l.var = i := by
        dsimp only [pigeonMatchSatLit] at hsat
        by_contra hne
        simp [hne] at hsat
      refine ⟨hhG, l, ?_, hsat⟩
      exact List.mem_filter.mpr ⟨hlC, decide_eq_true (hp ▸ hi)⟩
  · simp only [hi, ↓reduceIte]
    apply Finset.ext; intro h
    simp only [clauseNhbd, Finset.mem_filter, pigeonMatchSatClause_eq_true, Finset.notMem_empty,
      iff_false]
    rintro ⟨_, l, hl, hsat⟩
    have hlW : varPigeon m n hn l.var ∈ W := of_decide_eq_true (List.mem_filter.mp hl).2
    have hp : varPigeon m n hn l.var = i := by
      dsimp only [pigeonMatchSatLit] at hsat
      by_contra hne
      simp [hne] at hsat
    exact hi (hp ▸ hlW)

/-- Strengthening a clause with `≥ w₀` super-heavy pigeons to a chosen `w₀`-subset `W` yields a
`(w₀, d)`-axiom of pseudo-width exactly `w₀`. -/
theorem restrictClauseToPigeons_isWDAxiom {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n)
    {w₀ : Nat} {d : Fin m → Nat} {δ : Fin m → ℝ}
    (hδ0 : ∀ i, 0 ≤ δ i) (hδd : ∀ i, δ i < (d i : ℝ))
    {C : Clause (m * n)} {W : Finset (Fin m)}
    (hWsub : W ⊆ superHeavyPigeons G hn d C) (hWcard : W.card = w₀) :
    IsWDAxiom G hn w₀ d (restrictClauseToPigeons hn W C) ∧
      clausePseudoWidth G hn d δ (restrictClauseToPigeons hn W C) = w₀ := by
  classical
  have hsh : superHeavyPigeons G hn d (restrictClauseToPigeons hn W C) = W := by
    ext i
    simp only [superHeavyPigeons, Finset.mem_filter, Finset.mem_univ, true_and, clauseDeg,
      clauseNhbd_restrictClauseToPigeons]
    by_cases hi : i ∈ W
    · simp only [hi, ↓reduceIte, iff_true]
      have hmem := hWsub hi
      unfold superHeavyPigeons at hmem
      exact (Finset.mem_filter.mp hmem).2
    · simp only [hi, ↓reduceIte, Finset.card_empty, iff_false, not_le]
      have hdpos : (0 : ℝ) < (d i : ℝ) := lt_of_le_of_lt (hδ0 i) (hδd i)
      exact Nat.cast_pos.mp hdpos
  have hhv : heavyPigeons G hn d δ (restrictClauseToPigeons hn W C) = W := by
    ext i
    simp only [heavyPigeons, Finset.mem_filter, Finset.mem_univ, true_and, clauseDeg,
      clauseNhbd_restrictClauseToPigeons]
    by_cases hi : i ∈ W
    · simp only [hi, ↓reduceIte, iff_true]
      have hmem := superHeavy_subset_heavy G hn hδ0 C (hWsub hi)
      unfold heavyPigeons at hmem
      exact (Finset.mem_filter.mp hmem).2
    · simp only [hi, ↓reduceIte, Finset.card_empty, Nat.cast_zero, iff_false, not_le]
      linarith [hδd i]
  exact ⟨by unfold IsWDAxiom; rw [hsh, hWcard], by unfold clausePseudoWidth; rw [hhv, hWcard]⟩

/-- Single-step strengthening operator for `Lemma 4.2`: turns a Case-1 step into a `(w₀, d)`-axiom
and otherwise replays the step from strengthened premises `prev'`. -/
noncomputable def strengthenOneStep {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n)
    (w₀ : Nat) (d : Fin m → Nat) (prev' : List (Clause (m * n))) (s : DAGResStep (m * n)) :
    DAGResStep (m * n) × CNF (m * n) :=
  if h : w₀ ≤ (superHeavyPigeons G hn d s.clause).card then
    let W := Classical.choose (Finset.exists_subset_card_eq h)
    let c' := restrictClauseToPigeons hn W s.clause
    (.axiomClause c', [c'])
  else
    match s with
    | .axiomClause c0 => (.axiomClause c0, [])
    | .weaken idx _ =>
        match prev'[idx]? with
        | some c0' => (.weaken idx c0', [])
        | none => (.axiomClause s.clause, [])
    | .resolve v iL iR _ =>
        match prev'[iL]?, prev'[iR]? with
        | some cL', some cR' =>
            if decide (⟨v, true⟩ ∈ cL') then
              if decide (⟨v, false⟩ ∈ cR') then
                let res := (cL'.filter fun l => decide (l ≠ ⟨v, true⟩)) ++
                  (cR'.filter fun l => decide (l ≠ ⟨v, false⟩))
                (.resolve v iL iR res, [])
              else (.weaken iR cR', [])
            else (.weaken iL cL', [])
        | _, _ => (.axiomClause s.clause, [])

/-- `strengthenOneStep` introduces at most one `(w₀, d)`-axiom. -/
theorem strengthenOneStep_axioms_length_le_one {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n)
    (w₀ : Nat) (d : Fin m → Nat) (prev' : List (Clause (m * n))) (s : DAGResStep (m * n)) :
    (strengthenOneStep G hn w₀ d prev' s).2.length ≤ 1 := by
  unfold strengthenOneStep
  split_ifs
  · simp
  · cases s with
    | axiomClause _ => simp
    | weaken idx _ =>
        dsimp only
        cases prev'[idx]? with
        | none => simp
        | some _ => simp
    | resolve v iL iR _ =>
        dsimp only
        cases prev'[iL]? with
        | none => simp
        | some _ =>
            cases prev'[iR]? with
            | none => simp
            | some _ =>
                dsimp only
                split_ifs <;> simp

/-- Helper for `Lemma 4.2`: build a 1-to-1 strengthened `DAGResStep` list replacing Case-1 clauses
by `(w₀, d)`-axioms and preserving `C'_t ⊆ C_t` at every index. -/
noncomputable def strengthenSteps {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n)
    (w₀ : Nat) (d : Fin m → Nat) :
    List (Clause (m * n)) → List (DAGResStep (m * n)) →
      List (DAGResStep (m * n)) × CNF (m * n)
  | _, [] => ([], [])
  | prev', s :: ss =>
      let p := strengthenOneStep G hn w₀ d prev' s
      let rest := strengthenSteps G hn w₀ d (prev' ++ [p.1.clause]) ss
      (p.1 :: rest.1, p.2 ++ rest.2)

/-- Length of `strengthenSteps` equals the input step list length, and at most that many axioms are
added. -/
theorem strengthenSteps_lengths {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n)
    (w₀ : Nat) (d : Fin m → Nat) :
    ∀ (prev' : List (Clause (m * n))) (ss : List (DAGResStep (m * n))),
      (strengthenSteps G hn w₀ d prev' ss).1.length = ss.length ∧
      (strengthenSteps G hn w₀ d prev' ss).2.length ≤ ss.length
  | _, [] => ⟨rfl, le_rfl⟩
  | prev', s :: ss => by
      dsimp only [strengthenSteps]
      have hrec := strengthenSteps_lengths G hn w₀ d
        (prev' ++ [(strengthenOneStep G hn w₀ d prev' s).1.clause]) ss
      have hax := strengthenOneStep_axioms_length_le_one G hn w₀ d prev' s
      refine ⟨by simp [hrec.1], ?_⟩
      rw [List.length_append, List.length_cons]
      omega

/-- Prefix correspondence invariant for `strengthenSteps`: `prev'` has the same length as `prev`
and each clause of `prev'` is a subclause of the corresponding clause of `prev`. -/
def StrengthenInv {n : Nat} (prev prev' : List (Clause n)) : Prop :=
  prev'.length = prev.length ∧
    ∀ (j : Nat) (c : Clause n), prev[j]? = some c →
      ∃ c' : Clause n, prev'[j]? = some c' ∧ ∀ l ∈ c', l ∈ c

/-- Extending `StrengthenInv` by one strengthened clause pair. -/
theorem StrengthenInv.snoc {n : Nat} {prev prev' : List (Clause n)}
    (hinv : StrengthenInv prev prev') {c c' : Clause n} (hsub : ∀ l ∈ c', l ∈ c) :
    StrengthenInv (prev ++ [c]) (prev' ++ [c']) := by
  refine ⟨by simp [hinv.1], fun j cj hget => ?_⟩
  rcases Nat.lt_or_ge j prev.length with hlt | hge
  · have hlt' : j < prev'.length := hinv.1.symm ▸ hlt
    rw [List.getElem?_append_left hlt] at hget
    obtain ⟨cj', hget', hsub'⟩ := hinv.2 j cj hget
    exact ⟨cj', by rw [List.getElem?_append_left hlt']; exact hget', hsub'⟩
  · have hj_lt : j < (prev ++ [c]).length := (List.getElem?_eq_some_iff.mp hget).1
    rw [List.length_append, List.length_singleton] at hj_lt
    have hj_eq : j = prev.length := by omega
    subst hj_eq
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hget
    have hcj : cj = c := Option.some.inj hget.symm
    subst hcj
    refine ⟨c', ?_, hsub⟩
    rw [List.getElem?_append_right hinv.1.le, hinv.1, Nat.sub_self, List.getElem?_cons_zero]

/-- Soundness, axiom characterization, subclause preservation, and pseudo-width bound for
`strengthenSteps`. -/
theorem strengthenSteps_spec {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n)
    {w₀ B : Nat} {d : Fin m → Nat} {δ : Fin m → ℝ}
    (hδ0 : ∀ i, 0 ≤ δ i) (hδd : ∀ i, δ i < (d i : ℝ)) (hw₀B : w₀ ≤ B)
    (cnf : CNF (m * n)) :
    ∀ (prev prev' : List (Clause (m * n))) (ss : List (DAGResStep (m * n))),
      StrengthenInv prev prev' →
      dagStepsValid cnf prev ss = true →
      (∀ s ∈ ss, w₀ ≤ (superHeavyPigeons G hn d s.clause).card ∨
        clausePseudoWidth G hn d δ s.clause ≤ B) →
      let res := strengthenSteps G hn w₀ d prev' ss
      (∀ a ∈ res.2, IsWDAxiom G hn w₀ d a) ∧
      ((∀ cnfExt : CNF (m * n), (∀ a ∈ res.2, a ∈ cnfExt) →
        dagStepsValid (cnf ++ cnfExt) prev' res.1 = true) ∧
      ((∀ s' ∈ res.1, clausePseudoWidth G hn d δ s'.clause ≤ B) ∧
      (∀ (hne : ss ≠ []) (hne' : res.1 ≠ []),
        ∀ l ∈ (res.1.getLast hne').clause, l ∈ (ss.getLast hne).clause))) := by
  intro prev prev' ss
  induction ss generalizing prev prev' with
  | nil =>
      intro _ _ _
      dsimp only [strengthenSteps]
      exact ⟨(fun _ h => nomatch h), (fun _ _ => rfl), (fun _ h => nomatch h),
        (fun h => absurd rfl h)⟩
  | cons s ss ih =>
      intro hinv hval hcase
      simp only [dagStepsValid, Bool.and_eq_true] at hval
      dsimp only [strengthenSteps]
      by_cases hsh : w₀ ≤ (superHeavyPigeons G hn d s.clause).card
      · -- Case 1: strengthen `s.clause` into a `(w₀, d)`-axiom `c'`.
        set W := Classical.choose (Finset.exists_subset_card_eq hsh)
        have hWspec := Classical.choose_spec (Finset.exists_subset_card_eq hsh)
        set c' := restrictClauseToPigeons hn W s.clause
        have hp_eq : strengthenOneStep G hn w₀ d prev' s = (.axiomClause c', [c']) := by
          unfold strengthenOneStep; simp only [hsh, ↓reduceDIte, W, c']
        rw [hp_eq]
        dsimp only
        have hsub : ∀ l ∈ c', l ∈ s.clause := restrictClauseToPigeons_subset hn W s.clause
        have hwd := restrictClauseToPigeons_isWDAxiom G hn hδ0 hδd hWspec.1 hWspec.2
        have hrec := ih (prev ++ [s.clause]) (prev' ++ [c']) (hinv.snoc hsub) hval.2
          (fun x hx => hcase x (List.mem_cons_of_mem s hx))
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro a ha
          rcases List.mem_append.mp ha with ha1 | ha2
          · rw [List.mem_singleton.mp ha1]; exact hwd.1
          · exact hrec.1 a ha2
        · intro cnfExt hExt
          simp only [dagStepsValid, Bool.and_eq_true, DAGResStep.isValid, decide_eq_true_eq,
            DAGResStep.clause]
          refine ⟨List.mem_append_right cnf (hExt c' (List.mem_append_left _ List.mem_cons_self)),
            hrec.2.1 cnfExt (fun a ha => hExt a (List.mem_append_right _ ha))⟩
        · intro s' hs'
          rcases List.mem_cons.mp hs' with rfl | hs'2
          · simp only [DAGResStep.clause]; rw [hwd.2]; exact hw₀B
          · exact hrec.2.2.1 s' hs'2
        · intro _ _ l hl
          cases ss with
          | nil =>
              simp only [strengthenSteps, List.getLast_singleton, DAGResStep.clause] at hl ⊢
              exact hsub l hl
          | cons s2 ss2 =>
              have hne_tail : (s2 :: ss2) ≠ [] := List.cons_ne_nil _ _
              have hne'_tail : (strengthenSteps G hn w₀ d (prev' ++ [c']) (s2 :: ss2)).1 ≠ [] := by
                intro he
                have hlen := (strengthenSteps_lengths G hn w₀ d (prev' ++ [c']) (s2 :: ss2)).1
                rw [he] at hlen; simp at hlen
              simp only [DAGResStep.clause] at hl
              rw [List.getLast_cons hne'_tail] at hl
              rw [List.getLast_cons hne_tail]
              exact hrec.2.2.2 hne_tail hne'_tail l hl
      · -- Case 2: `clausePseudoWidth s.clause ≤ B`; derive `s'` from strengthened premises.
        have hB : clausePseudoWidth G hn d δ s.clause ≤ B :=
          (hcase s List.mem_cons_self).resolve_left hsh
        set s' := (strengthenOneStep G hn w₀ d prev' s).1
        have hax_nil : (strengthenOneStep G hn w₀ d prev' s).2 = [] := by
          unfold strengthenOneStep
          simp only [hsh, ↓reduceDIte]
          cases s with
          | axiomClause _ => rfl
          | weaken idx _ =>
              dsimp only
              cases prev'[idx]? with
              | none => rfl
              | some _ => rfl
          | resolve v iL iR _ =>
              dsimp only
              cases prev'[iL]? with
              | none => rfl
              | some _ =>
                  cases prev'[iR]? with
                  | none => rfl
                  | some _ =>
                      dsimp only
                      split_ifs <;> rfl
        have hstep_ok :
            (∀ l ∈ s'.clause, l ∈ s.clause) ∧
            (∀ cnfExt : CNF (m * n), s'.isValid (cnf ++ cnfExt) prev' = true) := by
          dsimp only [s']
          unfold strengthenOneStep
          simp only [hsh, ↓reduceDIte]
          cases s with
          | axiomClause c0 =>
              have hv := hval.1
              simp only [DAGResStep.isValid, decide_eq_true_eq] at hv
              exact ⟨fun _ h => h, fun cnfExt => by
                simp only [DAGResStep.isValid, decide_eq_true_eq]
                exact List.mem_append_left cnfExt hv⟩
          | weaken idx c =>
              obtain ⟨c0, hget, hsub0⟩ := weaken_isValid_elim hval.1
              obtain ⟨c0', hget', hsub'⟩ := hinv.2 idx c0 hget
              dsimp only
              rw [hget']
              refine ⟨fun l hl => hsub0 l (hsub' l hl), fun _ => ?_⟩
              exact weaken_isValid_of hget' fun _ h => h
          | resolve v iL iR c =>
              obtain ⟨cL, cR, hL, hR, hcond⟩ := resolve_isValid_elim hval.1
              obtain ⟨cL', hgetL', hsubL⟩ := hinv.2 iL cL hL
              obtain ⟨cR', hgetR', hsubR⟩ := hinv.2 iR cR hR
              simp only [resolveCond, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
                decide_eq_true_eq] at hcond
              rcases hcond with ⟨⟨⟨_, _⟩, hLall⟩, hRall⟩
              dsimp only
              rw [hgetL', hgetR']
              by_cases hpL : ⟨v, true⟩ ∈ cL'
              · simp only [hpL, decide_true, ↓reduceIte]
                by_cases hpR : ⟨v, false⟩ ∈ cR'
                · simp only [hpR, decide_true, ↓reduceIte]
                  refine ⟨?_, fun _ => ?_⟩
                  · intro l hl
                    simp only [DAGResStep.clause, List.mem_append, List.mem_filter,
                      decide_eq_true_eq] at hl
                    rcases hl with ⟨hl1, hne1⟩ | ⟨hr1, hne2⟩
                    · exact (hLall l (hsubL l hl1)).resolve_left hne1
                    · exact (hRall l (hsubR l hr1)).resolve_left hne2
                  · refine resolve_isValid_of hgetL' hgetR' ?_
                    simp only [resolveCond, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
                      decide_eq_true_eq, List.mem_append, List.mem_filter]
                    refine ⟨⟨⟨hpL, hpR⟩, fun l hl => ?_⟩, fun l hl => ?_⟩
                    · by_cases hlv : l = ⟨v, true⟩
                      · exact Or.inl hlv
                      · exact Or.inr (Or.inl ⟨hl, hlv⟩)
                    · by_cases hlv : l = ⟨v, false⟩
                      · exact Or.inl hlv
                      · exact Or.inr (Or.inr ⟨hl, hlv⟩)
                · simp only [hpR, decide_false, Bool.false_eq_true, ↓reduceIte]
                  refine ⟨fun l hl => ?_, fun _ => weaken_isValid_of hgetR' fun _ h => h⟩
                  exact (hRall l (hsubR l hl)).resolve_left (fun heq => hpR (heq ▸ hl))
              · simp only [hpL, decide_false, Bool.false_eq_true, ↓reduceIte]
                refine ⟨fun l hl => ?_, fun _ => weaken_isValid_of hgetL' fun _ h => h⟩
                exact (hLall l (hsubL l hl)).resolve_left (fun heq => hpL (heq ▸ hl))
        rw [hax_nil, List.nil_append]
        have hsub : ∀ l ∈ s'.clause, l ∈ s.clause := hstep_ok.1
        have hpw' : clausePseudoWidth G hn d δ s'.clause ≤ B :=
          (Finset.card_le_card (heavyPigeons_mono G hn hsub)).trans hB
        have hrec := ih (prev ++ [s.clause]) (prev' ++ [s'.clause]) (hinv.snoc hsub) hval.2
          (fun x hx => hcase x (List.mem_cons_of_mem s hx))
        refine ⟨hrec.1, ?_, ?_, ?_⟩
        · intro cnfExt hExt
          simp only [dagStepsValid, Bool.and_eq_true]
          exact ⟨hstep_ok.2 cnfExt, hrec.2.1 cnfExt hExt⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx2
          · exact hpw'
          · exact hrec.2.2.1 x hx2
        · intro _ _ l hl
          cases ss with
          | nil =>
              simp only [strengthenSteps, List.getLast_singleton] at hl ⊢
              exact hsub l hl
          | cons s2 ss2 =>
              have hne_tail : (s2 :: ss2) ≠ [] := List.cons_ne_nil _ _
              have hne'_tail :
                  (strengthenSteps G hn w₀ d (prev' ++ [s'.clause]) (s2 :: ss2)).1 ≠ [] := by
                intro he
                have hlen := (strengthenSteps_lengths G hn w₀ d (prev' ++ [s'.clause]) (s2 :: ss2)).1
                rw [he] at hlen; simp at hlen
              rw [List.getLast_cons hne'_tail] at hl
              rw [List.getLast_cons hne_tail]
              exact hrec.2.2.2 hne_tail hne'_tail l hl

/-- **Lemma 4.2 (Filtered Pseudo-Width Upper Bound):** Given any `DAGResProof` `π` of `FPHP(G)`
with `α ≥ 2`, `α² ≤ w₀`, `α² ≤ m`, `Real.log π.size < w₀`, and `δ_i = Δ_G(i) * ln α / ln m ≥ 1`,
there exist thresholds `d_i` with `δ_i < d_i ≤ Δ_G(i)`, a list `A` of at most `π.size` `(w₀, d)`-
axioms, and a refutation `π'` of `FPHP(G) ++ A` of pseudo-width at most `65 * α * w₀`. -/
theorem fphp_filter_to_low_pseudowidth {m n w₀ α : Nat} (G : BipartiteGraph m n) (hn : 0 < n)
    (hα : 2 ≤ α) (hw₀ : α ^ 2 ≤ w₀) (hm : α ^ 2 ≤ m)
    (π : DAGResProof (graphFPHPCNF G)) (hL : Real.log (π.size : ℝ) < (w₀ : ℝ))
    (hδ1 : ∀ i : Fin m, 1 ≤ ((G i).card : ℝ) * Real.log (α : ℝ) / Real.log (m : ℝ)) :
    let δ : Fin m → ℝ := fun i => ((G i).card : ℝ) * Real.log (α : ℝ) / Real.log (m : ℝ)
    ∃ (d : Fin m → Nat) (A : CNF (m * n)) (π' : DAGResProof (graphFPHPCNF G ++ A)),
      (∀ i : Fin m, δ i < (d i : ℝ) ∧ d i ≤ (G i).card) ∧
      A.length ≤ π.size ∧
      (∀ a ∈ A, IsWDAxiom G hn w₀ d a) ∧
      π'.size ≤ π.size ∧
      proofPseudoWidth G hn d δ π' ≤ 65 * α * w₀ := by
  classical
  intro δ
  have hαr : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
  have hlogα : 0 < Real.log (α : ℝ) := Real.log_pos (by linarith)
  have hmr : ((α : ℝ) ^ 2) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by nlinarith)
  have hδpos : ∀ i : Fin m, 0 < δ i := fun i => lt_of_lt_of_le zero_lt_one (hδ1 i)
  let rVec : Fin π.steps.length → Fin m → Nat := fun ℓ i =>
    Nat.floor ((((G i).card - clauseDeg G hn (π.steps[ℓ.val].clause) i : Nat) : ℝ) / δ i) + 1
  obtain ⟨r, hr_range, hr_filter⟩ :=
    pigeon_filter_lemma hα hw₀ hL hm rVec (fun _ _ => Nat.succ_pos _)
  set t := Nat.floor (Real.log (m : ℝ) / Real.log (α : ℝ)) - 1
  have h2le : (2 : ℝ) ≤ Real.log (m : ℝ) / Real.log (α : ℝ) := by
    rw [le_div_iff₀ hlogα]
    have hlog2 : Real.log ((α : ℝ) ^ 2) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by positivity) hmr
    rw [Real.log_pow] at hlog2
    simpa using hlog2
  have ht_add : ((t + 1 : Nat) : ℝ) ≤ Real.log (m : ℝ) / Real.log (α : ℝ) := by
    have hfl2 : 2 ≤ Nat.floor (Real.log (m : ℝ) / Real.log (α : ℝ)) := Nat.le_floor h2le
    have heq : t + 1 = Nat.floor (Real.log (m : ℝ) / Real.log (α : ℝ)) := by dsimp only [t]; omega
    rw [heq]
    exact Nat.floor_le (by positivity)
  -- Threshold vector `d_i = Δ_G(i) - ⌈δ_i r_i⌉₊ + 1` (Equation 4.8).
  let d : Fin m → Nat := fun i => (G i).card - Nat.ceil (δ i * (r i : ℝ)) + 1
  have hd_bounds : ∀ i : Fin m, δ i < (d i : ℝ) ∧ d i ≤ (G i).card := by
    intro i
    have hr1 : 1 ≤ r i := (hr_range i).1
    have hrt : r i ≤ t := (hr_range i).2
    have hprod_le : δ i * ((r i + 1 : Nat) : ℝ) ≤ ((G i).card : ℝ) := by
      have hri1 : ((r i + 1 : Nat) : ℝ) ≤ Real.log (m : ℝ) / Real.log (α : ℝ) :=
        le_trans (by exact_mod_cast (Nat.add_le_add_right hrt 1)) ht_add
      calc δ i * ((r i + 1 : Nat) : ℝ)
          ≤ δ i * (Real.log (m : ℝ) / Real.log (α : ℝ)) :=
            mul_le_mul_of_nonneg_left hri1 (le_of_lt (hδpos i))
        _ = ((G i).card : ℝ) := by
            dsimp only [δ]
            field_simp [ne_of_gt hlogα, ne_of_gt hlogm]
    have hceil_ge1 : 1 ≤ Nat.ceil (δ i * (r i : ℝ)) := by
      have h1 : (0 : ℝ) < δ i * (r i : ℝ) :=
        mul_pos (hδpos i) (Nat.cast_pos.mpr (by omega))
      exact Nat.ceil_pos.mpr h1
    have hceil_le : Nat.ceil (δ i * (r i : ℝ)) ≤ (G i).card := by
      have hle1 : δ i * (r i : ℝ) ≤ ((G i).card : ℝ) := by
        have : (r i : ℝ) ≤ ((r i + 1 : Nat) : ℝ) := by push_cast; linarith
        exact le_trans (mul_le_mul_of_nonneg_left this (le_of_lt (hδpos i))) hprod_le
      exact Nat.ceil_le.mpr hle1
    have hceil_lt : (Nat.ceil (δ i * (r i : ℝ)) : ℝ) < δ i * (r i : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (le_of_lt (hδpos i)) (Nat.cast_nonneg _))
    refine ⟨?_, by dsimp only [d]; omega⟩
    have hd_cast : (d i : ℝ) = ((G i).card : ℝ) - (Nat.ceil (δ i * (r i : ℝ)) : ℝ) + 1 := by
      dsimp only [d]
      rw [Nat.cast_add, Nat.cast_sub hceil_le, Nat.cast_one]
    rw [hd_cast]
    push_cast at hprod_le
    linarith
  -- Relate `rVec` filter outcomes to super-heavy and heavy pigeon counts.
  have hcase_steps : ∀ s ∈ π.steps,
      w₀ ≤ (superHeavyPigeons G hn d s.clause).card ∨
      clausePseudoWidth G hn d δ s.clause ≤ 65 * α * w₀ := by
    intro s hs
    obtain ⟨idx, hidx, hs_eq⟩ := List.getElem_of_mem hs
    let ℓ : Fin π.steps.length := ⟨idx, hidx⟩
    rcases hr_filter ℓ with h1 | h2
    · left
      refine h1.trans (Finset.card_le_card fun i hi => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, rVec, ℓ, hs_eq] at hi
      simp only [superHeavyPigeons, Finset.mem_filter, Finset.mem_univ, true_and]
      have hfl_lt :
          Nat.floor ((((G i).card - clauseDeg G hn s.clause i : Nat) : ℝ) / δ i) < r i := by omega
      have hlt_r :
          ((((G i).card - clauseDeg G hn s.clause i : Nat) : ℝ) / δ i) < (r i : ℝ) :=
        (Nat.floor_lt (div_nonneg (Nat.cast_nonneg _) (le_of_lt (hδpos i)))).mp hfl_lt
      have hdiff_lt : (((G i).card - clauseDeg G hn s.clause i : Nat) : ℝ) <
          (Nat.ceil (δ i * (r i : ℝ)) : ℝ) :=
        lt_of_lt_of_le ((div_lt_iff₀ (hδpos i)).mp hlt_r)
          (by rw [mul_comm]; exact Nat.le_ceil _)
      have hdiff_nat : (G i).card - clauseDeg G hn s.clause i < Nat.ceil (δ i * (r i : ℝ)) := by
        exact_mod_cast hdiff_lt
      have hdeg_le := clauseDeg_le_leftDeg G hn s.clause i
      have hceil_le : Nat.ceil (δ i * (r i : ℝ)) ≤ (G i).card := by
        have hlt_fl := (hd_bounds i).1
        by_contra hgt
        have hd1 : d i = 1 := by dsimp only [d]; omega
        have := hδ1 i
        rw [hd1, Nat.cast_one] at hlt_fl
        linarith
      dsimp only [d]; omega
    · right
      refine (Finset.card_le_card fun i hi => ?_).trans h2
      simp only [heavyPigeons, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, rVec, ℓ, hs_eq]
      have hceil_le : Nat.ceil (δ i * (r i : ℝ)) ≤ (G i).card := by
        have h := (hd_bounds i).2
        have h1 : 1 ≤ Nat.ceil (δ i * (r i : ℝ)) :=
          Nat.ceil_pos.mpr (mul_pos (hδpos i) (Nat.cast_pos.mpr (by have := (hr_range i).1; omega)))
        have h2' : (0 : ℝ) < δ i * (r i : ℝ) :=
          mul_pos (hδpos i) (Nat.cast_pos.mpr (by have := (hr_range i).1; omega))
        have hlt_fl := (hd_bounds i).1
        -- `d i = (G i).card - ceil + 1 > δ i ≥ 1` implies `ceil ≤ (G i).card`.
        by_contra hgt
        have hsub0 : (G i).card - Nat.ceil (δ i * (r i : ℝ)) = 0 := by omega
        have hd1 : d i = 1 := by dsimp only [d]; omega
        have := hδ1 i
        rw [hd1, Nat.cast_one] at hlt_fl
        linarith
      have hceil_lt : (Nat.ceil (δ i * (r i : ℝ)) : ℝ) < δ i * (r i : ℝ) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (le_of_lt (hδpos i)) (Nat.cast_nonneg _))
      have hd_cast : (d i : ℝ) = ((G i).card : ℝ) - (Nat.ceil (δ i * (r i : ℝ)) : ℝ) + 1 := by
        dsimp only [d]; rw [Nat.cast_add, Nat.cast_sub hceil_le, Nat.cast_one]
      have hdiff_lt : (((G i).card - clauseDeg G hn s.clause i : Nat) : ℝ) <
          δ i * ((r i + 1 : Nat) : ℝ) := by
        rw [Nat.cast_sub (clauseDeg_le_leftDeg G hn s.clause i)]
        push_cast
        linarith
      have hdiv_lt :
          (((G i).card - clauseDeg G hn s.clause i : Nat) : ℝ) / δ i < ((r i + 1 : Nat) : ℝ) :=
        (div_lt_iff₀ (hδpos i)).mpr (by linarith)
      have hfl_lt :
          Nat.floor ((((G i).card - clauseDeg G hn s.clause i : Nat) : ℝ) / δ i) < r i + 1 :=
        (Nat.floor_lt (div_nonneg (Nat.cast_nonneg _) (le_of_lt (hδpos i)))).mpr hdiv_lt
      omega
  have hw₀B : w₀ ≤ 65 * α * w₀ := by
    have : 1 ≤ 65 * α := by omega
    calc w₀ = 1 * w₀ := (Nat.one_mul w₀).symm
      _ ≤ (65 * α) * w₀ := Nat.mul_le_mul_right w₀ this
  have hspec := strengthenSteps_spec G hn (fun i => le_of_lt (hδpos i))
    (fun i => (hd_bounds i).1) hw₀B (graphFPHPCNF G) [] [] π.steps
    ⟨rfl, fun _ _ h => by simp at h⟩ π.valid hcase_steps
  have hlens := strengthenSteps_lengths G hn w₀ d [] π.steps
  set res := strengthenSteps G hn w₀ d [] π.steps
  have hne' : res.1 ≠ [] := by
    intro he
    have := hlens.1
    rw [he, List.length_nil] at this
    exact π.nonempty (List.eq_nil_of_length_eq_zero this.symm)
  have hlast' : (res.1.getLast hne').clause = [] := by
    have hsub_last := hspec.2.2.2 π.nonempty hne'
    rw [π.last_nil] at hsub_last
    cases hcl : (res.1.getLast hne').clause with
    | nil => rfl
    | cons l _ => exact False.elim (nomatch hsub_last l (hcl ▸ List.mem_cons_self))
  let π' : DAGResProof (graphFPHPCNF G ++ res.2) :=
    { steps := res.1
      valid := hspec.2.1 res.2 (fun _ h => h)
      nonempty := hne'
      last_nil := hlast' }
  refine ⟨d, res.2, π', hd_bounds, hlens.2, hspec.1, le_of_eq hlens.1,
    proofPseudoWidth_le_of_forall G hn d δ π' hspec.2.2.1⟩

/-! ## Section 4: Tensor Lossy Counting & Pseudo-Width Lower Bound (`Lemmas 4.9, 4.10, 4.3`) -/

/-- Lossy-counting tensor dimension `dim(Λ_i) = Δ_G(i) - d_i + ⌊Δ_G(i) * ξ⌋₊` for each pigeon. -/
noncomputable def fphpDim {m n : Nat} (G : BipartiteGraph m n) (d : Fin m → Nat) (ξ : ℝ)
    (i : Fin m) : Nat :=
  (G i).card - d i + Nat.floor (((G i).card : ℝ) * ξ)

/-- Linear subspace `λ(φ)` associated with a partial matching `φ` (Equation 4.10). -/
def matchingSubspace {m n : Nat} {G : BipartiteGraph m n} (dims : Fin m → Nat)
    (φ : PartialMatching G) : Submodule ℚ (TensorSpace dims) :=
  boxSpan fun i =>
    if i ∈ φ.dom then {vandermondeVec (dims i) ((φ.toFun i).val : ℚ)} else Set.univ

/-- Extension monotonicity: if `η` extends `φ`, then `λ(η) ≤ λ(φ)`. -/
theorem matchingSubspace_le_of_extends {m n : Nat} {G : BipartiteGraph m n} (dims : Fin m → Nat)
    {φ η : PartialMatching G} (hdom : φ.dom ⊆ η.dom)
    (hagree : ∀ i ∈ φ.dom, η.toFun i = φ.toFun i) :
    matchingSubspace dims η ≤ matchingSubspace dims φ := by
  refine boxSpan_mono fun i => ?_
  by_cases hi : i ∈ φ.dom
  · simp only [hi, hdom hi, ↓reduceIte, hagree i hi]
    exact Set.Subset.rfl
  · simp only [hi, ↓reduceIte]
    exact Set.subset_univ _

/-- Zero-space predicate `φ ∈ Z(C)` (Equation 4.11): `dom(φ) = closure(C)` and `C ↾ φ ≠ 1`. -/
def InZeroSpace {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n) (r Δ : Nat) (ξ : ℝ)
    (d : Fin m → Nat) (δ : Fin m → ℝ) (C : Clause (m * n)) (φ : PartialMatching G) : Prop :=
  φ.dom = bipartiteClosure G r ((1 - 3 * ξ) * (Δ : ℝ)) (heavyPigeons G hn d δ C) ∧
    ¬ matchingSatClause hn φ C

/-- Linear space `λ(C) = span { λ(φ) | φ ∈ Z(C) }` associated with clause `C` (Equation 4.12). -/
noncomputable def clauseSubspace {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n) (r Δ : Nat)
    (ξ : ℝ) (d : Fin m → Nat) (δ : Fin m → ℝ) (dims : Fin m → Nat) (C : Clause (m * n)) :
    Submodule ℚ (TensorSpace dims) :=
  ⨆ (φ : PartialMatching G) (_ : InZeroSpace G hn r Δ ξ d δ C φ), matchingSubspace dims φ

/-- The empty clause `⊥` spans the entire tensor space: `λ([]) = ⊤`. -/
theorem clauseSubspace_nil {m n r Δ : Nat} {G : BipartiteGraph m n} {hn : 0 < n}
    {ξ : ℝ} {d : Fin m → Nat} {δ : Fin m → ℝ} {dims : Fin m → Nat}
    (hexp : IsBipartiteBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ)))
    (hΔ1 : 1 ≤ Δ) (hξ0 : 0 < ξ) (hξ4 : ξ ≤ 1 / 4) (hδd : ∀ i, δ i < (d i : ℝ)) :
    clauseSubspace G hn r Δ ξ d δ dims [] = ⊤ := by
  have hν_pos : 0 < (1 - 3 * ξ) * (Δ : ℝ) := by
    have hΔr : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
    nlinarith
  have hν_le : (1 - 3 * ξ) * (Δ : ℝ) ≤ (1 - 2 * ξ) * (Δ : ℝ) := by
    have hΔr : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
    nlinarith
  let φ0 : PartialMatching G := PartialMatching.empty G ⟨0, hn⟩
  have hzero : InZeroSpace G hn r Δ ξ d δ [] φ0 := by
    refine ⟨?_, ?_⟩
    · rw [heavyPigeons_nil G hn hδd, bipartiteClosure_empty hexp hν_pos hν_le]; rfl
    · rintro ⟨i, hi, _⟩; exact Finset.notMem_empty i hi
  rw [eq_top_iff]
  have htop : matchingSubspace dims φ0 = ⊤ := by
    have heq : (fun i : Fin m => if i ∈ φ0.dom then
        ({vandermondeVec (dims i) ((φ0.toFun i).val : ℚ)} : Set (Fin (dims i) → ℚ))
        else Set.univ) = fun _ => Set.univ := by
      ext i v; simp [φ0, PartialMatching.empty]
    unfold matchingSubspace
    rw [heq]
    exact boxSpan_univ_eq_top
  rw [← htop]
  exact le_iSup₂ (f := fun (φ : PartialMatching G) (_ : InZeroSpace G hn r Δ ξ d δ [] φ) =>
    matchingSubspace dims φ) φ0 hzero

/-- Every axiom `A ∈ graphFPHPCNF G` has empty zero-space (`λ(A) = ⊥`) whenever `1 ≤ δ_i`,
`d_i ≤ Δ_G(i)`, and `2 ≤ r`. -/
theorem fphp_axiom_clauseSubspace_bot {m n r Δ : Nat} {G : BipartiteGraph m n} {hn : 0 < n}
    {ξ : ℝ} {d : Fin m → Nat} {δ : Fin m → ℝ} {dims : Fin m → Nat}
    (hδ1 : ∀ i, 1 ≤ δ i) (hd_le : ∀ i, d i ≤ (G i).card)
    {A : Clause (m * n)} (hA : A ∈ graphFPHPCNF G) :
    clauseSubspace G hn r Δ ξ d δ dims A = ⊥ := by
  classical
  rw [eq_bot_iff]
  refine iSup₂_le fun φ hφ => ?_
  exfalso
  unfold graphFPHPCNF at hA
  rw [List.mem_append, List.mem_append] at hA
  rcases hA with (hP | hF) | hH
  · -- Pigeon axiom `P_p`: `p` is heavy and satisfied by every `h ∈ G p`.
    rw [List.mem_map] at hP
    obtain ⟨p, _, rfl⟩ := hP
    have hsat_all : ∀ h ∈ G p, pigeonMatchSatClause hn p h (graphPigeonClause G p) = true := by
      intro h hh
      rw [pigeonMatchSatClause_eq_true]
      refine ⟨⟨edgeVar m n p h, true⟩, ?_, ?_⟩
      · unfold graphPigeonClause
        rw [List.mem_map]
        exact ⟨h, List.mem_filter.mpr ⟨List.mem_finRange h, decide_eq_true hh⟩, rfl⟩
      · simp [pigeonMatchSatLit, varPigeon_edgeVar, varHole_edgeVar]
    have hdeg_eq : clauseDeg G hn (graphPigeonClause G p) p = (G p).card := by
      unfold clauseDeg clauseNhbd
      have : (G p).filter (fun h => pigeonMatchSatClause hn p h (graphPigeonClause G p) = true) =
          G p := Finset.filter_true_of_mem hsat_all
      rw [this]
    have hp_heavy : p ∈ heavyPigeons G hn d δ (graphPigeonClause G p) := by
      simp only [heavyPigeons, Finset.mem_filter, Finset.mem_univ, true_and, hdeg_eq]
      have h1 : (d p : ℝ) ≤ ((G p).card : ℝ) := by exact_mod_cast hd_le p
      linarith [hδ1 p]
    have hp_dom : p ∈ φ.dom := by
      rw [hφ.1]; exact subset_bipartiteClosure G r _ _ hp_heavy
    exact hφ.2 ⟨p, hp_dom, hsat_all (φ.toFun p) (φ.mem_graph p hp_dom)⟩
  · -- Functionality axiom `F_{p, h, h'}`: `p` is heavy and satisfied by every `h0 ∈ G p`.
    unfold graphFuncClauses at hF
    rw [List.mem_flatMap] at hF
    obtain ⟨p, _, hF⟩ := hF
    rw [List.mem_flatMap] at hF
    obtain ⟨h1, hh1, hF⟩ := hF
    rw [List.mem_map] at hF
    obtain ⟨h2, hh2, rfl⟩ := hF
    have hlt12 : h1 < h2 := (of_decide_eq_true (List.mem_filter.mp hh2).2).1
    have hne12 : h1 ≠ h2 := ne_of_lt hlt12
    have hsat_all : ∀ h0 ∈ G p,
        pigeonMatchSatClause hn p h0
          [⟨edgeVar m n p h1, false⟩, ⟨edgeVar m n p h2, false⟩] = true := by
      intro h0 _
      rw [pigeonMatchSatClause_eq_true]
      by_cases heq : h0 = h1
      · refine ⟨⟨edgeVar m n p h2, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        simp [pigeonMatchSatLit, varPigeon_edgeVar, varHole_edgeVar, heq, hne12.symm]
      · refine ⟨⟨edgeVar m n p h1, false⟩, List.mem_cons_self, ?_⟩
        simp [pigeonMatchSatLit, varPigeon_edgeVar, varHole_edgeVar, Ne.symm heq]
    have hdeg_eq :
        clauseDeg G hn [⟨edgeVar m n p h1, false⟩, ⟨edgeVar m n p h2, false⟩] p = (G p).card := by
      unfold clauseDeg clauseNhbd
      rw [Finset.filter_true_of_mem hsat_all]
    have hp_heavy :
        p ∈ heavyPigeons G hn d δ [⟨edgeVar m n p h1, false⟩, ⟨edgeVar m n p h2, false⟩] := by
      simp only [heavyPigeons, Finset.mem_filter, Finset.mem_univ, true_and, hdeg_eq]
      have h1' : (d p : ℝ) ≤ ((G p).card : ℝ) := by exact_mod_cast hd_le p
      linarith [hδ1 p]
    have hp_dom : p ∈ φ.dom := by
      rw [hφ.1]; exact subset_bipartiteClosure G r _ _ hp_heavy
    exact hφ.2 ⟨p, hp_dom, hsat_all (φ.toFun p) (φ.mem_graph p hp_dom)⟩
  · -- Hole injectivity axiom `H_{p1, p2, h}`: both `p1` and `p2` are heavy (degree `≥ Δ_G - 1`).
    unfold graphHoleClauses at hH
    rw [List.mem_flatMap] at hH
    obtain ⟨p1, _, hH⟩ := hH
    rw [List.mem_flatMap] at hH
    obtain ⟨h, hh1, hH⟩ := hH
    rw [List.mem_map] at hH
    obtain ⟨p2, hp2, rfl⟩ := hH
    have hp12 : p1 < p2 := (of_decide_eq_true (List.mem_filter.mp hp2).2).1
    have hne12 : p1 ≠ p2 := ne_of_lt hp12
    have hsat_p1 : ∀ h0 ∈ (G p1).erase h,
        pigeonMatchSatClause hn p1 h0
          [⟨edgeVar m n p1 h, false⟩, ⟨edgeVar m n p2 h, false⟩] = true := by
      intro h0 hh0
      rw [pigeonMatchSatClause_eq_true]
      refine ⟨⟨edgeVar m n p1 h, false⟩, List.mem_cons_self, ?_⟩
      simp [pigeonMatchSatLit, varPigeon_edgeVar, varHole_edgeVar,
        (Finset.ne_of_mem_erase hh0).symm]
    have hsat_p2 : ∀ h0 ∈ (G p2).erase h,
        pigeonMatchSatClause hn p2 h0
          [⟨edgeVar m n p1 h, false⟩, ⟨edgeVar m n p2 h, false⟩] = true := by
      intro h0 hh0
      rw [pigeonMatchSatClause_eq_true]
      refine ⟨⟨edgeVar m n p2 h, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      simp [pigeonMatchSatLit, varPigeon_edgeVar, varHole_edgeVar,
        (Finset.ne_of_mem_erase hh0).symm]
    have hp1_heavy :
        p1 ∈ heavyPigeons G hn d δ [⟨edgeVar m n p1 h, false⟩, ⟨edgeVar m n p2 h, false⟩] := by
      simp only [heavyPigeons, Finset.mem_filter, Finset.mem_univ, true_and]
      have hge : (G p1).card - 1 ≤
          clauseDeg G hn [⟨edgeVar m n p1 h, false⟩, ⟨edgeVar m n p2 h, false⟩] p1 := by
        have hsub : (G p1).erase h ⊆
            clauseNhbd G hn [⟨edgeVar m n p1 h, false⟩, ⟨edgeVar m n p2 h, false⟩] p1 := by
          intro h0 hh0
          exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hh0, hsat_p1 h0 hh0⟩
        calc (G p1).card - 1 ≤ ((G p1).erase h).card := Finset.pred_card_le_card_erase
          _ ≤ _ := Finset.card_le_card hsub
      have h1' : (d p1 : ℝ) ≤ ((G p1).card : ℝ) := by exact_mod_cast hd_le p1
      have hge_r : ((G p1).card : ℝ) - 1 ≤
          (clauseDeg G hn [⟨edgeVar m n p1 h, false⟩, ⟨edgeVar m n p2 h, false⟩] p1 : ℝ) := by
        have : ((G p1).card - 1 : Nat) ≤
            clauseDeg G hn [⟨edgeVar m n p1 h, false⟩, ⟨edgeVar m n p2 h, false⟩] p1 := hge
        have hcast : (((G p1).card - 1 : Nat) : ℝ) ≤
            (clauseDeg G hn [⟨edgeVar m n p1 h, false⟩, ⟨edgeVar m n p2 h, false⟩] p1 : ℝ) := by
          exact_mod_cast this
        by_cases h0 : 1 ≤ (G p1).card
        · rwa [Nat.cast_sub h0, Nat.cast_one] at hcast
        · have hz : (G p1).card = 0 := by omega
          rw [hz, Nat.cast_zero]
          have hnn : (0 : ℝ) ≤
              (clauseDeg G hn [⟨edgeVar m n p1 h, false⟩, ⟨edgeVar m n p2 h, false⟩] p1 : ℝ) :=
            Nat.cast_nonneg _
          linarith
      linarith [hδ1 p1]
    have hp2_heavy :
        p2 ∈ heavyPigeons G hn d δ [⟨edgeVar m n p1 h, false⟩, ⟨edgeVar m n p2 h, false⟩] := by
      simp only [heavyPigeons, Finset.mem_filter, Finset.mem_univ, true_and]
      have hge : (G p2).card - 1 ≤
          clauseDeg G hn [⟨edgeVar m n p1 h, false⟩, ⟨edgeVar m n p2 h, false⟩] p2 := by
        have hsub : (G p2).erase h ⊆
            clauseNhbd G hn [⟨edgeVar m n p1 h, false⟩, ⟨edgeVar m n p2 h, false⟩] p2 := by
          intro h0 hh0
          exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hh0, hsat_p2 h0 hh0⟩
        calc (G p2).card - 1 ≤ ((G p2).erase h).card := Finset.pred_card_le_card_erase
          _ ≤ _ := Finset.card_le_card hsub
      have h2' : (d p2 : ℝ) ≤ ((G p2).card : ℝ) := by exact_mod_cast hd_le p2
      have hge_r : ((G p2).card : ℝ) - 1 ≤
          (clauseDeg G hn [⟨edgeVar m n p1 h, false⟩, ⟨edgeVar m n p2 h, false⟩] p2 : ℝ) := by
        have hcast : (((G p2).card - 1 : Nat) : ℝ) ≤
            (clauseDeg G hn [⟨edgeVar m n p1 h, false⟩, ⟨edgeVar m n p2 h, false⟩] p2 : ℝ) := by
          exact_mod_cast hge
        by_cases h0 : 1 ≤ (G p2).card
        · rwa [Nat.cast_sub h0, Nat.cast_one] at hcast
        · have hz : (G p2).card = 0 := by omega
          rw [hz, Nat.cast_zero]
          have hnn : (0 : ℝ) ≤
              (clauseDeg G hn [⟨edgeVar m n p1 h, false⟩, ⟨edgeVar m n p2 h, false⟩] p2 : ℝ) :=
            Nat.cast_nonneg _
          linarith
      linarith [hδ1 p2]
    have hp1_dom : p1 ∈ φ.dom := by rw [hφ.1]; exact subset_bipartiteClosure G r _ _ hp1_heavy
    have hp2_dom : p2 ∈ φ.dom := by rw [hφ.1]; exact subset_bipartiteClosure G r _ _ hp2_heavy
    by_cases h1eq : φ.toFun p1 = h
    · have h2ne : φ.toFun p2 ≠ h := fun h2eq => hne12 (φ.injOn p1 hp1_dom p2 hp2_dom (h1eq.trans h2eq.symm))
      exact hφ.2 ⟨p2, hp2_dom, hsat_p2 (φ.toFun p2)
        (Finset.mem_erase.mpr ⟨h2ne, φ.mem_graph p2 hp2_dom⟩)⟩
    · exact hφ.2 ⟨p1, hp1_dom, hsat_p1 (φ.toFun p1)
        (Finset.mem_erase.mpr ⟨h1eq, φ.mem_graph p1 hp1_dom⟩)⟩

/-- **Dimension Fraction Bound for `(w₀, d)`-Axioms (Equation 4.14):** Any `(w₀, d)`-axiom `A`
spans at most `(1 - ξ / 2) ^ w₀` of `TensorSpace (fphpDim G d ξ)`. -/
theorem fphp_wd_axiom_finrank_le {m n r Δ w₀ : Nat} {G : BipartiteGraph m n} {hn : 0 < n}
    {ξ : ℝ} {d : Fin m → Nat} {δ : Fin m → ℝ}
    (hξ0 : 0 < ξ)
    (hδ_def : ∀ i, δ i = 4 * ((G i).card : ℝ) * ξ)
    (hdeg_ξ : ∀ i, 2 ≤ ((G i).card : ℝ) * ξ)
    (hd_gt : ∀ i, δ i < (d i : ℝ)) (hd_le : ∀ i, d i ≤ (G i).card)
    {A : Clause (m * n)} (hA : IsWDAxiom G hn w₀ d A) :
    (Module.finrank ℚ (clauseSubspace G hn r Δ ξ d δ (fphpDim G d ξ) A) : ℝ) ≤
      (1 - ξ / 2) ^ w₀ * (Module.finrank ℚ (TensorSpace (fphpDim G d ξ)) : ℝ) := by
  classical
  let dims := fphpDim G d ξ
  let P := superHeavyPigeons G hn d A
  -- Construct a finite coordinate factor family `S i` covering every `φ ∈ Z(A)`.
  let S : ∀ i : Fin m, Finset (Fin (dims i) → ℚ) := fun i =>
    if i ∈ P then
      ((G i) \ clauseNhbd G hn A i).image fun h => vandermondeVec (dims i) (h.val : ℚ)
    else
      Finset.univ.image fun t : Fin (dims i) => (Pi.single t (1 : ℚ) : Fin (dims i) → ℚ)
  have hS_span : ∀ i : Fin m, i ∉ P →
      Submodule.span ℚ (S i : Set (Fin (dims i) → ℚ)) = ⊤ := by
    intro i hi
    rw [eq_top_iff]
    intro w _
    have hw : w = ∑ t : Fin (dims i), w t • (Pi.single t (1 : ℚ) : Fin (dims i) → ℚ) := by
      ext t'
      rw [Finset.sum_apply]
      simp [Pi.single_apply]
    rw [hw]
    refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ (w t) (Submodule.subset_span ?_)
    simp only [S, hi, ↓reduceIte, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨t, rfl⟩
  have hle_box : clauseSubspace G hn r Δ ξ d δ dims A ≤
      boxSpan (fun i => (S i : Set (Fin (dims i) → ℚ))) := by
    refine iSup₂_le fun φ hφ => ?_
    refine Submodule.span_le.mpr ?_
    rintro x ⟨v, hv, rfl⟩
    -- Replace each coordinate `i ∉ P` using `hS_span`, while for `i ∈ P` we already have `v i ∈ S i`.
    have hv_in_span : ∀ i : Fin m, v i ∈ Submodule.span ℚ (S i : Set (Fin (dims i) → ℚ)) := by
      intro i
      by_cases hi : i ∈ P
      · apply Submodule.subset_span
        have hδ0 : ∀ j, 0 ≤ δ j := fun j => by rw [hδ_def j]; positivity
        have hi_dom : i ∈ φ.dom := by
          rw [hφ.1]
          exact subset_bipartiteClosure G r _ _ (superHeavy_subset_heavy G hn hδ0 A hi)
        have hvi := hv i
        simp only [hi_dom, ↓reduceIte, Set.mem_singleton_iff] at hvi
        rw [hvi]
        simp only [S, hi, ↓reduceIte, Finset.mem_coe, Finset.mem_image, Finset.mem_sdiff]
        refine ⟨φ.toFun i, ⟨φ.mem_graph i hi_dom, ?_⟩, rfl⟩
        intro hmem_nhbd
        rw [clauseNhbd, Finset.mem_filter] at hmem_nhbd
        exact hφ.2 ⟨i, hi_dom, hmem_nhbd.2⟩
      · rw [hS_span i hi]; trivial
    -- Inductively replace coordinates `0..k-1` from `v` into `S`.
    have hind : ∀ k : Nat, k ≤ m →
        ∀ u : ∀ i : Fin m, Fin (dims i) → ℚ,
          (∀ i : Fin m, k ≤ i.val → u i ∈ S i) →
          (∀ i : Fin m, u i ∈ Submodule.span ℚ (S i : Set (Fin (dims i) → ℚ))) →
          pureTensor u ∈ boxSpan (fun i => (S i : Set (Fin (dims i) → ℚ))) := by
      intro k
      induction k with
      | zero =>
          intro _ u hu _
          exact Submodule.subset_span ⟨u, fun i => hu i (Nat.zero_le _), rfl⟩
      | succ k ih =>
          intro hkm u hu huspan
          let i₀ : Fin m := ⟨k, by omega⟩
          have hu_eq : setCoord u i₀ (u i₀) = u := by
            funext i; by_cases h : i = i₀
            · rw [h]; exact setCoord_self u i₀ (u i₀)
            · exact setCoord_ne u h (u i₀)
          rw [← hu_eq]
          refine pureTensor_mem_of_coord_span u i₀ (huspan i₀) fun w hw => ?_
          refine ih (by omega) (setCoord u i₀ w) (fun i hi => ?_) (fun i => ?_)
          · by_cases h : i = i₀
            · subst h; rw [setCoord_self]; exact hw
            · rw [setCoord_ne u h]
              have hne : i.val ≠ k := fun hv => h (Fin.ext hv)
              exact hu i (by omega)
          · by_cases h : i = i₀
            · subst h; rw [setCoord_self]; exact Submodule.subset_span hw
            · rw [setCoord_ne u h]; exact huspan i
    exact hind m le_rfl v (fun i hi => False.elim (by have := i.isLt; omega)) hv_in_span
  have hfin_le := finrank_le_prod_of_le_boxSpan S hle_box
  have hfin_r :
      (Module.finrank ℚ (clauseSubspace G hn r Δ ξ d δ dims A) : ℝ) ≤
        ∏ i : Fin m, ((S i).card : ℝ) := by
    exact_mod_cast hfin_le
  have htot_r :
      (Module.finrank ℚ (TensorSpace dims) : ℝ) = ∏ i : Fin m, (dims i : ℝ) := by
    rw [tensorSpace_finrank]; push_cast; rfl
  -- Compare each coordinate `(S i).card` against `dims i`.
  have hcoord_le : ∀ i : Fin m,
      ((S i).card : ℝ) ≤ (if i ∈ P then 1 - ξ / 2 else 1) * (dims i : ℝ) := by
    intro i
    by_cases hi : i ∈ P
    · simp only [S, hi, ↓reduceIte]
      have hcard_le : (((G i) \ clauseNhbd G hn A i).image
          (fun h => vandermondeVec (dims i) (h.val : ℚ))).card ≤ (G i).card - d i := by
        have hsh : d i ≤ clauseDeg G hn A i := by
          simp only [P, superHeavyPigeons, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact hi
        have hsdiff : ((G i) \ clauseNhbd G hn A i).card = (G i).card - clauseDeg G hn A i := by
          have hsub : clauseNhbd G hn A i ⊆ G i := Finset.filter_subset _ _
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
          rfl
        calc _ ≤ ((G i) \ clauseNhbd G hn A i).card := Finset.card_image_le
          _ = (G i).card - clauseDeg G hn A i := hsdiff
          _ ≤ (G i).card - d i := Nat.sub_le_sub_left hsh _
      have hcard_r : ((((G i) \ clauseNhbd G hn A i).image
          (fun h => vandermondeVec (dims i) (h.val : ℚ))).card : ℝ) ≤
          (((G i).card - d i : Nat) : ℝ) := by exact_mod_cast hcard_le
      have hfl_ge : ((G i).card : ℝ) * ξ / 2 ≤ (Nat.floor (((G i).card : ℝ) * ξ) : ℝ) := by
        have hlt := Nat.lt_floor_add_one (((G i).card : ℝ) * ξ)
        linarith [hdeg_ξ i]
      have hdim_le : (dims i : ℝ) ≤ ((G i).card : ℝ) := by
        dsimp only [dims, fphpDim]
        rw [Nat.cast_add, Nat.cast_sub (hd_le i)]
        have hfl_le : (Nat.floor (((G i).card : ℝ) * ξ) : ℝ) ≤ ((G i).card : ℝ) * ξ :=
          Nat.floor_le (by positivity)
        have hd_gt_i := hd_gt i
        rw [hδ_def i] at hd_gt_i
        linarith
      have hdim_eq : (dims i : ℝ) =
          (((G i).card - d i : Nat) : ℝ) + (Nat.floor (((G i).card : ℝ) * ξ) : ℝ) := by
        dsimp only [dims, fphpDim]; rw [Nat.cast_add]
      nlinarith
    · simp only [S, hi, ↓reduceIte, one_mul]
      have hle : (Finset.univ.image
          (fun t : Fin (dims i) => (Pi.single t (1 : ℚ) : Fin (dims i) → ℚ))).card ≤ dims i :=
        Finset.card_image_le.trans (by simp)
      exact_mod_cast hle
  rw [htot_r]
  calc (Module.finrank ℚ (clauseSubspace G hn r Δ ξ d δ dims A) : ℝ)
      ≤ ∏ i : Fin m, ((S i).card : ℝ) := hfin_r
    _ ≤ ∏ i : Fin m, ((if i ∈ P then 1 - ξ / 2 else 1) * (dims i : ℝ)) :=
        Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hcoord_le i)
    _ = (∏ i : Fin m, (if i ∈ P then 1 - ξ / 2 else 1)) * ∏ i : Fin m, (dims i : ℝ) :=
        Finset.prod_mul_distrib
    _ = (1 - ξ / 2) ^ w₀ * ∏ i : Fin m, (dims i : ℝ) := by
        congr 1
        rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
        have hPcard : P.card = w₀ := hA
        rw [hPcard]

/-- **Lemma 4.9 (Axiom Proper Subspace):** If `A` is a list of `(w₀, d)`-axioms (`w₀ ≥ 1`) with
`|A| ≤ (1 + ξ / 2) ^ w₀`, then the span of all axioms in `FPHP(G) ++ A` is a proper subspace of
`TensorSpace (fphpDim G d ξ)`. -/
theorem fphp_axioms_proper_subspace {m n r Δ w₀ : Nat} {G : BipartiteGraph m n} {hn : 0 < n}
    {ξ : ℝ} {d : Fin m → Nat} {δ : Fin m → ℝ}
    (hξ0 : 0 < ξ) (hξ4 : ξ ≤ 1 / 4) (hw₀1 : 1 ≤ w₀)
    (hδ_def : ∀ i, δ i = 4 * ((G i).card : ℝ) * ξ)
    (hdeg_ξ : ∀ i, 2 ≤ ((G i).card : ℝ) * ξ)
    (hd_gt : ∀ i, δ i < (d i : ℝ)) (hd_le : ∀ i, d i ≤ (G i).card)
    (A : CNF (m * n)) (hA_wd : ∀ a ∈ A, IsWDAxiom G hn w₀ d a)
    (hA_len : (A.length : ℝ) ≤ (1 + ξ / 2) ^ w₀) :
    (⨆ c ∈ (graphFPHPCNF G ++ A).toFinset,
      clauseSubspace G hn r Δ ξ d δ (fphpDim G d ξ) c) ≠ ⊤ := by
  classical
  let dims := fphpDim G d ξ
  have hδ1 : ∀ i, 1 ≤ δ i := fun i => by rw [hδ_def i]; linarith [hdeg_ξ i]
  have hdim_pos : 0 < Module.finrank ℚ (TensorSpace dims) := by
    rw [tensorSpace_finrank]
    refine Finset.prod_pos fun i _ => ?_
    have hfl1 : 1 ≤ Nat.floor (((G i).card : ℝ) * ξ) :=
      Nat.le_floor (by rw [Nat.cast_one]; linarith [hdeg_ξ i])
    dsimp only [dims, fphpDim]; omega
  apply biSup_ne_top_of_sum_finrank_lt
  have hlt_real :
      ((∑ c ∈ (graphFPHPCNF G ++ A).toFinset,
        Module.finrank ℚ (clauseSubspace G hn r Δ ξ d δ dims c) : Nat) : ℝ) <
      (Module.finrank ℚ (TensorSpace dims) : ℝ) := by
    rw [Nat.cast_sum]
    have hsub_sum :
        ∑ c ∈ (graphFPHPCNF G ++ A).toFinset,
          (Module.finrank ℚ (clauseSubspace G hn r Δ ξ d δ dims c) : ℝ) ≤
        ∑ c ∈ A.toFinset,
          (Module.finrank ℚ (clauseSubspace G hn r Δ ξ d δ dims c) : ℝ) := by
      have hsplit : (graphFPHPCNF G ++ A).toFinset ⊆ (graphFPHPCNF G).toFinset ∪ A.toFinset := by
        intro c hc; rw [List.mem_toFinset, List.mem_append] at hc
        rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset]; exact hc
      have h1 :
          ∑ c ∈ (graphFPHPCNF G ++ A).toFinset,
            (Module.finrank ℚ (clauseSubspace G hn r Δ ξ d δ dims c) : ℝ) ≤
          ∑ c ∈ (graphFPHPCNF G).toFinset ∪ A.toFinset,
            (Module.finrank ℚ (clauseSubspace G hn r Δ ξ d δ dims c) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsplit fun _ _ _ => Nat.cast_nonneg _
      have h2 :
          ∑ c ∈ (graphFPHPCNF G).toFinset ∪ A.toFinset,
            (Module.finrank ℚ (clauseSubspace G hn r Δ ξ d δ dims c) : ℝ) ≤
          (∑ c ∈ (graphFPHPCNF G).toFinset,
            (Module.finrank ℚ (clauseSubspace G hn r Δ ξ d δ dims c) : ℝ)) +
          (∑ c ∈ A.toFinset,
            (Module.finrank ℚ (clauseSubspace G hn r Δ ξ d δ dims c) : ℝ)) := by
        have hu := Finset.sum_union_inter (s₁ := (graphFPHPCNF G).toFinset) (s₂ := A.toFinset)
          (f := fun c => (Module.finrank ℚ (clauseSubspace G hn r Δ ξ d δ dims c) : ℝ))
        have hi : 0 ≤ ∑ c ∈ (graphFPHPCNF G).toFinset ∩ A.toFinset,
            (Module.finrank ℚ (clauseSubspace G hn r Δ ξ d δ dims c) : ℝ) :=
          Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        linarith
      have hzero :
          ∑ c ∈ (graphFPHPCNF G).toFinset,
            (Module.finrank ℚ (clauseSubspace G hn r Δ ξ d δ dims c) : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun c hc => ?_
        rw [fphp_axiom_clauseSubspace_bot hδ1 hd_le (List.mem_toFinset.mp hc)]
        simp
      linarith
    have hA_bound :
        ∑ c ∈ A.toFinset, (Module.finrank ℚ (clauseSubspace G hn r Δ ξ d δ dims c) : ℝ) ≤
          (A.length : ℝ) * ((1 - ξ / 2) ^ w₀ * (Module.finrank ℚ (TensorSpace dims) : ℝ)) := by
      calc _ ≤ ∑ _c ∈ A.toFinset,
                ((1 - ξ / 2) ^ w₀ * (Module.finrank ℚ (TensorSpace dims) : ℝ)) :=
            Finset.sum_le_sum fun c hc =>
              fphp_wd_axiom_finrank_le hξ0 hδ_def hdeg_ξ hd_gt hd_le
                (hA_wd c (List.mem_toFinset.mp hc))
        _ = (A.toFinset.card : ℝ) *
              ((1 - ξ / 2) ^ w₀ * (Module.finrank ℚ (TensorSpace dims) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (A.length : ℝ) *
              ((1 - ξ / 2) ^ w₀ * (Module.finrank ℚ (TensorSpace dims) : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by
              have : 0 ≤ 1 - ξ / 2 := by linarith
              positivity)
            exact_mod_cast List.toFinset_card_le A
    have hprod_lt : (1 + ξ / 2) ^ w₀ * (1 - ξ / 2) ^ w₀ < 1 := by
      rw [← mul_pow]
      have hbase : (1 + ξ / 2) * (1 - ξ / 2) < 1 := by nlinarith
      have hbase_nn : 0 ≤ (1 + ξ / 2) * (1 - ξ / 2) := by nlinarith
      exact pow_lt_one₀ hbase_nn hbase (by omega)
    have hdim_pos_r : (0 : ℝ) < (Module.finrank ℚ (TensorSpace dims) : ℝ) := by
      exact_mod_cast hdim_pos
    calc _ ≤ (A.length : ℝ) * ((1 - ξ / 2) ^ w₀ * (Module.finrank ℚ (TensorSpace dims) : ℝ)) :=
          hsub_sum.trans hA_bound
      _ ≤ (1 + ξ / 2) ^ w₀ * ((1 - ξ / 2) ^ w₀ * (Module.finrank ℚ (TensorSpace dims) : ℝ)) :=
          mul_le_mul_of_nonneg_right hA_len (by
            have : 0 ≤ 1 - ξ / 2 := by linarith
            positivity)
      _ = ((1 + ξ / 2) ^ w₀ * (1 - ξ / 2) ^ w₀) * (Module.finrank ℚ (TensorSpace dims) : ℝ) := by
          ring
      _ < 1 * (Module.finrank ℚ (TensorSpace dims) : ℝ) :=
          mul_lt_mul_of_pos_right hprod_lt hdim_pos_r
      _ = (Module.finrank ℚ (TensorSpace dims) : ℝ) := one_mul _
  exact_mod_cast hlt_real

/-- Inductive tensor extension over pairwise-disjoint private hole sets `H' : Fin m → Finset (Fin n)`:
if `φ'` is a partial matching with `φ'.dom` disjoint from `D`, and each `i ∈ D` has `≥ dims i`
private holes `H' i ⊆ G i` disjoint from `φ'.toFun '' φ'.dom` and from `H' j` (`j ≠ i`), and
every extension `ψ` of `φ'` to `φ'.dom ∪ D` using `H'` satisfies `matchingSubspace dims ψ ≤ M`,
then `matchingSubspace dims φ' ≤ M`. -/
theorem matchingSubspace_le_of_disjoint_hole_extensions {m n : Nat} {G : BipartiteGraph m n}
    (dims : Fin m → Nat) (M : Submodule ℚ (TensorSpace dims))
    (H' : Fin m → Finset (Fin n)) :
    ∀ (D : Finset (Fin m)) (φ' : PartialMatching G),
      Disjoint φ'.dom D →
      (∀ i ∈ D, H' i ⊆ G i) →
      (∀ i ∈ D, dims i ≤ (H' i).card) →
      (∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (H' i) (H' j)) →
      (∀ i ∈ D, ∀ j ∈ φ'.dom, φ'.toFun j ∉ H' i) →
      (∀ ψ : PartialMatching G,
        ψ.dom = φ'.dom ∪ D →
        (∀ i ∈ φ'.dom, ψ.toFun i = φ'.toFun i) →
        (∀ i ∈ D, ψ.toFun i ∈ H' i) →
        matchingSubspace dims ψ ≤ M) →
      matchingSubspace dims φ' ≤ M := by
  classical
  intro D
  induction hcard : D.card generalizing D with
  | zero =>
      intro φ' _ _ _ _ _ hext
      rw [Finset.card_eq_zero] at hcard
      subst hcard
      exact hext φ' (by simp) (fun _ _ => rfl) (fun _ h => nomatch h)
  | succ k ih =>
      intro φ' hdisj hHsub hHcard hHdisj hHfresh hext
      obtain ⟨i₀, hi₀D⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
      have hi₀_not_dom : i₀ ∉ φ'.dom := Finset.disjoint_right.mp hdisj hi₀D
      -- For each `h ∈ H' i₀`, extend `φ'` by `i₀ ↦ h` and apply the induction hypothesis on `D.erase i₀`.
      have hstep : ∀ h ∈ H' i₀,
          boxSpan (fun i =>
            if i ∈ insert i₀ φ'.dom then
              {vandermondeVec (dims i) ((if i = i₀ then h else φ'.toFun i).val : ℚ)}
            else Set.univ) ≤ M := by
        intro h hh
        let φ1 : PartialMatching G :=
          { dom := insert i₀ φ'.dom
            toFun := fun i => if i = i₀ then h else φ'.toFun i
            mem_graph := fun i hi => by
              rcases Finset.mem_insert.mp hi with hi0 | hi'
              · rw [hi0]; simp [hHsub i₀ hi₀D hh]
              · have hne : i ≠ i₀ := fun heq => hi₀_not_dom (heq ▸ hi')
                simp [hne, φ'.mem_graph i hi']
            injOn := fun i hi j hj heq => by
              rcases Finset.mem_insert.mp hi with hi0 | hi' <;>
                rcases Finset.mem_insert.mp hj with hj0 | hj'
              · rw [hi0, hj0]
              · have hnj : j ≠ i₀ := fun h' => hi₀_not_dom (h' ▸ hj')
                rw [hi0] at heq
                simp only [↓reduceIte, hnj] at heq
                exact False.elim (hHfresh i₀ hi₀D j hj' (heq ▸ hh))
              · have hni : i ≠ i₀ := fun h' => hi₀_not_dom (h' ▸ hi')
                rw [hj0] at heq
                simp only [↓reduceIte, hni] at heq
                exact False.elim (hHfresh i₀ hi₀D i hi' (heq.symm ▸ hh))
              · have hni : i ≠ i₀ := fun h' => hi₀_not_dom (h' ▸ hi')
                have hnj : j ≠ i₀ := fun h' => hi₀_not_dom (h' ▸ hj')
                simp only [hni, hnj, ↓reduceIte] at heq
                exact φ'.injOn i hi' j hj' heq }
        have hcard_er : (D.erase i₀).card = k := by
          rw [Finset.card_erase_of_mem hi₀D, hcard]; omega
        have hdisj1 : Disjoint φ1.dom (D.erase i₀) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_insert.mp hx1 with hx0 | hx'
          · rw [hx0] at hx2; exact (Finset.mem_erase.mp hx2).1 rfl
          · exact Finset.disjoint_left.mp hdisj hx' (Finset.mem_of_mem_erase hx2)
        have hfresh1 : ∀ i ∈ D.erase i₀, ∀ j ∈ φ1.dom, φ1.toFun j ∉ H' i := by
          intro i hi j hj
          rcases Finset.mem_insert.mp hj with hj0 | hj'
          · rw [hj0]; simp only [φ1, ↓reduceIte]
            exact Finset.disjoint_left.mp (hHdisj i₀ hi₀D i (Finset.mem_of_mem_erase hi)
              (Finset.ne_of_mem_erase hi).symm) hh
          · have hnj : j ≠ i₀ := fun h' => hi₀_not_dom (h' ▸ hj')
            simp only [φ1, hnj, ↓reduceIte]
            exact hHfresh i (Finset.mem_of_mem_erase hi) j hj'
        exact ih (D.erase i₀) hcard_er φ1 hdisj1
          (fun i hi => hHsub i (Finset.mem_of_mem_erase hi))
          (fun i hi => hHcard i (Finset.mem_of_mem_erase hi))
          (fun i hi j hj => hHdisj i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj))
          hfresh1
          (fun ψ hdom hagree hD =>
            hext ψ
              (by rw [hdom]; ext x; simp only [φ1, Finset.mem_union, Finset.mem_insert,
                    Finset.mem_erase]
                  constructor
                  · rintro ((rfl | hx) | ⟨_, hx⟩)
                    · exact Or.inr hi₀D
                    · exact Or.inl hx
                    · exact Or.inr hx
                  · rintro (hx | hx)
                    · exact Or.inl (Or.inr hx)
                    · by_cases hxi : x = i₀
                      · exact Or.inl (Or.inl hxi)
                      · exact Or.inr ⟨hxi, hx⟩)
              (fun i hi => by
                have hni : i ≠ i₀ := fun h' => hi₀_not_dom (h' ▸ hi)
                have := hagree i (Finset.mem_insert_of_mem hi)
                simpa [φ1, hni] using this)
              (fun i hi => by
                by_cases hxi : i = i₀
                · subst hxi
                  have h1 := hagree i (Finset.mem_insert_self i _)
                  simp only [φ1, ↓reduceIte] at h1
                  rw [h1]
                  exact hh
                · exact hD i (Finset.mem_erase.mpr ⟨hxi, hi⟩)))
      -- Combine the `|H' i₀| ≥ dims i₀` extensions via Vandermonde spanning at coordinate `i₀`.
      refine Submodule.span_le.mpr ?_
      rintro x ⟨v, hv, rfl⟩
      have hv_eq : setCoord v i₀ (v i₀) = v := by
        funext i; by_cases h : i = i₀
        · rw [h]; exact setCoord_self v i₀ (v i₀)
        · exact setCoord_ne v h (v i₀)
      rw [← hv_eq]
      have hspan_top := vandermonde_span_top_of_card_ge (hHcard i₀ hi₀D)
      refine pureTensor_mem_of_coord_span v i₀ (hspan_top ▸ Submodule.mem_top) ?_
      rintro _ ⟨h, hh, rfl⟩
      refine hstep h hh (Submodule.subset_span ⟨setCoord v i₀ (vandermondeVec (dims i₀) (h.val : ℚ)),
        fun i => ?_, rfl⟩)
      by_cases hi : i = i₀
      · subst hi
        simp [setCoord_self]
      · simp only [Finset.mem_insert, hi, false_or, ↓reduceIte, setCoord_ne v hi]
        have hvi := hv i
        simpa [hi] using hvi

/-- **Lemma 4.10 (Low-Closure Resolution Span Preservation):** If `C` is derived from `C_L` and
`C_R` by resolution (or from `C_0` by weakening) and all involved closures have size `≤ r / 4`,
then `λ(C) ≤ λ(C_L) ⊔ λ(C_R)`. -/
theorem fphp_resolution_span_preservation {m n r Δ : Nat} {G : BipartiteGraph m n} {hn : 0 < n}
    {ξ : ℝ} {d : Fin m → Nat} {δ : Fin m → ℝ}
    (hexp : IsBipartiteBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ)))
    (hΔ1 : 1 ≤ Δ) (hξ0 : 0 < ξ) (hξ4 : ξ ≤ 1 / 4)
    (hδ_def : ∀ i, δ i = 4 * ((G i).card : ℝ) * ξ)
    (hd_le : ∀ i, d i ≤ (G i).card)
    {C C_L C_R : Clause (m * n)}
    (hsound : ∀ φ : PartialMatching G, ¬ matchingSatClause hn φ C →
      ¬ matchingSatClause hn φ C_L ∨ ¬ matchingSatClause hn φ C_R)
    (hH_le : (heavyPigeons G hn d δ C).card ≤ r)
    (hcl_C : (bipartiteClosure G r ((1 - 3 * ξ) * (Δ : ℝ)) (heavyPigeons G hn d δ C)).card ≤ r / 4)
    (hcl_L : (bipartiteClosure G r ((1 - 3 * ξ) * (Δ : ℝ)) (heavyPigeons G hn d δ C_L)).card ≤ r / 4)
    (hcl_R : (bipartiteClosure G r ((1 - 3 * ξ) * (Δ : ℝ)) (heavyPigeons G hn d δ C_R)).card ≤ r / 4) :
    clauseSubspace G hn r Δ ξ d δ (fphpDim G d ξ) C ≤
      clauseSubspace G hn r Δ ξ d δ (fphpDim G d ξ) C_L ⊔
      clauseSubspace G hn r Δ ξ d δ (fphpDim G d ξ) C_R := by
  classical
  let ν : ℝ := (1 - 3 * ξ) * (Δ : ℝ)
  have hν_pos : 0 < ν := by
    have hΔr : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
    dsimp only [ν]; nlinarith
  set S := bipartiteClosure G r ν (heavyPigeons G hn d δ C)
  set S_L := bipartiteClosure G r ν (heavyPigeons G hn d δ C_L)
  set S_R := bipartiteClosure G r ν (heavyPigeons G hn d δ C_R)
  set S01 := S_L ∪ S_R
  set D := S01 \ S
  have hD_le : D.card ≤ r / 2 := by
    have h1 : D.card ≤ S01.card := Finset.card_le_card Finset.sdiff_subset
    have h2 : S01.card ≤ S_L.card + S_R.card := Finset.card_union_le _ _
    omega
  -- Residual boundary expansion on `D` (Lemma 3.4) + Peeling Lemma for private disjoint holes.
  have hD_exp : ∀ D' ⊆ D, ν * (D'.card : ℝ) ≤ ((G.boundary D' \ G.nhbd S).card : ℝ) := by
    intro D' hD'
    have hdisj : Disjoint S D' :=
      Finset.disjoint_left.mpr fun x hxS hxD' => (Finset.mem_sdiff.mp (hD' hxD')).2 hxS
    have hD'le : D'.card ≤ r / 2 := (Finset.card_le_card hD').trans hD_le
    have hS_le : (bipartiteClosure G r ν (heavyPigeons G hn d δ C)).card ≤ r / 2 := by
      change S.card ≤ r / 2
      have hS4 : S.card ≤ r / 4 := hcl_C
      omega
    exact bipartiteClosure_residual_boundary_expander G hν_pos hH_le hS_le hdisj hD'le
  obtain ⟨H, hHsub, hHcard, hHdisj⟩ := peeling_disjoint_private_holes G (G.nhbd S) ν D hD_exp
  -- Remove `clauseNhbd G hn C i` from each private hole set `H i` for light pigeons `i ∈ D`.
  let H' : Fin m → Finset (Fin n) := fun i => H i \ clauseNhbd G hn C i
  have hH'card : ∀ i ∈ D, fphpDim G d ξ i ≤ (H' i).card := by
    intro i hi
    have hi_not_S : i ∉ S := (Finset.mem_sdiff.mp hi).2
    have hi_light : (clauseDeg G hn C i : ℝ) < (d i : ℝ) - δ i := by
      have hi_not_hv : i ∉ heavyPigeons G hn d δ C := fun h =>
        hi_not_S (subset_bipartiteClosure G r ν _ h)
      simp only [heavyPigeons, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi_not_hv
      exact hi_not_hv
    have hcard_sdiff : ((H i).card : ℝ) - (clauseDeg G hn C i : ℝ) ≤ ((H' i).card : ℝ) := by
      have hnat : (H i).card ≤ (H' i).card + (clauseNhbd G hn C i).card := by
        have hsub : H i ⊆ H' i ∪ clauseNhbd G hn C i := by
          intro h hh
          by_cases hc : h ∈ clauseNhbd G hn C i
          · exact Finset.mem_union_right _ hc
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hh, hc⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hnat_r : ((H i).card : ℝ) ≤ ((H' i).card : ℝ) + (clauseDeg G hn C i : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hdeg_le_Δ : ((G i).card : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hexp.1 i
    have hfl_le : (Nat.floor (((G i).card : ℝ) * ξ) : ℝ) ≤ ((G i).card : ℝ) * ξ :=
      Nat.floor_le (by positivity)
    have hdim_le : (fphpDim G d ξ i : ℝ) ≤ ((H' i).card : ℝ) := by
      dsimp only [fphpDim]
      rw [Nat.cast_add, Nat.cast_sub (hd_le i)]
      have hHi := hHcard i hi
      dsimp only [ν] at hHi
      have hδi := hδ_def i
      nlinarith
    exact_mod_cast hdim_le
  refine iSup₂_le fun φ hφ => ?_
  have hSinter : S ∩ S01 ⊆ φ.dom := by rw [hφ.1]; exact Finset.inter_subset_left
  let φ' : PartialMatching G := φ.restrict (S ∩ S01) hSinter
  have hφ'_not : ¬ matchingSatClause hn φ' C := not_matchingSatClause_restrict hSinter hφ.2
  have hle_φ' : matchingSubspace (fphpDim G d ξ) φ ≤ matchingSubspace (fphpDim G d ξ) φ' :=
    matchingSubspace_le_of_extends _ hSinter (fun _ _ => rfl)
  refine hle_φ'.trans ?_
  refine matchingSubspace_le_of_disjoint_hole_extensions (fphpDim G d ξ)
    (clauseSubspace G hn r Δ ξ d δ (fphpDim G d ξ) C_L ⊔
      clauseSubspace G hn r Δ ξ d δ (fphpDim G d ξ) C_R) H' D φ' ?_ ?_ hH'card ?_ ?_ ?_
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
  · intro i hi
    exact Finset.sdiff_subset.trans ((hHsub i hi).trans Finset.sdiff_subset)
  · intro i hi j hj hij
    exact (hHdisj i hi j hj hij).mono Finset.sdiff_subset Finset.sdiff_subset
  · intro i hi j hj hmem
    have hhH : φ'.toFun j ∈ H i := (Finset.mem_sdiff.mp hmem).1
    have hnotN : φ'.toFun j ∉ G.nhbd S := (Finset.mem_sdiff.mp (hHsub i hi hhH)).2
    have hjS : j ∈ S := (Finset.mem_inter.mp hj).1
    exact hnotN (mem_nhbd_iff.mpr ⟨j, hjS, φ'.mem_graph j hj⟩)
  · intro ψ hψdom hψagree hψD
    have hψ_notC : ¬ matchingSatClause hn ψ C := by
      rintro ⟨i, hi, hsat⟩
      rw [hψdom, Finset.mem_union] at hi
      rcases hi with hiφ' | hiD
      · exact hφ'_not ⟨i, hiφ', hψagree i hiφ' ▸ hsat⟩
      · have hh_not : ψ.toFun i ∉ clauseNhbd G hn C i := (Finset.mem_sdiff.mp (hψD i hiD)).2
        exact hh_not (Finset.mem_filter.mpr ⟨ψ.mem_graph i (hψdom ▸ Finset.mem_union_right _ hiD),
          hsat⟩)
    have hS01_eq : ψ.dom = S01 := by
      rw [hψdom]
      ext x
      simp only [φ', PartialMatching.restrict, Finset.mem_union, Finset.mem_inter, D,
        Finset.mem_sdiff]
      tauto
    rcases hsound ψ hψ_notC with hnotL | hnotR
    · have hSL_sub : S_L ⊆ ψ.dom := by rw [hS01_eq]; exact Finset.subset_union_left
      let ψL := ψ.restrict S_L hSL_sub
      have hzeroL : InZeroSpace G hn r Δ ξ d δ C_L ψL :=
        ⟨rfl, not_matchingSatClause_restrict hSL_sub hnotL⟩
      have hleL : matchingSubspace (fphpDim G d ξ) ψL ≤
          clauseSubspace G hn r Δ ξ d δ (fphpDim G d ξ) C_L :=
        le_iSup₂ (f := fun (η : PartialMatching G) (_ : InZeroSpace G hn r Δ ξ d δ C_L η) =>
          matchingSubspace (fphpDim G d ξ) η) ψL hzeroL
      have hleψ : matchingSubspace (fphpDim G d ξ) ψ ≤ matchingSubspace (fphpDim G d ξ) ψL :=
        matchingSubspace_le_of_extends (fphpDim G d ξ) hSL_sub (fun _ _ => rfl)
      exact hleψ.trans (hleL.trans le_sup_left)
    · have hSR_sub : S_R ⊆ ψ.dom := by rw [hS01_eq]; exact Finset.subset_union_right
      let ψR := ψ.restrict S_R hSR_sub
      have hzeroR : InZeroSpace G hn r Δ ξ d δ C_R ψR :=
        ⟨rfl, not_matchingSatClause_restrict hSR_sub hnotR⟩
      have hleR : matchingSubspace (fphpDim G d ξ) ψR ≤
          clauseSubspace G hn r Δ ξ d δ (fphpDim G d ξ) C_R :=
        le_iSup₂ (f := fun (η : PartialMatching G) (_ : InZeroSpace G hn r Δ ξ d δ C_R η) =>
          matchingSubspace (fphpDim G d ξ) η) ψR hzeroR
      have hleψ : matchingSubspace (fphpDim G d ξ) ψ ≤ matchingSubspace (fphpDim G d ξ) ψR :=
        matchingSubspace_le_of_extends (fphpDim G d ξ) hSR_sub (fun _ _ => rfl)
      exact hleψ.trans (hleR.trans le_sup_right)

/-- **Lemma 4.3 (Pseudo-Width Lower Bound for `FPHP(G) ++ A`):** Let `G` be an
`(r, Δ, (1 - 2 ξ) Δ)`-boundary expander (`1 ≤ Δ`, `0 < ξ ≤ 1/4`, `4 ≤ ξ * Δ`, `1 ≤ r`),
`δ_i = 4 Δ_G(i) ξ`, `δ_i < d_i ≤ Δ_G(i)`, `1 ≤ w₀`, and `A` a list of `(w₀, d)`-axioms with
`|A| ≤ (1 + ξ / 2) ^ w₀`. Then every `DAGResProof` `π` of `FPHP(G) ++ A` has pseudo-width
`proofPseudoWidth G d δ π ≥ (r : ℝ) * ξ / 4`. -/
theorem fphp_pseudowidth_lower_bound {m n r Δ w₀ : Nat} {G : BipartiteGraph m n} {hn : 0 < n}
    {ξ : ℝ} {d : Fin m → Nat} {δ : Fin m → ℝ}
    (hexp : IsBipartiteBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ)))
    (hr1 : 1 ≤ r) (hΔ1 : 1 ≤ Δ) (hξ0 : 0 < ξ) (hξ4 : ξ ≤ 1 / 4) (hξΔ : 4 ≤ ξ * (Δ : ℝ))
    (hw₀1 : 1 ≤ w₀)
    (hδ_def : ∀ i, δ i = 4 * ((G i).card : ℝ) * ξ)
    (hd_gt : ∀ i, δ i < (d i : ℝ)) (hd_le : ∀ i, d i ≤ (G i).card)
    (A : CNF (m * n)) (hA_wd : ∀ a ∈ A, IsWDAxiom G hn w₀ d a)
    (hA_len : (A.length : ℝ) ≤ (1 + ξ / 2) ^ w₀)
    (π : DAGResProof (graphFPHPCNF G ++ A)) :
    (r : ℝ) * ξ / 4 ≤ (proofPseudoWidth G hn d δ π : ℝ) := by
  classical
  have hΔr : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
  -- Boundary expansion on singletons gives `Δ_G(i) ≥ (1 - 2 ξ) Δ ≥ Δ / 2`, hence `Δ_G(i) * ξ ≥ 2`.
  have hdeg_ξ : ∀ i : Fin m, 2 ≤ ((G i).card : ℝ) * ξ := by
    intro i
    have hsing := hexp.2 {i} (by simpa using hr1)
    rw [boundary_singleton, Finset.card_singleton, Nat.cast_one, mul_one] at hsing
    nlinarith
  by_contra hlt
  push Not at hlt
  let ν : ℝ := (1 - 3 * ξ) * (Δ : ℝ)
  have hν_pos : 0 < ν := by dsimp only [ν]; nlinarith
  -- Every step in `π` has heavy-pigeon count `< r * ξ / 4 ≤ r` and closure size `≤ r / 4`.
  have hstep_cl : ∀ c ∈ π.steps.map DAGResStep.clause,
      (heavyPigeons G hn d δ c).card ≤ r ∧
      (bipartiteClosure G r ν (heavyPigeons G hn d δ c)).card ≤ r / 4 := by
    intro c hc
    rw [List.mem_map] at hc
    obtain ⟨s, hs, rfl⟩ := hc
    have hpw_le : (clausePseudoWidth G hn d δ s.clause : ℝ) < (r : ℝ) * ξ / 4 :=
      lt_of_le_of_lt (by exact_mod_cast clausePseudoWidth_le_proofPseudoWidth G hn d δ π hs) hlt
    have hhv_lt : ((heavyPigeons G hn d δ s.clause).card : ℝ) < (r : ℝ) * ξ / 4 := hpw_le
    have hhv_le_r : (heavyPigeons G hn d δ s.clause).card ≤ r := by
      have : ((heavyPigeons G hn d δ s.clause).card : ℝ) ≤ (r : ℝ) := by nlinarith
      exact_mod_cast this
    refine ⟨hhv_le_r, ?_⟩
    have hcl_bd := bipartiteClosure_card_le hexp hν_pos hhv_le_r
    have hdiff : ((1 - 2 * ξ) * (Δ : ℝ) - ν) = ξ * (Δ : ℝ) := by dsimp only [ν]; ring
    rw [hdiff] at hcl_bd
    have hcl_lt_real : ((bipartiteClosure G r ν (heavyPigeons G hn d δ s.clause)).card : ℝ) <
        (r : ℝ) / 4 := by
      have hξΔ_pos : 0 < ξ * (Δ : ℝ) := by nlinarith
      have h1 : ξ * (Δ : ℝ) * ((bipartiteClosure G r ν (heavyPigeons G hn d δ s.clause)).card : ℝ) <
          (Δ : ℝ) * ((r : ℝ) * ξ / 4) :=
        lt_of_le_of_lt hcl_bd (mul_lt_mul_of_pos_left hhv_lt (by linarith))
      nlinarith
    have h4 : 4 * (bipartiteClosure G r ν (heavyPigeons G hn d δ s.clause)).card < r := by
      have : ((4 * (bipartiteClosure G r ν (heavyPigeons G hn d δ s.clause)).card : Nat) : ℝ) <
          (r : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    omega
  -- Inductively every clause in `π` lies inside the axiom span `AxSpan`.
  let dims := fphpDim G d ξ
  let AxSpan : Submodule ℚ (TensorSpace dims) :=
    ⨆ c ∈ (graphFPHPCNF G ++ A).toFinset, clauseSubspace G hn r Δ ξ d δ dims c
  have hind : ∀ (prev : List (Clause (m * n))) (steps : List (DAGResStep (m * n))),
      dagStepsValid (graphFPHPCNF G ++ A) prev steps = true →
      (∀ c ∈ prev, c ∈ π.steps.map DAGResStep.clause) →
      (∀ s ∈ steps, s ∈ π.steps) →
      (∀ c ∈ prev, clauseSubspace G hn r Δ ξ d δ dims c ≤ AxSpan) →
      ∀ s ∈ steps, clauseSubspace G hn r Δ ξ d δ dims s.clause ≤ AxSpan := by
    intro prev steps
    induction steps generalizing prev with
    | nil => intro _ _ _ _ _ h; cases h
    | cons s ss ih =>
        intro hval hprev_in hsteps_in hprev_le x hx
        simp only [dagStepsValid, Bool.and_eq_true] at hval
        have hs_in : s.clause ∈ π.steps.map DAGResStep.clause :=
          List.mem_map.mpr ⟨s, hsteps_in s List.mem_cons_self, rfl⟩
        have hs_le : clauseSubspace G hn r Δ ξ d δ dims s.clause ≤ AxSpan := by
          cases s with
          | axiomClause c =>
              have hv := hval.1
              simp only [DAGResStep.isValid, decide_eq_true_eq] at hv
              exact le_iSup₂ (f := fun (a : Clause (m * n)) (_ : a ∈ (graphFPHPCNF G ++ A).toFinset) =>
                clauseSubspace G hn r Δ ξ d δ dims a) c (List.mem_toFinset.mpr hv)
          | weaken idx c =>
              obtain ⟨c0, hget, hsub0⟩ := weaken_isValid_elim hval.1
              have hc0_prev : c0 ∈ prev := List.mem_of_getElem? hget
              have hc0_in : c0 ∈ π.steps.map DAGResStep.clause := hprev_in c0 hc0_prev
              have hpres := fphp_resolution_span_preservation hexp hΔ1 hξ0 hξ4 hδ_def hd_le
                (C := c) (C_L := c0) (C_R := c0)
                (fun φ hnot => Or.inl (not_matchingSatClause_of_subset hsub0 hnot))
                (hstep_cl c hs_in).1 (hstep_cl c hs_in).2
                (hstep_cl c0 hc0_in).2 (hstep_cl c0 hc0_in).2
              exact hpres.trans (sup_le (hprev_le c0 hc0_prev) (hprev_le c0 hc0_prev))
          | resolve v iL iR c =>
              obtain ⟨cL, cR, hL, hR, hcond⟩ := resolve_isValid_elim hval.1
              have hcL_prev : cL ∈ prev := List.mem_of_getElem? hL
              have hcR_prev : cR ∈ prev := List.mem_of_getElem? hR
              have hcL_in : cL ∈ π.steps.map DAGResStep.clause := hprev_in cL hcL_prev
              have hcR_in : cR ∈ π.steps.map DAGResStep.clause := hprev_in cR hcR_prev
              have hpres := fphp_resolution_span_preservation hexp hΔ1 hξ0 hξ4 hδ_def hd_le
                (C := c) (C_L := cL) (C_R := cR)
                (fun φ hnot => not_matchingSatClause_resolve hcond hnot)
                (hstep_cl c hs_in).1 (hstep_cl c hs_in).2
                (hstep_cl cL hcL_in).2 (hstep_cl cR hcR_in).2
              exact hpres.trans (sup_le (hprev_le cL hcL_prev) (hprev_le cR hcR_prev))
        rcases List.mem_cons.mp hx with rfl | hss
        · exact hs_le
        · refine ih (prev ++ [s.clause]) hval.2 ?_ (fun y hy => hsteps_in y (List.mem_cons_of_mem s hy))
            ?_ x hss
          · intro c hc
            rcases List.mem_append.mp hc with h1 | h2
            · exact hprev_in c h1
            · rw [List.mem_singleton.mp h2]; exact hs_in
          · intro c hc
            rcases List.mem_append.mp hc with h1 | h2
            · exact hprev_le c h1
            · rw [List.mem_singleton.mp h2]; exact hs_le
  have hlast_le : clauseSubspace G hn r Δ ξ d δ dims [] ≤ AxSpan := by
    have hmem := List.getLast_mem π.nonempty
    have h := hind [] π.steps π.valid (fun _ h => nomatch h) (fun _ h => h)
      (fun _ h => nomatch h) (π.steps.getLast π.nonempty) hmem
    rwa [π.last_nil] at h
  have htop_le : (⊤ : Submodule ℚ (TensorSpace dims)) ≤ AxSpan := by
    rw [← clauseSubspace_nil hexp hΔ1 hξ0 hξ4 hd_gt]
    exact hlast_le
  exact fphp_axioms_proper_subspace hξ0 hξ4 hw₀1 hδ_def hdeg_ξ hd_gt hd_le A hA_wd hA_len
    (top_unique htop_le)


/-! ## Section 6: Bipartite PM Semantics, Balanced Partitions (`Lemma 5.8`), & Tensor Subspaces (`Lemma 5.11`) -/

/-- Single-edge matching satisfaction `ρ_{(p, h)}(l) = 1` (Equation 5.1). -/
def pmSingleEdgeSatLit {m n : Nat} (hn : 0 < n) (p : Fin m) (h : Fin n) (l : Lit (m * n)) : Bool :=
  let vp := varPigeon m n hn l.var
  let vh := varHole m n hn l.var
  if vp = p ∧ vh = h then l.sign
  else if vp = p ∨ vh = h then !l.sign
  else false

/-- Single-edge matching satisfaction on a clause `C`. -/
def pmSingleEdgeSatClause {m n : Nat} (hn : 0 < n) (p : Fin m) (h : Fin n)
    (C : Clause (m * n)) : Bool :=
  C.any (pmSingleEdgeSatLit hn p h)

/-- Single-vertex-pair matching satisfaction `ρ_{{v, u}}(C) = 1` for `v, u : Fin (m + n)`. -/
def pmSingleVertSatClause {m n : Nat} (hn : 0 < n) (v u : Fin (m + n))
    (C : Clause (m * n)) : Bool :=
  if hv : v.val < m then
    if hu : m ≤ u.val then pmSingleEdgeSatClause hn ⟨v.val, hv⟩ ⟨u.val - m, by have := u.isLt; omega⟩ C
    else false
  else
    if hu : u.val < m then pmSingleEdgeSatClause hn ⟨u.val, hu⟩ ⟨v.val - m, by have := v.isLt; omega⟩ C
    else false

/-- Clause-neighborhood `N_C(v)` of vertex `v` in clause `C` (Equation 5.1). -/
def pmClauseNhbd {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n) (C : Clause (m * n))
    (v : Fin (m + n)) : Finset (Fin (m + n)) :=
  (pmNhbd G v).filter fun u => pmSingleVertSatClause hn v u C = true

/-- Vertex degree `Δ_C(v) = |N_C(v)|` of vertex `v` in clause `C` (Equation 5.2). -/
def pmClauseDeg {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n) (C : Clause (m * n))
    (v : Fin (m + n)) : Nat :=
  (pmClauseNhbd G hn C v).card

/-- `Δ_C(v) ≤ Δ_G(v)`. -/
theorem pmClauseDeg_le_deg {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n) (C : Clause (m * n))
    (v : Fin (m + n)) : pmClauseDeg G hn C v ≤ (pmNhbd G v).card :=
  Finset.card_filter_le _ _

/-- `pmClauseDeg` of the empty clause is `0`. -/
theorem pmClauseDeg_nil {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n) (v : Fin (m + n)) :
    pmClauseDeg G hn [] v = 0 := by
  have h0 : ∀ u, pmSingleVertSatClause hn v u [] = false := fun u => by
    unfold pmSingleVertSatClause pmSingleEdgeSatClause
    split_ifs <;> rfl
  simp [pmClauseDeg, pmClauseNhbd, h0]

/-- Partial-matching satisfaction of a literal under bipartite partial matching `φ` (`ρ_φ(l) = 1`). -/
def pmMatchingSatLit {m n : Nat} {G : BipartiteGraph m n} (hn : 0 < n)
    (φ : PartialMatching G) (l : Lit (m * n)) : Bool :=
  let p := varPigeon m n hn l.var
  let h := varHole m n hn l.var
  if p ∈ φ.dom then
    if φ.toFun p = h then l.sign else !l.sign
  else if h ∈ φ.dom.image φ.toFun then
    !l.sign
  else false

/-- Partial-matching satisfaction of a clause `C` under `φ`. -/
def pmMatchingSatClause {m n : Nat} {G : BipartiteGraph m n} (hn : 0 < n)
    (φ : PartialMatching G) (C : Clause (m * n)) : Bool :=
  C.any (pmMatchingSatLit hn φ)

/-- If `(p, h)` is an edge of `φ` and `ρ_{(p, h)}(l) = 1`, then `ρ_φ(l) = 1`. -/
theorem pmMatchingSatLit_of_edge {m n : Nat} {G : BipartiteGraph m n} {hn : 0 < n}
    {φ : PartialMatching G} {p : Fin m} {h : Fin n} (hp : p ∈ φ.dom) (hph : φ.toFun p = h)
    {l : Lit (m * n)} (hsat : pmSingleEdgeSatLit hn p h l = true) :
    pmMatchingSatLit hn φ l = true := by
  unfold pmSingleEdgeSatLit at hsat
  unfold pmMatchingSatLit
  dsimp only at hsat ⊢
  set vp := varPigeon m n hn l.var
  set vh := varHole m n hn l.var
  split_ifs at hsat with h1 h2
  · rcases h1 with ⟨rfl, rfl⟩
    simp only [hp, ↓reduceIte, hph, hsat]
  · rcases h2 with rfl | rfl
    · have hne : φ.toFun vp ≠ vh := fun heq => h1 ⟨rfl, heq.symm.trans hph⟩
      simp only [hp, ↓reduceIte, hne, hsat]
    · by_cases hvp : vp ∈ φ.dom
      · have hne : φ.toFun vp ≠ vh := fun heq => by
          have hp_eq : vp = p := φ.injOn vp hvp p hp (heq.trans hph.symm)
          exact h1 ⟨hp_eq, rfl⟩
        simp only [hvp, ↓reduceIte, hne, hsat]
      · have him : vh ∈ φ.dom.image φ.toFun := Finset.mem_image.mpr ⟨p, hp, hph⟩
        simp only [hvp, ↓reduceIte, him, hsat]

/-- Monotonicity of `pmMatchingSatClause` under sub-matchings. -/
theorem not_pmMatchingSatClause_of_sub {m n : Nat} {G : BipartiteGraph m n} {hn : 0 < n}
    {φ ψ : PartialMatching G} (hdom : φ.dom ⊆ ψ.dom)
    (hagree : ∀ p ∈ φ.dom, ψ.toFun p = φ.toFun p) {C : Clause (m * n)}
    (hnot : pmMatchingSatClause hn ψ C = false) :
    pmMatchingSatClause hn φ C = false := by
  simp only [pmMatchingSatClause, List.any_eq_false] at hnot ⊢
  intro l hl
  have hψ := hnot l hl
  by_contra hφ
  have hφt : pmMatchingSatLit hn φ l = true := hφ
  have hψt : pmMatchingSatLit hn ψ l = true := by
    unfold pmMatchingSatLit at hφt ⊢
    dsimp only at hφt ⊢
    generalize varPigeon m n hn l.var = vp at hφt ⊢
    generalize varHole m n hn l.var = vh at hφt ⊢
    split_ifs at hφt with h1 h2 h3
    · have h1' : vp ∈ ψ.dom := hdom h1
      have h2' : ψ.toFun vp = vh := (hagree vp h1).trans h2
      simp only [h1', ↓reduceIte, h2', hφt]
    · have h1' : vp ∈ ψ.dom := hdom h1
      have h2' : ψ.toFun vp ≠ vh := fun heq => h2 ((hagree vp h1).symm.trans heq)
      simp only [h1', ↓reduceIte, h2', hφt]
    · obtain ⟨q, hq, hqh⟩ := Finset.mem_image.mp h3
      have hq' : q ∈ ψ.dom := hdom hq
      have hqh' : ψ.toFun q = vh := (hagree q hq).trans hqh
      by_cases hvp : vp ∈ ψ.dom
      · have hne : ψ.toFun vp ≠ vh := fun heq => h1 (ψ.injOn vp hvp q hq' (heq.trans hqh'.symm) ▸ hq)
        simp only [hvp, ↓reduceIte, hne, hφt]
      · have him : vh ∈ ψ.dom.image ψ.toFun := Finset.mem_image.mpr ⟨q, hq', hqh'⟩
        simp only [hvp, ↓reduceIte, him, hφt]
  exact hψ hψt

/-- Soundness of weakening for `pmMatchingSatClause`. -/
theorem not_pmMatchingSatClause_of_subset {m n : Nat} {G : BipartiteGraph m n} {hn : 0 < n}
    {φ : PartialMatching G} {C₀ C : Clause (m * n)} (hsub : ∀ l ∈ C₀, l ∈ C)
    (hnot : pmMatchingSatClause hn φ C = false) :
    pmMatchingSatClause hn φ C₀ = false := by
  simp only [pmMatchingSatClause, List.any_eq_false] at hnot ⊢
  intro l hl; exact hnot l (hsub l hl)

/-- Soundness of resolution for `pmMatchingSatClause`. -/
theorem not_pmMatchingSatClause_resolve {m n : Nat} {G : BipartiteGraph m n} {hn : 0 < n}
    {φ : PartialMatching G} {v : Fin (m * n)} {cL cR c : Clause (m * n)}
    (hcond : resolveCond v cL cR c = true) (hnot : pmMatchingSatClause hn φ c = false) :
    pmMatchingSatClause hn φ cL = false ∨ pmMatchingSatClause hn φ cR = false := by
  simp only [resolveCond, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨⟨_, _⟩, hLall⟩, hRall⟩
  simp only [pmMatchingSatClause, List.any_eq_false] at hnot ⊢
  have hcomp : ¬ (pmMatchingSatLit hn φ ⟨v, true⟩ = true ∧ pmMatchingSatLit hn φ ⟨v, false⟩ = true) := by
    rintro ⟨ht, hf⟩
    unfold pmMatchingSatLit at ht hf
    dsimp only at ht hf
    split_ifs at ht hf <;> simp_all
  by_cases ht : pmMatchingSatLit hn φ ⟨v, true⟩ = true
  · right
    intro l hl hsat
    rcases hRall l hl with rfl | hmem
    · exact hcomp ⟨ht, hsat⟩
    · exact hnot l hmem hsat
  · left
    intro l hl hsat
    rcases hLall l hl with rfl | hmem
    · exact ht hsat
    · exact hnot l hmem hsat

/-- Super-heavy vertices `V_d(C) = {v ∈ Fin (m + n) | Δ_C(v) ≥ d v}` (Definition 5.1). -/
def pmSuperHeavy {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n)
    (d : Fin (m + n) → Nat) (C : Clause (m * n)) : Finset (Fin (m + n)) :=
  Finset.univ.filter fun v => d v ≤ pmClauseDeg G hn C v

/-- Heavy vertices `V_{d, δ}(C) = {v ∈ Fin (m + n) | Δ_C(v) ≥ d v - δ v}` (Definition 5.1). -/
noncomputable def pmHeavy {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n)
    (d : Fin (m + n) → Nat) (δ : Fin (m + n) → ℝ) (C : Clause (m * n)) : Finset (Fin (m + n)) := by
  classical
  exact Finset.univ.filter fun v => (d v : ℝ) - δ v ≤ (pmClauseDeg G hn C v : ℝ)

/-- Error vertex set `Ṽ(C) ⊆ Fin m` where `N_C(p) ∩ V_H` deviates from `|N_C(p)| / 2` by
more than `4 ξ Δ` (Claim 5.9 / Property 4 of Lemma 5.8). -/
noncomputable def pmErrorSet {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n) (Δ : Nat) (ξ : ℝ)
    (V_H : Finset (Fin (m + n))) (C : Clause (m * n)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun p : Fin m =>
    4 * ξ * (Δ : ℝ) <
      |(((pmClauseNhbd G hn C (pmToLeft p) ∩ V_H).card : Nat) : ℝ) -
        (pmClauseDeg G hn C (pmToLeft p) : ℝ) / 2|

/-- Union of clause-neighborhoods of a left vertex set `S ⊆ Fin m`. -/
def pmClauseNhbdLeft {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n) (C : Clause (m * n))
    (S : Finset (Fin m)) : Finset (Fin (m + n)) :=
  S.biUnion fun p => pmClauseNhbd G hn C (pmToLeft p)

/-- **Claim 5.9 (`pm_error_set_expansion_deviation`):** If `G` is an `(r, Δ, (1 - 2 ξ) Δ)`-boundary
expander and `2 * k ≤ (pmErrorSet G hn Δ ξ V_H C).card` (`k ≤ r`), then there exists `S ⊆ Fin m`
with `S.card = k` such that
`| |(N_C(S) ∩ V_H)| - |N_C(S)| / 2 | > 2 ξ Δ k`. -/
theorem pm_error_set_expansion_deviation {m n r Δ k : Nat} {G : BipartiteGraph m n} {hn : 0 < n}
    {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hexp : IsBipartiteBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ)))
    (hk1 : 1 ≤ k) (hkr : k ≤ r) (V_H : Finset (Fin (m + n))) (C : Clause (m * n))
    (herr : 2 * k ≤ (pmErrorSet G hn Δ ξ V_H C).card) :
    ∃ S : Finset (Fin m), S.card = k ∧
      2 * ξ * (Δ : ℝ) * (k : ℝ) <
        |(((pmClauseNhbdLeft G hn C S ∩ V_H).card : Nat) : ℝ) -
          ((pmClauseNhbdLeft G hn C S).card : ℝ) / 2| := by
  classical
  set E := pmErrorSet G hn Δ ξ V_H C
  set Epos := E.filter fun p =>
    (pmClauseDeg G hn C (pmToLeft p) : ℝ) / 2 + 4 * ξ * (Δ : ℝ) <
      ((pmClauseNhbd G hn C (pmToLeft p) ∩ V_H).card : ℝ)
  set Eneg := E.filter fun p =>
    ((pmClauseNhbd G hn C (pmToLeft p) ∩ V_H).card : ℝ) <
      (pmClauseDeg G hn C (pmToLeft p) : ℝ) / 2 - 4 * ξ * (Δ : ℝ)
  have hsub : E ⊆ Epos ∪ Eneg := by
    intro p hp
    have hgt : 4 * ξ * (Δ : ℝ) <
        |((pmClauseNhbd G hn C (pmToLeft p) ∩ V_H).card : ℝ) -
          (pmClauseDeg G hn C (pmToLeft p) : ℝ) / 2| := (Finset.mem_filter.mp hp).2
    rcases lt_abs.mp hgt with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, by linarith only [h1]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, by linarith only [h2]⟩)
  have hsum_ge : 2 * k ≤ Epos.card + Eneg.card :=
    herr.trans ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
  -- Common non-unique edge count bound for any `S` of size `k ≤ r`.
  have hnonuniq : ∀ S : Finset (Fin m), S.card = k →
      (∑ p ∈ S, ((G p \ G.boundary S).card : ℝ)) ≤ 2 * ξ * (Δ : ℝ) * (k : ℝ) := by
    intro S hSc
    have hbd_sum : (G.boundary S).card = ∑ p ∈ S, (G p ∩ G.boundary S).card := by
      have hdisj : (S : Set (Fin m)).PairwiseDisjoint fun p => G p ∩ G.boundary S := by
        intro p₁ hp₁ p₂ hp₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro h h1 h2
        have hcard1 := (mem_boundary_iff.mp (Finset.mem_inter.mp h1).2)
        have hm1 : p₁ ∈ S.filter fun p => h ∈ G p :=
          Finset.mem_filter.mpr ⟨hp₁, (Finset.mem_inter.mp h1).1⟩
        have hm2 : p₂ ∈ S.filter fun p => h ∈ G p :=
          Finset.mem_filter.mpr ⟨hp₂, (Finset.mem_inter.mp h2).1⟩
        exact hne (Finset.card_le_one.mp (le_of_eq hcard1) p₁ hm1 p₂ hm2)
      rw [← Finset.card_biUnion hdisj]
      congr 1; ext h
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · intro hh
        obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [mem_boundary_iff.mp hh]; omega)
        exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2, hh⟩
      · rintro ⟨_, _, _, hh⟩; exact hh
    have hpart : ∀ p ∈ S, (G p \ G.boundary S).card + (G p ∩ G.boundary S).card = (G p).card :=
      fun p _ => Finset.card_sdiff_add_card_inter (G p) (G.boundary S)
    have htot : (∑ p ∈ S, (G p \ G.boundary S).card) + (G.boundary S).card = ∑ p ∈ S, (G p).card := by
      rw [hbd_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hpart
    have hdeg_sum : ∑ p ∈ S, (G p).card ≤ Δ * k := by
      calc ∑ p ∈ S, (G p).card ≤ ∑ _p ∈ S, Δ := Finset.sum_le_sum fun p _ => hexp.1 p
        _ = k * Δ := by rw [Finset.sum_const, smul_eq_mul, hSc]
        _ = Δ * k := Nat.mul_comm _ _
    have hbd_lb := hexp.2 S (by omega)
    rw [hSc] at hbd_lb
    have htot_r : (∑ p ∈ S, ((G p \ G.boundary S).card : ℝ)) + ((G.boundary S).card : ℝ) ≤
        (Δ : ℝ) * (k : ℝ) := by
      have : ((∑ p ∈ S, (G p \ G.boundary S).card) + (G.boundary S).card : Nat) ≤ Δ * k := by omega
      have hcast : (((∑ p ∈ S, (G p \ G.boundary S).card) + (G.boundary S).card : Nat) : ℝ) ≤
          ((Δ * k : Nat) : ℝ) := by exact_mod_cast this
      push_cast at hcast
      exact hcast
    linarith only [htot_r, hbd_lb]
  by_cases hpos : k ≤ Epos.card
  · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hpos
    refine ⟨S, hScard, ?_⟩
    have hbd_disj : (S : Set (Fin m)).PairwiseDisjoint fun p =>
        pmClauseNhbd G hn C (pmToLeft p) ∩ V_H ∩ (G.boundary S).image pmToRight := by
      intro p₁ hp₁ p₂ hp₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu₁).2
      have hm1 : h ∈ G p₁ := by
        have := Finset.filter_subset _ _ (Finset.mem_inter.mp (Finset.mem_inter.mp hu₁).1).1
        rw [pmNhbd_toLeft] at this
        obtain ⟨h', hh', heq⟩ := Finset.mem_image.mp this
        have : h' = h := Fin.ext (by have := congrArg Fin.val heq; simp only [pmToRight, Fin.val_natAdd] at this; omega)
        rwa [← this]
      have hm2 : h ∈ G p₂ := by
        have := Finset.filter_subset _ _ (Finset.mem_inter.mp (Finset.mem_inter.mp hu₂).1).1
        rw [pmNhbd_toLeft] at this
        obtain ⟨h', hh', heq⟩ := Finset.mem_image.mp this
        have : h' = h := Fin.ext (by have := congrArg Fin.val heq; simp only [pmToRight, Fin.val_natAdd] at this; omega)
        rwa [← this]
      exact hne (Finset.card_le_one.mp (le_of_eq (mem_boundary_iff.mp hh))
        p₁ (Finset.mem_filter.mpr ⟨hp₁, hm1⟩) p₂ (Finset.mem_filter.mpr ⟨hp₂, hm2⟩))
    have hbiU_sub :
        S.biUnion (fun p => pmClauseNhbd G hn C (pmToLeft p) ∩ V_H ∩ (G.boundary S).image pmToRight) ⊆
        pmClauseNhbdLeft G hn C S ∩ V_H := by
      intro u hu
      obtain ⟨p, hpS, hup⟩ := Finset.mem_biUnion.mp hu
      have h1 := (Finset.mem_inter.mp hup).1
      exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨p, hpS, (Finset.mem_inter.mp h1).1⟩,
        (Finset.mem_inter.mp h1).2⟩
    have hcard_ge :
        ∑ p ∈ S, (((pmClauseNhbd G hn C (pmToLeft p) ∩ V_H).card : ℝ) -
          ((G p \ G.boundary S).card : ℝ)) ≤
        ((pmClauseNhbdLeft G hn C S ∩ V_H).card : ℝ) := by
      have hper : ∀ p ∈ S,
          (pmClauseNhbd G hn C (pmToLeft p) ∩ V_H).card ≤
            (pmClauseNhbd G hn C (pmToLeft p) ∩ V_H ∩ (G.boundary S).image pmToRight).card +
            (G p \ G.boundary S).card := by
        intro p _
        have hsp : pmClauseNhbd G hn C (pmToLeft p) ∩ V_H ⊆
            (pmClauseNhbd G hn C (pmToLeft p) ∩ V_H ∩ (G.boundary S).image pmToRight) ∪
            (G p \ G.boundary S).image pmToRight := by
          intro u hu
          by_cases hbd : u ∈ (G.boundary S).image pmToRight
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, hbd⟩)
          · refine Finset.mem_union_right _ ?_
            have hun := Finset.filter_subset _ _ (Finset.mem_inter.mp hu).1
            rw [pmNhbd_toLeft] at hun
            obtain ⟨h, hhG, rfl⟩ := Finset.mem_image.mp hun
            refine Finset.mem_image.mpr
              ⟨h, Finset.mem_sdiff.mpr ⟨hhG, fun hh => hbd (Finset.mem_image_of_mem _ hh)⟩, rfl⟩
        calc _ ≤ ((pmClauseNhbd G hn C (pmToLeft p) ∩ V_H ∩ (G.boundary S).image pmToRight) ∪
                  (G p \ G.boundary S).image pmToRight).card := Finset.card_le_card hsp
          _ ≤ _ + ((G p \ G.boundary S).image pmToRight).card := Finset.card_union_le _ _
          _ ≤ _ + (G p \ G.boundary S).card := Nat.add_le_add_left Finset.card_image_le _
      have h1 : ∑ p ∈ S, (((pmClauseNhbd G hn C (pmToLeft p) ∩ V_H).card : ℝ) -
            ((G p \ G.boundary S).card : ℝ)) ≤
          ∑ p ∈ S, ((pmClauseNhbd G hn C (pmToLeft p) ∩ V_H ∩ (G.boundary S).image pmToRight).card : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpr : ((pmClauseNhbd G hn C (pmToLeft p) ∩ V_H).card : ℝ) ≤
            ((pmClauseNhbd G hn C (pmToLeft p) ∩ V_H ∩ (G.boundary S).image pmToRight).card : ℝ) +
            ((G p \ G.boundary S).card : ℝ) := by exact_mod_cast hper p hp
        linarith only [hpr]
      have h2 : ∑ p ∈ S, ((pmClauseNhbd G hn C (pmToLeft p) ∩ V_H ∩ (G.boundary S).image pmToRight).card : ℝ) ≤
          ((pmClauseNhbdLeft G hn C S ∩ V_H).card : ℝ) := by
        have hn2 : ∑ p ∈ S, (pmClauseNhbd G hn C (pmToLeft p) ∩ V_H ∩ (G.boundary S).image pmToRight).card ≤
            (pmClauseNhbdLeft G hn C S ∩ V_H).card := by
          rw [← Finset.card_biUnion hbd_disj]
          exact Finset.card_le_card hbiU_sub
        exact_mod_cast hn2
      exact h1.trans h2
    have hsum_strict :
        (∑ p ∈ S, ((pmClauseDeg G hn C (pmToLeft p) : ℝ) / 2 + 4 * ξ * (Δ : ℝ))) <
        ∑ p ∈ S, ((pmClauseNhbd G hn C (pmToLeft p) ∩ V_H).card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) fun p hp =>
        (Finset.mem_filter.mp (hSsub hp)).2
    have hbiU_ub : ((pmClauseNhbdLeft G hn C S).card : ℝ) ≤
        ∑ p ∈ S, (pmClauseDeg G hn C (pmToLeft p) : ℝ) := by
      have : (pmClauseNhbdLeft G hn C S).card ≤ ∑ p ∈ S, pmClauseDeg G hn C (pmToLeft p) :=
        Finset.card_biUnion_le
      exact_mod_cast this
    have hnu := hnonuniq S hScard
    rw [Finset.sum_sub_distrib] at hcard_ge
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hScard, ← Finset.sum_div] at hsum_strict
    have hgt : 2 * ξ * (Δ : ℝ) * (k : ℝ) <
        ((pmClauseNhbdLeft G hn C S ∩ V_H).card : ℝ) - ((pmClauseNhbdLeft G hn C S).card : ℝ) / 2 := by
      linarith only [hcard_ge, hsum_strict, hbiU_ub, hnu]
    exact lt_of_lt_of_le hgt (le_abs_self _)
  · -- Negative deviation case: `k ≤ Eneg.card`
    have hneg : k ≤ Eneg.card := by omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hneg
    refine ⟨S, hScard, ?_⟩
    have hupper : ((pmClauseNhbdLeft G hn C S ∩ V_H).card : ℝ) ≤
        ∑ p ∈ S, ((pmClauseNhbd G hn C (pmToLeft p) ∩ V_H).card : ℝ) := by
      have hsub' : pmClauseNhbdLeft G hn C S ∩ V_H ⊆
          S.biUnion fun p => pmClauseNhbd G hn C (pmToLeft p) ∩ V_H := by
        intro u hu
        obtain ⟨p, hp, hup⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hu).1
        exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_inter.mpr ⟨hup, (Finset.mem_inter.mp hu).2⟩⟩
      exact_mod_cast (Finset.card_le_card hsub').trans Finset.card_biUnion_le
    have hsum_strict :
        ∑ p ∈ S, ((pmClauseNhbd G hn C (pmToLeft p) ∩ V_H).card : ℝ) <
        ∑ p ∈ S, ((pmClauseDeg G hn C (pmToLeft p) : ℝ) / 2 - 4 * ξ * (Δ : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) fun p hp =>
        (Finset.mem_filter.mp (hSsub hp)).2
    have hbd_disj : (S : Set (Fin m)).PairwiseDisjoint fun p =>
        pmClauseNhbd G hn C (pmToLeft p) ∩ (G.boundary S).image pmToRight := by
      intro p₁ hp₁ p₂ hp₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu₁).2
      have hm1 : h ∈ G p₁ := by
        have := Finset.filter_subset _ _ (Finset.mem_inter.mp hu₁).1
        rw [pmNhbd_toLeft] at this
        obtain ⟨h', hh', heq⟩ := Finset.mem_image.mp this
        have : h' = h := Fin.ext (by have := congrArg Fin.val heq; simp only [pmToRight, Fin.val_natAdd] at this; omega)
        rwa [← this]
      have hm2 : h ∈ G p₂ := by
        have := Finset.filter_subset _ _ (Finset.mem_inter.mp hu₂).1
        rw [pmNhbd_toLeft] at this
        obtain ⟨h', hh', heq⟩ := Finset.mem_image.mp this
        have : h' = h := Fin.ext (by have := congrArg Fin.val heq; simp only [pmToRight, Fin.val_natAdd] at this; omega)
        rwa [← this]
      exact hne (Finset.card_le_one.mp (le_of_eq (mem_boundary_iff.mp hh))
        p₁ (Finset.mem_filter.mpr ⟨hp₁, hm1⟩) p₂ (Finset.mem_filter.mpr ⟨hp₂, hm2⟩))
    have hdeg_le_biU :
        ∑ p ∈ S, (pmClauseDeg G hn C (pmToLeft p) : ℝ) ≤
          ((pmClauseNhbdLeft G hn C S).card : ℝ) + ∑ p ∈ S, ((G p \ G.boundary S).card : ℝ) := by
      have hper : ∀ p ∈ S,
          pmClauseDeg G hn C (pmToLeft p) ≤
            (pmClauseNhbd G hn C (pmToLeft p) ∩ (G.boundary S).image pmToRight).card +
            (G p \ G.boundary S).card := by
        intro p _
        have hsp : pmClauseNhbd G hn C (pmToLeft p) ⊆
            (pmClauseNhbd G hn C (pmToLeft p) ∩ (G.boundary S).image pmToRight) ∪
            (G p \ G.boundary S).image pmToRight := by
          intro u hu
          by_cases hbd : u ∈ (G.boundary S).image pmToRight
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, hbd⟩)
          · refine Finset.mem_union_right _ ?_
            have hun := Finset.filter_subset _ _ hu
            rw [pmNhbd_toLeft] at hun
            obtain ⟨h, hhG, rfl⟩ := Finset.mem_image.mp hun
            refine Finset.mem_image.mpr
              ⟨h, Finset.mem_sdiff.mpr ⟨hhG, fun hh => hbd (Finset.mem_image_of_mem _ hh)⟩, rfl⟩
        calc _ ≤ ((pmClauseNhbd G hn C (pmToLeft p) ∩ (G.boundary S).image pmToRight) ∪
                  (G p \ G.boundary S).image pmToRight).card := Finset.card_le_card hsp
          _ ≤ _ + ((G p \ G.boundary S).image pmToRight).card := Finset.card_union_le _ _
          _ ≤ _ + (G p \ G.boundary S).card := Nat.add_le_add_left Finset.card_image_le _
      have hbi_le : ∑ p ∈ S, (pmClauseNhbd G hn C (pmToLeft p) ∩ (G.boundary S).image pmToRight).card ≤
          (pmClauseNhbdLeft G hn C S).card := by
        rw [← Finset.card_biUnion hbd_disj]
        refine Finset.card_le_card fun u hu => ?_
        obtain ⟨p, hp, hup⟩ := Finset.mem_biUnion.mp hu
        exact Finset.mem_biUnion.mpr ⟨p, hp, (Finset.mem_inter.mp hup).1⟩
      have hnat : ∑ p ∈ S, pmClauseDeg G hn C (pmToLeft p) ≤
          (pmClauseNhbdLeft G hn C S).card + ∑ p ∈ S, (G p \ G.boundary S).card := by
        calc ∑ p ∈ S, pmClauseDeg G hn C (pmToLeft p)
            ≤ ∑ p ∈ S, ((pmClauseNhbd G hn C (pmToLeft p) ∩ (G.boundary S).image pmToRight).card +
                (G p \ G.boundary S).card) := Finset.sum_le_sum hper
          _ = (∑ p ∈ S, (pmClauseNhbd G hn C (pmToLeft p) ∩ (G.boundary S).image pmToRight).card) +
                ∑ p ∈ S, (G p \ G.boundary S).card := Finset.sum_add_distrib
          _ ≤ _ := Nat.add_le_add_right hbi_le _
      exact_mod_cast hnat
    have hnu := hnonuniq S hScard
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hScard, ← Finset.sum_div] at hsum_strict
    have hrew : (k : ℝ) * (4 * ξ * (Δ : ℝ)) = 4 * ξ * (Δ : ℝ) * (k : ℝ) := by ring
    have hξΔk : 0 ≤ ξ * (Δ : ℝ) * (k : ℝ) := by positivity
    have hgt : 2 * ξ * (Δ : ℝ) * (k : ℝ) <
        -(((pmClauseNhbdLeft G hn C S ∩ V_H).card : ℝ) - ((pmClauseNhbdLeft G hn C S).card : ℝ) / 2) := by
      linarith only [hupper, hsum_strict, hdeg_le_biU, hnu, hrew, hξΔk]
    exact lt_of_lt_of_le hgt (neg_le_abs _)


/-- **Lemma 5.8 (`pm_exists_balanced_partition`):** Under the expansion and minimum-degree
hypotheses, there exists a balanced vertex subset `V_H ⊆ Fin (m + n)` simultaneously satisfying
Properties 1–4 for a given list of `w₀`-element axiom-witness sets `axSets` and proof clauses
`clauses` (both of size `≤ exp(w₀ / 32)`). -/
theorem pm_exists_balanced_partition {m n r Δ w₀ : Nat} {G : BipartiteGraph m n} {hn : 0 < n}
    {ξ : ℝ} (hexp : IsBipartiteBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ)))
    (hmn : 32 ≤ m + n) (hξ0 : 0 < ξ) (hξ64 : ξ ≤ 1 / 64)
    (hw₀64 : 64 ≤ w₀) (hw₀r : w₀ ≤ r)
    (hΔ_lb : Real.log ((m + n : Nat) : ℝ) / ξ ^ 2 ≤ (Δ : ℝ))
    (hRdeg : ∀ h : Fin n, (Real.log ((m + n : Nat) : ℝ) + (w₀ : ℝ)) / ξ ^ 2 ≤ (G.rightDeg h : ℝ))
    (axSets : List (Finset (Fin (m + n))))
    (hax_card : ∀ W ∈ axSets, W.card = w₀)
    (hax_len : (axSets.length : ℝ) ≤ Real.exp ((w₀ : ℝ) / 32))
    (clauses : List (Clause (m * n)))
    (hcl_len : (clauses.length : ℝ) ≤ Real.exp ((w₀ : ℝ) / 32)) :
    ∃ V_H : Finset (Fin (m + n)),
      (∀ W ∈ axSets, (w₀ : ℝ) / 4 < ((W \ V_H).card : ℝ)) ∧
      (∀ v : Fin (m + n),
        |((pmNhbd G v ∩ V_H).card : ℝ) - ((pmNhbd G v).card : ℝ) / 2| ≤
          4 * ξ * ((pmNhbd G v).card : ℝ)) ∧
      (∀ C ∈ clauses, ∀ h : Fin n,
        |((pmClauseNhbd G hn C (pmToRight h) ∩ V_H).card : ℝ) -
          ((pmClauseDeg G hn C (pmToRight h) : ℝ) / 2)| ≤
          4 * ξ * (G.rightDeg h : ℝ)) ∧
      (∀ C ∈ clauses, (pmErrorSet G hn Δ ξ V_H C).card < 2 * (w₀ / 16)) := by
  classical
  let N := m + n
  let Vof : (Fin N → Bool) → Finset (Fin N) := fun ω => Finset.univ.filter fun v => ω v = true
  have hlog32 : (3 : ℝ) < Real.log (32 : ℝ) := by
    have hlt : Real.exp 3 < (32 : ℝ) := by
      have h1 : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) := by linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
      have h2 : Real.exp (1 / 4) ≤ 4 / 3 := by
        rw [show (1 / 4 : ℝ) = -(-1 / 4 : ℝ) by ring, Real.exp_neg]
        rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith only [h1]
      have h3 : Real.exp 3 = (Real.exp (1 / 4)) ^ 12 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [h3]
      exact (pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h2 12).trans_lt (by norm_num)
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hlt
  have hmn_r : (32 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmn
  have hlogN_gt3 : (3 : ℝ) < Real.log (N : ℝ) :=
    hlog32.trans_le (Real.log_le_log (by norm_num) hmn_r)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith only [hlogN_gt3]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hmn_r]
  have hw₀r_pos : (64 : ℝ) ≤ (w₀ : ℝ) := by exact_mod_cast hw₀64
  -- Define bad event finsets for Properties 1, 2, 3, 4.
  let bad1 : Finset (Fin N → Bool) :=
    Finset.univ.filter fun ω => ∃ W ∈ axSets, ((W \ Vof ω).card : ℝ) ≤ (w₀ : ℝ) / 4
  let bad2 : Finset (Fin N → Bool) :=
    Finset.univ.filter fun ω => ∃ v : Fin N,
      4 * ξ * ((pmNhbd G v).card : ℝ) <
        |((pmNhbd G v ∩ Vof ω).card : ℝ) - ((pmNhbd G v).card : ℝ) / 2|
  let bad3 : Finset (Fin N → Bool) :=
    Finset.univ.filter fun ω => ∃ C ∈ clauses, ∃ h : Fin n,
      4 * ξ * (G.rightDeg h : ℝ) <
        |((pmClauseNhbd G hn C (pmToRight h) ∩ Vof ω).card : ℝ) -
          ((pmClauseDeg G hn C (pmToRight h) : ℝ) / 2)|
  let bad4 : Finset (Fin N → Bool) :=
    Finset.univ.filter fun ω => ∃ C ∈ clauses, 2 * (w₀ / 16) ≤ (pmErrorSet G hn Δ ξ (Vof ω) C).card
  -- Helper: probability of bad1 ≤ 1/4.
  have hbad1 : (bad1.card : ℝ) / (2 : ℝ) ^ N ≤ 1 / 4 := by
    have hsub : bad1 ⊆ axSets.toFinset.biUnion fun W =>
        Finset.univ.filter fun ω : Fin N → Bool => ((W.filter fun v => ω v = false).card : ℝ) ≤ (W.card : ℝ) / 4 := by
      intro ω hω
      obtain ⟨W, hW, hle⟩ := (Finset.mem_filter.mp hω).2
      refine Finset.mem_biUnion.mpr ⟨W, List.mem_toFinset.mpr hW, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have heq : W \ Vof ω = W.filter fun v => ω v = false := by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_filter, Vof, Finset.mem_univ, true_and]
        cases ω v <;> simp
      rw [← heq, hax_card W hW]; exact hle
    have hcard : (bad1.card : ℝ) ≤ ∑ W ∈ axSets.toFinset,
        ((Finset.univ.filter fun ω : Fin N → Bool =>
          ((W.filter fun v => ω v = false).card : ℝ) ≤ (W.card : ℝ) / 4).card : ℝ) := by
      have hn1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      exact_mod_cast hn1
    calc (bad1.card : ℝ) / (2 : ℝ) ^ N
        ≤ (∑ W ∈ axSets.toFinset, ((Finset.univ.filter fun ω : Fin N → Bool =>
            ((W.filter fun v => ω v = false).card : ℝ) ≤ (W.card : ℝ) / 4).card : ℝ)) / (2 : ℝ) ^ N :=
          div_le_div_of_nonneg_right hcard (by positivity)
      _ = ∑ W ∈ axSets.toFinset, (((Finset.univ.filter fun ω : Fin N → Bool =>
            ((W.filter fun v => ω v = false).card : ℝ) ≤ (W.card : ℝ) / 4).card : ℝ) / (2 : ℝ) ^ N) :=
          Finset.sum_div ..
      _ ≤ ∑ _W ∈ axSets.toFinset, Real.exp (-(w₀ : ℝ) / 16) := by
          refine Finset.sum_le_sum fun W hW => ?_
          have hWc := hax_card W (List.mem_toFinset.mp hW)
          simpa [hWc] using uniform_subset_chernoff_lower_compl W (by omega)
      _ = (axSets.toFinset.card : ℝ) * Real.exp (-(w₀ : ℝ) / 16) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp ((w₀ : ℝ) / 32) * Real.exp (-(w₀ : ℝ) / 16) := by
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
          exact (Nat.cast_le.mpr (List.toFinset_card_le axSets)).trans hax_len
      _ = Real.exp (-(w₀ : ℝ) / 32) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith only [hw₀r_pos])
      _ ≤ 1 / 4 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
          have he2 : (4 : ℝ) ≤ (Real.exp 1) ^ 2 := by
            have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            nlinarith only [h1]
          simpa [← Real.exp_nat_mul] using he2
  -- Minimum degree lower bound for every vertex `v : Fin N`.
  have hmin_deg : ∀ v : Fin N, (31 / 32 : ℝ) * (Real.log (N : ℝ) / ξ ^ 2) ≤ ((pmNhbd G v).card : ℝ) := by
    intro v
    by_cases hv : v.val < m
    · let p : Fin m := ⟨v.val, hv⟩
      have hveq : v = pmToLeft p := Fin.ext rfl
      rw [hveq, pmNhbd_toLeft_card]
      have h1 : (1 - 2 * ξ) * (Δ : ℝ) ≤ ((G p).card : ℝ) := by
        have hbd := hexp.2 {p} (by rw [Finset.card_singleton]; omega)
        rw [Finset.card_singleton, Nat.cast_one, mul_one] at hbd
        have hsub : G.boundary {p} ⊆ G p := by
          intro h hh
          have h1' := Finset.card_pos.mp (by rw [mem_boundary_iff.mp hh]; omega)
          obtain ⟨q, hq⟩ := h1'
          have hq' := Finset.mem_filter.mp hq
          rw [Finset.mem_singleton.mp hq'.1] at hq'; exact hq'.2
        exact hbd.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
      have h12 : (31 / 32 : ℝ) ≤ 1 - 2 * ξ := by linarith only [hξ64]
      have hΔ' : Real.log (N : ℝ) / ξ ^ 2 ≤ (Δ : ℝ) := hΔ_lb
      exact (mul_le_mul h12 hΔ' (div_nonneg (le_of_lt hlogN_pos) (sq_nonneg ξ))
        (by linarith only [hξ64])).trans h1
    · have hvlt : v.val < m + n := v.isLt
      let h : Fin n := ⟨v.val - m, by omega⟩
      have hveq : v = pmToRight h :=
        Fin.ext (by simp [pmToRight, h]; omega)
      rw [hveq, pmNhbd_toRight_card]
      have hr := hRdeg h
      have h1 : (Real.log (N : ℝ) / ξ ^ 2) ≤ (Real.log (N : ℝ) + (w₀ : ℝ)) / ξ ^ 2 :=
        div_le_div_of_nonneg_right (by linarith only [hw₀r_pos]) (by positivity)
      have h2 : (31 / 32 : ℝ) * (Real.log (N : ℝ) / ξ ^ 2) ≤ Real.log (N : ℝ) / ξ ^ 2 := by
        have : 0 ≤ Real.log (N : ℝ) / ξ ^ 2 := by positivity
        linarith only [this]
      exact (h2.trans h1).trans hr
  -- Helper: probability of bad2 ≤ 1/8.
  have hbad2 : (bad2.card : ℝ) / (2 : ℝ) ^ N ≤ 1 / 8 := by
    have hsub : bad2 ⊆ Finset.univ.biUnion fun v : Fin N =>
        Finset.univ.filter fun ω : Fin N → Bool =>
          4 * ξ * ((pmNhbd G v).card : ℝ) ≤
            |(((pmNhbd G v).filter fun u => ω u = true).card : ℝ) - ((pmNhbd G v).card : ℝ) / 2| := by
      intro ω hω
      obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hω).2
      refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have heq : pmNhbd G v ∩ Vof ω = (pmNhbd G v).filter fun u => ω u = true := by
        ext u; simp [Vof]
      rw [← heq]; exact le_of_lt hv
    have hcard : (bad2.card : ℝ) ≤ ∑ v : Fin N,
        ((Finset.univ.filter fun ω : Fin N → Bool =>
          4 * ξ * ((pmNhbd G v).card : ℝ) ≤
            |(((pmNhbd G v).filter fun u => ω u = true).card : ℝ) - ((pmNhbd G v).card : ℝ) / 2|).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc (bad2.card : ℝ) / (2 : ℝ) ^ N
        ≤ ∑ v : Fin N, (((Finset.univ.filter fun ω : Fin N → Bool =>
            4 * ξ * ((pmNhbd G v).card : ℝ) ≤
              |(((pmNhbd G v).filter fun u => ω u = true).card : ℝ) -
                ((pmNhbd G v).card : ℝ) / 2|).card : ℝ) / (2 : ℝ) ^ N) := by
          rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hcard (by positivity)
      _ ≤ ∑ _v : Fin N, (2 * Real.exp (-7 * Real.log (N : ℝ))) := by
          refine Finset.sum_le_sum fun v _ => ?_
          have h1 := uniform_subset_chernoff_two_sided (pmNhbd G v) (δ := 4 * ξ * ((pmNhbd G v).card : ℝ))
            (by positivity)
          have h2 := pm_chernoff_deg_bound hξ0 (by linarith only [hξ64]) (Nat.cast_nonneg _)
            (Nat.cast_nonneg _) le_rfl (D := ((pmNhbd G v).card : ℝ)) (K := ((pmNhbd G v).card : ℝ))
          have h3 : 7 * Real.log (N : ℝ) ≤ 8 * ξ ^ 2 * ((pmNhbd G v).card : ℝ) := by
            have hmd := hmin_deg v
            have hmul := mul_le_mul_of_nonneg_left hmd (show 0 ≤ 8 * ξ ^ 2 by positivity)
            have hsimp : 8 * ξ ^ 2 * ((31 / 32 : ℝ) * (Real.log (N : ℝ) / ξ ^ 2)) =
                (31 / 4 : ℝ) * Real.log (N : ℝ) := by
              have hξne : ξ ≠ 0 := ne_of_gt hξ0
              field_simp [hξne]; ring
            rw [hsimp] at hmul
            linarith only [hmul, hlogN_pos]
          exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h3]))
            (by norm_num))
      _ = (N : ℝ) * (2 * Real.exp (-7 * Real.log (N : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 1 / 8 := by
          have hexp7 : Real.exp (-7 * Real.log (N : ℝ)) ≤ (N : ℝ)⁻¹ * (1 / 16) := by
            have hln : Real.log (16 * (N : ℝ)) ≤ 7 * Real.log (N : ℝ) := by
              rw [Real.log_mul (by norm_num) (ne_of_gt hN_pos)]
              have h16 : Real.log (16 : ℝ) ≤ Real.log (N : ℝ) :=
                Real.log_le_log (by norm_num) (by linarith only [hmn_r])
              linarith only [h16, hlogN_pos]
            have hinv : Real.exp (-7 * Real.log (N : ℝ)) ≤ Real.exp (-Real.log (16 * (N : ℝ))) :=
              Real.exp_le_exp.mpr (by linarith only [hln])
            rw [Real.exp_neg, Real.exp_log (by positivity)] at hinv
            simpa [mul_inv, mul_comm] using hinv
          have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp7 (by norm_num : (0 : ℝ) ≤ 2))
            (le_of_lt hN_pos)
          have hsimp : (N : ℝ) * (2 * ((N : ℝ)⁻¹ * (1 / 16))) = 1 / 8 := by
            field_simp [ne_of_gt hN_pos]; ring
          linarith only [hmul, hsimp]
  -- Helper: probability of bad3 ≤ 1/8.
  have hbad3 : (bad3.card : ℝ) / (2 : ℝ) ^ N ≤ 1 / 8 := by
    have hsub : bad3 ⊆ (clauses.toFinset ×ˢ (Finset.univ : Finset (Fin n))).biUnion fun p =>
        Finset.univ.filter fun ω : Fin N → Bool =>
          4 * ξ * (G.rightDeg p.2 : ℝ) ≤
            |(((pmClauseNhbd G hn p.1 (pmToRight p.2)).filter fun u => ω u = true).card : ℝ) -
              ((pmClauseNhbd G hn p.1 (pmToRight p.2)).card : ℝ) / 2| := by
      intro ω hω
      obtain ⟨C, hC, h, hh⟩ := (Finset.mem_filter.mp hω).2
      refine Finset.mem_biUnion.mpr ⟨(C, h),
        Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hC, Finset.mem_univ _⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have heq : pmClauseNhbd G hn C (pmToRight h) ∩ Vof ω =
          (pmClauseNhbd G hn C (pmToRight h)).filter fun u => ω u = true := by ext u; simp [Vof]
      rw [← heq]; exact le_of_lt hh
    have hcard : (bad3.card : ℝ) ≤ ∑ p ∈ clauses.toFinset ×ˢ (Finset.univ : Finset (Fin n)),
        ((Finset.univ.filter fun ω : Fin N → Bool =>
          4 * ξ * (G.rightDeg p.2 : ℝ) ≤
            |(((pmClauseNhbd G hn p.1 (pmToRight p.2)).filter fun u => ω u = true).card : ℝ) -
              ((pmClauseNhbd G hn p.1 (pmToRight p.2)).card : ℝ) / 2|).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc (bad3.card : ℝ) / (2 : ℝ) ^ N
        ≤ ∑ p ∈ clauses.toFinset ×ˢ (Finset.univ : Finset (Fin n)),
            (((Finset.univ.filter fun ω : Fin N → Bool =>
              4 * ξ * (G.rightDeg p.2 : ℝ) ≤
                |(((pmClauseNhbd G hn p.1 (pmToRight p.2)).filter fun u => ω u = true).card : ℝ) -
                  ((pmClauseNhbd G hn p.1 (pmToRight p.2)).card : ℝ) / 2|).card : ℝ) / (2 : ℝ) ^ N) := by
          rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hcard (by positivity)
      _ ≤ ∑ _p ∈ clauses.toFinset ×ˢ (Finset.univ : Finset (Fin n)),
            (2 * Real.exp (-8 * Real.log (N : ℝ) - 8 * (w₀ : ℝ))) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have h1 := uniform_subset_chernoff_two_sided (pmClauseNhbd G hn p.1 (pmToRight p.2))
            (δ := 4 * ξ * (G.rightDeg p.2 : ℝ)) (by positivity)
          have hKD : ((pmClauseNhbd G hn p.1 (pmToRight p.2)).card : ℝ) ≤ (G.rightDeg p.2 : ℝ) := by
            rw [← pmNhbd_toRight_card G p.2]
            exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
          have h2 := pm_chernoff_deg_bound hξ0 (by linarith only [hξ64]) (Nat.cast_nonneg _)
            (Nat.cast_nonneg _) hKD
          have h3 : 8 * Real.log (N : ℝ) + 8 * (w₀ : ℝ) ≤ 8 * ξ ^ 2 * (G.rightDeg p.2 : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_left (hRdeg p.2) (show 0 ≤ 8 * ξ ^ 2 by positivity)
            have hsimp : 8 * ξ ^ 2 * ((Real.log (N : ℝ) + (w₀ : ℝ)) / ξ ^ 2) =
                8 * Real.log (N : ℝ) + 8 * (w₀ : ℝ) := by
              field_simp [ne_of_gt hξ0]
            linarith only [hmul, hsimp]
          exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h3]))
            (by norm_num))
      _ = ((clauses.toFinset.card * n : Nat) : ℝ) *
            (2 * Real.exp (-8 * Real.log (N : ℝ) - 8 * (w₀ : ℝ))) := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (Real.exp ((w₀ : ℝ) / 32) * (N : ℝ)) *
            (2 * Real.exp (-8 * Real.log (N : ℝ) - 8 * (w₀ : ℝ))) := by
          push_cast
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul ((Nat.cast_le.mpr (List.toFinset_card_le clauses)).trans hcl_len)
            (Nat.cast_le.mpr (Nat.le_add_left n m)) (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _))
      _ ≤ 1 / 8 := by
          have hexp_le : Real.exp ((w₀ : ℝ) / 32) * Real.exp (-8 * Real.log (N : ℝ) - 8 * (w₀ : ℝ)) ≤
              Real.exp (-Real.log (16 * (N : ℝ))) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            rw [Real.log_mul (by norm_num) (ne_of_gt hN_pos)]
            have h16 : Real.log (16 : ℝ) ≤ Real.log (N : ℝ) :=
              Real.log_le_log (by norm_num) (by linarith only [hmn_r])
            linarith only [h16, hlogN_pos, hw₀r_pos]
          rw [Real.exp_neg, Real.exp_log (by positivity)] at hexp_le
          have hcalc : (Real.exp ((w₀ : ℝ) / 32) * (N : ℝ)) *
              (2 * Real.exp (-8 * Real.log (N : ℝ) - 8 * (w₀ : ℝ))) =
              2 * (N : ℝ) * (Real.exp ((w₀ : ℝ) / 32) * Real.exp (-8 * Real.log (N : ℝ) - 8 * (w₀ : ℝ))) := by ring
          rw [hcalc]
          have hmul := mul_le_mul_of_nonneg_left hexp_le (show 0 ≤ 2 * (N : ℝ) by positivity)
          have hsimp : 2 * (N : ℝ) * (16 * (N : ℝ))⁻¹ = 1 / 8 := by
            field_simp [ne_of_gt hN_pos]; ring
          linarith only [hmul, hsimp]
  -- Helper: probability of bad4 ≤ 1/8 (via Claim 5.9 + union bound over `k = w₀ / 16` subsets `S`).
  let k := w₀ / 16
  have hk4 : 4 ≤ k := by dsimp only [k]; omega
  have hkr : k ≤ r := by dsimp only [k]; omega
  have hbad4 : (bad4.card : ℝ) / (2 : ℝ) ^ N ≤ 1 / 8 := by
    let Sfam : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard k
    have hsub : bad4 ⊆ (clauses.toFinset ×ˢ Sfam).biUnion fun p =>
        Finset.univ.filter fun ω : Fin N → Bool =>
          2 * ξ * (Δ : ℝ) * (k : ℝ) ≤
            |(((pmClauseNhbdLeft G hn p.1 p.2).filter fun u => ω u = true).card : ℝ) -
              ((pmClauseNhbdLeft G hn p.1 p.2).card : ℝ) / 2| := by
      intro ω hω
      obtain ⟨C, hC, herr⟩ := (Finset.mem_filter.mp hω).2
      obtain ⟨S, hSc, hdev⟩ :=
        pm_error_set_expansion_deviation (le_of_lt hξ0) hexp (by omega) hkr (Vof ω) C herr
      refine Finset.mem_biUnion.mpr ⟨(C, S),
        Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hC, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSc⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have heq : pmClauseNhbdLeft G hn C S ∩ Vof ω =
          (pmClauseNhbdLeft G hn C S).filter fun u => ω u = true := by ext u; simp [Vof]
      rw [← heq]; exact le_of_lt hdev
    have hcard : (bad4.card : ℝ) ≤ ∑ p ∈ clauses.toFinset ×ˢ Sfam,
        ((Finset.univ.filter fun ω : Fin N → Bool =>
          2 * ξ * (Δ : ℝ) * (k : ℝ) ≤
            |(((pmClauseNhbdLeft G hn p.1 p.2).filter fun u => ω u = true).card : ℝ) -
              ((pmClauseNhbdLeft G hn p.1 p.2).card : ℝ) / 2|).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hSfam_card : (Sfam.card : ℝ) ≤ (N : ℝ) ^ k := by
      have h1 : Sfam.card = Nat.choose m k := by
        simp [Sfam, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [h1]
      have h2 : Nat.choose m k ≤ m ^ k := by
        have := Nat.descFactorial_le_pow m k
        have h3 := Nat.descFactorial_eq_factorial_mul_choose m k
        have hpos : 0 < Nat.factorial k := Nat.factorial_pos k
        nlinarith
      exact_mod_cast (h2.trans (Nat.pow_le_pow_left (Nat.le_add_right m n) k))
    have hkr_pos : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    have h16k : (w₀ : ℝ) ≤ 16 * (k : ℝ) + 15 := by
      have : w₀ ≤ 16 * k + 15 := by dsimp only [k]; omega
      exact_mod_cast this
    calc (bad4.card : ℝ) / (2 : ℝ) ^ N
        ≤ ∑ p ∈ clauses.toFinset ×ˢ Sfam,
            (((Finset.univ.filter fun ω : Fin N → Bool =>
              2 * ξ * (Δ : ℝ) * (k : ℝ) ≤
                |(((pmClauseNhbdLeft G hn p.1 p.2).filter fun u => ω u = true).card : ℝ) -
                  ((pmClauseNhbdLeft G hn p.1 p.2).card : ℝ) / 2|).card : ℝ) / (2 : ℝ) ^ N) := by
          rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hcard (by positivity)
      _ ≤ ∑ _p ∈ clauses.toFinset ×ˢ Sfam, (2 * Real.exp (-2 * Real.log (N : ℝ) * (k : ℝ))) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hSc : p.2.card = k := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).2
          have h1 := uniform_subset_chernoff_two_sided (pmClauseNhbdLeft G hn p.1 p.2)
            (δ := 2 * ξ * (Δ : ℝ) * (k : ℝ)) (by positivity)
          have hU_le : ((pmClauseNhbdLeft G hn p.1 p.2).card : ℝ) ≤ (Δ : ℝ) * (k : ℝ) := by
            have hnat : (pmClauseNhbdLeft G hn p.1 p.2).card ≤ Δ * k := by
              calc (pmClauseNhbdLeft G hn p.1 p.2).card
                  ≤ ∑ q ∈ p.2, (pmClauseNhbd G hn p.1 (pmToLeft q)).card := Finset.card_biUnion_le
                _ ≤ ∑ q ∈ p.2, (pmNhbd G (pmToLeft q)).card :=
                    Finset.sum_le_sum fun q _ => Finset.card_le_card (Finset.filter_subset _ _)
                _ ≤ ∑ _q ∈ p.2, Δ := Finset.sum_le_sum fun q _ => by rw [pmNhbd_toLeft_card]; exact hexp.1 q
                _ = k * Δ := by rw [Finset.sum_const, smul_eq_mul, hSc]
                _ = Δ * k := Nat.mul_comm _ _
            exact_mod_cast hnat
          have hΔpos : (0 : ℝ) < (Δ : ℝ) := lt_of_lt_of_le (by positivity) hΔ_lb
          have hΔk_pos : 0 < (Δ : ℝ) * (k : ℝ) := by positivity
          have hξΔk_pos : 0 < ξ * ((Δ : ℝ) * (k : ℝ)) := by positivity
          have hden_pos : 0 < ((pmClauseNhbdLeft G hn p.1 p.2).card : ℝ) + 2 * ξ * (Δ : ℝ) * (k : ℝ) := by
            have : (0 : ℝ) ≤ ((pmClauseNhbdLeft G hn p.1 p.2).card : ℝ) := Nat.cast_nonneg _
            linarith only [this, hξΔk_pos]
          have hden_le : ((pmClauseNhbdLeft G hn p.1 p.2).card : ℝ) + 2 * ξ * (Δ : ℝ) * (k : ℝ) ≤
              2 * ((Δ : ℝ) * (k : ℝ)) := by
            nlinarith only [hU_le, hξ64, hΔk_pos]
          have hfrac : 2 * ξ ^ 2 * (Δ : ℝ) * (k : ℝ) ≤
              (2 * ξ * (Δ : ℝ) * (k : ℝ)) ^ 2 /
                (((pmClauseNhbdLeft G hn p.1 p.2).card : ℝ) + 2 * ξ * (Δ : ℝ) * (k : ℝ)) := by
            rw [le_div_iff₀ hden_pos]
            have hmul := mul_le_mul_of_nonneg_left hden_le (show 0 ≤ 2 * ξ ^ 2 * ((Δ : ℝ) * (k : ℝ)) by positivity)
            have hrw : 2 * ξ ^ 2 * ((Δ : ℝ) * (k : ℝ)) * (2 * ((Δ : ℝ) * (k : ℝ))) =
                (2 * ξ * (Δ : ℝ) * (k : ℝ)) ^ 2 := by ring
            have hrw2 : 2 * ξ ^ 2 * (Δ : ℝ) * (k : ℝ) *
                (((pmClauseNhbdLeft G hn p.1 p.2).card : ℝ) + 2 * ξ * (Δ : ℝ) * (k : ℝ)) =
                2 * ξ ^ 2 * ((Δ : ℝ) * (k : ℝ)) *
                (((pmClauseNhbdLeft G hn p.1 p.2).card : ℝ) + 2 * ξ * (Δ : ℝ) * (k : ℝ)) := by ring
            linarith only [hmul, hrw, hrw2]
          have hΔξ : 2 * Real.log (N : ℝ) * (k : ℝ) ≤ 2 * ξ ^ 2 * (Δ : ℝ) * (k : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_left hΔ_lb (show 0 ≤ 2 * ξ ^ 2 * (k : ℝ) by positivity)
            have hsimp : 2 * ξ ^ 2 * (k : ℝ) * (Real.log (N : ℝ) / ξ ^ 2) =
                2 * Real.log (N : ℝ) * (k : ℝ) := by field_simp [ne_of_gt hξ0]
            linarith only [hmul, hsimp]
          refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
          have hneg : -(2 * ξ * (Δ : ℝ) * (k : ℝ)) ^ 2 /
              (((pmClauseNhbdLeft G hn p.1 p.2).card : ℝ) + 2 * ξ * (Δ : ℝ) * (k : ℝ)) =
              -((2 * ξ * (Δ : ℝ) * (k : ℝ)) ^ 2 /
                (((pmClauseNhbdLeft G hn p.1 p.2).card : ℝ) + 2 * ξ * (Δ : ℝ) * (k : ℝ))) := by ring
          linarith only [hfrac, hΔξ, hneg]
      _ = ((clauses.toFinset.card * Sfam.card : Nat) : ℝ) *
            (2 * Real.exp (-2 * Real.log (N : ℝ) * (k : ℝ))) := by
          rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]
      _ ≤ (Real.exp ((w₀ : ℝ) / 32) * (N : ℝ) ^ k) *
            (2 * Real.exp (-2 * Real.log (N : ℝ) * (k : ℝ))) := by
          push_cast
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul ((Nat.cast_le.mpr (List.toFinset_card_le clauses)).trans hcl_len)
            hSfam_card (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _))
      _ ≤ 1 / 8 := by
          have hNk : (N : ℝ) ^ k = Real.exp (Real.log (N : ℝ) * (k : ℝ)) := by
            rw [mul_comm, Real.exp_nat_mul, Real.exp_log hN_pos]
          rw [hNk]
          have hcomb : (Real.exp ((w₀ : ℝ) / 32) * Real.exp (Real.log (N : ℝ) * (k : ℝ))) *
              (2 * Real.exp (-2 * Real.log (N : ℝ) * (k : ℝ))) =
              2 * Real.exp ((w₀ : ℝ) / 32 - Real.log (N : ℝ) * (k : ℝ)) := by
            have h1 : Real.exp ((w₀ : ℝ) / 32) * Real.exp (Real.log (N : ℝ) * (k : ℝ)) *
                Real.exp (-2 * Real.log (N : ℝ) * (k : ℝ)) =
                Real.exp ((w₀ : ℝ) / 32 - Real.log (N : ℝ) * (k : ℝ)) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            linarith only [h1]
          rw [hcomb]
          have hexp_le : Real.exp ((w₀ : ℝ) / 32 - Real.log (N : ℝ) * (k : ℝ)) ≤ Real.exp (-3) := by
            apply Real.exp_le_exp.mpr
            nlinarith only [hlogN_gt3, hkr_pos, h16k]
          have he3 : (16 : ℝ) ≤ Real.exp 3 := by
            have h1' : (8 / 3 : ℝ) ≤ Real.exp 1 := by
              have h4 := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 4
              norm_num [Finset.sum_range_succ, Nat.factorial] at h4
              linarith only [h4]
            have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
            rw [h3]
            exact (by norm_num : (16 : ℝ) ≤ (8 / 3 : ℝ) ^ 3).trans
              (pow_le_pow_left₀ (by norm_num) h1' 3)
          have hinv3 : Real.exp (-3) ≤ 1 / 16 := by
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 3) (by norm_num)]
            simpa using he3
          linarith only [hexp_le, hinv3]
  -- Union bound: `|(bad1 ∪ bad2 ∪ bad3 ∪ bad4)| < 2^N`, so a good `ω` exists.
  have hbad_lt : ((bad1 ∪ bad2 ∪ bad3 ∪ bad4).card : ℝ) < (2 : ℝ) ^ N := by
    have hunion : (bad1 ∪ bad2 ∪ bad3 ∪ bad4).card ≤ bad1.card + bad2.card + bad3.card + bad4.card := by
      calc _ ≤ (bad1 ∪ bad2 ∪ bad3).card + bad4.card := Finset.card_union_le _ _
        _ ≤ (bad1 ∪ bad2).card + bad3.card + bad4.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ bad1.card + bad2.card + bad3.card + bad4.card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    have hunion_r : ((bad1 ∪ bad2 ∪ bad3 ∪ bad4).card : ℝ) / (2 : ℝ) ^ N ≤ 5 / 8 := by
      calc ((bad1 ∪ bad2 ∪ bad3 ∪ bad4).card : ℝ) / (2 : ℝ) ^ N
          ≤ ((bad1.card : ℝ) + (bad2.card : ℝ) + (bad3.card : ℝ) + (bad4.card : ℝ)) / (2 : ℝ) ^ N := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact_mod_cast hunion
        _ = (bad1.card : ℝ) / (2 : ℝ) ^ N + (bad2.card : ℝ) / (2 : ℝ) ^ N +
            (bad3.card : ℝ) / (2 : ℝ) ^ N + (bad4.card : ℝ) / (2 : ℝ) ^ N := by ring
        _ ≤ 1 / 4 + 1 / 8 + 1 / 8 + 1 / 8 := by linarith only [hbad1, hbad2, hbad3, hbad4]
        _ = 5 / 8 := by norm_num
    have h2p : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have h1 := (div_le_iff₀ h2p).mp hunion_r
    linarith only [h1, h2p]
  have hlt_nat : (bad1 ∪ bad2 ∪ bad3 ∪ bad4).card < (Finset.univ : Finset (Fin N → Bool)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact_mod_cast hbad_lt
  obtain ⟨ω, _, hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_nat
  simp only [Finset.mem_union, not_or] at hgood
  rcases hgood with ⟨⟨⟨hg1, hg2⟩, hg3⟩, hg4⟩
  refine ⟨Vof ω, ?_, ?_, ?_, ?_⟩
  · intro W hW
    by_contra hle; push Not at hle
    exact hg1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, W, hW, hle⟩)
  · intro v
    by_contra hlt; push Not at hlt
    exact hg2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hlt⟩)
  · intro C hC h
    by_contra hlt; push Not at hlt
    exact hg3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, C, hC, h, hlt⟩)
  · intro C hC
    by_contra hge; push Not at hge
    exact hg4 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, C, hC, hge⟩)


/-- Local tensor factor dimension `dim Λ_v = ⌊((|N_G(v)| - d v) / 2) + 16 ξ |N_G(v)|⌋₊` for
pigeon-side vertices `v ∈ V_P` (Section 5.3). -/
noncomputable def pmDim {m n : Nat} (G : BipartiteGraph m n) (d : Fin (m + n) → Nat) (ξ : ℝ)
    (v : Fin (m + n)) : Nat :=
  Nat.floor ((((pmNhbd G v).card - d v : Nat) : ℝ) / 2 + 16 * ((pmNhbd G v).card : ℝ) * ξ)

/-- Full ambient dimension vector over `Fin (m + n)`: `1` on hole-side vertices `V_H` and
`pmDim G d ξ v` on pigeon-side vertices `V_P = V \ V_H`. -/
noncomputable def pmDims {m n : Nat} (G : BipartiteGraph m n) (V_H : Finset (Fin (m + n)))
    (d : Fin (m + n) → Nat) (ξ : ℝ) (v : Fin (m + n)) : Nat :=
  if v ∈ V_H then 1 else pmDim G d ξ v

/-- No-pigeon-pigeon-edge predicate (`φ ∈ M`): every edge of `φ` has at least one endpoint in
`V_H` (Section 5.3). -/
def NoPigeonPigeonEdge {m n : Nat} {G : BipartiteGraph m n} (V_H : Finset (Fin (m + n)))
    (φ : PartialMatching G) : Prop :=
  ∀ p ∈ φ.dom, pmToLeft p ∈ V_H ∨ pmToRight (φ.toFun p) ∈ V_H

/-- Coordinate generator set of `λ(φ)` at vertex `v : Fin (m + n)` (Equation 5.23). -/
noncomputable def pmMatchingCoordSet {m n : Nat} {G : BipartiteGraph m n}
    (dims : Fin (m + n) → Nat) (V_H : Finset (Fin (m + n))) (φ : PartialMatching G)
    (v : Fin (m + n)) : Set (Fin (dims v) → ℚ) := by
  classical
  exact if v ∈ V_H then Set.univ
    else if hv : v.val < m then
      if ⟨v.val, hv⟩ ∈ φ.dom then
        {vandermondeVec (dims v) ((φ.toFun ⟨v.val, hv⟩).val : ℚ)}
      else Set.univ
    else
      let h : Fin n := ⟨v.val - m, by have := v.isLt; omega⟩
      if hex : ∃ p ∈ φ.dom, φ.toFun p = h then
        {vandermondeVec (dims v) ((Classical.choose hex).val : ℚ)}
      else Set.univ

/-- Tensor subspace `λ(φ) ⊆ TensorSpace dims` associated with a partial matching `φ` (Eq. 5.23). -/
noncomputable def pmMatchingSubspace {m n : Nat} {G : BipartiteGraph m n}
    (dims : Fin (m + n) → Nat) (V_H : Finset (Fin (m + n))) (φ : PartialMatching G) :
    Submodule ℚ (TensorSpace dims) :=
  boxSpan (pmMatchingCoordSet dims V_H φ)

/-- Monotonicity of `pmMatchingSubspace` under sub-matchings (`ψ ⊆ φ → λ(φ) ≤ λ(ψ)`). -/
theorem pmMatchingSubspace_le_of_sub {m n : Nat} {G : BipartiteGraph m n}
    (dims : Fin (m + n) → Nat) (V_H : Finset (Fin (m + n)))
    {ψ φ : PartialMatching G} (hdom : ψ.dom ⊆ φ.dom)
    (hagree : ∀ p ∈ ψ.dom, φ.toFun p = ψ.toFun p) :
    pmMatchingSubspace dims V_H φ ≤ pmMatchingSubspace dims V_H ψ := by
  classical
  refine Submodule.span_le.mpr ?_
  rintro x ⟨v, hv, rfl⟩
  refine Submodule.subset_span ⟨v, fun u => ?_, rfl⟩
  have hvu := hv u
  unfold pmMatchingCoordSet at hvu ⊢
  dsimp only at hvu ⊢
  by_cases huH : u ∈ V_H
  · simp only [huH, ↓reduceIte]; trivial
  · simp only [huH, ↓reduceIte] at hvu ⊢
    by_cases hum : u.val < m
    · simp only [hum, ↓reduceDIte] at hvu ⊢
      by_cases hdom' : (⟨u.val, hum⟩ : Fin m) ∈ ψ.dom
      · have hdomφ : (⟨u.val, hum⟩ : Fin m) ∈ φ.dom := hdom hdom'
        simp only [hdom', hdomφ, ↓reduceIte] at hvu ⊢
        rwa [hagree _ hdom'] at hvu
      · simp only [hdom', ↓reduceIte]; trivial
    · simp only [hum, ↓reduceDIte] at hvu ⊢
      split_ifs at hvu ⊢ with hexψ hexφ hexφ
      · have hch : Classical.choose hexφ = Classical.choose hexψ := by
          have h1 := Classical.choose_spec hexφ
          have h2 := Classical.choose_spec hexψ
          exact φ.injOn _ h1.1 _ (hdom h2.1) (h1.2.trans ((hagree _ h2.1).trans h2.2).symm)
        rwa [hch] at hvu
      · exfalso
        obtain ⟨p, hp, hph⟩ := hexψ
        exact hexφ ⟨p, hdom hp, (hagree p hp).trans hph⟩
      · trivial
      · trivial

/-- Zero space `Z(C; S, R)` of partial matchings `φ ∈ M` covering `S ⊆ V_L` and `R ⊆ V_R`
without satisfying `C` (Equation 5.24). -/
def PMZeroSpace {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n)
    (V_H : Finset (Fin (m + n))) (C : Clause (m * n))
    (S : Finset (Fin m)) (R : Finset (Fin n)) : Set (PartialMatching G) :=
  {φ | NoPigeonPigeonEdge V_H φ ∧ S ⊆ φ.dom ∧ R ⊆ φ.dom.image φ.toFun ∧
    pmMatchingSatClause hn φ C = false}

/-- Clause tensor subspace `λ(C; S, R) = span {λ(φ) | φ ∈ Z(C; S, R)}` (Equation 5.25). -/
noncomputable def pmClauseSubspace {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n)
    (dims : Fin (m + n) → Nat) (V_H : Finset (Fin (m + n))) (C : Clause (m * n))
    (S : Finset (Fin m)) (R : Finset (Fin n)) : Submodule ℚ (TensorSpace dims) :=
  ⨆ φ ∈ PMZeroSpace G hn V_H C S R, pmMatchingSubspace dims V_H φ

/-- The empty clause `[]` with empty relevant sets spans the entire space `⊤`. -/
theorem pmClauseSubspace_nil {m n : Nat} (G : BipartiteGraph m n) (hn : 0 < n)
    (dims : Fin (m + n) → Nat) (V_H : Finset (Fin (m + n))) :
    pmClauseSubspace G hn dims V_H [] ∅ ∅ = ⊤ := by
  classical
  let φ0 : PartialMatching G :=
    { dom := ∅, toFun := fun _ => ⟨0, hn⟩,
      mem_graph := (fun _ h => nomatch h), injOn := (fun _ h => nomatch h) }
  have hmem : φ0 ∈ PMZeroSpace G hn V_H [] ∅ ∅ :=
    ⟨(fun _ h => nomatch h), Finset.empty_subset _, Finset.empty_subset _, rfl⟩
  rw [eq_top_iff]
  have htop : (⊤ : Submodule ℚ (TensorSpace dims)) ≤ pmMatchingSubspace dims V_H φ0 := by
    rw [← boxSpan_univ_eq_top (dims := dims)]
    refine Submodule.span_mono ?_
    rintro x ⟨v, _, rfl⟩
    refine ⟨v, fun u => ?_, rfl⟩
    unfold pmMatchingCoordSet
    dsimp only
    split_ifs with h1 h2 h3 h4
    · trivial
    · exact False.elim (by simp [φ0] at h3)
    · trivial
    · rcases h4 with ⟨p, hp, _⟩; exact False.elim (by simp [φ0] at hp)
    · trivial
  exact htop.trans (le_biSup (fun φ => pmMatchingSubspace dims V_H φ) hmem)


/-- **Lemma 5.11 (`pm_wd_axiom_finrank_le`):** Any `(w₀, d)`-axiom `A` with witness set
`W ⊆ pmSuperHeavy G hn d A` satisfying Properties 1–4 of Lemma 5.8 spans at most a
`(1 - 6 ξ) ^ (w₀ / 8)` fraction of `TensorSpace (pmDims G V_H d ξ)`. -/
theorem pm_wd_axiom_finrank_le {m n r Δ w₀ : Nat} {G : BipartiteGraph m n} {hn : 0 < n}
    {ξ : ℝ} {d : Fin (m + n) → Nat} {V_H : Finset (Fin (m + n))}
    (hexp : IsBipartiteBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ)))
    (hξ0 : 0 < ξ) (hξ64 : ξ ≤ 1 / 64) (_hw₀64 : 64 ≤ w₀) (h1r : 1 ≤ r)
    (hd_le : ∀ v, d v ≤ (pmNhbd G v).card)
    (hdeg_ξ : ∀ v, 1 ≤ ((pmNhbd G v).card : ℝ) * ξ)
    (hprop2 : ∀ v : Fin (m + n),
      |((pmNhbd G v ∩ V_H).card : ℝ) - ((pmNhbd G v).card : ℝ) / 2| ≤
        4 * ξ * ((pmNhbd G v).card : ℝ))
    {A : Clause (m * n)} {W : Finset (Fin (m + n))}
    (hW_sub : W ⊆ pmSuperHeavy G hn d A)
    (hprop1 : (w₀ : ℝ) / 4 < ((W \ V_H).card : ℝ))
    (hprop3 : ∀ h : Fin n,
      |((pmClauseNhbd G hn A (pmToRight h) ∩ V_H).card : ℝ) -
        ((pmClauseDeg G hn A (pmToRight h) : ℝ) / 2)| ≤ 4 * ξ * (G.rightDeg h : ℝ))
    (hprop4 : (pmErrorSet G hn Δ ξ V_H A).card < 2 * (w₀ / 16)) :
    let S_W := Finset.univ.filter fun p : Fin m => pmToLeft p ∈ W
    let R_W := Finset.univ.filter fun h : Fin n => pmToRight h ∈ W
    (Module.finrank ℚ (pmClauseSubspace G hn (pmDims G V_H d ξ) V_H A S_W R_W) : ℝ) ≤
      (1 - 6 * ξ) ^ (w₀ / 8) * (Module.finrank ℚ (TensorSpace (pmDims G V_H d ξ)) : ℝ) := by
  classical
  intro S_W R_W
  let dims := pmDims G V_H d ξ
  let Wgood : Finset (Fin (m + n)) := (W \ V_H) \ (pmErrorSet G hn Δ ξ V_H A).image (pmToLeft (n := n))
  have hWgood_card : w₀ / 8 ≤ Wgood.card := by
    have h1 : (W \ V_H).card ≤ Wgood.card + ((pmErrorSet G hn Δ ξ V_H A).image (pmToLeft (n := n))).card := by
      have hs : W \ V_H ⊆ Wgood ∪ (pmErrorSet G hn Δ ξ V_H A).image (pmToLeft (n := n)) := fun v hv => by
        by_cases he : v ∈ (pmErrorSet G hn Δ ξ V_H A).image (pmToLeft (n := n))
        · exact Finset.mem_union_right _ he
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, he⟩)
      exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    have h2 : ((pmErrorSet G hn Δ ξ V_H A).image (pmToLeft (n := n))).card ≤
        (pmErrorSet G hn Δ ξ V_H A).card := Finset.card_image_le
    have h3 : w₀ / 4 < (W \ V_H).card := by
      by_contra hle; push Not at hle
      have hle_r : ((W \ V_H).card : ℝ) ≤ (w₀ / 4 : Nat) := Nat.cast_le.mpr hle
      have hdiv : ((w₀ / 4 : Nat) : ℝ) ≤ (w₀ : ℝ) / 4 := by
        have := Nat.div_mul_le_self w₀ 4
        have hr : ((w₀ / 4 : Nat) : ℝ) * 4 ≤ (w₀ : ℝ) := by exact_mod_cast this
        linarith only [hr]
      linarith only [hprop1, hle_r, hdiv]
    omega
  -- Coordinate factor sets `S_coord v`: valid `V_H` neighbors for `v ∈ Wgood`, standard basis else.
  let S_coord : ∀ v : Fin (m + n), Finset (Fin (dims v) → ℚ) := fun v =>
    if v ∈ Wgood then
      ((pmNhbd G v \ pmClauseNhbd G hn A v) ∩ V_H).image fun u =>
        vandermondeVec (dims v) (if v.val < m then ((u.val - m : Nat) : ℚ) else (u.val : ℚ))
    else
      Finset.univ.image fun t : Fin (dims v) => (Pi.single t (1 : ℚ) : Fin (dims v) → ℚ)
  have hS_span : ∀ v : Fin (m + n), v ∉ Wgood →
      Submodule.span ℚ (S_coord v : Set (Fin (dims v) → ℚ)) = ⊤ := by
    intro v hv
    rw [eq_top_iff]; intro w _
    have hw : w = ∑ t : Fin (dims v), w t • (Pi.single t (1 : ℚ) : Fin (dims v) → ℚ) := by
      ext t'; rw [Finset.sum_apply]; simp [Pi.single_apply]
    rw [hw]
    refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ (w t) (Submodule.subset_span ?_)
    simp only [S_coord, hv, ↓reduceIte, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨t, rfl⟩
  have hle_box : pmClauseSubspace G hn dims V_H A S_W R_W ≤
      boxSpan (fun v => (S_coord v : Set (Fin (dims v) → ℚ))) := by
    refine iSup₂_le fun φ hφ => Submodule.span_le.mpr ?_
    rintro x ⟨vec, hvec, rfl⟩
    have hvin : ∀ v : Fin (m + n), vec v ∈ Submodule.span ℚ (S_coord v : Set (Fin (dims v) → ℚ)) := by
      intro v
      by_cases hv : v ∈ Wgood
      · apply Submodule.subset_span
        have hvW : v ∈ W := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).1
        have hvP : v ∉ V_H := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2
        have hvv := hvec v
        unfold pmMatchingCoordSet at hvv
        dsimp only at hvv
        simp only [hvP, ↓reduceIte] at hvv
        simp only [S_coord, hv, ↓reduceIte, Finset.mem_coe, Finset.mem_image, Finset.mem_inter,
          Finset.mem_sdiff]
        by_cases hvm : v.val < m
        · let p : Fin m := ⟨v.val, hvm⟩
          have hveq : v = pmToLeft p := Fin.ext rfl
          have hpS : p ∈ S_W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hveq ▸ hvW⟩
          have hpdom : p ∈ φ.dom := hφ.2.1 hpS
          simp only [hvm, ↓reduceDIte] at hvv
          have hpdom' : (⟨v.val, hvm⟩ : Fin m) ∈ φ.dom := hpdom
          simp only [hpdom', ↓reduceIte, Set.mem_singleton_iff] at hvv
          rw [hvv]
          refine ⟨pmToRight (φ.toFun p), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · rw [hveq, pmNhbd_toLeft]; exact Finset.mem_image_of_mem _ (φ.mem_graph p hpdom)
          · intro hmem
            have hsat := (Finset.mem_filter.mp hmem).2
            rw [hveq] at hsat
            unfold pmSingleVertSatClause at hsat
            have hlt_l : (pmToLeft (n := n) p).val < m := p.isLt
            have hge_r : m ≤ (pmToRight (m := m) (φ.toFun p)).val :=
              Nat.le_add_right m _
            simp only [hlt_l, hge_r, ↓reduceDIte] at hsat
            have h1 : (⟨(pmToLeft (n := n) p).val, hlt_l⟩ : Fin m) = p :=
              Fin.ext rfl
            have h2 : (⟨(pmToRight (m := m) (φ.toFun p)).val - m,
                by have := (pmToRight (m := m) (φ.toFun p)).isLt; omega⟩ : Fin n) =
                φ.toFun p := Fin.ext (Nat.add_sub_cancel_left m _)
            rw [h1, h2] at hsat
            obtain ⟨l, hl, hlsat⟩ := List.any_eq_true.mp hsat
            have hsat_φ := pmMatchingSatLit_of_edge hpdom rfl hlsat
            have hnot := (List.any_eq_false.mp hφ.2.2.2) l hl
            exact hnot hsat_φ
          · rcases hφ.1 p hpdom with hL | hR
            · exfalso; exact hvP (hveq.symm ▸ hL)
            · exact hR
          · simp only [hvm, ↓reduceIte, pmToRight, Fin.val_natAdd,
              Nat.add_sub_cancel_left]
            rfl
        · have hvlt : v.val < m + n := v.isLt
          let h : Fin n := ⟨v.val - m, by omega⟩
          have hveq : v = pmToRight h :=
            Fin.ext (by simp [pmToRight, h]; omega)
          have hhR : h ∈ R_W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hveq]⟩
          have hex : ∃ p ∈ φ.dom, φ.toFun p = h := Finset.mem_image.mp (hφ.2.2.1 hhR)
          simp only [hvm, ↓reduceDIte] at hvv
          have hex' : ∃ p ∈ φ.dom, φ.toFun p = ⟨v.val - m, by omega⟩ := hex
          simp only [hex', ↓reduceDIte, Set.mem_singleton_iff] at hvv
          rw [hvv]
          set p := Classical.choose hex'
          have hp_spec : p ∈ φ.dom ∧ φ.toFun p = h := Classical.choose_spec hex'
          refine ⟨pmToLeft p, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · rw [hveq, pmNhbd_toRight]
            exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hp_spec.2 ▸ φ.mem_graph p hp_spec.1⟩)
          · intro hmem
            have hsat := (Finset.mem_filter.mp hmem).2
            rw [hveq] at hsat
            unfold pmSingleVertSatClause at hsat
            have hnotlt : ¬ ((pmToRight (m := m) h).val < m) := by
              simp [pmToRight]
            have hlt_l : (pmToLeft (n := n) p).val < m := p.isLt
            simp only [hnotlt, hlt_l, ↓reduceDIte] at hsat
            have h1 : (⟨(pmToLeft (n := n) p).val, hlt_l⟩ : Fin m) = p :=
              Fin.ext rfl
            have h2 : (⟨(pmToRight (m := m) h).val - m,
                by have := (pmToRight (m := m) h).isLt; omega⟩ : Fin n) = h :=
              Fin.ext (Nat.add_sub_cancel_left m _)
            rw [h1, h2] at hsat
            obtain ⟨l, hl, hlsat⟩ := List.any_eq_true.mp hsat
            have hsat_φ := pmMatchingSatLit_of_edge hp_spec.1 hp_spec.2 hlsat
            exact (List.any_eq_false.mp hφ.2.2.2) l hl hsat_φ
          · rcases hφ.1 p hp_spec.1 with hL | hR
            · exact hL
            · exfalso; rw [hp_spec.2, ← hveq] at hR; exact hvP hR
          · simp only [hvm, ↓reduceIte, pmToLeft, Fin.val_castAdd]
      · rw [hS_span v hv]; trivial
    have hind : ∀ k : Nat, k ≤ m + n →
        ∀ u : ∀ v : Fin (m + n), Fin (dims v) → ℚ,
          (∀ v : Fin (m + n), k ≤ v.val → u v ∈ S_coord v) →
          (∀ v : Fin (m + n), u v ∈ Submodule.span ℚ (S_coord v : Set (Fin (dims v) → ℚ))) →
          pureTensor u ∈ boxSpan (fun v => (S_coord v : Set (Fin (dims v) → ℚ))) := by
      intro k
      induction k with
      | zero => intro _ u hu _; exact Submodule.subset_span ⟨u, fun v => hu v (Nat.zero_le _), rfl⟩
      | succ k ih =>
          intro hkm u hu huspan
          let v₀ : Fin (m + n) := ⟨k, by omega⟩
          have hu_eq : setCoord u v₀ (u v₀) = u := by
            funext v; by_cases h : v = v₀
            · rw [h]; exact setCoord_self u v₀ (u v₀)
            · exact setCoord_ne u h (u v₀)
          rw [← hu_eq]
          refine pureTensor_mem_of_coord_span u v₀ (huspan v₀) fun w hw => ?_
          refine ih (by omega) (setCoord u v₀ w) (fun v hv => ?_) (fun v => ?_)
          · by_cases h : v = v₀
            · subst h; rw [setCoord_self]; exact hw
            · rw [setCoord_ne u h]; exact hu v (by have : v.val ≠ k := fun heq => h (Fin.ext heq); omega)
          · by_cases h : v = v₀
            · subst h; rw [setCoord_self]; exact Submodule.subset_span hw
            · rw [setCoord_ne u h]; exact huspan v
    exact hind (m + n) le_rfl vec (fun v hv => False.elim (by have := v.isLt; omega)) hvin
  have hfin_r : (Module.finrank ℚ (pmClauseSubspace G hn dims V_H A S_W R_W) : ℝ) ≤
      ∏ v : Fin (m + n), ((S_coord v).card : ℝ) := by
    exact_mod_cast finrank_le_prod_of_le_boxSpan S_coord hle_box
  have htot_r : (Module.finrank ℚ (TensorSpace dims) : ℝ) = ∏ v : Fin (m + n), (dims v : ℝ) := by
    rw [tensorSpace_finrank]; push_cast; rfl
  have hcoord_le : ∀ v : Fin (m + n),
      ((S_coord v).card : ℝ) ≤ (if v ∈ Wgood then 1 - 6 * ξ else 1) * (dims v : ℝ) := by
    intro v
    by_cases hv : v ∈ Wgood
    · simp only [S_coord, hv, ↓reduceIte]
      have hvW : v ∈ W := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).1
      have hvP : v ∉ V_H := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2
      have hv_not_err : v ∉ (pmErrorSet G hn Δ ξ V_H A).image pmToLeft := (Finset.mem_sdiff.mp hv).2
      have hsh : d v ≤ pmClauseDeg G hn A v := (Finset.mem_filter.mp (hW_sub hvW)).2
      set D := (pmNhbd G v).card
      have hdim_eq : dims v = pmDim G d ξ v := by simp [dims, pmDims, hvP]
      rw [hdim_eq]
      have hcard_le :
          ((((pmNhbd G v \ pmClauseNhbd G hn A v) ∩ V_H).image fun u =>
            vandermondeVec (pmDim G d ξ v)
              (if v.val < m then ((u.val - m : Nat) : ℚ) else (u.val : ℚ))).card : ℝ) ≤
          ((pmNhbd G v ∩ V_H).card : ℝ) - ((pmClauseNhbd G hn A v ∩ V_H).card : ℝ) := by
        have hsub : pmClauseNhbd G hn A v ∩ V_H ⊆ pmNhbd G v ∩ V_H :=
          Finset.inter_subset_inter_right (Finset.filter_subset _ _)
        have hsd : (pmNhbd G v \ pmClauseNhbd G hn A v) ∩ V_H =
            (pmNhbd G v ∩ V_H) \ (pmClauseNhbd G hn A v ∩ V_H) := by
          ext u; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hnat : ((pmNhbd G v \ pmClauseNhbd G hn A v) ∩ V_H).card +
            (pmClauseNhbd G hn A v ∩ V_H).card = (pmNhbd G v ∩ V_H).card := by
          rw [hsd]; exact Finset.card_sdiff_add_card_eq_card hsub
        have him : (((pmNhbd G v \ pmClauseNhbd G hn A v) ∩ V_H).image fun u =>
            vandermondeVec (pmDim G d ξ v)
              (if v.val < m then ((u.val - m : Nat) : ℚ) else (u.val : ℚ))).card ≤
            ((pmNhbd G v \ pmClauseNhbd G hn A v) ∩ V_H).card := Finset.card_image_le
        have hr : ((((pmNhbd G v \ pmClauseNhbd G hn A v) ∩ V_H).image fun u =>
            vandermondeVec (pmDim G d ξ v)
              (if v.val < m then ((u.val - m : Nat) : ℚ) else (u.val : ℚ))).card : ℝ) +
            ((pmClauseNhbd G hn A v ∩ V_H).card : ℝ) ≤ ((pmNhbd G v ∩ V_H).card : ℝ) := by
          exact_mod_cast (Nat.add_le_add_right him (pmClauseNhbd G hn A v ∩ V_H).card).trans (le_of_eq hnat)
        linarith only [hr]
      have hp2 := (abs_le.mp (hprop2 v)).2
      have hcl_lb : (pmClauseDeg G hn A v : ℝ) / 2 - 5 * ξ * (D : ℝ) ≤
          ((pmClauseNhbd G hn A v ∩ V_H).card : ℝ) := by
        by_cases hvm : v.val < m
        · let p : Fin m := ⟨v.val, hvm⟩
          have hveq : v = pmToLeft p := Fin.ext rfl
          have hp_ne : p ∉ pmErrorSet G hn Δ ξ V_H A := fun hp =>
            hv_not_err (Finset.mem_image.mpr ⟨p, hp, hveq.symm⟩)
          simp only [pmErrorSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp_ne
          have h1 := (abs_le.mp hp_ne).1
          rw [← hveq] at h1
          have hD_lb : (1 - 2 * ξ) * (Δ : ℝ) ≤ (D : ℝ) := by
            have hbd1 := hexp.2 {p} (by rw [Finset.card_singleton]; omega)
            rw [Finset.card_singleton, Nat.cast_one, mul_one] at hbd1
            have hsub1 : G.boundary {p} ⊆ G p := fun h hh => by
              obtain ⟨q, hq⟩ := Finset.card_pos.mp (by rw [mem_boundary_iff.mp hh]; omega)
              have hq' := Finset.mem_filter.mp hq
              rw [Finset.mem_singleton.mp hq'.1] at hq'; exact hq'.2
            have hDeq : D = (G p).card := by rw [← pmNhbd_toLeft_card G p, ← hveq]
            rw [hDeq]; exact hbd1.trans (Nat.cast_le.mpr (Finset.card_le_card hsub1))
          have hΔ_le : 4 * ξ * (Δ : ℝ) ≤ 5 * ξ * (D : ℝ) := by
            have hΔnn : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg _
            have hmul := mul_le_mul_of_nonneg_left hD_lb (show 0 ≤ 5 * ξ by positivity)
            have h45 : 4 * ξ ≤ 5 * ξ * (1 - 2 * ξ) := by nlinarith only [hξ0, hξ64]
            have hmul2 := mul_le_mul_of_nonneg_right h45 hΔnn
            have hrw : 5 * ξ * ((1 - 2 * ξ) * (Δ : ℝ)) = 5 * ξ * (1 - 2 * ξ) * (Δ : ℝ) := by ring
            linarith only [hmul, hmul2, hrw]
          linarith only [h1, hΔ_le]
        · have hvlt : v.val < m + n := v.isLt
          let h : Fin n := ⟨v.val - m, by omega⟩
          have hveq : v = pmToRight h := Fin.ext (by simp [pmToRight, h]; omega)
          have h1 := (abs_le.mp (hprop3 h)).1
          have hDeq : D = G.rightDeg h := by rw [← pmNhbd_toRight_card G h, ← hveq]
          rw [← hveq, ← hDeq] at h1
          have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
          nlinarith only [h1, hξ0, hDnn]
      have hfl_gt : ((((D - d v : Nat) : ℝ) / 2 + 16 * (D : ℝ) * ξ) - 1) < (pmDim G d ξ v : ℝ) := by
        have := Nat.lt_floor_add_one ((((D - d v : Nat) : ℝ) / 2 + 16 * (D : ℝ) * ξ))
        dsimp only [pmDim]; linarith only [this]
      have hfl_le : (pmDim G d ξ v : ℝ) ≤ ((D - d v : Nat) : ℝ) / 2 + 16 * (D : ℝ) * ξ :=
        Nat.floor_le (by positivity)
      have hdim_le_D : (pmDim G d ξ v : ℝ) ≤ (D : ℝ) := by
        have hsub_le : ((D - d v : Nat) : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr (Nat.sub_le D (d v))
        have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
        nlinarith only [hfl_le, hsub_le, hξ64, hDnn]
      have hsub_cast : ((D - d v : Nat) : ℝ) = (D : ℝ) - (d v : ℝ) := Nat.cast_sub (hd_le v)
      have hsh_r : (d v : ℝ) ≤ (pmClauseDeg G hn A v : ℝ) := Nat.cast_le.mpr hsh
      have hDξ : 1 ≤ (D : ℝ) * ξ := hdeg_ξ v
      have hstep : ((pmNhbd G v ∩ V_H).card : ℝ) - ((pmClauseNhbd G hn A v ∩ V_H).card : ℝ) ≤
          (1 - 6 * ξ) * (pmDim G d ξ v : ℝ) := by
        nlinarith only [hp2, hcl_lb, hfl_gt, hdim_le_D, hsub_cast, hsh_r, hDξ, hξ0]
      exact hcard_le.trans hstep
    · simp only [S_coord, hv, ↓reduceIte, one_mul]
      have hle : (Finset.univ.image fun t : Fin (dims v) =>
          (Pi.single t (1 : ℚ) : Fin (dims v) → ℚ)).card ≤ dims v :=
        Finset.card_image_le.trans (by simp)
      exact_mod_cast hle
  rw [htot_r]
  calc (Module.finrank ℚ (pmClauseSubspace G hn dims V_H A S_W R_W) : ℝ)
      ≤ ∏ v : Fin (m + n), ((S_coord v).card : ℝ) := hfin_r
    _ ≤ ∏ v : Fin (m + n), ((if v ∈ Wgood then 1 - 6 * ξ else 1) * (dims v : ℝ)) :=
        Finset.prod_le_prod₀ (fun v _ => Nat.cast_nonneg _) (fun v _ => hcoord_le v)
    _ = (∏ v : Fin (m + n), (if v ∈ Wgood then 1 - 6 * ξ else 1)) * ∏ v : Fin (m + n), (dims v : ℝ) :=
        Finset.prod_mul_distrib
    _ = (1 - 6 * ξ) ^ Wgood.card * ∏ v : Fin (m + n), (dims v : ℝ) := by
        congr 1; rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    _ ≤ (1 - 6 * ξ) ^ (w₀ / 8) * ∏ v : Fin (m + n), (dims v : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun v _ => Nat.cast_nonneg _)
        exact pow_le_pow_of_le_one (by linarith only [hξ64]) (by linarith only [hξ0]) hWgood_card



/-- Inserting a fresh edge `(p₀, h₀)` that does not satisfy `C` preserves
`pmMatchingSatClause hn φ C = false`. -/
theorem not_pmMatchingSatClause_insert {m n : Nat} {G : BipartiteGraph m n} {hn : 0 < n}
    {φ : PartialMatching G} {p₀ : Fin m} {h₀ : Fin n}
    (hp₀_mem : h₀ ∈ G p₀) (hp₀_dom : p₀ ∉ φ.dom) (hh₀_im : h₀ ∉ φ.dom.image φ.toFun)
    {C : Clause (m * n)} (hnot_φ : pmMatchingSatClause hn φ C = false)
    (hnot_e : pmSingleEdgeSatClause hn p₀ h₀ C = false) :
    let φ' : PartialMatching G :=
      { dom := insert p₀ φ.dom
        toFun := fun p => if p = p₀ then h₀ else φ.toFun p
        mem_graph := fun p hp => by
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · simpa using hp₀_mem
          · have hne : p ≠ p₀ := fun h => hp₀_dom (h ▸ hp')
            simpa [hne] using φ.mem_graph p hp'
        injOn := fun p₁ hp₁ p₂ hp₂ heq => by
          by_cases h1 : p₁ = p₀ <;> by_cases h2 : p₂ = p₀
          · exact h1.trans h2.symm
          · have hp₂' : p₂ ∈ φ.dom := (Finset.mem_insert.mp hp₂).resolve_left h2
            simp only [h1, h2, ↓reduceIte] at heq
            exact False.elim (hh₀_im (Finset.mem_image.mpr ⟨p₂, hp₂', heq.symm⟩))
          · have hp₁' : p₁ ∈ φ.dom := (Finset.mem_insert.mp hp₁).resolve_left h1
            simp only [h1, h2, ↓reduceIte] at heq
            exact False.elim (hh₀_im (Finset.mem_image.mpr ⟨p₁, hp₁', heq⟩))
          · have hp₁' : p₁ ∈ φ.dom := (Finset.mem_insert.mp hp₁).resolve_left h1
            have hp₂' : p₂ ∈ φ.dom := (Finset.mem_insert.mp hp₂).resolve_left h2
            simp only [h1, h2, ↓reduceIte] at heq
            exact φ.injOn p₁ hp₁' p₂ hp₂' heq }
    pmMatchingSatClause hn φ' C = false := by
  intro φ'
  simp only [pmMatchingSatClause, pmSingleEdgeSatClause, List.any_eq_false] at hnot_φ hnot_e ⊢
  intro l hl hsat
  have h1 := hnot_φ l hl
  have h2 := hnot_e l hl
  unfold pmMatchingSatLit at hsat h1
  unfold pmSingleEdgeSatLit at h2
  dsimp only at hsat h1 h2
  set vp := varPigeon m n hn l.var
  set vh := varHole m n hn l.var
  by_cases hvp : vp = p₀
  · by_cases hvh : vh = h₀
    · subst hvp; subst hvh
      simp only [φ', Finset.mem_insert_self, ↓reduceIte] at hsat
      simp only [and_self, ↓reduceIte] at h2
      exact h2 hsat
    · subst hvp
      simp only [φ', Finset.mem_insert_self, ↓reduceIte, Ne.symm hvh] at hsat
      simp only [hvh, and_false, ↓reduceIte, true_or] at h2
      exact h2 hsat
  · by_cases hvh : vh = h₀
    · subst hvh
      have him : vh ∈ φ'.dom.image φ'.toFun :=
        Finset.mem_image.mpr ⟨p₀, Finset.mem_insert_self _ _, by simp [φ']⟩
      by_cases hdom : vp ∈ φ.dom
      · have hne : φ.toFun vp ≠ vh := fun heq => hh₀_im (Finset.mem_image.mpr ⟨vp, hdom, heq⟩)
        simp only [φ', Finset.mem_insert, hvp, false_or, hdom, ↓reduceIte, hne] at hsat
        simp only [hvp, false_and, ↓reduceIte, or_true] at h2
        exact h2 hsat
      · simp only [φ', Finset.mem_insert, hvp, false_or, hdom, ↓reduceIte, him] at hsat
        simp only [hvp, false_and, ↓reduceIte, or_true] at h2
        exact h2 hsat
    · have him_iff : vh ∈ φ'.dom.image φ'.toFun ↔ vh ∈ φ.dom.image φ.toFun := by
        simp only [φ', Finset.mem_image, Finset.mem_insert]
        constructor
        · rintro ⟨q, rfl | hq, hqh⟩
          · simp only [↓reduceIte] at hqh; exact False.elim (hvh hqh.symm)
          · have hne : q ≠ p₀ := fun h => hp₀_dom (h ▸ hq)
            simp only [hne, ↓reduceIte] at hqh
            exact ⟨q, hq, hqh⟩
        · rintro ⟨q, hq, hqh⟩
          have hne : q ≠ p₀ := fun h => hp₀_dom (h ▸ hq)
          exact ⟨q, Or.inr hq, by simpa [hne] using hqh⟩
      simp only [φ', Finset.mem_insert, hvp, false_or, him_iff] at hsat
      exact h1 hsat

/-- Lazy matching update (`Algorithm 1` step): removes any pre-existing edge incident to `h₀`
and inserts `(p₀, h₀)`. -/
noncomputable def pmLazyUpdate {m n : Nat} {G : BipartiteGraph m n} (φ : PartialMatching G)
    (p₀ : Fin m) (h₀ : Fin n) (hp₀_dom : p₀ ∉ φ.dom) (hh₀ : h₀ ∈ G p₀) : PartialMatching G := by
  classical
  exact
    { dom := insert p₀ (φ.dom.filter fun q => φ.toFun q ≠ h₀)
      toFun := fun p => if p = p₀ then h₀ else φ.toFun p
      mem_graph := fun p hp => by
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · simpa using hh₀
        · have hq := (Finset.mem_filter.mp hp').1
          have hne : p ≠ p₀ := fun h => hp₀_dom (h ▸ hq)
          simpa [hne] using φ.mem_graph p hq
      injOn := fun p₁ hp₁ p₂ hp₂ heq => by
        by_cases h1 : p₁ = p₀ <;> by_cases h2 : p₂ = p₀
        · exact h1.trans h2.symm
        · have hp₂' := (Finset.mem_insert.mp hp₂).resolve_left h2
          simp only [h1, h2, ↓reduceIte] at heq
          exact False.elim ((Finset.mem_filter.mp hp₂').2 heq.symm)
        · have hp₁' := (Finset.mem_insert.mp hp₁).resolve_left h1
          simp only [h1, h2, ↓reduceIte] at heq
          exact False.elim ((Finset.mem_filter.mp hp₁').2 heq)
        · have hq1 := (Finset.mem_filter.mp ((Finset.mem_insert.mp hp₁).resolve_left h1)).1
          have hq2 := (Finset.mem_filter.mp ((Finset.mem_insert.mp hp₂).resolve_left h2)).1
          simp only [h1, h2, ↓reduceIte] at heq
          exact φ.injOn p₁ hq1 p₂ hq2 heq }


/-- Evaluate `pmSingleVertSatClause` on a left-right pair `(toLeft p, toRight h)`. -/
theorem pmSingleVertSatClause_toLeft_toRight {m n : Nat} (hn : 0 < n) (p : Fin m) (h : Fin n)
    (C : Clause (m * n)) :
    pmSingleVertSatClause hn (pmToLeft p)
      (pmToRight h) C = pmSingleEdgeSatClause hn p h C := by
  unfold pmSingleVertSatClause
  have hlt : (pmToLeft (n := n) p).val < m := p.isLt
  have hge : m ≤ (pmToRight (m := m) h).val := Nat.le_add_right m _
  simp only [hlt, hge, ↓reduceDIte]
  have h1 : (⟨(pmToLeft (n := n) p).val, hlt⟩ : Fin m) = p := Fin.ext rfl
  have h2 : (⟨(pmToRight (m := m) h).val - m,
      by have := (pmToRight (m := m) h).isLt; omega⟩ : Fin n) = h :=
    Fin.ext (Nat.add_sub_cancel_left m _)
  rw [h1, h2]

/-- Evaluate `pmSingleVertSatClause` on a right-left pair `(toRight h, toLeft p)`. -/
theorem pmSingleVertSatClause_toRight_toLeft {m n : Nat} (hn : 0 < n) (h : Fin n) (p : Fin m)
    (C : Clause (m * n)) :
    pmSingleVertSatClause hn (pmToRight h)
      (pmToLeft p) C = pmSingleEdgeSatClause hn p h C := by
  unfold pmSingleVertSatClause
  have hnotlt : ¬ ((pmToRight (m := m) h).val < m) := by
    simp [pmToRight]
  have hlt : (pmToLeft (n := n) p).val < m := p.isLt
  simp only [hnotlt, hlt, ↓reduceDIte]
  have h1 : (⟨(pmToLeft (n := n) p).val, hlt⟩ : Fin m) = p := Fin.ext rfl
  have h2 : (⟨(pmToRight (m := m) h).val - m,
      by have := (pmToRight (m := m) h).isLt; omega⟩ : Fin n) = h :=
    Fin.ext (Nat.add_sub_cancel_left m _)
  rw [h1, h2]


end PNP.TensorLossyCountingPseudoWidthCore
