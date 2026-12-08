/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.RazborovPigeonFilterPseudoWidthCore
import PNP.RazRazborovWPHPDAGResLB

/-!
# Razborov Matroid / Vandermonde Tensor Core Bound Theorem

Completes the unconditional proof of `RazborovCoreBound 4096` for functional weak pigeonhole
principles over arbitrary duplicate-free pigeon lists `U`:

1. **Rational Vandermonde Vectors & Finite Tensor Lossy Counting (`Section 1`):**
   - `vandermondeVec k x : Fin k → ℚ` and `vandermonde_span_top_of_card_ge` showing that any `≥ k`
     distinct holes span `Fin k → ℚ`.
   - Concrete tensor space `TensorSpace dims`, `pureTensor`, `setCoord`, `boxSpan`, exact
     rational dimension `tensorSpace_finrank`, factor cardinality bound `boxSpan_finrank_le`,
     linear-span absorption `pureTensor_mem_boxSpan_of_mem_span`, and dimension pigeonhole
     `biSup_ne_top_of_sum_finrank_lt`.
2. **Injective Partial Matchings & Clause-Subspace Soundness (`Section 2`):**
   - `PartialMatching m n` and `pcClauseSubspace d δ dims C` spanning the pure-tensor subspaces of
     injective partial matchings on `heavy d δ C` that falsify `C`.
   - Base axioms `pcTotalityAxiom` and `pcInjAxiom` collapse to `⊥` (`fphpPCAxiom_subspace_bot`),
     every `(w₀, d)`-cut axiom has dimension fraction at most `(n / (n + δ / 2)) ^ w₀`
     (`cutAxiom_finrank_le`), and weakening plus resolution preserve `pcClauseSubspace` inclusion
     via Vandermonde matching extensions (`fphp_pc_pseudowidth_lower_bound`).
3. **Unconditional `RazborovCoreBound razborovDenseCoreConst` (`Section 3`):**
   - Sets `razborovDenseCoreConst := 4096` and proves `razborovCoreBound_proved`, discharging the
     `2 ^ (n / (4096 * (Nat.log2 U.length + 1) ^ 2)) ≤ π.size` lower bound from Section 4 of
     `PNP.RazRazborovWPHPDAGResLB`.

## References
- A. A. Razborov (2003), *Resolution lower bounds for the weak functional pigeonhole principle*,
  *Theor. Comput. Sci.* 303(1):233–243, `doi:10.1016/S0304-3975(02)00453-X`.
-/

set_option autoImplicit false

namespace PNP.RazborovMatroidTensorCoreBoundTheorem

open Finset BigOperators
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.RazborovPseudoWidthWPHP
open PNP.RazRazborovWPHPDAGResLB
open PNP.PositiveCalculusFPHPNormalFormCore
open PNP.RazborovPigeonFilterPseudoWidthCore

/-! ## Section 1: Rational Vandermonde Vectors & Finite Tensor Lossy Counting -/

/-- Rational Vandermonde vector `(1, x, x^2, ..., x^{k-1}) : Fin k → ℚ`. -/
def vandermondeVec (k : Nat) (x : ℚ) : Fin k → ℚ :=
  fun t => x ^ t.val

/-- Any hole subset `J ⊆ Fin n` of size `≥ k` has Vandermonde images spanning `Fin k → ℚ`. -/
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

/-- Concrete finite-dimensional rational tensor product `⨂_{i : Fin p} (Fin (dims i) → ℚ)`. -/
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

/-- Replacing `i₀` by `v i₀` recovers `v`. -/
theorem setCoord_self_eq {p : Nat} {dims : Fin p → Nat}
    (v : ∀ i : Fin p, Fin (dims i) → ℚ) (i₀ : Fin p) :
    setCoord v i₀ (v i₀) = v := by
  funext i
  by_cases h : i = i₀
  · subst h; exact setCoord_self v i (v i)
  · exact setCoord_ne v h (v i₀)

/-- Additivity of `pureTensor` in coordinate `i₀`. -/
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

/-- Scalar homogeneity of `pureTensor` in coordinate `i₀`. -/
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

/-- Single-coordinate linear span closure for `pureTensor`. -/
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

/-- If every coordinate `v i` lies in `Submodule.span ℚ (S i)`, then `pureTensor v ∈ boxSpan S`. -/
theorem pureTensor_mem_boxSpan_of_mem_span {p : Nat} {dims : Fin p → Nat}
    {S : ∀ i : Fin p, Set (Fin (dims i) → ℚ)} :
    ∀ (T : Finset (Fin p)) (v : ∀ i : Fin p, Fin (dims i) → ℚ),
      (∀ i ∈ T, v i ∈ Submodule.span ℚ (S i)) →
      (∀ i ∉ T, v i ∈ S i) →
      pureTensor v ∈ boxSpan S := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
      intro v _ hout
      exact Submodule.subset_span ⟨v, fun i => hout i (Finset.notMem_empty i), rfl⟩
  | insert i₀ T₀ hi₀ ih =>
      intro v hin hout
      rw [← setCoord_self_eq v i₀]
      refine pureTensor_mem_of_coord_span v i₀ (hin i₀ (Finset.mem_insert_self i₀ T₀)) ?_
      intro u hu
      refine ih (setCoord v i₀ u) ?_ ?_
      · intro i hiT
        have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hiT)
        rw [setCoord_ne v hne]
        exact hin i (Finset.mem_insert_of_mem hiT)
      · intro i hiT
        by_cases h : i = i₀
        · subst h; rw [setCoord_self]; exact hu
        · rw [setCoord_ne v h]
          exact hout i fun him => by
            rcases Finset.mem_insert.mp him with rfl | h'
            · exact h rfl
            · exact hiT h'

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

/-! ## Section 2: Injective Partial Matchings & Clause-Subspace Soundness -/

/-- Injective partial matching of pigeons `dom ⊆ Fin m` into holes `Fin n`. -/
structure PartialMatching (m n : Nat) where
  -- Subset of pigeons currently matched to holes.
  dom : Finset (Fin m)
  -- Hole map (injective on `dom`).
  toFun : Fin m → Fin n
  -- Distinct matched pigeons occupy distinct holes.
  injOn : Set.InjOn toFun dom

/-- Restrict an injective partial matching `φ` to `φ.dom ∩ S`. -/
def PartialMatching.restrict {m n : Nat} (φ : PartialMatching m n) (S : Finset (Fin m)) :
    PartialMatching m n where
  dom := φ.dom ∩ S
  toFun := φ.toFun
  injOn := φ.injOn.mono (Finset.coe_subset.mpr Finset.inter_subset_left)

/-- Satisfaction of a positive-calculus clause `C` by a partial matching `φ`: some matched pigeon
`i ∈ φ.dom` maps to a hole `φ.toFun i ∈ C i`. -/
def pcMatchSat {m n : Nat} (φ : PartialMatching m n) (C : PClause m n) : Prop :=
  ∃ i ∈ φ.dom, φ.toFun i ∈ C i

/-- Tensor box associated to a partial matching `φ`: matched pigeons `i ∈ φ.dom` are pinned to
`vandermondeVec (dims i) (φ.toFun i)` and unmatched pigeons remain unconstrained (`Set.univ`). -/
def matchingTensor {m n : Nat} (dims : Fin m → Nat) (φ : PartialMatching m n) :
    Submodule ℚ (TensorSpace dims) :=
  boxSpan (fun i =>
    if i ∈ φ.dom then {vandermondeVec (dims i) ((φ.toFun i).val : ℚ)} else Set.univ)

/-- Shrinking `φ.dom` enlarges `matchingTensor`. -/
theorem matchingTensor_restrict_ge {m n : Nat} (dims : Fin m → Nat)
    (φ : PartialMatching m n) (S : Finset (Fin m)) :
    matchingTensor dims φ ≤ matchingTensor dims (φ.restrict S) := by
  refine boxSpan_mono fun i x hx => ?_
  dsimp only [PartialMatching.restrict] at hx ⊢
  by_cases hiS : i ∈ S <;> by_cases hiD : i ∈ φ.dom
  · simpa [hiD, hiS] using hx
  · simp [hiD, hiS]
  · simp [hiD, hiS]
  · simp [hiD, hiS]

/-- Subspace `pcClauseSubspace d δ dims C` spanned by the tensor boxes of all injective partial
matchings on `heavy d δ C` that falsify `C`. -/
def pcClauseSubspace {m n : Nat} (d : Fin m → Nat) (δ : Nat) (dims : Fin m → Nat)
    (C : PClause m n) : Submodule ℚ (TensorSpace dims) :=
  ⨆ (φ : PartialMatching m n), ⨆ (_ : φ.dom = heavy d δ C ∧ ¬ pcMatchSat φ C),
    matchingTensor dims φ

/-- The empty clause `pClauseNil m n` has full subspace `⊤` whenever `0 < n`. -/
theorem pcClauseSubspace_nil {m n : Nat} (hn : 0 < n) (d : Fin m → Nat) (δ : Nat)
    (dims : Fin m → Nat) :
    pcClauseSubspace d δ dims (pClauseNil m n) = ⊤ := by
  have hnil : heavy d δ (pClauseNil m n) = ∅ := by
    ext i
    rw [heavy, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, pClauseNil, Finset.card_empty, Finset.notMem_empty,
      iff_false]
    exact Nat.not_lt_zero _
  let φ₀ : PartialMatching m n :=
    { dom := ∅
      toFun := fun _ => ⟨0, hn⟩
      injOn := by simp }
  have hdom : φ₀.dom = heavy d δ (pClauseNil m n) := hnil.symm
  have hnsat : ¬ pcMatchSat φ₀ (pClauseNil m n) := by
    rintro ⟨i, hi, _⟩
    exact Finset.notMem_empty i hi
  have htop : (⊤ : Submodule ℚ (TensorSpace dims)) ≤ matchingTensor dims φ₀ := by
    rw [← boxSpan_univ_eq_top (dims := dims)]
    refine boxSpan_mono fun i _ _ => ?_
    simp [φ₀]
  have hle : matchingTensor dims φ₀ ≤ pcClauseSubspace d δ dims (pClauseNil m n) :=
    le_iSup_of_le φ₀ (le_iSup (fun _ : φ₀.dom = heavy d δ (pClauseNil m n) ∧
      ¬ pcMatchSat φ₀ (pClauseNil m n) => matchingTensor dims φ₀) ⟨hdom, hnsat⟩)
  exact eq_top_iff.mpr (htop.trans hle)

/-- Base `FPHP^m_n` positive-calculus axioms (`pcTotalityAxiom` and `pcInjAxiom`) have trivial
subspace `⊥` whenever `2 ≤ δ` and `∀ i, δ < d i ∧ d i ≤ n`. -/
theorem fphpPCAxiom_subspace_bot {m n : Nat} {d : Fin m → Nat} {δ : Nat}
    (hδ2 : 2 ≤ δ) (hd : ∀ i, δ < d i ∧ d i ≤ n) (dims : Fin m → Nat)
    {C : PClause m n} (hax : isFPHPPCAxiom m n C = true) :
    pcClauseSubspace d δ dims C = ⊥ := by
  rw [eq_bot_iff]
  refine iSup_le fun φ => iSup_le fun ⟨hdom, hnsat⟩ => ?_
  exfalso
  rcases (isFPHPPCAxiom_iff C).mp hax with ⟨i, rfl⟩ | ⟨i₁, i₂, j, hne, rfl⟩
  · have hcard : (pcTotalityAxiom m n i i).card = n := by
      simp [pcTotalityAxiom]
    have hi_heavy : i ∈ heavy d δ (pcTotalityAxiom m n i) := by
      rw [heavy, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hcard]
      obtain ⟨hdi1, hdi2⟩ := hd i
      omega
    have hi_dom : i ∈ φ.dom := hdom ▸ hi_heavy
    apply hnsat
    refine ⟨i, hi_dom, ?_⟩
    simp [pcTotalityAxiom]
  · have hcard1 : (pcInjAxiom m n i₁ i₂ j i₁).card = n - 1 := by
      simp [pcInjAxiom, Finset.card_erase_of_mem (Finset.mem_univ j)]
    have hcard2 : (pcInjAxiom m n i₁ i₂ j i₂).card = n - 1 := by
      simp [pcInjAxiom, Finset.card_erase_of_mem (Finset.mem_univ j)]
    have hi₁ : i₁ ∈ heavy d δ (pcInjAxiom m n i₁ i₂ j) := by
      rw [heavy, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hcard1]
      obtain ⟨hdi1, hdi2⟩ := hd i₁
      omega
    have hi₂ : i₂ ∈ heavy d δ (pcInjAxiom m n i₁ i₂ j) := by
      rw [heavy, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hcard2]
      obtain ⟨hdi1, hdi2⟩ := hd i₂
      omega
    have hi₁_dom : i₁ ∈ φ.dom := hdom ▸ hi₁
    have hi₂_dom : i₂ ∈ φ.dom := hdom ▸ hi₂
    have hneq_val : φ.toFun i₁ ≠ φ.toFun i₂ :=
      fun heq => hne (φ.injOn hi₁_dom hi₂_dom heq)
    by_cases hj₁ : φ.toFun i₁ = j
    · have hj₂ : φ.toFun i₂ ≠ j := fun h => hneq_val (hj₁.trans h.symm)
      apply hnsat
      refine ⟨i₂, hi₂_dom, ?_⟩
      simp [pcInjAxiom, hj₂]
    · apply hnsat
      refine ⟨i₁, hi₁_dom, ?_⟩
      simp [pcInjAxiom, hj₁]

/-- Dimension bound for a filtered cut axiom `a` (`(superHeavy d a).card = w₀`, vanishing outside
`superHeavy d a`): `finrank (pcClauseSubspace d δ dims a) * (n + h) ^ w₀ ≤ finrank (TensorSpace dims) * n ^ w₀`. -/
theorem cutAxiom_finrank_le {m n : Nat} {d : Fin m → Nat} {δ w₀ h : Nat}
    (hδ1 : 1 ≤ δ) (hd : ∀ i, δ < d i ∧ d i ≤ n) (dims : Fin m → Nat)
    (hdims : ∀ i, dims i = n - d i + h)
    {a : PClause m n} (hw : (superHeavy d a).card = w₀)
    (hzero : ∀ i ∉ superHeavy d a, a i = ∅) :
    Module.finrank ℚ (pcClauseSubspace d δ dims a) * (n + h) ^ w₀ ≤
      Module.finrank ℚ (TensorSpace dims) * n ^ w₀ := by
  classical
  let W := superHeavy d a
  have hheavy_eq : heavy d δ a = W := by
    ext i
    simp only [heavy, superHeavy, W, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt
      by_contra hnot
      have ha0 : a i = ∅ := hzero i (by simpa [superHeavy] using hnot)
      rw [ha0, Finset.card_empty] at hlt
      exact Nat.not_lt_zero _ hlt
    · intro hle
      obtain ⟨hdi1, _⟩ := hd i
      omega
  let S : ∀ i : Fin m, Finset (Fin (dims i) → ℚ) := fun i =>
    if i ∈ W then
      (Finset.univ \ a i).image (fun j : Fin n => vandermondeVec (dims i) (j.val : ℚ))
    else
      Finset.univ.image (fun t : Fin (dims i) => (Pi.single t (1 : ℚ) : Fin (dims i) → ℚ))
  have hsub : pcClauseSubspace d δ dims a ≤
      boxSpan (fun i => (S i : Set (Fin (dims i) → ℚ))) := by
    refine iSup_le fun φ => iSup_le fun ⟨hdom, hnsat⟩ => Submodule.span_le.mpr ?_
    rintro x ⟨v, hv, rfl⟩
    refine pureTensor_mem_boxSpan_of_mem_span (Finset.univ \ W) v ?_ ?_
    · intro i hi
      have hniW : i ∉ W := (Finset.mem_sdiff.mp hi).2
      have hv_eq : v i = ∑ t : Fin (dims i), v i t • (Pi.single t (1 : ℚ) : Fin (dims i) → ℚ) := by
        ext t'
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hv_eq]
      refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ (v i t) ?_
      apply Submodule.subset_span
      rw [Finset.mem_coe]
      dsimp only [S]
      simp only [hniW, ↓reduceIte]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
    · intro i hi
      have hiW : i ∈ W := by
        by_contra hniW
        exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hniW⟩)
      have hi_dom : i ∈ φ.dom := hdom ▸ hheavy_eq ▸ hiW
      have hvi := hv i
      simp only [hi_dom, ↓reduceIte, Set.mem_singleton_iff] at hvi
      have hnot_in : φ.toFun i ∉ a i := fun hmem => hnsat ⟨i, hi_dom, hmem⟩
      rw [hvi, Finset.mem_coe]
      dsimp only [S]
      simp only [hiW, ↓reduceIte]
      exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot_in⟩)
  have hbox := (Submodule.finrank_mono hsub).trans (boxSpan_finrank_le S)
  have hflt : Finset.univ.filter (fun i : Fin m => i ∈ W) = W := by ext i; simp
  have hpow1 : (n + h) ^ w₀ = ∏ i : Fin m, if i ∈ W then n + h else 1 := by
    rw [← Finset.prod_filter (p := fun i => i ∈ W) (f := fun _ => n + h), hflt, Finset.prod_const]
    exact congrArg ((n + h) ^ ·) hw.symm
  have hpow2 : n ^ w₀ = ∏ i : Fin m, if i ∈ W then n else 1 := by
    rw [← Finset.prod_filter (p := fun i => i ∈ W) (f := fun _ => n), hflt, Finset.prod_const]
    exact congrArg (n ^ ·) hw.symm
  have hprod_le : (∏ i : Fin m, (S i).card) * (n + h) ^ w₀ ≤
      (∏ i : Fin m, dims i) * n ^ w₀ := by
    rw [hpow1, hpow2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun i _ => ?_
    by_cases hiW : i ∈ W
    · simp only [hiW, ↓reduceIte]
      have hScard : (S i).card ≤ n - (a i).card := by
        dsimp only [S]
        simp only [hiW, ↓reduceIte]
        calc ((Finset.univ \ a i).image
              (fun j : Fin n => vandermondeVec (dims i) (j.val : ℚ))).card
            ≤ (Finset.univ \ a i).card := Finset.card_image_le
          _ = n - (a i).card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin]
      have hda : d i ≤ (a i).card := (Finset.mem_filter.mp hiW).2
      have h1 : (S i).card ≤ n - d i := hScard.trans (Nat.sub_le_sub_left hda n)
      have h2 : (n - d i) * (n + h) ≤ (n - d i + h) * n := by
        have hnd : n - d i ≤ n := Nat.sub_le n (d i)
        nlinarith
      calc (S i).card * (n + h) ≤ (n - d i) * (n + h) := Nat.mul_le_mul_right _ h1
        _ ≤ (n - d i + h) * n := h2
        _ = dims i * n := by rw [← hdims i]
    · simp only [hiW, ↓reduceIte, Nat.mul_one]
      dsimp only [S]
      simp only [hiW, ↓reduceIte]
      exact Finset.card_image_le.trans (by simp)
  rw [tensorSpace_finrank]
  exact (Nat.mul_le_mul_right ((n + h) ^ w₀) hbox).trans hprod_le

/-- Extend an injective partial matching `φ` at an unassigned pigeon `i₀` with an unused hole `h`. -/
private def PartialMatching.insertAt {m n : Nat} (φ : PartialMatching m n) (i₀ : Fin m)
    (h : Fin n) (hh : h ∉ φ.dom.image φ.toFun) : PartialMatching m n where
  dom := insert i₀ φ.dom
  toFun := fun i => if i = i₀ then h else φ.toFun i
  injOn := by
    intro a ha b hb hab
    have ha' := Finset.mem_insert.mp ha
    have hb' := Finset.mem_insert.mp hb
    by_cases ha0 : a = i₀ <;> by_cases hb0 : b = i₀
    · exact ha0.trans hb0.symm
    · have hb_dom : b ∈ φ.dom := hb'.resolve_left hb0
      simp only [ha0, ↓reduceIte, hb0] at hab
      exact False.elim (hh (Finset.mem_image.mpr ⟨b, hb_dom, hab.symm⟩))
    · have ha_dom : a ∈ φ.dom := ha'.resolve_left ha0
      simp only [ha0, ↓reduceIte, hb0] at hab
      exact False.elim (hh (Finset.mem_image.mpr ⟨a, ha_dom, hab⟩))
    · have ha_dom : a ∈ φ.dom := ha'.resolve_left ha0
      have hb_dom : b ∈ φ.dom := hb'.resolve_left hb0
      simp only [ha0, ↓reduceIte, hb0] at hab
      exact φ.injOn ha_dom hb_dom hab

/-- Core Vandermonde extension lemma: if every extension `ψ` of `φ₀` onto `φ₀.dom ∪ D` that
falsifies `C` has `matchingTensor dims ψ ≤ M`, and `φ₀.dom.card + D.card ≤ δ / 2`, and `C` is
non-heavy on `D`, then `matchingTensor dims φ₀ ≤ M`. -/
private theorem matchingTensor_le_of_ext {m n : Nat} {d : Fin m → Nat} {δ : Nat}
    {dims : Fin m → Nat} (_hδ2 : 2 ≤ δ) (hd : ∀ i, δ < d i ∧ d i ≤ n)
    (hdims : ∀ i, dims i = n - d i + δ / 2)
    (C : PClause m n) (M : Submodule ℚ (TensorSpace dims)) :
    ∀ (k : Nat) (D : Finset (Fin m)), D.card = k →
      ∀ (φ₀ : PartialMatching m n),
        Disjoint φ₀.dom D →
        ¬ pcMatchSat φ₀ C →
        (∀ i ∈ D, (C i).card ≤ d i - δ) →
        φ₀.dom.card + D.card ≤ δ / 2 →
        (∀ ψ : PartialMatching m n,
          ψ.dom = φ₀.dom ∪ D →
          (∀ i ∈ φ₀.dom, ψ.toFun i = φ₀.toFun i) →
          ¬ pcMatchSat ψ C →
          matchingTensor dims ψ ≤ M) →
        matchingTensor dims φ₀ ≤ M := by
  intro k
  induction k with
  | zero =>
      intro D hk φ₀ _ hnsat _ _ hext
      have hD : D = ∅ := Finset.card_eq_zero.mp hk
      subst hD
      exact hext φ₀ (Finset.union_empty _).symm (fun _ _ => rfl) hnsat
  | succ k ih =>
      intro D hk φ₀ hdisj hnsat hC hcard hext
      have hDpos : 0 < D.card := by omega
      obtain ⟨i₀, hi₀D⟩ := Finset.card_pos.mp hDpos
      let D' := D.erase i₀
      have hi₀_dom : i₀ ∉ φ₀.dom := Finset.disjoint_right.mp hdisj hi₀D
      have hD'card : D'.card = k := by
        rw [Finset.card_erase_of_mem hi₀D, hk]; simp
      let H' : Finset (Fin n) := (Finset.univ \ C i₀) \ (φ₀.dom.image φ₀.toFun)
      have hdim_le : dims i₀ ≤ H'.card := by
        have hsub_u : (Finset.univ \ C i₀) ⊆ H' ∪ (φ₀.dom.image φ₀.toFun) := by
          intro y hy
          by_cases hy2 : y ∈ φ₀.dom.image φ₀.toFun
          · exact Finset.mem_union_right _ hy2
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy, hy2⟩)
        have hcov := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
        have himg : (φ₀.dom.image φ₀.toFun).card ≤ φ₀.dom.card := Finset.card_image_le
        have hdiff : (Finset.univ \ C i₀).card = n - (C i₀).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin]
        have hCi₀ := hC i₀ hi₀D
        obtain ⟨hdi₀1, hdi₀2⟩ := hd i₀
        have hδ_half : δ / 2 + δ / 2 ≤ δ := by omega
        rw [hdims i₀]
        omega
      have hstep_ext : ∀ h (hh : h ∈ H'),
          matchingTensor dims (φ₀.insertAt i₀ h (Finset.mem_sdiff.mp hh).2) ≤ M := by
        intro h hh
        let φ₁ := φ₀.insertAt i₀ h (Finset.mem_sdiff.mp hh).2
        refine ih D' hD'card φ₁ ?_ ?_ ?_ ?_ ?_
        · rw [Finset.disjoint_left]
          intro i hi1 hi2
          rcases Finset.mem_insert.mp hi1 with rfl | hi_dom
          · exact Finset.notMem_erase _ _ hi2
          · exact Finset.disjoint_left.mp hdisj hi_dom (Finset.mem_of_mem_erase hi2)
        · rintro ⟨i, hi1, hi2⟩
          rcases Finset.mem_insert.mp hi1 with rfl | hi_dom
          · have hnotC : h ∉ C i := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hh).1).2
            simp only [φ₁, PartialMatching.insertAt, ↓reduceIte] at hi2
            exact hnotC hi2
          · have hne : i ≠ i₀ := fun heq => hi₀_dom (heq ▸ hi_dom)
            simp only [φ₁, PartialMatching.insertAt, hne, ↓reduceIte] at hi2
            exact hnsat ⟨i, hi_dom, hi2⟩
        · intro i hiD'
          exact hC i (Finset.mem_of_mem_erase hiD')
        · have hcard1 : φ₁.dom.card = φ₀.dom.card + 1 := Finset.card_insert_of_notMem hi₀_dom
          rw [hcard1, hD'card]
          omega
        · intro ψ hψdom hψagree hψnsat
          have hdom_eq : ψ.dom = φ₀.dom ∪ D := by
            rw [hψdom]
            ext i
            simp only [φ₁, PartialMatching.insertAt, Finset.mem_union, Finset.mem_insert, D',
              Finset.mem_erase]
            constructor
            · rintro ((rfl | hi) | ⟨_, hi⟩) <;> [exact Or.inr hi₀D; exact Or.inl hi; exact Or.inr hi]
            · rintro (hi | hi)
              · exact Or.inl (Or.inr hi)
              · by_cases heq : i = i₀
                · subst heq; exact Or.inl (Or.inl rfl)
                · exact Or.inr ⟨heq, hi⟩
          have hagree0 : ∀ i ∈ φ₀.dom, ψ.toFun i = φ₀.toFun i := by
            intro i hi
            have hi1 : i ∈ φ₁.dom := Finset.mem_insert_of_mem hi
            have hne : i ≠ i₀ := fun heq => hi₀_dom (heq ▸ hi)
            calc ψ.toFun i = φ₁.toFun i := hψagree i hi1
              _ = φ₀.toFun i := by simp [φ₁, PartialMatching.insertAt, hne]
          exact hext ψ hdom_eq hagree0 hψnsat
      refine Submodule.span_le.mpr ?_
      rintro x ⟨v, hv, rfl⟩
      rw [← setCoord_self_eq v i₀]
      have hv_span : v i₀ ∈ Submodule.span ℚ
          ((fun j : Fin n => vandermondeVec (dims i₀) (j.val : ℚ)) '' (H' : Set (Fin n))) := by
        rw [vandermonde_span_top_of_card_ge hdim_le]
        trivial
      refine pureTensor_mem_of_coord_span v i₀ hv_span ?_
      rintro _ ⟨h, hh, rfl⟩
      refine hstep_ext h hh (Submodule.subset_span ⟨setCoord v i₀ _, fun i => ?_, rfl⟩)
      by_cases hi : i = i₀
      · subst hi
        simp only [PartialMatching.insertAt, Finset.mem_insert_self, ↓reduceIte, setCoord_self,
          Set.mem_singleton_iff]
      · rw [setCoord_ne v hi]
        by_cases hid : i ∈ φ₀.dom
        · have hi1 : i ∈ (φ₀.insertAt i₀ h (Finset.mem_sdiff.mp hh).2).dom :=
            Finset.mem_insert_of_mem hid
          simp only [hi1, ↓reduceIte, Set.mem_singleton_iff]
          simpa [PartialMatching.insertAt, hi, hid] using hv i
        · have hi1 : i ∉ (φ₀.insertAt i₀ h (Finset.mem_sdiff.mp hh).2).dom := by
            simp only [PartialMatching.insertAt, Finset.mem_insert]
            rintro (rfl | h')
            · exact hi rfl
            · exact hid h'
          simp only [hi1, ↓reduceIte]
          trivial

/-- Stepwise subspace preservation across a `PCProof`: every derived clause has
`pcClauseSubspace d δ dims s.clause ≤ M` whenever base `FPHP` axioms lie in `⊥`, cut axioms lie in
`M`, and every step has pseudo-width at most `B` with `2 * B ≤ δ / 2`. -/
private theorem pcStepsValid_subspace_le
    {m n : Nat} {d : Fin m → Nat} {δ B : Nat} {dims : Fin m → Nat}
    (hδ2 : 2 ≤ δ) (hd : ∀ i, δ < d i ∧ d i ≤ n) (hdims : ∀ i, dims i = n - d i + δ / 2)
    (hB : 2 * B ≤ δ / 2) (M : Submodule ℚ (TensorSpace dims)) {axioms : PClause m n → Bool}
    (hax : ∀ c, axioms c = true → pcClauseSubspace d δ dims c ≤ M) :
    ∀ (prev : List (PClause m n)) (steps : List (PCStep m n)),
      (∀ c ∈ prev, pcClausePseudoWidth d δ c ≤ B ∧ pcClauseSubspace d δ dims c ≤ M) →
      pcStepsValid axioms prev steps = true →
      (∀ s ∈ steps, pcClausePseudoWidth d δ s.clause ≤ B) →
      ∀ s ∈ steps, pcClauseSubspace d δ dims s.clause ≤ M := by
  intro prev steps
  induction steps generalizing prev with
  | nil => intro _ _ _ _ h; cases h
  | cons s ss ih =>
      intro hprev hval hpw x hx
      simp only [pcStepsValid, Bool.and_eq_true] at hval
      have hs_sub : pcClauseSubspace d δ dims s.clause ≤ M := by
        cases s with
        | axiomClause c =>
            exact hax c hval.1
        | weaken idx c =>
            dsimp only [PCStep.isValid] at hval
            cases hget : prev[idx]? with
            | none => rw [hget] at hval; cases hval.1
            | some c₀ =>
                rw [hget] at hval
                have hsub : pClauseSubset c₀ c := of_decide_eq_true hval.1
                have hc₀ := hprev c₀ (List.mem_of_getElem? hget)
                refine iSup_le fun φ => iSup_le fun ⟨hdom, hnsat⟩ => ?_
                let hres := φ.restrict (heavy d δ c₀)
                have hdom_res : hres.dom = heavy d δ c₀ := by
                  dsimp only [hres, PartialMatching.restrict]
                  rw [hdom]
                  exact Finset.inter_eq_right.mpr (heavy_mono d δ hsub)
                have hnsat_res : ¬ pcMatchSat hres c₀ := by
                  rintro ⟨i, hi, hic⟩
                  have hidom : i ∈ φ.dom := (Finset.mem_inter.mp hi).1
                  exact hnsat ⟨i, hidom, hsub i hic⟩
                have hle1 := matchingTensor_restrict_ge dims φ (heavy d δ c₀)
                have hle2 : matchingTensor dims hres ≤ pcClauseSubspace d δ dims c₀ :=
                  le_iSup_of_le hres (le_iSup (fun _ : hres.dom = heavy d δ c₀ ∧
                    ¬ pcMatchSat hres c₀ => matchingTensor dims hres) ⟨hdom_res, hnsat_res⟩)
                exact hle1.trans (hle2.trans hc₀.2)
        | resolve i₀ iL iR c =>
            dsimp only [PCStep.isValid] at hval
            cases hL : prev[iL]? with
            | none => rw [hL] at hval; cases hval.1
            | some cL =>
                cases hR : prev[iR]? with
                | none => rw [hL, hR] at hval; cases hval.1
                | some cR =>
                    rw [hL, hR, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hval
                    have hcL := hprev cL (List.mem_of_getElem? hL)
                    have hcR := hprev cR (List.mem_of_getElem? hR)
                    refine iSup_le fun φ => iSup_le fun ⟨hdom, hnsat⟩ => ?_
                    let U := heavy d δ cL ∪ heavy d δ cR
                    let φ₀ := φ.restrict U
                    have hle_res := matchingTensor_restrict_ge dims φ U
                    have hnsat0 : ¬ pcMatchSat φ₀ c := by
                      rintro ⟨i, hi, hic⟩
                      exact hnsat ⟨i, (Finset.mem_inter.mp hi).1, hic⟩
                    let D := U \ φ₀.dom
                    have hdisj : Disjoint φ₀.dom D :=
                      Finset.disjoint_left.mpr fun _ hi1 hi2 => (Finset.mem_sdiff.mp hi2).2 hi1
                    have hC_bound : ∀ i ∈ D, (c i).card ≤ d i - δ := by
                      intro i hi
                      have hni0 : i ∉ φ₀.dom := (Finset.mem_sdiff.mp hi).2
                      have hiU : i ∈ U := (Finset.mem_sdiff.mp hi).1
                      have hni : i ∉ φ.dom := fun hid => hni0 (Finset.mem_inter.mpr ⟨hid, hiU⟩)
                      rw [hdom] at hni
                      simp only [heavy, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hni
                      exact hni
                    have hdomU : φ₀.dom ∪ D = U := by
                      ext i
                      simp only [φ₀, PartialMatching.restrict, D, Finset.mem_union,
                        Finset.mem_sdiff, Finset.mem_inter]
                      tauto
                    have hcard_bound : φ₀.dom.card + D.card ≤ δ / 2 := by
                      have hU_card : U.card ≤ 2 * B := by
                        calc U.card ≤ (heavy d δ cL).card + (heavy d δ cR).card :=
                              Finset.card_union_le _ _
                          _ ≤ B + B := Nat.add_le_add hcL.1 hcR.1
                          _ = 2 * B := by ring
                      rw [← Finset.card_union_of_disjoint hdisj, hdomU]
                      exact hU_card.trans hB
                    have hext : ∀ ψ : PartialMatching m n,
                        ψ.dom = φ₀.dom ∪ D →
                        (∀ i ∈ φ₀.dom, ψ.toFun i = φ₀.toFun i) →
                        ¬ pcMatchSat ψ c →
                        matchingTensor dims ψ ≤ M := by
                      intro ψ hψdom _ hψnsat
                      rw [hdomU] at hψdom
                      let ψL := ψ.restrict (heavy d δ cL)
                      let ψR := ψ.restrict (heavy d δ cR)
                      have hdomL : ψL.dom = heavy d δ cL := by
                        dsimp only [ψL, PartialMatching.restrict]
                        rw [hψdom]
                        exact Finset.inter_eq_right.mpr Finset.subset_union_left
                      have hdomR : ψR.dom = heavy d δ cR := by
                        dsimp only [ψR, PartialMatching.restrict]
                        rw [hψdom]
                        exact Finset.inter_eq_right.mpr Finset.subset_union_right
                      by_cases hsatL : pcMatchSat ψL cL
                      · by_cases hsatR : pcMatchSat ψR cR
                        · obtain ⟨iL', hiL', hLmem⟩ := hsatL
                          obtain ⟨iR', hiR', hRmem⟩ := hsatR
                          have hiL_ψ : iL' ∈ ψ.dom := (Finset.mem_inter.mp hiL').1
                          have hiR_ψ : iR' ∈ ψ.dom := (Finset.mem_inter.mp hiR').1
                          exfalso
                          by_cases hL0 : iL' = i₀
                          · by_cases hR0 : iR' = i₀
                            · have hLmem0 : ψ.toFun i₀ ∈ cL i₀ := hL0 ▸ hLmem
                              have hRmem0 : ψ.toFun i₀ ∈ cR i₀ := hR0 ▸ hRmem
                              have hboth : ψ.toFun i₀ ∈ cL i₀ ∩ cR i₀ :=
                                Finset.mem_inter.mpr ⟨hLmem0, hRmem0⟩
                              exact hψnsat ⟨i₀, hL0 ▸ hiL_ψ, hval.1.2 hboth⟩
                            · have hsubR : cR iR' ⊆ c iR' := (hval.1.1 iR' hR0).2
                              exact hψnsat ⟨iR', hiR_ψ, hsubR hRmem⟩
                          · have hsubL : cL iL' ⊆ c iL' := (hval.1.1 iL' hL0).1
                            exact hψnsat ⟨iL', hiL_ψ, hsubL hLmem⟩
                        · have h1 := matchingTensor_restrict_ge dims ψ (heavy d δ cR)
                          have h2 : matchingTensor dims ψR ≤ pcClauseSubspace d δ dims cR :=
                            le_iSup_of_le ψR (le_iSup (fun _ : ψR.dom = heavy d δ cR ∧
                              ¬ pcMatchSat ψR cR => matchingTensor dims ψR) ⟨hdomR, hsatR⟩)
                          exact h1.trans (h2.trans hcR.2)
                      · have h1 := matchingTensor_restrict_ge dims ψ (heavy d δ cL)
                        have h2 : matchingTensor dims ψL ≤ pcClauseSubspace d δ dims cL :=
                          le_iSup_of_le ψL (le_iSup (fun _ : ψL.dom = heavy d δ cL ∧
                            ¬ pcMatchSat ψL cL => matchingTensor dims ψL) ⟨hdomL, hsatL⟩)
                        exact h1.trans (h2.trans hcL.2)
                    have hle0 := matchingTensor_le_of_ext hδ2 hd hdims c M D.card D rfl φ₀
                      hdisj hnsat0 hC_bound hcard_bound hext
                    exact hle_res.trans hle0
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hs_sub
      · refine ih (prev ++ [s.clause]) ?_ hval.2
          (fun y hy => hpw y (List.mem_cons_of_mem s hy)) x hxs
        intro c hc
        rcases List.mem_append.mp hc with hc_prev | hc_eq
        · exact hprev c hc_prev
        · rw [List.mem_singleton.mp hc_eq]
          exact ⟨hpw s List.mem_cons_self, hs_sub⟩

/-- **Positive-Calculus Pseudo-Width / Cut-Axiom Lower Bound (`fphp_pc_pseudowidth_lower_bound`):**
Any `PCProof m n (pcAxiomsWithCut m n A)` with pseudo-width `B` satisfying `2 * B ≤ δ / 2`,
thresholds `δ < d i ≤ n` (`2 ≤ δ`), and `w₀`-regular cut axioms `A` must satisfy
`(n + δ / 2) ^ w₀ ≤ A.length * n ^ w₀`. -/
theorem fphp_pc_pseudowidth_lower_bound {m n w₀ δ B : Nat} (hn : 0 < n) (hδ2 : 2 ≤ δ)
    {d : Fin m → Nat} (hd : ∀ i, δ < d i ∧ d i ≤ n) (hBw : 2 * B ≤ δ / 2)
    {A : List (PClause m n)}
    (hA : ∀ a ∈ A, (superHeavy d a).card = w₀ ∧ ∀ i ∉ superHeavy d a, a i = ∅)
    (P' : PCProof m n (pcAxiomsWithCut m n A)) (hPW : pcPseudoWidth d δ P' ≤ B) :
    (n + δ / 2) ^ w₀ ≤ A.length * n ^ w₀ := by
  by_contra hlt
  push Not at hlt
  let dims : Fin m → Nat := fun i => n - d i + δ / 2
  have hdims : ∀ i, dims i = n - d i + δ / 2 := fun _ => rfl
  let M : Submodule ℚ (TensorSpace dims) :=
    ⨆ a ∈ A.toFinset, pcClauseSubspace d δ dims a
  have hax : ∀ c, pcAxiomsWithCut m n A c = true → pcClauseSubspace d δ dims c ≤ M := by
    intro c hc
    simp only [pcAxiomsWithCut, Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases hc with hc_base | hc_cut
    · rw [fphpPCAxiom_subspace_bot hδ2 hd dims hc_base]
      exact bot_le
    · exact le_biSup (fun a => pcClauseSubspace d δ dims a) (List.mem_toFinset.mpr hc_cut)
  have hsteps := pcStepsValid_subspace_le hδ2 hd hdims hBw M hax [] P'.steps
    (fun _ h => nomatch h) P'.valid
    (fun s hs => (pcClausePseudoWidth_le_pcPseudoWidth d δ P' hs).trans hPW)
  have hlast_sub : pcClauseSubspace d δ dims (P'.steps.getLast P'.nonempty).clause ≤ M :=
    hsteps _ (List.getLast_mem P'.nonempty)
  rw [P'.last_nil, pcClauseSubspace_nil hn] at hlast_sub
  have hM_top : M = ⊤ := eq_top_iff.mpr hlast_sub
  have hsum_mul : (∑ a ∈ A.toFinset, Module.finrank ℚ (pcClauseSubspace d δ dims a)) *
      (n + δ / 2) ^ w₀ < Module.finrank ℚ (TensorSpace dims) * (n + δ / 2) ^ w₀ := by
    have hsum_le : (∑ a ∈ A.toFinset, Module.finrank ℚ (pcClauseSubspace d δ dims a)) *
        (n + δ / 2) ^ w₀ ≤
        ∑ a ∈ A.toFinset, Module.finrank ℚ (TensorSpace dims) * n ^ w₀ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun a ha => ?_
      have ha_mem := List.mem_toFinset.mp ha
      exact cutAxiom_finrank_le (by omega : 1 ≤ δ) hd dims hdims (hA a ha_mem).1 (hA a ha_mem).2
    have hV_pos : 0 < Module.finrank ℚ (TensorSpace dims) := by
      rw [tensorSpace_finrank]
      refine Finset.prod_pos fun i _ => ?_
      obtain ⟨_, _⟩ := hd i
      dsimp only [dims]
      omega
    have hn_pos : 0 < n ^ w₀ := pow_pos hn w₀
    calc (∑ a ∈ A.toFinset, Module.finrank ℚ (pcClauseSubspace d δ dims a)) * (n + δ / 2) ^ w₀
        ≤ A.toFinset.card * (Module.finrank ℚ (TensorSpace dims) * n ^ w₀) := by
          simpa [Finset.sum_const, smul_eq_mul] using hsum_le
      _ ≤ A.length * (Module.finrank ℚ (TensorSpace dims) * n ^ w₀) :=
          Nat.mul_le_mul_right _ (List.toFinset_card_le A)
      _ = Module.finrank ℚ (TensorSpace dims) * (A.length * n ^ w₀) := by ring
      _ < Module.finrank ℚ (TensorSpace dims) * (n + δ / 2) ^ w₀ :=
          Nat.mul_lt_mul_of_pos_left hlt hV_pos
  have hpos_pow : 0 < (n + δ / 2) ^ w₀ := pow_pos (by omega) w₀
  have hsum_lt : ∑ a ∈ A.toFinset, Module.finrank ℚ (pcClauseSubspace d δ dims a) <
      Module.finrank ℚ (TensorSpace dims) :=
    Nat.lt_of_mul_lt_mul_right hsum_mul
  exact biSup_ne_top_of_sum_finrank_lt A.toFinset (fun a => pcClauseSubspace d δ dims a)
    hsum_lt hM_top

/-! ## Section 3: Unconditional `RazborovCoreBound razborovDenseCoreConst` -/

/-- Explicit unconditional constant `4096` for Razborov's (2003) `DAGRes` core bound
(`exp(n / (4096 * (log₂ |U| + 1) ^ 2))`). -/
def razborovDenseCoreConst : Nat := 4096

/-- Elementary `Nat` binomial inequality: `a ^ q + q * a ^ (q - 1) * b ≤ (a + b) ^ q`. -/
private theorem nat_add_pow_ge (a b : Nat) :
    ∀ q : Nat, a ^ q + q * a ^ (q - 1) * b ≤ (a + b) ^ q
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
      have ih := nat_add_pow_ge a b (k + 1)
      have h1 : (a ^ (k + 1) + (k + 1) * a ^ k * b) * (a + b) ≤ (a + b) ^ (k + 2) := by
        simpa [pow_succ] using Nat.mul_le_mul_right (a + b) ih
      have h2 : a ^ (k + 2) + (k + 2) * a ^ (k + 1) * b ≤
          (a ^ (k + 1) + (k + 1) * a ^ k * b) * (a + b) := by
        have heq : (a ^ (k + 1) + (k + 1) * a ^ k * b) * (a + b) =
            (a ^ (k + 2) + (k + 2) * a ^ (k + 1) * b) + (k + 1) * a ^ k * b * b := by ring
        rw [heq]
        exact Nat.le_add_right _ _
      exact h2.trans h1

/-- Doubling amplification over `q` steps: if `n ≤ q * h`, then `2 * n ^ q ≤ (n + h) ^ q`. -/
private theorem nat_two_mul_pow_le_add_pow {n h q : Nat} (hq : 1 ≤ q) (hn : n ≤ q * h) :
    2 * n ^ q ≤ (n + h) ^ q := by
  have h1 := nat_add_pow_ge n h q
  have hpow : n ^ q = n ^ (q - 1) * n := by
    conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ]
  have h2 : n ^ q ≤ q * n ^ (q - 1) * h := by
    calc n ^ q = n ^ (q - 1) * n := hpow
      _ ≤ n ^ (q - 1) * (q * h) := Nat.mul_le_mul_left _ hn
      _ = q * n ^ (q - 1) * h := by ring
  omega

/-- Iterated exponentiation amplification: if `2 * n ^ q ≤ (n + h) ^ q` and `q * K ≤ w₀`, then
`2 ^ K * n ^ w₀ ≤ (n + h) ^ w₀`. -/
private theorem nat_pow_two_mul_pow_le_add_pow {n h q K w₀ : Nat}
    (hstep : 2 * n ^ q ≤ (n + h) ^ q) (hK : q * K ≤ w₀) :
    2 ^ K * n ^ w₀ ≤ (n + h) ^ w₀ := by
  have h1 : (2 * n ^ q) ^ K ≤ ((n + h) ^ q) ^ K := Nat.pow_le_pow_left hstep K
  rw [mul_pow, ← pow_mul, ← pow_mul] at h1
  have hrem : n ^ (w₀ - q * K) ≤ (n + h) ^ (w₀ - q * K) :=
    Nat.pow_le_pow_left (Nat.le_add_right n h) _
  have hsplit_n : n ^ w₀ = n ^ (q * K) * n ^ (w₀ - q * K) := by
    rw [← pow_add, Nat.add_sub_cancel' hK]
  have hsplit_nh : (n + h) ^ w₀ = (n + h) ^ (q * K) * (n + h) ^ (w₀ - q * K) := by
    rw [← pow_add, Nat.add_sub_cancel' hK]
  calc 2 ^ K * n ^ w₀ = (2 ^ K * n ^ (q * K)) * n ^ (w₀ - q * K) := by
        rw [hsplit_n]; ring
    _ ≤ (n + h) ^ (q * K) * (n + h) ^ (w₀ - q * K) := Nat.mul_le_mul h1 hrem
    _ = (n + h) ^ w₀ := hsplit_nh.symm

/-- **Unconditional Discharge of `RazborovCoreBound 4096` (`razborovCoreBound_proved`):**
For every `m`, `n`, duplicate-free pigeon list `U : List (Fin m)` with `n + 1 ≤ U.length`, and
every `DAGRes` refutation `π` of `fwphpOn U n`,
`2 ^ (n / (razborovDenseCoreConst * (Nat.log2 U.length + 1) ^ 2)) ≤ π.size`. -/
theorem razborovCoreBound_proved : RazborovCoreBound razborovDenseCoreConst := by
  intro m n U _hUnd hUge π
  set L := U.length
  set t := Nat.log2 L
  set E := n / (razborovDenseCoreConst * (t + 1) ^ 2)
  by_cases hsmall : n < razborovDenseCoreConst * (t + 1) ^ 2
  · have hE0 : E = 0 := Nat.div_eq_of_lt hsmall
    rw [hE0, pow_zero]
    exact π.one_le_size
  · have hlarge : razborovDenseCoreConst * (t + 1) ^ 2 ≤ n := Nat.le_of_not_lt hsmall
    by_contra hlt_size
    push Not at hlt_size
    have ht1 : 1 ≤ t + 1 := Nat.succ_pos t
    have hE1 : 1 ≤ E := by
      exact Nat.div_pos hlarge (by dsimp only [razborovDenseCoreConst]; positivity)
    have hn_pos : 0 < n := by
      have : 1 ≤ (t + 1) ^ 2 := Nat.one_le_pow 2 _ ht1
      dsimp only [razborovDenseCoreConst] at hlarge
      omega
    have hL4 : 4 ≤ L := by
      have : 1 ≤ (t + 1) ^ 2 := Nat.one_le_pow 2 _ ht1
      dsimp only [razborovDenseCoreConst] at hlarge
      omega
    set δ := n / (t + 1)
    set w₀ := δ / 76
    set q := 4 * (t + 1)
    set K := w₀ / q
    have hδ_mul : (t + 1) * δ ≤ n := Nat.mul_div_le n (t + 1)
    have hδ_lt : n < (t + 1) * (δ + 1) := Nat.lt_mul_div_succ n ht1
    have hδ4096 : 4096 * (t + 1) ≤ δ := by
      have h1 : (t + 1) * (4096 * (t + 1)) ≤ n := by
        simpa [razborovDenseCoreConst, pow_two, Nat.mul_assoc, Nat.mul_left_comm] using hlarge
      exact (Nat.le_div_iff_mul_le ht1).mpr (by simpa [Nat.mul_comm] using h1)
    have hδ3 : 3 ≤ δ := by
      have : 4096 ≤ δ := le_trans (Nat.le_mul_of_pos_right 4096 ht1) hδ4096
      omega
    have hw₀4 : 4 ≤ w₀ := by
      have h1 : 4 * 76 ≤ 4096 := by norm_num
      have h2 : 4 * 76 ≤ δ := h1.trans (le_trans (Nat.le_mul_of_pos_right 4096 ht1) hδ4096)
      exact (Nat.le_div_iff_mul_le (by norm_num)).mpr h2
    have hE_mul : E * (4096 * (t + 1) ^ 2) ≤ n := Nat.div_mul_le_self n _
    have hw_lt : δ < 76 * (w₀ + 1) := by
      simpa [Nat.mul_comm] using Nat.lt_mul_div_succ δ (by norm_num : 0 < 76)
    have hK_lt : w₀ < q * (K + 1) := by
      simpa [Nat.mul_comm] using Nat.lt_mul_div_succ w₀ (by dsimp only [q]; positivity)
    have hEK : E + 2 ≤ K := by
      have h1 : 4096 * (t + 1) ^ 2 * E ≤
          (t + 1) * (76 * (4 * (t + 1) * K + 4 * (t + 1)) + 76) := by
        calc 4096 * (t + 1) ^ 2 * E = E * (4096 * (t + 1) ^ 2) := by ring
          _ ≤ n := hE_mul
          _ ≤ (t + 1) * (δ + 1) := Nat.le_of_lt hδ_lt
          _ ≤ (t + 1) * (76 * (w₀ + 1)) := Nat.mul_le_mul_left _ hw_lt
          _ ≤ (t + 1) * (76 * (q * (K + 1)) + 76) := by
              refine Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _)
              exact Nat.mul_le_mul_left 76 (Nat.le_of_lt hK_lt)
          _ = (t + 1) * (76 * (4 * (t + 1) * K + 4 * (t + 1)) + 76) := by
              dsimp only [q]; ring
      have h2 : (t + 1) * (76 * (4 * (t + 1) * K + 4 * (t + 1)) + 76) ≤
          (t + 1) ^ 2 * (304 * K + 380) := by
        have h3 : 76 * (t + 1) ≤ 76 * (t + 1) ^ 2 := by
          rw [pow_two]
          exact Nat.mul_le_mul_left 76 (Nat.le_mul_of_pos_right _ ht1)
        calc (t + 1) * (76 * (4 * (t + 1) * K + 4 * (t + 1)) + 76)
            = 304 * (t + 1) ^ 2 * K + 304 * (t + 1) ^ 2 + 76 * (t + 1) := by ring
          _ ≤ 304 * (t + 1) ^ 2 * K + 304 * (t + 1) ^ 2 + 76 * (t + 1) ^ 2 := by omega
          _ = (t + 1) ^ 2 * (304 * K + 380) := by ring
      have h3 : (t + 1) ^ 2 * (4096 * E) ≤ (t + 1) ^ 2 * (304 * K + 380) := by
        calc (t + 1) ^ 2 * (4096 * E) = 4096 * (t + 1) ^ 2 * E := by ring
          _ ≤ (t + 1) ^ 2 * (304 * K + 380) := h1.trans h2
      have h4 : 4096 * E ≤ 304 * K + 380 :=
        Nat.le_of_mul_le_mul_left h3 (by positivity)
      omega
    have hK_le_w : K ≤ 4 * w₀ := by
      have : K ≤ w₀ := Nat.div_le_self w₀ q
      omega
    let P := (fwphpOnToPC hn_pos U π).1
    have hP_le : P.size ≤ 2 * π.size := (fwphpOnToPC hn_pos U π).2
    have hP_bound : 2 * P.size < 2 ^ (4 * w₀) := by
      have h1 : 2 * P.size < 2 ^ (E + 2) := by
        calc 2 * P.size ≤ 4 * π.size := by omega
          _ < 4 * 2 ^ E := by omega
          _ = 2 ^ (E + 2) := by rw [pow_add]; ring
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (hEK.trans hK_le_w))
    obtain ⟨d, A, P', hd, hAlen, hAreg, hPW⟩ :=
      fphp_pc_filter_to_low_pseudowidth hn_pos hL4 (by omega : 2 ≤ δ) hδ_mul hw₀4 P hP_bound
    have hBw : 2 * (19 * w₀) ≤ δ / 2 := by
      have hdiv : 76 * (δ / 76) ≤ δ := Nat.mul_div_le δ 76
      dsimp only [w₀]
      omega
    have h_lb := fphp_pc_pseudowidth_lower_bound hn_pos (by omega : 2 ≤ δ) hd hBw hAreg P' hPW
    have hnq : n ≤ q * (δ / 2) := by
      have h1 : δ + 1 ≤ 4 * (δ / 2) := by omega
      calc n ≤ (t + 1) * (δ + 1) := Nat.le_of_lt hδ_lt
        _ ≤ (t + 1) * (4 * (δ / 2)) := Nat.mul_le_mul_left _ h1
        _ = q * (δ / 2) := by dsimp only [q]; ring
    have hstep := nat_two_mul_pow_le_add_pow (by dsimp only [q]; omega : 1 ≤ q) hnq
    have hamp := nat_pow_two_mul_pow_le_add_pow hstep (Nat.mul_div_le w₀ q)
    have hA_lt : A.length < 2 ^ K := by
      have h1 : P.size < 2 ^ (E + 1) := by
        calc P.size ≤ 2 * π.size := hP_le
          _ < 2 * 2 ^ E := by omega
          _ = 2 ^ (E + 1) := by rw [pow_succ']
      exact lt_of_le_of_lt hAlen
        (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h_ub : A.length * n ^ w₀ < (n + δ / 2) ^ w₀ := by
      calc A.length * n ^ w₀ < 2 ^ K * n ^ w₀ :=
            Nat.mul_lt_mul_of_pos_right hA_lt (pow_pos hn_pos w₀)
        _ ≤ (n + δ / 2) ^ w₀ := hamp
    exact absurd h_lb (Nat.not_le_of_lt h_ub)

end PNP.RazborovMatroidTensorCoreBoundTheorem
