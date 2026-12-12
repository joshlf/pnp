/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import PNP.AJR15NoncommUniqueFactAndDerivCore
import PNP.RazShpilkaDeterministicNCPIT

/-!
# Homogeneous Factorization, Partial-Derivative PIT Equivalence, and Black-Box Matrix Queries (`AJR15`)

This module mechanizes Sections 2.2–2.3 and Section 3 (`Lemma 3.3`, `Theorem 3.4`) of V. Arvind,
Pushkar S. Joglekar, and Gaurav Rattan, *"On the Complexity of Noncommutative Polynomial
Factorization"*, *MFCS 2015* (`doi:10.1007/978-3-662-48054-0_4`) / *Information and Computation*
262 (2018):252–263 (`doi:10.1016/j.ic.2018.05.009`; `arXiv:1501.00671v1`,
`doi:10.48550/arXiv.1501.00671`; ECCC `TR15-004`):

1. **Section 1 — Position-Indexed Homogeneous Lifting (`Lemma 3.3`, `Theorem 3.4`, `[AJR15-E4]`):**
   Position-indexed lift `liftHomogSlice`, projection `projectPos`, factor layer-alignment
   (`factors_of_layerAligned`), slice projection injectivity (`liftHomogSlice_projectPos`),
   `Lemma 3.3` irreducibility correspondence, and `Theorem 3.4` unique homogeneous factorization.
2. **Section 2 — White-Box `HomogNCABP` Operations and PIT Equivalence (`Theorems 2.7–2.9`):**
   Left/right derivative product partitions (`leftDeriv_mul_partition`, `rightDeriv_mul_partition`),
   width-`W`-preserving `HomogNCABP` operations (`abpSubstVarZero`, `abpLeftDeriv`, `abpRightDeriv`,
   `abpLiftHomog`) wired to `razShpilkaZeroTest`, repaired `Theorem 2.7` (`[AJR15-E2a]`), repaired
   `Theorem 2.8` inclusive `1 ≤ a ≤ b ≤ d` extraction (`[AJR15-E2b]` + `f = x_0 x_1` falsification),
   and `Theorem 2.9` PIT ↔ variable-disjoint factoring equivalence (`f + y z`).
3. **Section 3 — Black-Box Matrix Derivatives (`Lemmas 2.12–2.13`, `[AJR15-E3]`) and `Theorem 2.10`:**
   Superdiagonal path-product evaluation (`evalWordMat_superdiagBlockMat`), repaired `Lemma 2.13`
   (`k ≤ j ≤ D`) + `[AJR15-E3]` triple-bug falsification over `ℚ, 𝔽_2, 𝔽_3, 𝔽_5`, unified 3-zone
   single-query mixed/right derivative matrix `mixedDerivQueryMat`, and `Theorem 2.10`.
-/

set_option autoImplicit false

namespace PNP.AJR15NoncommPartialDerivPITCore

open scoped BigOperators
open Matrix PNP.Nisan91NonCommABPCore PNP.RazShpilkaDeterministicNCPIT PNP.AJR15NoncommUniqueFactAndDerivCore
open PNP.NonCommutativeFormulaAndABP hiding NCPoly NCMonomial

/-! ## Section 1: Position-Indexed Homogeneous Lifting (`Lemma 3.3`, `Theorem 3.4`, `[AJR15-E4]`) -/

section HomogeneousFactorization
/-- Encode `(i : Fin n, j : Fin d)` into the flattened index `i * d + j : Fin (n * d)`. -/
def posVar {n d : Nat} (i : Fin n) (j : Fin d) : Fin (n * d) :=
  ⟨i.val * d + j.val, by
    have h1 : i.val * d + j.val < (i.val + 1) * d := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right d i.isLt)⟩
/-- Extract the base variable index `i : Fin n` from `p : Fin (n * d)`. -/
def posVarVar {n d : Nat} (_hd : 0 < d) (p : Fin (n * d)) : Fin n :=
  ⟨p.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ p.isLt)⟩
/-- Extract the position/layer index `j : Fin d` from `p : Fin (n * d)`. -/
def posVarLayer {n d : Nat} (hd : 0 < d) (p : Fin (n * d)) : Fin d :=
  ⟨p.val % d, Nat.mod_lt p.val hd⟩
/-- Decoding `posVarVar` recovers `i`. -/
@[simp] theorem posVarVar_posVar {n d : Nat} (hd : 0 < d) (i : Fin n) (j : Fin d) :
    posVarVar hd (posVar i j) = i := by
  apply Fin.ext; simp only [posVarVar, posVar]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
/-- Decoding `posVarLayer` recovers `j`. -/
@[simp] theorem posVarLayer_posVar {n d : Nat} (hd : 0 < d) (i : Fin n) (j : Fin d) :
    posVarLayer hd (posVar i j) = j := by
  apply Fin.ext; simp only [posVarLayer, posVar]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
/-- Reassembling `posVar` from `(posVarVar, posVarLayer)` is the identity. -/
@[simp] theorem posVar_eta {n d : Nat} (hd : 0 < d) (p : Fin (n * d)) :
    posVar (posVarVar hd p) (posVarLayer hd p) = p := by
  apply Fin.ext; simp only [posVar, posVarVar, posVarLayer]; rw [Nat.mul_comm]; exact Nat.div_add_mod p.val d
/-- Lift word `w : List (Fin n)` starting at layer offset `s` into `List (Fin (n * d))`. -/
def liftWordPos {n : Nat} (d s : Nat) (w : List (Fin n)) (hw : s + w.length ≤ d) : List (Fin (n * d)) :=
  List.ofFn fun r : Fin w.length => posVar (w[r.val]) ⟨s + r.val, by omega⟩
/-- Length of `liftWordPos` equals `w.length`. -/
@[simp] theorem liftWordPos_length {n : Nat} (d s : Nat) (w : List (Fin n)) (hw : s + w.length ≤ d) :
    (liftWordPos d s w hw).length = w.length := by simp [liftWordPos]
/-- `liftWordPos` is independent of its bound proof `hw`. -/
theorem liftWordPos_congr {n d s : Nat} {w₁ w₂ : List (Fin n)} (h : w₁ = w₂)
    (hw₁ : s + w₁.length ≤ d) (hw₂ : s + w₂.length ≤ d) :
    liftWordPos d s w₁ hw₁ = liftWordPos d s w₂ hw₂ := by subst h; rfl
/-- Projection `posVarVar hd` maps `liftWordPos d s w hw` back to `w`. -/
theorem map_posVarVar_liftWordPos {n : Nat} {d s : Nat} (hd : 0 < d) (w : List (Fin n))
    (hw : s + w.length ≤ d) : (liftWordPos d s w hw).map (posVarVar hd) = w :=
  List.ext_getElem (by simp [liftWordPos]) fun _ _ _ => by simp [liftWordPos]
/-- Layer-alignment predicate on slice `[s, s+k)` (`[AJR15-E4]`): every nonzero monomial `w'` has length `k` and
position `r` carries layer `s + r`. -/
def IsLayerAligned {F : Type*} [Semiring F] {n d : Nat} (hd : 0 < d) (s k : Nat) (g' : NCPoly F (n * d)) : Prop :=
  ∀ w' ∈ ncMonSupport g', w'.length = k ∧
    ∀ (r : Nat) (hr : r < w'.length), (posVarLayer hd w'[r]).val = s + r
/-- Every layer-aligned polynomial is both homogeneous of degree `k` and multilinear. -/
theorem IsLayerAligned.isHomog_and_multilinear {F : Type*} [Semiring F] {n d s k : Nat} {hd : 0 < d}
    {g' : NCPoly F (n * d)} (h : IsLayerAligned hd s k g') : IsHomogNCPoly k g' ∧ IsMultilinearNCPoly g' := by
  refine ⟨fun w' hw' => (h w' ((mem_ncMonSupport_iff w' g').mpr hw')).1, fun w' hw' => ?_⟩
  rw [List.nodup_iff_injective_getElem]; intro r₁ r₂ heq; apply Fin.ext
  have hlay := congrArg (fun p => (posVarLayer hd p).val) heq
  rw [(h w' hw').2 r₁.val r₁.isLt, (h w' hw').2 r₂.val r₂.isLt] at hlay; omega
/-- Every word in a layer-aligned slice `[s, s+k)` is uniquely determined by its projection. -/
theorem layerAligned_word_eq_lift {n d s k : Nat} (hd : 0 < d) (hsk : s + k ≤ d)
    {w' : List (Fin (n * d))} (hlen : w'.length = k)
    (hlay : ∀ (r : Nat) (hr : r < w'.length), (posVarLayer hd w'[r]).val = s + r) :
    w' = liftWordPos d s (w'.map (posVarVar hd)) (by simp [hlen, hsk]) := by
  refine List.ext_getElem (by simp) fun r h1 _ => ?_
  simp only [liftWordPos, List.getElem_ofFn, List.getElem_map]
  have hlayer : (⟨s + r, by omega⟩ : Fin d) = posVarLayer hd w'[r] := Fin.ext (hlay r h1).symm
  rw [hlayer, posVar_eta]
/-- Position-indexed lift of a degree-`k` slice at layer offset `s` (`s + k ≤ d`). -/
noncomputable def liftHomogSlice {F : Type*} [Semiring F] {n : Nat} (d s k : Nat) (hsk : s + k ≤ d)
    (f : NCPoly F n) : NCPoly F (n * d) := by
  classical
  exact ∑ w ∈ ncMonSupport f,
    if hw : w.length = k then ncMonomial (liftWordPos d s w (by omega)) (ncCoeff w f) else 0
/-- Full position-indexed lift `f ↦ f'` of a degree-`d` homogeneous polynomial (`Lemma 3.3`). -/
noncomputable def liftHomog {F : Type*} [Semiring F] {n : Nat} (d : Nat) (f : NCPoly F n) :
    NCPoly F (n * d) := liftHomogSlice d 0 d (by omega) f
/-- Projection algebra homomorphism `φ(x_{i,j}) = x_i` (`projectPos`). -/
noncomputable def projectPos {F : Type*} [CommSemiring F] {n d : Nat} (hd : 0 < d) :
    NCPoly F (n * d) →ₐ[F] NCPoly F n := renameNCPoly (posVarVar hd)
/-- Action of `projectPos` on `ncMonomial w' c`. -/
theorem projectPos_ncMonomial {F : Type*} [CommSemiring F] {n d : Nat} (hd : 0 < d)
    (w' : List (Fin (n * d))) (c : F) :
    projectPos hd (ncMonomial w' c) = ncMonomial (w'.map (posVarVar hd)) c := by
  change renameNCPoly (posVarVar hd) (MonoidAlgebra.single (FreeMonoid.ofList w') c) = _
  rw [renameNCPoly_single]; rfl
/-- Exact coefficient of a lifted word in `liftHomogSlice`. -/
theorem ncCoeff_liftHomogSlice {F : Type*} [Semiring F] {n d s k : Nat} (hd : 0 < d) (hsk : s + k ≤ d)
    (f : NCPoly F n) (w : List (Fin n)) (hw : w.length = k) (hw_le : s + w.length ≤ d) :
    ncCoeff (liftWordPos d s w hw_le) (liftHomogSlice d s k hsk f) = ncCoeff w f := by
  classical
  simp only [liftHomogSlice, ncCoeff_sum]
  have hinj : ∀ (u : List (Fin n)) (hu : s + u.length ≤ d),
      liftWordPos d s u hu = liftWordPos d s w hw_le → u = w := fun u hu heq => by
    have := congrArg (List.map (posVarVar hd)) heq
    rwa [map_posVarVar_liftWordPos hd, map_posVarVar_liftWordPos hd] at this
  rw [Finset.sum_eq_single w]
  · simp [hw]
  · intro u _ hne; split_ifs with hu
    · have hne_lw : liftWordPos d s u (by omega) ≠ liftWordPos d s w hw_le := fun h => hne (hinj u _ h)
      simp [hne_lw]
    · simp
  · intro hnot
    have hz : ncCoeff w f = 0 := by by_contra hne; exact hnot ((mem_ncMonSupport_iff w f).mpr hne)
    simp [hw, hz]
/-- `liftHomogSlice` always produces a layer-aligned polynomial on `[s, s+k)`. -/
theorem liftHomogSlice_isLayerAligned {F : Type*} [Semiring F] {n d s k : Nat} (hd : 0 < d)
    (hsk : s + k ≤ d) (f : NCPoly F n) : IsLayerAligned hd s k (liftHomogSlice d s k hsk f) := by
  classical
  intro w' hw'; rw [mem_ncMonSupport_iff, liftHomogSlice, ncCoeff_sum] at hw'
  have hex : ∃ u ∈ ncMonSupport f, ncCoeff w' (if hu : u.length = k then
      ncMonomial (liftWordPos d s u (by omega)) (ncCoeff u f) else 0) ≠ 0 := by
    by_contra hall; exact hw' (Finset.sum_eq_zero fun u hu => by by_contra hne; exact hall ⟨u, hu, hne⟩)
  rcases hex with ⟨u, _, hu_ne⟩; split_ifs at hu_ne with hlen
  · rw [ncCoeff_ncMonomial] at hu_ne; split_ifs at hu_ne with heq
    · subst heq; exact ⟨by simp [hlen], fun _ _ => by simp [liftWordPos]⟩
    · exact absurd rfl hu_ne
  · exact absurd (ncCoeff_zero w') hu_ne
/-- `projectPos` is a left inverse to `liftHomogSlice` on homogeneous degree-`k` polynomials. -/
theorem projectPos_liftHomogSlice {F : Type*} [CommSemiring F] {n d s k : Nat} (hd : 0 < d)
    (hsk : s + k ≤ d) {f : NCPoly F n} (hf : IsHomogNCPoly k f) :
    projectPos hd (liftHomogSlice d s k hsk f) = f := by
  classical
  conv_rhs => rw [ncPoly_eq_sum_ncMonSupport f]
  simp only [liftHomogSlice, map_sum]; refine Finset.sum_congr rfl fun w hw => ?_
  have hlen : w.length = k := hf w ((mem_ncMonSupport_iff w f).mp hw)
  simp only [hlen, ↓reduceDIte, projectPos_ncMonomial, map_posVarVar_liftWordPos hd]
/-- **`[AJR15-E4]` Projection Injectivity on Layer-Aligned Slices (`liftHomogSlice_projectPos`):** Lifting the
projection of any layer-aligned `g'` on `[s, s+k)` recovers `g'` identically. -/
theorem liftHomogSlice_projectPos {F : Type*} [CommSemiring F] {n d s k : Nat} (hd : 0 < d)
    (hsk : s + k ≤ d) {g' : NCPoly F (n * d)} (hg' : IsLayerAligned hd s k g') :
    liftHomogSlice d s k hsk (projectPos hd g') = g' := by
  apply ncCoeff_ext; intro w'
  by_cases hform : w'.length = k ∧ ∀ (r : Nat) (hr : r < w'.length), (posVarLayer hd w'[r]).val = s + r
  · rcases hform with ⟨hlen, hlay⟩
    have hw'_eq := layerAligned_word_eq_lift hd hsk hlen hlay
    have hL_eq : ncCoeff w' (liftHomogSlice d s k hsk (projectPos hd g')) =
        ncCoeff (w'.map (posVarVar hd)) (projectPos hd g') := by
      conv_lhs => rw [hw'_eq]
      exact ncCoeff_liftHomogSlice hd hsk (projectPos hd g') (w'.map (posVarVar hd))
        (by simp [hlen]) (by simp [hlen, hsk])
    rw [hL_eq]; conv_lhs => rw [ncPoly_eq_sum_ncMonSupport g']; rw [map_sum, ncCoeff_sum]
    have hinj : ∀ u' ∈ ncMonSupport g', u'.map (posVarVar hd) = w'.map (posVarVar hd) → u' = w' :=
      fun u' hu' hmeq => (layerAligned_word_eq_lift hd hsk (hg' u' hu').1 (hg' u' hu').2).trans
        ((liftWordPos_congr hmeq _ _).trans hw'_eq.symm)
    rw [Finset.sum_eq_single w']
    · rw [projectPos_ncMonomial, ncCoeff_ncMonomial]; simp
    · intro u' hu' hne; rw [projectPos_ncMonomial, ncCoeff_ncMonomial]
      have hne_m : u'.map (posVarVar hd) ≠ w'.map (posVarVar hd) := fun hm => hne (hinj u' hu' hm)
      simp [hne_m]
    · intro hnot
      have hz : ncCoeff w' g' = 0 := by by_contra h; exact hnot ((mem_ncMonSupport_iff _ _).mpr h)
      rw [projectPos_ncMonomial, ncCoeff_ncMonomial]; simp [hz]
  · have hL : ncCoeff w' (liftHomogSlice d s k hsk (projectPos hd g')) = 0 := by
      by_contra hne; exact hform (liftHomogSlice_isLayerAligned hd hsk (projectPos hd g') w'
        ((mem_ncMonSupport_iff w' _).mpr hne))
    have hR : ncCoeff w' g' = 0 := by
      by_contra hne; exact hform (hg' w' ((mem_ncMonSupport_iff w' g').mpr hne))
    rw [hL, hR]
/-- Projection of a layer-aligned degree-`k` polynomial is homogeneous of degree `k` and nonzero. -/
theorem projectPos_isHomog_and_ne_zero_of_layerAligned {F : Type*} [CommSemiring F] {n d s k : Nat}
    (hd : 0 < d) (hsk : s + k ≤ d) {g' : NCPoly F (n * d)} (hg' : IsLayerAligned hd s k g') :
    IsHomogNCPoly k (projectPos hd g') ∧ (g' ≠ 0 → projectPos hd g' ≠ 0) := by
  refine ⟨fun w hw => ?_, fun hne h0 => hne ?_⟩
  · rw [ncPoly_eq_sum_ncMonSupport g', map_sum, ncCoeff_sum] at hw
    have hex : ∃ u' ∈ ncMonSupport g',
        ncCoeff w (projectPos hd (ncMonomial u' (ncCoeff u' g'))) ≠ 0 := by
      by_contra hall; exact hw (Finset.sum_eq_zero fun u' hu' => by by_contra hne; exact hall ⟨u', hu', hne⟩)
    rcases hex with ⟨u', hu', hne⟩; rw [projectPos_ncMonomial, ncCoeff_ncMonomial] at hne
    split_ifs at hne with heq
    · rw [← heq, List.length_map]; exact (hg' u' hu').1
    · exact absurd rfl hne
  · have hrec := liftHomogSlice_projectPos hd hsk hg'
    rw [h0] at hrec; exact hrec.symm.trans (by simp [liftHomogSlice])
/-- **`[AJR15-E4]` Layer-Alignment & Homogeneity of Factors (`factors_of_layerAligned`):** If `f' ≠ 0` is
layer-aligned on `[s, s+k)` and `f' = g' * h'`, then `g'` is layer-aligned on `[s, s + ncDeg g')` and `h'` is
layer-aligned on `[s + ncDeg g', s + k)`. -/
theorem factors_of_layerAligned {F : Type*} [Field F] {n d s k : Nat} {hd : 0 < d}
    {f' g' h' : NCPoly F (n * d)} (hf'_ne : f' ≠ 0) (hf' : IsLayerAligned hd s k f') (heq : f' = g' * h') :
    IsLayerAligned hd s (ncDeg g') g' ∧ IsLayerAligned hd (s + ncDeg g') (ncDeg h') h' ∧
    ncDeg g' + ncDeg h' = k := by
  have hg'_ne : g' ≠ 0 := fun h0 => hf'_ne (by rw [heq, h0, zero_mul])
  have hh'_ne : h' ≠ 0 := fun h0 => hf'_ne (by rw [heq, h0, mul_zero])
  have ⟨hf'_hom, hf'_ml⟩ := hf'.isHomog_and_multilinear
  have ⟨hg'_hom, hh'_hom⟩ := isHomog_of_mul_isHomog hg'_ne hh'_ne (heq ▸ hf'_hom)
  have hdisj := lemma3_1_multilinear_factor_varDisjoint hf'_ml heq
  have hsum : ncDeg g' + ncDeg h' = k := by
    rw [← ncDeg_mul hg'_ne hh'_ne, ← heq, ncDeg_of_isHomog hf'_hom hf'_ne]
  obtain ⟨u₀, hu₀⟩ := (ncMonSupport_nonempty_iff g').mpr hg'_ne
  obtain ⟨v₀, hv₀⟩ := (ncMonSupport_nonempty_iff h').mpr hh'_ne
  refine ⟨fun u hu => ⟨hg'_hom u ((mem_ncMonSupport_iff u g').mp hu), fun r hr => ?_⟩,
    fun v hv => ⟨hh'_hom v ((mem_ncMonSupport_iff v h').mp hv), fun r hr => ?_⟩, hsum⟩
  · have huv : u ++ v₀ ∈ ncMonSupport f' :=
      heq ▸ (lemma2_3_varDisjoint_monSupport hdisj _).mpr ⟨u, hu, v₀, hv₀, rfl⟩
    have hv₀len := hh'_hom v₀ ((mem_ncMonSupport_iff v₀ h').mp hv₀)
    have hlay := (hf' (u ++ v₀) huv).2 r (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hr] at hlay
  · have hu₀len : u₀.length = ncDeg g' := hg'_hom u₀ ((mem_ncMonSupport_iff u₀ g').mp hu₀)
    have huv : u₀ ++ v ∈ ncMonSupport f' :=
      heq ▸ (lemma2_3_varDisjoint_monSupport hdisj _).mpr ⟨u₀, hu₀, v, hv, rfl⟩
    have hlay := (hf' (u₀ ++ v) huv).2 (u₀.length + r) (by rw [List.length_append]; omega)
    simp only [List.getElem_append_right (Nat.le_add_right u₀.length r), Nat.add_sub_cancel_left] at hlay; omega
/-- Multiplicativity of `liftHomogSlice` on products of homogeneous polynomials. -/
theorem liftHomogSlice_mul {F : Type*} [CommSemiring F] {n d s k₁ k₂ : Nat} (hd : 0 < d)
    (hsk : s + (k₁ + k₂) ≤ d) {g h : NCPoly F n} (hg : IsHomogNCPoly k₁ g) (hh : IsHomogNCPoly k₂ h) :
    liftHomogSlice d s (k₁ + k₂) hsk (g * h) =
      liftHomogSlice d s k₁ (by omega) g * liftHomogSlice d (s + k₁) k₂ (by omega) h := by
  have hprod_align : IsLayerAligned hd s (k₁ + k₂)
      (liftHomogSlice d s k₁ (by omega) g * liftHomogSlice d (s + k₁) k₂ (by omega) h) := by
    intro w' hw'; rw [mem_ncMonSupport_iff, ncCoeff_mul] at hw'
    have hex : ∃ t : Fin (w'.length + 1),
        ncCoeff (w'.take t.val) (liftHomogSlice d s k₁ (by omega) g) *
        ncCoeff (w'.drop t.val) (liftHomogSlice d (s + k₁) k₂ (by omega) h) ≠ 0 := by
      by_contra hall; exact hw' (Finset.sum_eq_zero fun t _ => by by_contra hne; exact hall ⟨t, hne⟩)
    rcases hex with ⟨t, ht⟩
    have h1 := liftHomogSlice_isLayerAligned (s := s) (k := k₁) hd (by omega) g (w'.take t.val)
      ((mem_ncMonSupport_iff _ _).mpr fun hz => ht (by rw [hz, zero_mul]))
    have h2 := liftHomogSlice_isLayerAligned (s := s + k₁) (k := k₂) hd (by omega) h (w'.drop t.val)
      ((mem_ncMonSupport_iff _ _).mpr fun hz => ht (by rw [hz, mul_zero]))
    have hlen1 := h1.1; have hlen2 := h2.1; have ht_le : t.val ≤ w'.length := Nat.le_of_lt_succ t.isLt
    have ht_k1 : t.val = k₁ := by rw [List.length_take, Nat.min_eq_left ht_le] at hlen1; exact hlen1
    have hw_len : w'.length = k₁ + k₂ := by rw [List.length_drop] at hlen2; omega
    refine ⟨hw_len, fun r hr => ?_⟩
    by_cases hr1 : r < t.val
    · have hlay := h1.2 r (by rw [List.length_take]; omega); rwa [List.getElem_take] at hlay
    · have hlay := h2.2 (r - t.val) (by rw [List.length_drop]; omega)
      simp only [List.getElem_drop, Nat.add_sub_of_le (by omega : t.val ≤ r)] at hlay; omega
  have hproj : projectPos hd
      (liftHomogSlice d s k₁ (by omega) g * liftHomogSlice d (s + k₁) k₂ (by omega) h) = g * h := by
    rw [map_mul, projectPos_liftHomogSlice hd (s := s) (k := k₁) (by omega) hg,
      projectPos_liftHomogSlice hd (s := s + k₁) (k := k₂) (by omega) hh]
  rw [← hproj]; exact liftHomogSlice_projectPos hd hsk hprod_align
/-- Nonzero layer-aligned `g'` on `[s, s+k)` is irreducible iff `projectPos hd g'` is irreducible. -/
theorem layerAligned_irred_iff_projectPos {F : Type*} [Field F] {n d s k : Nat} (hd : 0 < d)
    (hsk : s + k ≤ d) {g' : NCPoly F (n * d)} (hg'_ne : g' ≠ 0) (hg'_al : IsLayerAligned hd s k g') :
    IsNCIrreducible g' ↔ IsNCIrreducible (projectPos hd g') := by
  have hproj_lift := liftHomogSlice_projectPos hd hsk hg'_al
  obtain ⟨hg_hom, hne_fn⟩ := projectPos_isHomog_and_ne_zero_of_layerAligned hd hsk hg'_al
  have hg_ne := hne_fn hg'_ne
  have hg'_deg := ncDeg_of_isHomog hg'_al.isHomog_and_multilinear.1 hg'_ne
  have hg_deg := ncDeg_of_isHomog hg_hom hg_ne
  constructor
  · intro ⟨hk_pos, hno⟩; refine ⟨by omega, fun a b ⟨hab, ha_pos, hb_pos⟩ => ?_⟩
    have ha_ne : a ≠ 0 := fun h0 => by subst h0; simp at ha_pos
    have hb_ne : b ≠ 0 := fun h0 => by subst h0; simp at hb_pos
    obtain ⟨ha_hom, hb_hom⟩ := isHomog_of_mul_isHomog ha_ne hb_ne (hab ▸ hg_hom)
    have hsum : ncDeg a + ncDeg b = k := by rw [← ncDeg_mul ha_ne hb_ne, ← hab, hg_deg]
    let a' := liftHomogSlice d s (ncDeg a) (by omega) a
    let b' := liftHomogSlice d (s + ncDeg a) (ncDeg b) (by omega) b
    have hmul' : g' = a' * b' := by
      have h1 := liftHomogSlice_mul hd (s := s) (k₁ := ncDeg a) (k₂ := ncDeg b) (by omega) ha_hom hb_hom
      have h2 : liftHomogSlice d s (ncDeg a + ncDeg b) (by omega) (a * b) = g' := by
        have hpeq : a * b = projectPos hd g' := hab.symm; subst hsum; rw [hpeq]; exact hproj_lift
      exact h2.symm.trans h1
    have ha'_ne : a' ≠ 0 := fun h0 => ha_ne (by
      have hp := projectPos_liftHomogSlice hd (s := s) (k := ncDeg a) (by omega) ha_hom
      change projectPos hd a' = a at hp; rw [h0, map_zero] at hp; exact hp.symm)
    have hb'_ne : b' ≠ 0 := fun h0 => hb_ne (by
      have hp := projectPos_liftHomogSlice hd (s := s + ncDeg a) (k := ncDeg b) (by omega) hb_hom
      change projectPos hd b' = b at hp; rw [h0, map_zero] at hp; exact hp.symm)
    have ha'_deg : ncDeg a' = ncDeg a := ncDeg_of_isHomog
      (liftHomogSlice_isLayerAligned (s := s) (k := ncDeg a) hd (by omega) a).isHomog_and_multilinear.1 ha'_ne
    have hb'_deg : ncDeg b' = ncDeg b := ncDeg_of_isHomog
      (liftHomogSlice_isLayerAligned (s := s + ncDeg a) (k := ncDeg b) hd (by omega) b).isHomog_and_multilinear.1 hb'_ne
    exact hno a' b' ⟨hmul', by omega, by omega⟩
  · intro ⟨hk_pos, hno⟩; refine ⟨by omega, fun a' b' ⟨hab', ha'_pos, hb'_pos⟩ => ?_⟩
    obtain ⟨ha'_al, hb'_al, _⟩ := factors_of_layerAligned hg'_ne hg'_al hab'
    obtain ⟨ha_hom, ha_ne_fn⟩ := projectPos_isHomog_and_ne_zero_of_layerAligned hd (by omega) ha'_al
    obtain ⟨hb_hom, hb_ne_fn⟩ := projectPos_isHomog_and_ne_zero_of_layerAligned hd (by omega) hb'_al
    exact hno (projectPos hd a') (projectPos hd b') ⟨by rw [hab', map_mul],
      by rw [ncDeg_of_isHomog ha_hom (ha_ne_fn fun h0 => by subst h0; simp at ha'_pos)]; exact ha'_pos,
      by rw [ncDeg_of_isHomog hb_hom (hb_ne_fn fun h0 => by subst h0; simp at hb'_pos)]; exact hb'_pos⟩
/-- **Lemma 3.3(a) (AJR '15, Irreducibility Correspondence):** For nonzero homogeneous degree-`d` (`d > 0`) `f`,
`liftHomog d f` is variable-disjoint irreducible iff `f` is irreducible (`IsNCIrreducible f`). -/
theorem lemma3_3_homog_lift_irred_iff {F : Type*} [Field F] {n d : Nat} (hd : 0 < d) {f : NCPoly F n}
    (hf : f ≠ 0) (hf_hom : IsHomogNCPoly d f) : IsVarDisjointIrreducible (liftHomog d f) ↔ IsNCIrreducible f := by
  have halign : IsLayerAligned hd 0 d (liftHomog d f) :=
    liftHomogSlice_isLayerAligned hd (s := 0) (k := d) (by omega) f
  have hproj : projectPos hd (liftHomog d f) = f :=
    projectPos_liftHomogSlice hd (s := 0) (k := d) (by omega) hf_hom
  have hf'_ne : liftHomog d f ≠ 0 := fun h0 => hf (by rw [← hproj, h0, map_zero])
  rw [← isNCIrreducible_iff_varDisjoint_of_multilinear halign.isHomog_and_multilinear.2,
    layerAligned_irred_iff_projectPos hd (by omega) hf'_ne halign, hproj]
/-- Recursive position-indexed lift of a homogeneous factor list at layer offset `s`. -/
noncomputable def liftFactorList {F : Type*} [Semiring F] {n : Nat} (d : Nat) :
    (s : Nat) → (fs : List (NCPoly F n)) → (s + (fs.map ncDeg).sum ≤ d) → List (NCPoly F (n * d))
  | _, [], _ => []
  | s, a :: tl, hle =>
      liftHomogSlice d s (ncDeg a) (by simp at hle; omega) a ::
        liftFactorList d (s + ncDeg a) tl (by simp at hle; omega)
/-- `liftFactorList` preserves length. -/
@[simp] theorem liftFactorList_length {F : Type*} [Semiring F] {n d s : Nat} (fs : List (NCPoly F n))
    (hle : s + (fs.map ncDeg).sum ≤ d) : (liftFactorList d s fs hle).length = fs.length := by
  induction fs generalizing s with | nil => rfl | cons _ _ ih => simp [liftFactorList, ih]
/-- `liftFactorList` lifts an irreducible homogeneous factorization to an irreducible factorization of
`liftHomogSlice`, whose projection recovers the original list. -/
theorem liftFactorList_spec {F : Type*} [Field F] {n d : Nat} (hd : 0 < d) :
    ∀ (fs : List (NCPoly F n)) (s : Nat) (hle : s + (fs.map ncDeg).sum ≤ d),
      (∀ g ∈ fs, IsNCIrreducible g) → (∀ g ∈ fs, IsHomogNCPoly (ncDeg g) g) →
      (liftFactorList d s fs hle).prod = liftHomogSlice d s (fs.map ncDeg).sum hle fs.prod ∧
      (∀ g' ∈ liftFactorList d s fs hle, IsNCIrreducible g') ∧
      (liftFactorList d s fs hle).map (projectPos hd) = fs := by
  intro fs; induction fs with
  | nil =>
    intro s hle _ _; refine ⟨?_, by simp [liftFactorList], rfl⟩
    have hsupp1 : ncMonSupport (1 : NCPoly F n) = {[]} := by
      ext w; rw [mem_ncMonSupport_iff, ncCoeff_one, Finset.mem_singleton]
      by_cases hw : w = [] <;> simp [hw]
    simp only [liftFactorList, List.prod_nil, List.map_nil, List.sum_nil, liftHomogSlice, hsupp1,
      Finset.sum_singleton, List.length_nil, ↓reduceDIte, ncCoeff_one, ↓reduceIte]
    rw [ncPoly_one_eq_ncConst]; simp [liftWordPos, ncConst]
  | cons a tl ih =>
    intro s hle hirr hhom; have ha_hom := hhom a List.mem_cons_self
    have ha_ne : a ≠ 0 := fun h0 => by have := (hirr a List.mem_cons_self).1; rw [h0] at this; simp at this
    have htl_hom := isHomogNCPoly_listProd tl fun g hg => hhom g (List.mem_cons_of_mem a hg)
    obtain ⟨hprod_tl, hirr_tl, hproj_tl⟩ := ih (s + ncDeg a) (by simp at hle; omega)
      (fun g hg => hirr g (List.mem_cons_of_mem a hg)) (fun g hg => hhom g (List.mem_cons_of_mem a hg))
    let a' := liftHomogSlice d s (ncDeg a) (by simp at hle; omega) a
    have ha'_proj : projectPos hd a' = a := projectPos_liftHomogSlice hd (by simp at hle; omega) ha_hom
    have ha'_ne : a' ≠ 0 := fun h0 => ha_ne (by rw [← ha'_proj, h0, map_zero])
    have ha'_irr : IsNCIrreducible a' := (layerAligned_irred_iff_projectPos hd (by simp at hle; omega) ha'_ne
        (liftHomogSlice_isLayerAligned hd (by simp at hle; omega) a)).mpr
        (ha'_proj.symm ▸ hirr a List.mem_cons_self)
    refine ⟨?_, fun g' hg' => ?_, by simp [liftFactorList, a', ha'_proj, hproj_tl]⟩
    · simp only [liftFactorList, List.prod_cons, hprod_tl, List.map_cons, List.sum_cons]
      exact (liftHomogSlice_mul hd (by simp at hle; omega) ha_hom htl_hom).symm
    · rcases List.mem_cons.mp hg' with rfl | hgtl <;> [exact ha'_irr; exact hirr_tl g' hgtl]
/-- **Lemma 3.3(b) & Theorem 3.4 (Homogeneous Unique Factorization, AJR '15 §3):** Projecting any
variable-disjoint irreducible factorization of `liftHomog d f` yields an irreducible homogeneous factorization
of `f`; every nonzero homogeneous polynomial `f` has a unique (up to nonzero scalars) factorization into general
irreducibles, all homogeneous. -/
theorem lemma3_3_and_theorem3_4_homog_unique_factorization {F : Type*} [Field F] {n d : Nat}
    {f : NCPoly F n} (hf : f ≠ 0) (hf_hom : IsHomogNCPoly d f) :
    (∀ (hd : 0 < d) (c : F) (fs' : List (NCPoly F (n * d))),
      IsVarDisjointIrredFactorList (liftHomog d f) c fs' →
      IsNCIrredFactorList f c (fs'.map (projectPos hd)) ∧
      ∀ g ∈ fs'.map (projectPos hd), IsHomogNCPoly (ncDeg g) g) ∧
    (∃ (c : F) (fs : List (NCPoly F n)),
      IsNCIrredFactorList f c fs ∧ ∀ g ∈ fs, IsHomogNCPoly (ncDeg g) g) ∧
    (∀ (c₁ c₂ : F) (fs₁ fs₂ : List (NCPoly F n)),
      IsNCIrredFactorList f c₁ fs₁ → IsNCIrredFactorList f c₂ fs₂ →
      ∃ hlen : fs₁.length = fs₂.length,
        ∀ (i : Nat) (hi : i < fs₁.length), ∃ α : F, α ≠ 0 ∧ fs₁[i] = α • fs₂[i]'(hlen ▸ hi)) := by
  have hhom_factors : ∀ (fs : List (NCPoly F n)) (c : F) (k : Nat),
      IsNCIrredFactorList (c • fs.prod) c fs → IsHomogNCPoly k (c • fs.prod) →
      ∀ g ∈ fs, IsHomogNCPoly (ncDeg g) g := by
    intro fs; induction fs with
    | nil => intro _ _ _ _ _ hg; simp at hg
    | cons a tl ih =>
      intro c k ⟨hc, _, hirr⟩ hhom g hg
      have ha_ne : a ≠ 0 := fun h0 => by have := (hirr a List.mem_cons_self).1; rw [h0] at this; simp at this
      have htl_ne : tl.prod ≠ 0 := (ncPoly_listProd_ne_zero_and_deg tl fun y hy h0 => by
        have := (hirr y (List.mem_cons_of_mem a hy)).1; rw [h0] at this; simp at this).1
      have hhom_prod : IsHomogNCPoly k (a * tl.prod) := by
        simpa [List.prod_cons, smul_smul, inv_mul_cancel₀ hc] using isHomogNCPoly_smul c⁻¹ hhom
      obtain ⟨ha_hom, htl_hom⟩ := isHomog_of_mul_isHomog ha_ne htl_ne hhom_prod
      rcases List.mem_cons.mp hg with rfl | hgtl
      · exact ha_hom
      · exact ih 1 (ncDeg tl.prod) ⟨one_ne_zero, by simp, fun y hy => hirr y (List.mem_cons_of_mem a hy)⟩
          (by simpa using htl_hom) g hgtl
  have hpart1 : ∀ (hd : 0 < d) (c : F) (fs' : List (NCPoly F (n * d))),
      IsVarDisjointIrredFactorList (liftHomog d f) c fs' →
      IsNCIrredFactorList f c (fs'.map (projectPos hd)) ∧
      ∀ g ∈ fs'.map (projectPos hd), IsHomogNCPoly (ncDeg g) g := by
    intro hd c fs' ⟨hc, hf'_eq, hirr', _⟩
    have halign : IsLayerAligned hd 0 d (liftHomog d f) :=
      liftHomogSlice_isLayerAligned hd (s := 0) (k := d) (by omega) f
    have hproj_f : projectPos hd (liftHomog d f) = f :=
      projectPos_liftHomogSlice hd (s := 0) (k := d) (by omega) hf_hom
    have hproj_prod : f = c • (fs'.map (projectPos hd)).prod := by
      rw [← hproj_f, hf'_eq, map_smul, map_list_prod]
    have halign_list : ∀ (L : List (NCPoly F (n * d))) (s k : Nat), s + k ≤ d →
        (∀ g' ∈ L, IsVarDisjointIrreducible g') → IsLayerAligned hd s k L.prod →
        ∀ g' ∈ L, IsNCIrreducible (projectPos hd g') := by
      intro L; induction L with
      | nil => intro _ _ _ _ _ _ hg; simp at hg
      | cons a' tl' ihL =>
        intro s k hsk hL_irr hL_al g' hg'
        have ha'_ne : a' ≠ 0 := fun h0 => by
          have := (hL_irr a' List.mem_cons_self).1; rw [h0] at this; simp at this
        have htl'_ne : tl'.prod ≠ 0 := (ncPoly_listProd_ne_zero_and_deg tl' fun y hy h0 => by
          have := (hL_irr y (List.mem_cons_of_mem a' hy)).1; rw [h0] at this; simp at this).1
        obtain ⟨ha'_al, htl'_al, hsum⟩ := factors_of_layerAligned
          (by rw [List.prod_cons]; exact ncPoly_mul_ne_zero ha'_ne htl'_ne) hL_al List.prod_cons
        rcases List.mem_cons.mp hg' with rfl | hgtl'
        · exact (layerAligned_irred_iff_projectPos hd (by omega) ha'_ne ha'_al).mp
            ((isNCIrreducible_iff_varDisjoint_of_multilinear ha'_al.isHomog_and_multilinear.2).mpr
              (hL_irr g' List.mem_cons_self))
        · exact ihL (s + ncDeg a') (ncDeg tl'.prod) (by omega)
            (fun y hy => hL_irr y (List.mem_cons_of_mem a' hy)) htl'_al g' hgtl'
    have hfl : IsNCIrredFactorList f c (fs'.map (projectPos hd)) :=
      ⟨hc, hproj_prod, fun g hg => by
        rcases List.mem_map.mp hg with ⟨g', hg', rfl⟩
        exact halign_list fs' 0 d (by omega) hirr'
          (fun w' hw' => halign w' (by rw [hf'_eq, ncMonSupport_smul hc]; exact hw')) g' hg'⟩
    exact ⟨hfl, hhom_factors _ c d (hproj_prod ▸ hfl) (hproj_prod ▸ hf_hom)⟩
  refine ⟨hpart1, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · obtain ⟨c, hc, rfl⟩ := (ncDeg_eq_zero_iff hf).mp (ncDeg_of_isHomog hf_hom hf)
      exact ⟨c, [], ⟨hc, ncCoeff_ext fun _ => by simp, by simp⟩, by simp⟩
    · have hproj_f : projectPos hd (liftHomog d f) = f :=
        projectPos_liftHomogSlice hd (s := 0) (k := d) (by omega) hf_hom
      have hf'_ne : liftHomog d f ≠ 0 := fun h0 => hf (by rw [← hproj_f, h0, map_zero])
      obtain ⟨c, fs', hfl'⟩ :=
        theorem2_6_exists_varDisjoint_factorization (ncDeg (liftHomog d f)) (liftHomog d f) hf'_ne rfl
      exact ⟨c, fs'.map (projectPos hd), hpart1 hd c fs' hfl'⟩
  · intro c₁ c₂ fs₁ fs₂ h1 h2
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hnil : ∀ (c : F) (fs : List (NCPoly F n)), IsNCIrredFactorList f c fs → fs = [] := by
        intro c fs ⟨hc, hfeq, hirr⟩; cases fs with
        | nil => rfl
        | cons a tl =>
          exfalso; have hdeg0 := ncDeg_of_isHomog hf_hom hf
          have hsum := (ncPoly_listProd_ne_zero_and_deg (a :: tl) fun g hg h0 => by
            have := (hirr g hg).1; rw [h0] at this; simp at this).2
          rw [hfeq, ncDeg_smul hc, hsum] at hdeg0
          have := (hirr a List.mem_cons_self).1; simp at hdeg0; omega
      rw [hnil c₁ fs₁ h1, hnil c₂ fs₂ h2]; exact ⟨rfl, fun _ hi => by simp at hi⟩
    · have hhom1 := hhom_factors fs₁ c₁ d (h1.2.1 ▸ h1) (h1.2.1 ▸ hf_hom)
      have hhom2 := hhom_factors fs₂ c₂ d (h2.2.1 ▸ h2) (h2.2.1 ▸ hf_hom)
      have hsum1 : (fs₁.map ncDeg).sum = d := by
        rw [← (ncPoly_listProd_ne_zero_and_deg fs₁ fun g hg h0 => by
          have := (h1.2.2 g hg).1; rw [h0] at this; simp at this).2,
          ← ncDeg_smul h1.1, ← h1.2.1]; exact ncDeg_of_isHomog hf_hom hf
      have hsum2 : (fs₂.map ncDeg).sum = d := by
        rw [← (ncPoly_listProd_ne_zero_and_deg fs₂ fun g hg h0 => by
          have := (h2.2.2 g hg).1; rw [h0] at this; simp at this).2,
          ← ncDeg_smul h2.1, ← h2.2.1]; exact ncDeg_of_isHomog hf_hom hf
      let fs₁' := liftFactorList d 0 fs₁ (by omega); let fs₂' := liftFactorList d 0 fs₂ (by omega)
      obtain ⟨hprod1', hirr1', hproj1'⟩ := liftFactorList_spec hd fs₁ 0 (by omega) h1.2.2 hhom1
      obtain ⟨hprod2', hirr2', hproj2'⟩ := liftFactorList_spec hd fs₂ 0 (by omega) h2.2.2 hhom2
      have hlift_smul : ∀ (c : F) (hc : c ≠ 0) (p : NCPoly F n),
          liftHomog d (c • p) = c • liftHomog d p := fun c hc p => by
        classical
        simp only [liftHomog, liftHomogSlice, ncMonSupport_smul hc, Finset.smul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_; split_ifs <;> [(exact ncCoeff_ext fun _ => by simp); simp]
      have hfl1' : IsNCIrredFactorList (liftHomog d f) c₁ fs₁' := ⟨h1.1, by
        have h1eq : liftHomogSlice d 0 (fs₁.map ncDeg).sum (by omega) fs₁.prod =
          liftHomog d fs₁.prod := by subst hsum1; rfl
        rw [h1.2.1, hlift_smul c₁ h1.1, ← h1eq, hprod1'], hirr1'⟩
      have hfl2' : IsNCIrredFactorList (liftHomog d f) c₂ fs₂' := ⟨h2.1, by
        have h2eq : liftHomogSlice d 0 (fs₂.map ncDeg).sum (by omega) fs₂.prod =
          liftHomog d fs₂.prod := by subst hsum2; rfl
        rw [h2.2.1, hlift_smul c₂ h2.1, ← h2eq, hprod2'], hirr2'⟩
      have hproj_f : projectPos hd (liftHomog d f) = f :=
        projectPos_liftHomogSlice hd (s := 0) (k := d) (by omega) hf_hom
      have hf'_ne : liftHomog d f ≠ 0 := fun h0 => hf (by rw [← hproj_f, h0, map_zero])
      obtain ⟨hlen', hprop'⟩ := (theorem3_1_multilinear_unique_factorization hf'_ne
        (liftHomogSlice_isLayerAligned (s := 0) (k := d) hd (by omega) f).isHomog_and_multilinear.2).2
        c₁ c₂ fs₁' fs₂' hfl1' hfl2'
      have hlen : fs₁.length = fs₂.length := by simpa [fs₁', fs₂'] using hlen'
      refine ⟨hlen, fun i hi => ?_⟩
      have hi' : i < fs₁'.length := by simpa [fs₁'] using hi
      obtain ⟨α, hα, heq'⟩ := hprop' i hi'; refine ⟨α, hα, ?_⟩
      have hproj_i := congrArg (projectPos hd) heq'; rw [map_smul] at hproj_i
      have h1i : projectPos hd fs₁'[i] = fs₁[i] := by
        have := congrArg (fun L => L[i]?) hproj1'
        rw [List.getElem?_map, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi] at this
        exact Option.some.inj (by simpa using this)
      have h2i : projectPos hd (fs₂'[i]'(hlen' ▸ hi')) = fs₂[i]'(hlen ▸ hi) := by
        have := congrArg (fun L => L[i]?) hproj2'
        rw [List.getElem?_map, List.getElem?_eq_getElem (hlen' ▸ hi'),
          List.getElem?_eq_getElem (hlen ▸ hi)] at this
        exact Option.some.inj (by simpa using this)
      rwa [h1i, h2i] at hproj_i

end HomogeneousFactorization

/-! ## Section 2: White-Box `HomogNCABP` Derivatives, Raz–Shpilka PIT Tests, and `Theorems 2.7–2.9` -/

section WhiteBoxAndPIT
/-- **Exact `[AMS10]` Left-Derivative Product Partition Identity (`leftDeriv_mul_partition`):**
`∂^l_m (u * v) = (∂^l_m u) * v + ∑ k : Fin m.length, ncCoeff (m.take k) u • ∂^l_{m.drop k} v`. -/
theorem leftDeriv_mul_partition {F : Type*} [Semiring F] {n : Nat} (m : List (Fin n)) (u v : NCPoly F n) :
    leftDeriv m (u * v) =
      leftDeriv m u * v + ∑ k : Fin m.length, ncCoeff (m.take k.val) u • leftDeriv (m.drop k.val) v := by
  apply ncCoeff_ext; intro w; rw [ncCoeff_leftDeriv, ncCoeff_add, ncCoeff_mul, ncCoeff_mul, ncCoeff_sum]
  simp_rw [ncCoeff_smul, ncCoeff_leftDeriv]
  have hmw_len : (m ++ w).length = m.length + w.length := List.length_append
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun t : Fin ((m ++ w).length + 1) => m.length ≤ t.val)]; congr 1
  · refine Finset.sum_nbij' (fun t => ⟨t.val - m.length, by have := t.isLt; omega⟩)
      (fun j => ⟨m.length + j.val, by have := j.isLt; omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩)
      (fun t ht => Fin.ext (Nat.add_sub_of_le (Finset.mem_filter.mp ht).2))
      (fun j _ => Fin.ext (Nat.add_sub_cancel_left m.length j.val)) fun t ht => ?_
    have hge : m.length ≤ t.val := (Finset.mem_filter.mp ht).2; dsimp only
    rw [List.take_append, List.take_of_length_le hge, List.drop_append, List.drop_eq_nil_of_le hge, List.nil_append]
  · refine Finset.sum_bij (fun t ht => ⟨t.val, Nat.lt_of_not_ge (Finset.mem_filter.mp ht).2⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin m.length => x.val) h))
      (fun k _ => ⟨⟨k.val, by have := k.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.not_le.mpr k.isLt⟩, Fin.ext rfl⟩) fun t ht => ?_
    have hlt := Nat.lt_of_not_ge (Finset.mem_filter.mp ht).2; dsimp only
    rw [List.take_append_of_le_length (le_of_lt hlt), List.drop_append_of_le_length (le_of_lt hlt)]
/-- **Exact `[AMS10]` Right-Derivative Product Partition Identity (`rightDeriv_mul_partition`):**
`∂^r_m (u * v) = u * (∂^r_m v) + ∑ k : Fin m.length, ncCoeff (m.drop (k+1)) v • ∂^r_{m.take (k+1)} u`. -/
theorem rightDeriv_mul_partition {F : Type*} [CommSemiring F] {n : Nat} (m : List (Fin n)) (u v : NCPoly F n) :
    rightDeriv m (u * v) = u * rightDeriv m v +
      ∑ k : Fin m.length, ncCoeff (m.drop (k.val + 1)) v • rightDeriv (m.take (k.val + 1)) u := by
  apply ncCoeff_ext; intro w; rw [ncCoeff_rightDeriv, ncCoeff_add, ncCoeff_mul, ncCoeff_mul, ncCoeff_sum]
  simp_rw [ncCoeff_smul, ncCoeff_rightDeriv]
  have hwm_len : (w ++ m).length = w.length + m.length := List.length_append
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun t : Fin ((w ++ m).length + 1) => t.val ≤ w.length)]; congr 1
  · refine Finset.sum_nbij' (fun t => ⟨t.val % (w.length + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)
      (fun j => ⟨j.val, by have := j.isLt; omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ j.isLt⟩)
      (fun t ht => Fin.ext (Nat.mod_eq_of_lt (Nat.lt_succ_of_le (Finset.mem_filter.mp ht).2)))
      (fun j _ => Fin.ext (Nat.mod_eq_of_lt j.isLt)) fun t ht => ?_
    have hle : t.val ≤ w.length := (Finset.mem_filter.mp ht).2; dsimp only
    simp only [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hle), List.take_append_of_le_length hle,
      List.drop_append_of_le_length hle]
  · refine Finset.sum_bij (fun t ht => ⟨t.val - (w.length + 1), by
        have := (Finset.mem_filter.mp ht).2; have := t.isLt; omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => by
        have ha' := Nat.lt_of_not_ge (Finset.mem_filter.mp ha).2
        have hb' := Nat.lt_of_not_ge (Finset.mem_filter.mp hb).2
        have hval := congrArg (fun x : Fin m.length => x.val) h; dsimp only at hval; exact Fin.ext (by omega))
      (fun k _ => ⟨⟨w.length + (k.val + 1), by have := k.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Fin.ext (by dsimp only; omega)⟩)
      fun t ht => ?_
    have hgt := Nat.lt_of_not_ge (Finset.mem_filter.mp ht).2; dsimp only
    have hsub : t.val - (w.length + 1) + 1 = t.val - w.length := by omega
    rw [hsub, List.take_append, List.take_of_length_le (le_of_lt hgt), List.drop_append,
      List.drop_eq_nil_of_le (le_of_lt hgt), List.nil_append, mul_comm]
/-- Propagate row vector `v : Fin W → R` forward along word `m` starting at layer `s` of `A`. -/
def abpPropagatePrefix {R : Type*} [Semiring R] {n d W : Nat} (A : HomogNCABP R n d W) :
    (s : Nat) → (m : List (Fin n)) → (s + m.length ≤ d) → (Fin W → R) → (Fin W → R)
  | _, [], _, v => v
  | s, a :: tl, hle, v =>
      abpPropagatePrefix A (s + 1) tl (by simp at hle; omega)
        (HomogNCABP.stepRow (A.layerWeight ⟨s, by simp at hle; omega⟩ a) v)
/-- `abpPropagatePrefix` composes across list concatenation `m₁ ++ m₂`. -/
theorem abpPropagatePrefix_append {R : Type*} [Semiring R] {n d W : Nat}
    (A : HomogNCABP R n d W) (m₁ m₂ : List (Fin n)) :
    ∀ (s : Nat) (hle : s + (m₁ ++ m₂).length ≤ d) (v : Fin W → R),
      abpPropagatePrefix A s (m₁ ++ m₂) hle v =
        abpPropagatePrefix A (s + m₁.length) m₂ (by simp at hle; omega)
          (abpPropagatePrefix A s m₁ (by simp at hle; omega) v) := by
  induction m₁ with
  | nil => intro s hle v; simp [abpPropagatePrefix]
  | cons a tl ih =>
    intro s hle v; simp only [List.cons_append, abpPropagatePrefix, List.length_cons]; rw [ih (s + 1)]
    congr 1; omega
/-- `stateFormal` coefficients at `FreeMonoid.ofList w` match `abpPropagatePrefix A 0 w`. -/
theorem stateFormal_coeff_ofList {R : Type*} [CommRing R] {n d W : Nat}
    (A : HomogNCABP R n d W) (w : List (Fin n)) (hw : w.length ≤ d) :
    (fun v => (A.stateFormal w.length hw v).coeff (FreeMonoid.ofList w)) =
      abpPropagatePrefix A 0 w (by omega) A.startVec := by
  induction w using List.reverseRecOn with
  | nil => ext v; simp [abpPropagatePrefix]
  | append_singleton u i ih =>
    have hu_le : u.length ≤ d := by simp at hw; omega
    have hmul : FreeMonoid.ofList (u ++ [i]) = FreeMonoid.ofList u * FreeMonoid.of i := by simp
    ext v
    have hcast : A.stateFormal (u ++ [i]).length hw v =
        A.stateFormal (u.length + 1) (by simp at hw; omega) v := by congr 1; simp
    rw [hcast, hmul, HomogNCABP.coeff_stateFormal_mul_of,
      abpPropagatePrefix_append A u [i] 0 (by simp at hw ⊢; omega)]
    simp only [abpPropagatePrefix, Nat.zero_add]; exact congrFun (congrArg (HomogNCABP.stepRow _) (ih hu_le)) v
/-- Word-level coefficient formula for `A.evalFormal` via `abpPropagatePrefix`. -/
theorem ncCoeff_homogNCABP_evalFormal {R : Type*} [CommRing R] {n d W : Nat}
    (A : HomogNCABP R n d W) (w : List (Fin n)) : ncCoeff w A.evalFormal =
      if hw : w.length = d then
        HomogNCABP.dotVec (abpPropagatePrefix A 0 w (by omega) A.startVec) A.acceptVec
      else 0 := by
  have hlen_of : (FreeMonoid.ofList w).length = w.length := by
    induction w with | nil => rfl | cons _ _ ih => simp [ih, Nat.add_comm]
  by_cases hw : w.length = d
  · simp only [hw, ↓reduceDIte]; change A.evalFormal.coeff (FreeMonoid.ofList w) = _
    rw [HomogNCABP.coeff_evalFormal]; have hst := stateFormal_coeff_ofList A w (le_of_eq hw); subst hw; rw [← hst]
  · simp only [hw, ↓reduceDIte]
    exact HomogNCABP.coeff_evalFormal_eq_zero_of_length_ne A (FreeMonoid.ofList w) (by omega)
/-- Zero-substitution on `HomogNCABP`: zeros transition matrix `layerWeight t i` at variable `i`, preserving
exact width `W` and computing `substVarZero i A.evalFormal`. -/
def abpSubstVarZero {R : Type*} [Zero R] {n d W : Nat} (i : Fin n) (A : HomogNCABP R n d W) :
    HomogNCABP R n d W where
  startVec := A.startVec
  layerWeight := fun t j u v => if j = i then 0 else A.layerWeight t j u v
  acceptVec := A.acceptVec
/-- `abpSubstVarZero i A` computes `substVarZero i A.evalFormal`. -/
theorem evalFormal_abpSubstVarZero {F : Type*} [Field F] {n d W : Nat} (i : Fin n) (A : HomogNCABP F n d W) :
    (abpSubstVarZero i A).evalFormal = substVarZero i A.evalFormal := by
  have hzero_vec : ∀ (w : List (Fin n)) (s : Nat) (hle : s + w.length ≤ d),
      abpPropagatePrefix (abpSubstVarZero i A) s w hle (fun _ => 0) = fun _ => 0 := by
    intro w; induction w with
    | nil => intro _ _; rfl
    | cons a tl ih =>
      intro s hle; simp only [abpPropagatePrefix]
      convert ih (s + 1) (by simp at hle; omega) using 2; ext q; simp [HomogNCABP.stepRow]
  have hprop : ∀ (w : List (Fin n)) (s : Nat) (hle : s + w.length ≤ d) (vec : Fin W → F),
      abpPropagatePrefix (abpSubstVarZero i A) s w hle vec =
        if i ∈ w then (fun _ => 0) else abpPropagatePrefix A s w hle vec := by
    intro w; induction w with
    | nil => intro _ _ _; simp [abpPropagatePrefix]
    | cons a tl ih =>
      intro s hle vec; simp only [abpPropagatePrefix, List.mem_cons]
      by_cases hai : i = a
      · subst hai
        have hst0 : HomogNCABP.stepRow ((abpSubstVarZero i A).layerWeight ⟨s, by simp at hle; omega⟩ i)
            vec = fun _ => 0 := by ext q; simp [HomogNCABP.stepRow, abpSubstVarZero]
        rw [hst0, hzero_vec]; simp
      · have hne : a ≠ i := Ne.symm hai
        have hst : (abpSubstVarZero i A).layerWeight ⟨s, by simp at hle; omega⟩ a =
            A.layerWeight ⟨s, by simp at hle; omega⟩ a := by ext u v; simp [abpSubstVarZero, hne]
        rw [hst, ih (s + 1)]; simp [hai]
  apply ncCoeff_ext; intro w
  rw [ncCoeff_substVarZero, ncCoeff_homogNCABP_evalFormal, ncCoeff_homogNCABP_evalFormal]
  by_cases hw : w.length = d
  · simp only [hw, ↓reduceDIte, hprop]; by_cases hiw : i ∈ w <;> simp [hiw, abpSubstVarZero, HomogNCABP.dotVec]
  · simp [hw]
/-- Propagate column vector `v : Fin W → R` backward along word `m` starting at layer `s` of `A`. -/
def abpPropagateSuffix {R : Type*} [Semiring R] {n d W : Nat} (A : HomogNCABP R n d W) :
    (s : Nat) → (m : List (Fin n)) → (s + m.length ≤ d) → (Fin W → R) → (Fin W → R)
  | _, [], _, v => v
  | s, a :: tl, hle, v =>
      let tailVec := abpPropagateSuffix A (s + 1) tl (by simp at hle; omega) v
      fun u => ∑ q : Fin W, A.layerWeight ⟨s, by simp at hle; omega⟩ a u q * tailVec q
/-- Adjointness of `abpPropagatePrefix` and `abpPropagateSuffix` under `HomogNCABP.dotVec`. -/
theorem dotVec_abpPropagatePrefix_eq_suffix {R : Type*} [Semiring R] {n d W : Nat}
    (A : HomogNCABP R n d W) (m : List (Fin n)) : ∀ (s : Nat) (hle : s + m.length ≤ d) (vec y : Fin W → R),
      HomogNCABP.dotVec (abpPropagatePrefix A s m hle vec) y =
        HomogNCABP.dotVec vec (abpPropagateSuffix A s m hle y) := by
  induction m with
  | nil => intro _ _ _ _; rfl
  | cons a tl ih =>
    intro s hle vec y; simp only [abpPropagatePrefix, abpPropagateSuffix]
    rw [ih (s + 1), stepRow_eq_vecMatMul, dotVec_vecMatMul]; rfl
/-- Scale the output weights of a `HomogNCABP` by scalar `c`. -/
def abpScale {R : Type*} [Mul R] {n d W : Nat} (c : R) (A : HomogNCABP R n d W) : HomogNCABP R n d W where
  startVec := A.startVec
  layerWeight := A.layerWeight
  acceptVec := fun v => c * A.acceptVec v
/-- Difference of two width-`W` homogeneous ABPs via `HomogNCABP.directSum` (width `2 * W`). -/
def abpSubSameWidth {R : Type*} [Ring R] {n d W : Nat} (A B : HomogNCABP R n d W) : HomogNCABP R n d (2 * W) :=
  HomogNCABP.directSum fun b : Fin 2 => if b.val = 0 then A else abpScale (-1) B
/-- `abpSubSameWidth A B` computes `A.evalFormal - B.evalFormal`. -/
theorem evalFormal_abpSubSameWidth {R : Type*} [CommRing R] {n d W : Nat} (A B : HomogNCABP R n d W) :
    (abpSubSameWidth A B).evalFormal = A.evalFormal - B.evalFormal := by
  have hneg : (abpScale (-1 : R) B).evalFormal = -B.evalFormal := by
    apply ncCoeff_ext; intro w; rw [ncCoeff_neg, ncCoeff_homogNCABP_evalFormal, ncCoeff_homogNCABP_evalFormal]
    have hpre : ∀ (u : List (Fin n)) (s : Nat) (hu : s + u.length ≤ d) (vec : Fin W → R),
        abpPropagatePrefix (abpScale (-1 : R) B) s u hu vec = abpPropagatePrefix B s u hu vec := by
      intro u; induction u with | nil => intro _ _ _; rfl | cons _ _ ih => intro s _ _; exact ih (s + 1) _ _
    split_ifs with hw <;> [ (rw [hpre]; simp [HomogNCABP.dotVec, abpScale, Finset.sum_neg_distrib]); simp]
  simp [abpSubSameWidth, Fin.sum_univ_two, hneg, sub_eq_add_neg]
/-- Deterministic Raz–Shpilka PIT test deciding `i ∉ ncVarSupport A.evalFormal` (`[AJR15-E2a]`). -/
def abpVarAbsentTest {F : Type*} [Field F] [DecidableEq F] {n d W : Nat}
    (i : Fin n) (A : HomogNCABP F n d W) : Bool :=
  razShpilkaZeroTest (abpSubSameWidth A (abpSubstVarZero i A))
/-- **Exact Soundness of `abpVarAbsentTest` (`[AJR15-E2a]`):**
`abpVarAbsentTest i A = true ↔ i ∉ ncVarSupport A.evalFormal`. -/
theorem abpVarAbsentTest_eq_true_iff {F : Type*} [Field F] [DecidableEq F] {n d W : Nat}
    (i : Fin n) (A : HomogNCABP F n d W) : abpVarAbsentTest i A = true ↔ i ∉ ncVarSupport A.evalFormal := by
  rw [abpVarAbsentTest, raz_shpilka_ncabp_zero_iff, evalFormal_abpSubSameWidth,
    evalFormal_abpSubstVarZero, ← not_mem_ncVarSupport_iff_substVarZero_eq]
/-- **Theorem 2.7 (Candidate Variable-Disjoint Split Criterion, `[AJR15-E2a]` Repaired):** For `f ≠ 0` and
max-degree monomial split `m = m₁ ++ m₂` (`|m₁| > 0`, `|m₂| > 0`), letting `h = leftDeriv m₁ f`, `g = rightDeriv
m₂ f`, `α = ncCoeff m f`, `β = ncCoeff m₁ g`, and `γ = ncCoeff m₂ h`, `f` admits a variable-disjoint split of
`m` at `|m₁|` iff `Disjoint (ncVarSupport g) (ncVarSupport h) ∧ β ≠ 0 ∧ γ ≠ 0 ∧ f - (α * (β * γ)⁻¹) • (g * h) =
0`. -/
theorem theorem2_7_candidate_split_iff {F : Type*} [Field F] {n : Nat} {f : NCPoly F n}
    {m₁ m₂ : List (Fin n)} (hm_mem : m₁ ++ m₂ ∈ ncMonSupport f) (hm_deg : (m₁ ++ m₂).length = ncDeg f)
    (hm₁ : 0 < m₁.length) (hm₂ : 0 < m₂.length) : let h := leftDeriv m₁ f; let g := rightDeriv m₂ f
    let α := ncCoeff (m₁ ++ m₂) f; let β := ncCoeff m₁ g; let γ := ncCoeff m₂ h
    (Disjoint (ncVarSupport g) (ncVarSupport h) ∧ β ≠ 0 ∧ γ ≠ 0 ∧ f - (α * (β * γ)⁻¹) • (g * h) = 0) ↔
    (∃ G H : NCPoly F n, IsVarDisjointFactorization f G H ∧
      m₁ ∈ ncMonSupport G ∧ m₁.length = ncDeg G ∧ m₂ ∈ ncMonSupport H ∧ m₂.length = ncDeg H) := by
  intro h g α β γ
  have hα : α ≠ 0 := (mem_ncMonSupport_iff _ f).mp hm_mem
  have hβ_eq : β = α := by simp [β, g, α]
  have hγ_eq : γ = α := by simp [γ, h, α]
  constructor
  · rintro ⟨hdisj, hβ, hγ, hsub⟩
    let c : F := α * (β * γ)⁻¹; have hc : c ≠ 0 := mul_ne_zero hα (inv_ne_zero (mul_ne_zero hβ hγ))
    have hfeq : f = (c • g) * h := by rw [smul_mul_assoc]; exact sub_eq_zero.mp hsub
    have hm₁_g : m₁ ∈ ncMonSupport (c • g) := by rw [ncMonSupport_smul hc, mem_ncMonSupport_iff]; exact hβ
    have hm₂_h : m₂ ∈ ncMonSupport h := (mem_ncMonSupport_iff m₂ h).mpr hγ
    have hlen_g := length_le_ncDeg hm₁_g; have hlen_h := length_le_ncDeg hm₂_h
    have hg_ne : c • g ≠ 0 := fun h0 => by rw [h0] at hm₁_g; exact Finset.notMem_empty _ hm₁_g
    have hh_ne : h ≠ 0 := fun h0 => by rw [h0] at hm₂_h; exact Finset.notMem_empty _ hm₂_h
    have hsum := ncDeg_mul hg_ne hh_ne; rw [← hfeq, ← hm_deg, List.length_append] at hsum
    have hdisj' : Disjoint (ncVarSupport (c • g)) (ncVarSupport h) := by rwa [ncVarSupport_smul hc]
    exact ⟨c • g, h, ⟨⟨hfeq, by omega, by omega⟩, hdisj'⟩, hm₁_g, by omega, hm₂_h, by omega⟩
  · rintro ⟨G, H, ⟨⟨hfGH, _, _⟩, hdisjGH⟩, hm₁G, hm₁_degG, hm₂H, hm₂_degH⟩
    have hl : h = ncCoeff m₁ G • H := by
      show leftDeriv m₁ f = _; rw [hfGH]; exact leftDeriv_mul_of_varDisjoint_maxDeg hdisjGH hm₁G hm₁_degG
    have hr : g = ncCoeff m₂ H • G := by
      show rightDeriv m₂ f = _; rw [hfGH]; exact rightDeriv_mul_of_varDisjoint_maxDeg hdisjGH hm₂H hm₂_degH
    have hc₁ := (mem_ncMonSupport_iff m₁ G).mp hm₁G; have hc₂ := (mem_ncMonSupport_iff m₂ H).mp hm₂H
    have hdisj_gh : Disjoint (ncVarSupport g) (ncVarSupport h) := by
      rw [hr, hl, ncVarSupport_smul hc₂, ncVarSupport_smul hc₁]; exact hdisjGH
    have hα_prod : α = ncCoeff m₁ G * ncCoeff m₂ H := by
      show ncCoeff (m₁ ++ m₂) f = _; rw [hfGH]; exact lemma2_3_varDisjoint_mul_coeff hdisjGH hm₁G hm₂H
    refine ⟨hdisj_gh, hβ_eq ▸ hα, hγ_eq ▸ hα, ?_⟩
    have hscalar : (α * (α * α)⁻¹) * (ncCoeff m₂ H * ncCoeff m₁ G) = 1 := by
      have hcomm : ncCoeff m₂ H * ncCoeff m₁ G = α := by rw [mul_comm, ← hα_prod]
      rw [hcomm]; field_simp
    rw [hβ_eq, hγ_eq, hr, hl, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
      mul_assoc, ← hfGH, hscalar, one_smul, sub_self]
/-- **Theorem 2.8 (`[AJR15-E2b]` Repaired Inclusive Range `1 ≤ a ≤ b ≤ d` Extraction):** Under inclusive `1 ≤ a
≤ b ≤ d`, `leftDeriv m₁ (rightDeriv m₃ (g₁ * g₂ * g₃))` recovers `(ncCoeff m₁ g₁ * ncCoeff m₃ g₃) • g₂` (fixing
both `1 ≤ a < b < d` and `g_3 → g_2`). -/
theorem theorem2_8_inclusive_range_factor_extract {F : Type*} [Field F] {n : Nat} {g₁ g₂ g₃ : NCPoly F n}
    (hd12 : Disjoint (ncVarSupport g₁) (ncVarSupport g₂)) (hd13 : Disjoint (ncVarSupport g₁) (ncVarSupport g₃))
    (hd23 : Disjoint (ncVarSupport g₂) (ncVarSupport g₃)) {m₁ m₂ m₃ : List (Fin n)}
    (hm₁ : m₁ ∈ ncMonSupport g₁) (hdeg₁ : m₁.length = ncDeg g₁)
    (hm₂ : m₂ ∈ ncMonSupport g₂) (_hdeg₂ : m₂.length = ncDeg g₂)
    (hm₃ : m₃ ∈ ncMonSupport g₃) (hdeg₃ : m₃.length = ncDeg g₃) :
    let d := (m₁ ++ m₂ ++ m₃).length; let a := m₁.length + 1; let b := m₁.length + m₂.length
    (0 < m₂.length → 1 ≤ a ∧ a ≤ b ∧ b ≤ d) ∧ ncCoeff m₁ g₁ * ncCoeff m₃ g₃ ≠ 0 ∧
    leftDeriv m₁ (rightDeriv m₃ (g₁ * g₂ * g₃)) = (ncCoeff m₁ g₁ * ncCoeff m₃ g₃) • g₂ := by
  intro d a b
  have hg₁_ne : g₁ ≠ 0 := fun h0 => by rw [h0] at hm₁; exact Finset.notMem_empty _ hm₁
  have hg₂_ne : g₂ ≠ 0 := fun h0 => by rw [h0] at hm₂; exact Finset.notMem_empty _ hm₂
  have hd_12_3 : Disjoint (ncVarSupport (g₁ * g₂)) (ncVarSupport g₃) := by
    rw [lemma2_3_varDisjoint_varSupport hg₁_ne hg₂_ne hd12, Finset.disjoint_union_left]; exact ⟨hd13, hd23⟩
  refine ⟨fun _ => ⟨by omega, by omega, by simp [d]; omega⟩,
    mul_ne_zero ((mem_ncMonSupport_iff m₁ g₁).mp hm₁) ((mem_ncMonSupport_iff m₃ g₃).mp hm₃), ?_⟩
  rw [rightDeriv_mul_of_varDisjoint_maxDeg hd_12_3 hm₃ hdeg₃, leftDeriv_smul,
    leftDeriv_mul_of_varDisjoint_maxDeg hd12 hm₁ hdeg₁, smul_smul, mul_comm]
/-- **`[AJR15-E2b]` Empty-Range Falsification Witness (`theorem2_8_e2b_xy_empty_range_falsification`):** On `f =
x_0 * x_1` (`d = 2`), strict `1 ≤ a < b < 2` is empty, missing both `x_0` (`a = b = 1`) and `x_1` (`a = b = 2`),
whereas inclusive `1 ≤ a ≤ b ≤ 2` extracts both factors over every field `F`. -/
theorem theorem2_8_e2b_xy_empty_range_falsification (F : Type*) [Field F] :
    let x0 : NCPoly F 2 := ncVar F 0; let x1 : NCPoly F 2 := ncVar F 1; let f : NCPoly F 2 := x0 * x1
    ncDeg f = 2 ∧ (¬ ∃ a b : Nat, 1 ≤ a ∧ a < b ∧ b < 2) ∧
    ((1 ≤ (1 : Nat) ∧ (1 : Nat) ≤ 1 ∧ (1 : Nat) ≤ 2) ∧ leftDeriv [] (rightDeriv [1] f) = x0) ∧
    ((1 ≤ (2 : Nat) ∧ (2 : Nat) ≤ 2 ∧ (2 : Nat) ≤ 2) ∧ leftDeriv [0] (rightDeriv [] f) = x1) := by
  intro x0 x1 f
  have hf_m : f = ncMonomial [0, 1] (1 : F) := by simp [f, x0, x1, ncVar, ncMonomial_mul_ncMonomial]
  refine ⟨by rw [hf_m, ncDeg_ncMonomial _ one_ne_zero]; rfl, by rintro ⟨_, _, _, _, _⟩; omega,
    ⟨by omega, ncCoeff_ext fun w => by
      rw [hf_m]
      have hiff : ([0, 1] : List (Fin 2)) = w ++ [1] ↔ [0] = w :=
        ⟨fun h => (List.append_inj_left' h.symm rfl).symm, fun h => by subst h; rfl⟩
      simp [x0, ncVar, hiff]⟩,
    ⟨by omega, ncCoeff_ext fun w => by rw [hf_m]; simp [x1, ncVar]⟩⟩
/-- Embed `NCPoly F n` into `NCPoly F (n + 2)` via `Fin.castAdd 2` for `Theorem 2.9`. -/
noncomputable def embedAddTwo {F : Type*} [CommSemiring F] {n : Nat} :
    NCPoly F n →ₐ[F] NCPoly F (n + 2) := renameNCPoly (Fin.castAdd 2)
/-- Word coefficient of `embedAddTwo f`. -/
theorem ncCoeff_embedAddTwo {F : Type*} [CommSemiring F] {n : Nat} (f : NCPoly F n) (w : List (Fin (n + 2))) :
    ncCoeff w (embedAddTwo f) =
      if hw : ∀ x ∈ w, x.val < n then
        ncCoeff (w.attach.map fun ⟨x, hx⟩ => ⟨x.val, hw x hx⟩) f
      else 0 := by
  conv_lhs => rw [ncPoly_eq_sum_ncMonSupport f]
  rw [map_sum, ncCoeff_sum]
  have hsingle : ∀ v : List (Fin n),
      embedAddTwo (ncMonomial v (ncCoeff v f)) = ncMonomial (v.map (Fin.castAdd 2)) (ncCoeff v f) := fun v => by
    change renameNCPoly (Fin.castAdd 2) (MonoidAlgebra.single (FreeMonoid.ofList v) _) = _
    rw [renameNCPoly_single]; rfl
  simp_rw [hsingle]; split_ifs with hw
  · set u : List (Fin n) := w.attach.map fun ⟨x, hx⟩ => ⟨x.val, hw x hx⟩
    have hmap_u : u.map (Fin.castAdd 2) = w := List.ext_getElem (by simp [u]) fun _ _ _ => by simp [u]
    have hinj : ∀ v : List (Fin n), v.map (Fin.castAdd 2) = w → v = u := fun v heq => by
      rw [← hmap_u] at heq; exact (List.map_injective_iff (f := Fin.castAdd 2)).mpr
        (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)) heq
    rw [Finset.sum_eq_single u
      (fun v _ hvu => by have hne : v.map (Fin.castAdd 2) ≠ w := fun h => hvu (hinj v h); simp [hne])
      (fun hnot => by
        have hz : ncCoeff u f = 0 := by by_contra h; exact hnot ((mem_ncMonSupport_iff u f).mpr h)
        simp [hz])]
    rw [hmap_u, ncCoeff_ncMonomial]; simp
  · refine Finset.sum_eq_zero fun v _ => ?_
    have hne : v.map (Fin.castAdd 2) ≠ w := fun heq => hw fun x hx => by
      rw [← heq, List.mem_map] at hx; rcases hx with ⟨a, _, rfl⟩; exact a.isLt
    simp [hne]
/-- **Theorem 2.9 (AJR '15, Deterministic Equivalence of PIT and Variable-Disjoint Factoring):** For any `f :
NCPoly F n` over a field `F` and fresh variables `y = x_n, z = x_{n+1}`, `f = 0 ↔ ∃ g h,
IsVarDisjointFactorization (embedAddTwo f + y * z) g h`. -/
theorem theorem2_9_pit_iff_varDisjoint_reducible {F : Type*} [Field F] {n : Nat} (f : NCPoly F n) :
    let y : NCPoly F (n + 2) := ncVar F ⟨n, by omega⟩; let z : NCPoly F (n + 2) := ncVar F ⟨n + 1, by omega⟩
    f = 0 ↔ ∃ g h : NCPoly F (n + 2), IsVarDisjointFactorization (embedAddTwo f + y * z) g h := by
  intro y z; set yIdx : Fin (n + 2) := ⟨n, by omega⟩; set zIdx : Fin (n + 2) := ⟨n + 1, by omega⟩
  have hyz_m : y * z = ncMonomial [yIdx, zIdx] (1 : F) := by
    simp [y, z, yIdx, zIdx, ncVar, ncMonomial_mul_ncMonomial]
  constructor
  · rintro rfl
    refine ⟨y, z, ⟨⟨by simp, by simp [y], by simp [z]⟩, Finset.disjoint_left.mpr fun i hiy hiz => ?_⟩⟩
    obtain ⟨w₁, hw₁, hiw₁⟩ := (mem_ncVarSupport_iff i y).mp hiy
    obtain ⟨w₂, hw₂, hiw₂⟩ := (mem_ncVarSupport_iff i z).mp hiz
    simp only [y, z, ncCoeff_ncVar] at hw₁ hw₂
    split_ifs at hw₁ with h1 <;> [skip; exact hw₁ rfl]
    split_ifs at hw₂ with h2 <;> [skip; exact hw₂ rfl]
    subst h1; subst h2; simp only [List.mem_singleton] at hiw₁ hiw₂
    have hval := congrArg Fin.val (hiw₁.symm.trans hiw₂); dsimp [yIdx, zIdx] at hval; omega
  · rintro ⟨g, h, ⟨⟨heq, hg_pos, hh_pos⟩, hdisj⟩⟩
    set P : NCPoly F (n + 2) := embedAddTwo f + y * z
    have hfresh_word : ∀ w ∈ ncMonSupport P, (yIdx ∈ w ∨ zIdx ∈ w) → w = [yIdx, zIdx] := by
      intro w hw hmem; rw [mem_ncMonSupport_iff] at hw
      simp only [P, hyz_m, ncCoeff_add, ncCoeff_embedAddTwo, ncCoeff_ncMonomial] at hw
      have hnot_lt : ¬ ∀ x ∈ w, x.val < n := fun hall => by
        rcases hmem with hy | hz
        · have := hall yIdx hy; dsimp [yIdx] at this; omega
        · have := hall zIdx hz; dsimp [zIdx] at this; omega
      simp only [hnot_lt, ↓reduceDIte, zero_add] at hw
      by_cases hw_eq : [yIdx, zIdx] = w <;> [exact hw_eq.symm; (simp [hw_eq] at hw)]
    have hyz_in : [yIdx, zIdx] ∈ ncMonSupport (g * h) := by
      rw [← heq, mem_ncMonSupport_iff]
      have hnot : ¬ ∀ x ∈ ([yIdx, zIdx] : List (Fin (n + 2))), x.val < n := fun hall => by
        have := hall yIdx (by simp); dsimp [yIdx] at this; omega
      simp only [P, hyz_m, ncCoeff_add, ncCoeff_embedAddTwo, ncCoeff_ncMonomial]
      rw [dite_eq_right_iff.mpr fun hall => absurd hall hnot]; simp
    rcases (lemma2_3_varDisjoint_monSupport hdisj _).mp hyz_in with ⟨u₀, hu₀, v₀, hv₀, hsplit⟩
    have hlen_uv : u₀.length + v₀.length = 2 := by
      simpa [List.length_append] using (congrArg List.length hsplit).symm
    have hu₀_ne : u₀ ≠ [] := by
      rintro rfl; simp at hsplit; rw [← hsplit] at hv₀
      obtain ⟨u₁, hu₁, hu₁_len⟩ := exists_max_deg_word (f := g) (fun h0 => by subst h0; simp at hg_pos)
      have heq_yz := hfresh_word _ (heq.symm ▸ (lemma2_3_varDisjoint_monSupport hdisj _).mpr
        ⟨u₁, hu₁, [yIdx, zIdx], hv₀, rfl⟩) (Or.inl (by simp))
      have hlen_eq := congrArg List.length heq_yz
      rw [List.length_append, hu₁_len] at hlen_eq; dsimp at hlen_eq; omega
    have hv₀_ne : v₀ ≠ [] := by
      rintro rfl; simp at hsplit; rw [← hsplit] at hu₀
      obtain ⟨v₁, hv₁, hv₁_len⟩ := exists_max_deg_word (f := h) (fun h0 => by subst h0; simp at hh_pos)
      have heq_yz := hfresh_word _ (heq.symm ▸ (lemma2_3_varDisjoint_monSupport hdisj _).mpr
        ⟨[yIdx, zIdx], hu₀, v₁, hv₁, rfl⟩) (Or.inl (by simp))
      have hlen_eq := congrArg List.length heq_yz
      rw [List.length_append, hv₁_len] at hlen_eq; dsimp at hlen_eq; omega
    have hu₀_1 : u₀.length = 1 := by
      have := List.length_pos_of_ne_nil hu₀_ne; have := List.length_pos_of_ne_nil hv₀_ne; omega
    have hu₀_eq : u₀ = [yIdx] := by
      cases u₀ with
      | nil => simp at hu₀_1
      | cons a tl => simp at hu₀_1; subst hu₀_1; simp at hsplit; exact congrArg (· :: []) hsplit.1.symm
    have hv₀_eq : v₀ = [zIdx] := by subst hu₀_eq; simp at hsplit; exact hsplit.symm
    subst hu₀_eq; subst hv₀_eq
    have hmon_g : ∀ u ∈ ncMonSupport g, u = [yIdx] := fun u hu => List.append_inj_left'
      (hfresh_word _ (heq.symm ▸ (lemma2_3_varDisjoint_monSupport hdisj _).mpr ⟨u, hu, [zIdx], hv₀, rfl⟩)
        (Or.inr (by simp))) rfl
    have hmon_h : ∀ v ∈ ncMonSupport h, v = [zIdx] := fun v hv => by
      have hfw := hfresh_word _
        (heq.symm ▸ (lemma2_3_varDisjoint_monSupport hdisj _).mpr ⟨[yIdx], hu₀, v, hv, rfl⟩) (Or.inl (by simp))
      simpa using hfw
    apply ncCoeff_ext; intro w
    have hw_lt : ∀ x ∈ w.map (Fin.castAdd 2), x.val < n := fun x hx => by
      rw [List.mem_map] at hx; rcases hx with ⟨a, _, rfl⟩; exact a.isLt
    have hP_w : ncCoeff (w.map (Fin.castAdd 2)) P = ncCoeff w f := by
      have hne_yz : [yIdx, zIdx] ≠ w.map (Fin.castAdd 2) := fun h => by
        have := hw_lt yIdx (h ▸ by simp); dsimp [yIdx] at this; omega
      simp only [P, hyz_m, ncCoeff_add, ncCoeff_embedAddTwo, ncCoeff_ncMonomial, hne_yz, ↓reduceIte, add_zero]
      split_ifs; congr 1; exact List.ext_getElem (by simp) fun _ _ _ => by simp
    rw [← hP_w, heq]; by_contra hnz
    rcases (lemma2_3_varDisjoint_monSupport hdisj _).mp ((mem_ncMonSupport_iff _ _).mpr hnz) with ⟨u, hu, v, hv, hcat⟩
    rw [hmon_g u hu, hmon_h v hv] at hcat; have := hw_lt yIdx (hcat ▸ by simp); dsimp [yIdx] at this; omega
end WhiteBoxAndPIT
/-! ## Section 3: Black-Box Matrix Evaluations, Repaired `Lemma 2.13` (`[AJR15-E3]`), and `Theorem 2.10` -/
section BlackBoxMatrixDerivatives
/-- Evaluate word `w : List (Fin n)` on matrix tuple `M : Fin n → Matrix I I F` as `(w.map M).prod`. -/
def evalWordMat {F : Type*} [Semiring F] {n : Nat} {I : Type*} [Fintype I] [DecidableEq I]
    (M : Fin n → Matrix I I F) (w : List (Fin n)) : Matrix I I F := (w.map M).prod
/-- Black-box matrix evaluation of `f : NCPoly F n` on `M : Fin n → Matrix I I F`. -/
noncomputable def evalMat {F : Type*} [Semiring F] {n : Nat} {I : Type*} [Fintype I] [DecidableEq I]
    (M : Fin n → Matrix I I F) (f : NCPoly F n) : Matrix I I F :=
  ∑ w ∈ ncMonSupport f, ncCoeff w f • evalWordMat M w
/-- `evalMat` on `0` yields `0`. -/
@[simp] theorem evalMat_zero {F : Type*} [Semiring F] {n : Nat} {I : Type*} [Fintype I] [DecidableEq I]
    (M : Fin n → Matrix I I F) : evalMat M (0 : NCPoly F n) = 0 := by simp [evalMat]
/-- `evalMat` on `ncMonomial w c` yields `c • evalWordMat M w`. -/
@[simp] theorem evalMat_ncMonomial {F : Type*} [Semiring F] {n : Nat} {I : Type*}
    [Fintype I] [DecidableEq I] (M : Fin n → Matrix I I F) (w : List (Fin n)) (c : F) :
    evalMat M (ncMonomial w c) = c • evalWordMat M w := by
  by_cases hc : c = 0
  · subst hc; have h0 : (ncMonomial w (0 : F) : NCPoly F n) = 0 := ncCoeff_ext fun _ => by simp
    rw [h0, evalMat_zero, zero_smul]
  · have hsupp : ncMonSupport (ncMonomial w c) = {w} := by
      ext u; rw [mem_ncMonSupport_iff, ncCoeff_ncMonomial, Finset.mem_singleton]
      by_cases hwu : w = u <;> [ (subst hwu; simp [hc]); simp [hwu, Ne.symm hwu]]
    simp [evalMat, hsupp]
/-- `evalMat` is additive over any semiring. -/
theorem evalMat_add {F : Type*} [Semiring F] {n : Nat} {I : Type*} [Fintype I] [DecidableEq I]
    (M : Fin n → Matrix I I F) (f g : NCPoly F n) : evalMat M (f + g) = evalMat M f + evalMat M g := by
  classical
  let S := ncMonSupport f ∪ ncMonSupport g
  have hsum : ∀ p : NCPoly F n, ncMonSupport p ⊆ S →
      evalMat M p = ∑ w ∈ S, ncCoeff w p • evalWordMat M w := fun p hp =>
    Finset.sum_subset hp fun w _ hwnot => by
      have hz : ncCoeff w p = 0 := by by_contra hne; exact hwnot ((mem_ncMonSupport_iff w p).mpr hne)
      rw [hz, zero_smul]
  have hsub_fg : ncMonSupport (f + g) ⊆ S := fun w hw => by
    rw [mem_ncMonSupport_iff, ncCoeff_add] at hw; rw [Finset.mem_union, mem_ncMonSupport_iff, mem_ncMonSupport_iff]
    by_contra hboth; have h1 : ncCoeff w f = 0 := by by_contra h; exact hboth (Or.inl h)
    have h2 : ncCoeff w g = 0 := by by_contra h; exact hboth (Or.inr h)
    exact hw (by rw [h1, h2, add_zero])
  rw [hsum (f + g) hsub_fg, hsum f Finset.subset_union_left, hsum g Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => by rw [ncCoeff_add, add_smul]
/-- `evalMat` commutes with finite sums. -/
theorem evalMat_finset_sum {F : Type*} [Semiring F] {n : Nat} {I : Type*} [Fintype I] [DecidableEq I]
    {ι : Type*} (M : Fin n → Matrix I I F) (s : Finset ι) (p : ι → NCPoly F n) :
    evalMat M (∑ x ∈ s, p x) = ∑ x ∈ s, evalMat M (p x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, evalMat_add, ih, Finset.sum_insert ha]
/-- `evalMat` respects scalar multiplication over a field. -/
theorem evalMat_smul {F : Type*} [Field F] {n : Nat} {I : Type*} [Fintype I] [DecidableEq I]
    (M : Fin n → Matrix I I F) (c : F) (f : NCPoly F n) : evalMat M (c • f) = c • evalMat M f := by
  by_cases hc : c = 0 <;> [ (subst hc; simp);
    simp only [evalMat, ncMonSupport_smul hc, ncCoeff_smul, Finset.smul_sum, smul_smul]]
/-- Extract the `(a, b)` `t × t` block from a block matrix on `Fin B × Fin t`. -/
def extractBlock {F : Type*} {B t : Nat} (X : Matrix (Fin B × Fin t) (Fin B × Fin t) F)
    (a b : Fin B) : Matrix (Fin t) (Fin t) F := fun p q => X (a, p) (b, q)
/-- Strictly superdiagonal block matrix on `Fin (B + 1) × Fin t` placing `step a` at `(a, a + 1)`. -/
def superdiagBlockMat {F : Type*} [Zero F] {B t : Nat} (step : (a : Nat) → a < B → Matrix (Fin t) (Fin t) F) :
    Matrix (Fin (B + 1) × Fin t) (Fin (B + 1) × Fin t) F :=
  fun ⟨a, p⟩ ⟨b, q⟩ => if h : a.val + 1 = b.val then step a.val (by omega) p q else 0
/-- Helper: splitting a `List.ofFn` over `l₁ + l₂` and evaluating a 0/1 word-matching product. -/
private theorem ofFn_split_and_match_prod {F : Type*} [Semiring F] {n t : Nat} :
    (∀ (l₁ l₂ : Nat) (g : (r : Nat) → r < l₁ + l₂ → Matrix (Fin t) (Fin t) F),
      (List.ofFn fun r : Fin (l₁ + l₂) => g r.val r.isLt).prod =
        (List.ofFn fun r : Fin l₁ => g r.val (by omega)).prod *
        (List.ofFn fun r : Fin l₂ => g (l₁ + r.val) (by omega)).prod) ∧
    (∀ (p w : List (Fin n)) (hw : w.length = p.length),
      (List.ofFn fun r : Fin w.length =>
        if p[r.val]'(by omega) = w[r.val] then (1 : Matrix (Fin t) (Fin t) F) else 0).prod =
      if w = p then 1 else 0) := by
  refine ⟨fun l₁ l₂ g => ?_, fun p => ?_⟩
  · rw [← List.prod_append]; congr 1
    refine List.ext_getElem (by simp) fun r h1 _ => ?_
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]; by_cases hr : r < l₁
    · simp [hr]
    · simp only [hr, ↓reduceDIte]; congr 1; omega
  · induction p with
    | nil => intro w hw; cases w with | nil => simp | cons _ _ => simp at hw
    | cons a tl ih =>
      intro w hw; cases w with
      | nil => simp at hw
      | cons b w' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hw
        have hstep : (List.ofFn fun r : Fin (b :: w').length =>
            if (a :: tl)[r.val]'(by have := r.isLt; simp [hw] at this ⊢; omega) = (b :: w')[r.val] then
              (1 : Matrix (Fin t) (Fin t) F) else 0) =
            (if a = b then 1 else 0) :: List.ofFn fun r : Fin w'.length =>
              if tl[r.val]'(by omega) = w'[r.val] then 1 else 0 := by
          simp only [List.ofFn_succ]; rfl
        rw [hstep, List.prod_cons, ih w' hw]
        by_cases hab : a = b
        · subst hab; by_cases hw' : w' = tl <;> simp [hw']
        · have hba : b ≠ a := Ne.symm hab; simp [hab, hba]
/-- **Superdiagonal Path-Product Lemma (`evalWordMat_superdiagBlockMat`):** Block `(a, b)` of `evalWordMat
(superdiagBlockMat ∘ step) w` vanishes unless `a + |w| = b`, where it equals the ordered product of `step w[r]
(a + r)` for `0 ≤ r < |w|`. -/
theorem evalWordMat_superdiagBlockMat {F : Type*} [Semiring F] {n B t : Nat}
    (step : Fin n → (a : Nat) → a < B → Matrix (Fin t) (Fin t) F) : ∀ (w : List (Fin n)) (a b : Fin (B + 1)),
      extractBlock (evalWordMat (fun i => superdiagBlockMat (step i)) w) a b =
        if h : a.val + w.length = b.val then
          (List.ofFn fun r : Fin w.length => step w[r.val] (a.val + r.val) (by omega)).prod
        else 0 := by
  intro w; induction w with
  | nil =>
    intro a b; ext p q; simp only [extractBlock, evalWordMat, List.map_nil, List.prod_nil, Matrix.one_apply,
      Prod.mk.injEq, List.ofFn_zero]
    by_cases hab : a.val = b.val
    · have haeq : a = b := Fin.ext hab; subst haeq; simp [Matrix.one_apply]
    · have hne : a ≠ b := fun h => hab (congrArg Fin.val h); simp [hab, hne]
  | cons x tl ih =>
    intro a b; have hmul : extractBlock (evalWordMat (fun i => superdiagBlockMat (step i)) (x :: tl)) a b =
        ∑ c : Fin (B + 1), extractBlock (superdiagBlockMat (step x)) a c *
          extractBlock (evalWordMat (fun i => superdiagBlockMat (step i)) tl) c b := by
      ext p q; simp only [extractBlock, evalWordMat, List.map_cons, List.prod_cons, Matrix.mul_apply,
        Fintype.sum_prod_type, Matrix.sum_apply]
    rw [hmul]; by_cases ha_lt : a.val < B
    · rw [Finset.sum_eq_single ⟨a.val + 1, by omega⟩]
      · have hstep_x : extractBlock (superdiagBlockMat (step x)) a ⟨a.val + 1, by omega⟩ =
            step x a.val ha_lt := by ext p q; simp [extractBlock, superdiagBlockMat]
        rw [hstep_x, ih ⟨a.val + 1, by omega⟩ b]; split_ifs
        · simp only [List.ofFn_succ, List.prod_cons]
          congr 2; refine List.ext_getElem (by simp) fun r _ _ => ?_
          simp only [List.getElem_ofFn, Fin.val_succ, List.getElem_cons_succ]; congr 1; omega
        · exfalso; simp_all; omega
        · exfalso; simp_all; omega
        · simp
      · intro c _ hc
        have hzero : extractBlock (superdiagBlockMat (step x)) a c = 0 := by
          ext p q; have hne : a.val + 1 ≠ c.val := fun h => hc (Fin.ext h.symm)
          simp [extractBlock, superdiagBlockMat, hne]
        rw [hzero, Matrix.zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [Finset.sum_eq_zero fun c _ => by
        have hzero : extractBlock (superdiagBlockMat (step x)) a c = 0 := by
          ext p q; have hne : a.val + 1 ≠ c.val := by have := c.isLt; omega
          simp [extractBlock, superdiagBlockMat, hne]
        rw [hzero, Matrix.zero_mul]]
      split_ifs with hlen <;> [ (have := b.isLt; simp at hlen; omega); rfl]
/-- Helper: reassembling `evalMat M g` by summing `evalMat M (homogPart (j - k) g)` over `k ≤ j ≤ D`. -/
private theorem sum_filter_homogPart_evalMat {F : Type*} [Semiring F] {n t : Nat} (k D : Nat)
    (M : Fin n → Matrix (Fin t) (Fin t) F) (g : NCPoly F n)
    (hgt : ¬ k ≤ D → g = 0) (hle : k ≤ D → ncDeg g ≤ D - k) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin (D + 1) => k ≤ j.val),
      evalMat M (homogPart (j.val - k) g)) = evalMat M g := by
  by_cases hk : k ≤ D
  · have hdeg := hle hk
    have hdecomp : g = ∑ d ∈ Finset.range (D - k + 1), homogPart d g := by
      apply ncCoeff_ext; intro u; rw [ncCoeff_sum]; simp_rw [ncCoeff_homogPart]
      by_cases hu_le : u.length < D - k + 1
      · rw [Finset.sum_eq_single u.length (fun d _ hd => by simp [Ne.symm hd])
          (fun hnot => absurd (Finset.mem_range.mpr hu_le) hnot)]; simp
      · rw [Finset.sum_eq_zero fun d hd => by
          have : u.length ≠ d := by rw [Finset.mem_range] at hd; omega
          simp [this]]
        by_contra hne; have := length_le_ncDeg ((mem_ncMonSupport_iff u g).mpr hne); omega
    conv_rhs => rw [hdecomp, evalMat_finset_sum]
    refine Finset.sum_nbij' (fun j => j.val - k)
      (fun d => ⟨(k + d) % (D + 1), Nat.mod_lt _ (Nat.succ_pos D)⟩) ?_ ?_ ?_ ?_ ?_
    · intro j hj; have := j.isLt; have := (Finset.mem_filter.mp hj).2; rw [Finset.mem_range]; omega
    · intro d hd; rw [Finset.mem_range] at hd
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · intro j hj; have hge := (Finset.mem_filter.mp hj).2; have := j.isLt
      apply Fin.ext; dsimp only; rw [Nat.add_sub_of_le hge, Nat.mod_eq_of_lt j.isLt]
    · intro d hd; rw [Finset.mem_range] at hd; dsimp only; rw [Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel_left]
    · intro _ _; rfl
  · have hemp : Finset.univ.filter (fun j : Fin (D + 1) => k ≤ j.val) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have := j.isLt; omega
    rw [hemp, hgt hk, Finset.sum_empty, evalMat_zero]
/-- **Left-Derivative Query Matrix (`leftDerivQueryMat`, `Lemmas 2.12–2.13`):** Superdiagonal `(D + 1) × (D +
1)` block matrix matching `m` (`|m| = k`) with `I_t` on layers `0 .. k - 1` and evaluating `M i` on layers `k ..
D - 1`. -/
def leftDerivQueryMat {F : Type*} [Semiring F] {n t : Nat} (D : Nat) (m : List (Fin n))
    (M : Fin n → Matrix (Fin t) (Fin t) F) (i : Fin n) : Matrix (Fin (D + 1) × Fin t) (Fin (D + 1) × Fin t) F :=
  superdiagBlockMat fun a _ => if ha : a < m.length then if m[a] = i then 1 else 0 else M i
/-- Exact block `(0, j)` evaluation of `leftDerivQueryMat` (`Lemma 2.12` at `j = d`): for `j < m.length`, block
`(0, j)` equals `ncCoeff (m.take j) f • 1`; for `m.length ≤ j ≤ D`, it equals `evalMat M (homogPart (j -
m.length) (leftDeriv m f))`. -/
theorem extractBlock_leftDerivQueryMat {F : Type*} [Semiring F] {n D t : Nat}
    (m : List (Fin n)) (M : Fin n → Matrix (Fin t) (Fin t) F) (f : NCPoly F n) (j : Fin (D + 1)) :
    extractBlock (evalMat (leftDerivQueryMat D m M) f) ⟨0, Nat.zero_lt_succ D⟩ j =
      if j.val < m.length then ncCoeff (m.take j.val) f • (1 : Matrix (Fin t) (Fin t) F)
      else evalMat M (homogPart (j.val - m.length) (leftDeriv m f)) := by
  have hblk_lin : extractBlock (evalMat (leftDerivQueryMat D m M) f) ⟨0, Nat.zero_lt_succ D⟩ j =
      ∑ w ∈ ncMonSupport f, ncCoeff w f •
        extractBlock (evalWordMat (leftDerivQueryMat D m M) w) ⟨0, Nat.zero_lt_succ D⟩ j := by
    ext p q; simp [extractBlock, evalMat, Matrix.sum_apply]
  rw [hblk_lin]; obtain ⟨hsplit_prod, hmatch_prod⟩ := ofFn_split_and_match_prod (F := F) (n := n) (t := t)
  have hword : ∀ w : List (Fin n),
      extractBlock (evalWordMat (leftDerivQueryMat D m M) w) ⟨0, Nat.zero_lt_succ D⟩ j =
        if w.length = j.val then
          if j.val < m.length then if w = m.take j.val then 1 else 0
          else if m <+: w then evalWordMat M (w.drop m.length) else 0
        else 0 := fun w => by
    unfold leftDerivQueryMat; rw [evalWordMat_superdiagBlockMat]; simp only [Nat.zero_add]
    by_cases hlen : w.length = j.val
    · rw [dite_eq_left_iff.mpr fun hnot => absurd hlen hnot]; conv_rhs => simp only [hlen, ↓reduceIte]
      by_cases hj : j.val < m.length
      · conv_rhs => simp only [hj, ↓reduceIte]
        have hlen_tk : w.length = (m.take j.val).length := by rw [List.length_take, Nat.min_eq_left (le_of_lt hj), hlen]
        have heq_fn : (List.ofFn fun r : Fin w.length =>
            if ha : r.val < m.length then if m[r.val] = w[r.val] then (1 : Matrix (Fin t) (Fin t) F) else 0
            else M w[r.val]) = List.ofFn fun r : Fin w.length =>
              if (m.take j.val)[r.val]'(by omega) = w[r.val] then 1 else 0 :=
          List.ext_getElem (by simp) fun r h1 _ => by
            have hr_m : r < m.length := by simp at h1; omega
            simp [hr_m, List.getElem_take]
        rw [heq_fn, hmatch_prod (m.take j.val) w hlen_tk]
      · conv_rhs => simp only [hj, ↓reduceIte]
        have hsum_len : w.length = m.length + (j.val - m.length) := by omega
        let g : (r : Nat) → r < m.length + (j.val - m.length) → Matrix (Fin t) (Fin t) F := fun r hr =>
          if ha : r < m.length then if m[r] = w[r]'(by omega) then 1 else 0 else M (w[r]'(by omega))
        have hrew : (List.ofFn fun r : Fin w.length =>
            if ha : r.val < m.length then if m[r.val] = w[r.val] then (1 : Matrix (Fin t) (Fin t) F) else 0
            else M w[r.val]) = List.ofFn fun r : Fin (m.length + (j.val - m.length)) => g r.val r.isLt :=
          List.ext_getElem (by simp [hsum_len]) fun _ _ _ => by simp [g]
        rw [hrew, hsplit_prod]
        have h1 : (List.ofFn fun r : Fin m.length => g r.val (by omega)).prod =
            if w.take m.length = m then 1 else 0 := by
          have htk_len : (w.take m.length).length = m.length := by rw [List.length_take]; omega
          have hfn1 : (List.ofFn fun r : Fin m.length => g r.val (by omega)) =
              List.ofFn fun r : Fin (w.take m.length).length =>
                if m[r.val]'(by omega) = (w.take m.length)[r.val] then 1 else 0 :=
            List.ext_getElem (by simp [htk_len]) fun r _ _ => by simp [g, List.getElem_take]
          rw [hfn1, hmatch_prod m (w.take m.length) htk_len]
        have h2 : (List.ofFn fun r : Fin (j.val - m.length) => g (m.length + r.val) (by omega)) =
            (w.drop m.length).map M :=
          List.ext_getElem (by simp [hlen]) fun r _ _ => by simp [g, List.getElem_drop]
        rw [h1, h2]; change _ * evalWordMat M (w.drop m.length) = _
        have hpref_iff : w.take m.length = m ↔ m <+: w :=
          ⟨fun h => ⟨w.drop m.length, by conv_rhs => rw [← List.take_append_drop m.length w, h]⟩,
           fun ⟨u, hu⟩ => by rw [← hu, List.take_left]⟩
        by_cases hp : m <+: w
        · simp [hp, hpref_iff.mpr hp]
        · have hnot : w.take m.length ≠ m := mt hpref_iff.mp hp
          simp [hp, hnot]
    · simp [hlen]
  simp_rw [hword]; split_ifs with hj
  · rw [Finset.sum_eq_single (m.take j.val)]
    · have hlen_tk : (m.take j.val).length = j.val := by rw [List.length_take]; omega
      simp [hlen_tk]
    · intro w _ hne; split_ifs <;> simp_all
    · intro hnot
      have hz : ncCoeff (m.take j.val) f = 0 := by by_contra h; exact hnot ((mem_ncMonSupport_iff _ f).mpr h)
      simp [hz]
  · classical
    have hflt : (∑ w ∈ ncMonSupport f, ncCoeff w f •
        if w.length = j.val then if m <+: w then evalWordMat M (w.drop m.length) else 0 else 0) =
        ∑ w ∈ (ncMonSupport f).filter (fun w => w.length = j.val ∧ m <+: w),
          ncCoeff w f • evalWordMat M (w.drop m.length) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun w _ => ?_; split_ifs <;> simp_all
    rw [hflt]; unfold evalMat; symm
    refine Finset.sum_nbij' (fun u => m ++ u) (fun w => w.drop m.length) ?_ ?_ ?_ ?_ ?_
    · intro u hu; rw [mem_ncMonSupport_iff, ncCoeff_homogPart] at hu; split_ifs at hu with hlen_u
      · rw [ncCoeff_leftDeriv] at hu
        exact Finset.mem_filter.mpr ⟨(mem_ncMonSupport_iff _ f).mpr hu,
          by rw [List.length_append]; omega, List.prefix_append m u⟩
      · exact absurd rfl hu
    · intro w hw; obtain ⟨hw_supp, hw_len, ⟨u, rfl⟩⟩ := Finset.mem_filter.mp hw
      rw [List.drop_left, mem_ncMonSupport_iff, ncCoeff_homogPart]
      have hu_len : u.length = j.val - m.length := by rw [List.length_append] at hw_len; omega
      simp only [hu_len, ↓reduceIte, ncCoeff_leftDeriv]; exact (mem_ncMonSupport_iff _ f).mp hw_supp
    · intro _ _; exact List.drop_left
    · intro w hw; obtain ⟨_, _, ⟨u, rfl⟩⟩ := Finset.mem_filter.mp hw; simp
    · intro u hu; rw [mem_ncMonSupport_iff, ncCoeff_homogPart] at hu; split_ifs at hu with hlen_u
      · simp [ncCoeff_homogPart, hlen_u]
      · exact absurd rfl hu
/-- **Repaired Lemma 2.13 (`[AJR15-E3]`, Exact `m.length ≤ j ≤ D` Left-Derivative Block Sum):** For any `f :
NCPoly F n` with `ncDeg f ≤ D`, summing block `(0, j)` of `evalMat (leftDerivQueryMat D m M) f` over **`m.length
≤ j ≤ D`** recovers `evalMat M (leftDeriv m f)` in a single black-box evaluation of `f`. -/
theorem lemma2_13_leftDeriv_blackbox_repaired {F : Type*} [Semiring F] {n D t : Nat}
    (m : List (Fin n)) (M : Fin n → Matrix (Fin t) (Fin t) F) {f : NCPoly F n} (hf_deg : ncDeg f ≤ D) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin (D + 1) => m.length ≤ j.val),
      extractBlock (evalMat (leftDerivQueryMat D m M) f) ⟨0, Nat.zero_lt_succ D⟩ j) =
    evalMat M (leftDeriv m f) := by
  have hcongr : (∑ j ∈ Finset.univ.filter (fun j : Fin (D + 1) => m.length ≤ j.val),
      extractBlock (evalMat (leftDerivQueryMat D m M) f) ⟨0, Nat.zero_lt_succ D⟩ j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (D + 1) => m.length ≤ j.val),
        evalMat M (homogPart (j.val - m.length) (leftDeriv m f)) :=
    Finset.sum_congr rfl fun j hj => by
      rw [extractBlock_leftDerivQueryMat]; simp [Nat.not_lt.mpr (Finset.mem_filter.mp hj).2]
  rw [hcongr]; refine sum_filter_homogPart_evalMat m.length D M (leftDeriv m f) (fun hgt => ?_) (fun _ => ?_)
  · apply ncCoeff_ext; intro u; rw [ncCoeff_leftDeriv, ncCoeff_zero]; by_contra hne
    have := length_le_ncDeg ((mem_ncMonSupport_iff _ f).mpr hne); rw [List.length_append] at this; omega
  · by_cases h0 : leftDeriv m f = 0 <;> [simp [h0]; skip]
    obtain ⟨u, hu, hu_deg⟩ := exists_max_deg_word h0
    have hmu : m ++ u ∈ ncMonSupport f :=
      (mem_ncMonSupport_iff _ f).mpr (by simpa [ncCoeff_leftDeriv] using (mem_ncMonSupport_iff u _).mp hu)
    have := length_le_ncDeg hmu; rw [List.length_append] at this; omega
/-- **`[AJR15-E3]` Triple-Bug Falsification of Printed Lemma 2.13 (`lemma2_13_e3_triple_bug_falsification`):**
Over every field `F`, AJR '15's printed sum `∑_{j=2}^{D+1} [f(M)]_{1, j+1}` (0-indexed blocks `(0, j)` for `2 ≤
j ≤ D + 1`) fails in three independent ways: (1) `j = D + 1` OOB; (2) `k = 1` (`D = 2, f = x_0`) gives `0 ≠ 1`;
(3) `k = 3` (`D = 4, f = x_0 x_1 + x_0 x_1 x_2 x_3` at `M_3 = 0`) gives polluted `1 ≠ 0`. -/
theorem lemma2_13_e3_triple_bug_falsification (F : Type*) [Field F] : (∀ D : Nat, ¬ (D + 1 < D + 1)) ∧
    (let f1 : NCPoly F 1 := ncVar F 0; let M1 : Fin 1 → Matrix (Fin 1) (Fin 1) F := fun _ => 1
     (∑ j ∈ Finset.univ.filter (fun j : Fin 3 => 2 ≤ j.val),
        extractBlock (evalMat (leftDerivQueryMat 2 [0] M1) f1) ⟨0, by omega⟩ j) = 0 ∧
     evalMat M1 (leftDeriv [0] f1) = 1 ∧ (∑ j ∈ Finset.univ.filter (fun j : Fin 3 => 2 ≤ j.val),
        extractBlock (evalMat (leftDerivQueryMat 2 [0] M1) f1) ⟨0, by omega⟩ j) ≠
      evalMat M1 (leftDeriv [0] f1)) ∧
    (let x : Fin 4 → NCPoly F 4 := ncVar F; let f3 : NCPoly F 4 := x 0 * x 1 + x 0 * x 1 * x 2 * x 3
     let m3 : List (Fin 4) := [0, 1, 2]; let M3 : Fin 4 → Matrix (Fin 1) (Fin 1) F := fun i => if i = 3 then 0 else 1
     (∑ j ∈ Finset.univ.filter (fun j : Fin 5 => 2 ≤ j.val),
        extractBlock (evalMat (leftDerivQueryMat 4 m3 M3) f3) ⟨0, by omega⟩ j) = 1 ∧
     evalMat M3 (leftDeriv m3 f3) = 0 ∧ (∑ j ∈ Finset.univ.filter (fun j : Fin 5 => 2 ≤ j.val),
        extractBlock (evalMat (leftDerivQueryMat 4 m3 M3) f3) ⟨0, by omega⟩ j) ≠
      evalMat M3 (leftDeriv m3 f3)) := by
  have h1_ne_0 : (1 : Matrix (Fin 1) (Fin 1) F) ≠ 0 := fun h =>
    (one_ne_zero (α := F)) (by simpa using congrFun (congrFun h (0 : Fin 1)) (0 : Fin 1))
  refine ⟨fun D => Nat.lt_irrefl (D + 1), ?_, ?_⟩
  · intro f1 M1
    have hflt : Finset.univ.filter (fun j : Fin 3 => 2 ≤ j.val) = {⟨2, by omega⟩} := by
      ext j; fin_cases j <;> simp
    have hld1 : leftDeriv [0] f1 = ncMonomial [] (1 : F) := ncCoeff_ext fun w => by simp [f1]
    have hhp1 : homogPart 1 (leftDeriv [0] f1) = 0 := ncCoeff_ext fun w => by
      rw [hld1, ncCoeff_homogPart]; split_ifs with h
      · have : ([] : List (Fin 1)) ≠ w := fun heq => by rw [← heq] at h; simp at h
        simp [this]
      · simp
    have hev0 : extractBlock (evalMat (leftDerivQueryMat 2 [0] M1) f1) ⟨0, by omega⟩ ⟨2, by omega⟩ = 0 := by
      rw [extractBlock_leftDerivQueryMat]
      change (if (2 : Nat) < 1 then _ else evalMat M1 (homogPart 1 (leftDeriv [0] f1))) = 0; simp [hhp1]
    have hev1 : evalMat M1 (leftDeriv [0] f1) = 1 := by rw [hld1, evalMat_ncMonomial]; simp [evalWordMat]
    refine ⟨by rw [hflt, Finset.sum_singleton, hev0], hev1, ?_⟩
    rw [hflt, Finset.sum_singleton, hev0, hev1]; exact h1_ne_0.symm
  · intro x f3 m3 M3
    have hf3_eq : f3 = ncMonomial [0, 1] (1 : F) + ncMonomial [0, 1, 2, 3] (1 : F) := by
      simp [f3, x, ncVar, ncMonomial_mul_ncMonomial]
    have hld3 : leftDeriv m3 f3 = ncMonomial [3] (1 : F) := ncCoeff_ext fun w => by
      rw [hf3_eq, ncCoeff_leftDeriv, ncCoeff_add, ncCoeff_ncMonomial, ncCoeff_ncMonomial, ncCoeff_ncMonomial]
      have hne2 : ([0, 1] : List (Fin 4)) ≠ m3 ++ w := fun h => by have := congrArg List.length h; simp [m3] at this
      have heq4 : ([0, 1, 2, 3] : List (Fin 4)) = m3 ++ w ↔ [3] = w := by simp [m3]
      by_cases hw3 : [3] = w
      · rw [← hw3]; simp [m3]
      · have hne4 : ([0, 1, 2, 3] : List (Fin 4)) ≠ m3 ++ w := fun h => hw3 (heq4.mp h)
        simp [hne2, hne4, hw3]
    have hev_true : evalMat M3 (leftDeriv m3 f3) = 0 := by rw [hld3, evalMat_ncMonomial]; simp [evalWordMat, M3]
    have hhp0 : homogPart 0 (leftDeriv m3 f3) = 0 := ncCoeff_ext fun w => by
      rw [hld3, ncCoeff_homogPart]
      by_cases h : w.length = 0 <;> [(rw [List.eq_nil_of_length_eq_zero h]; simp); simp [h]]
    have hhp1 : homogPart 1 (leftDeriv m3 f3) = ncMonomial [3] (1 : F) := ncCoeff_ext fun w => by
      rw [hld3, ncCoeff_homogPart]; by_cases h : w.length = 1
      · simp [h]
      · have hne : ([3] : List (Fin 4)) ≠ w := fun heq => h (by rw [← heq]; rfl); simp [h, hne]
    have hflt : Finset.univ.filter (fun j : Fin 5 => 2 ≤ j.val) = {⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} := by
      ext j; fin_cases j <;> simp
    have hb2 : extractBlock (evalMat (leftDerivQueryMat 4 m3 M3) f3) ⟨0, by omega⟩ ⟨2, by omega⟩ = 1 := by
      rw [extractBlock_leftDerivQueryMat]; have htk : m3.take 2 = [0, 1] := rfl
      have hc2 : ncCoeff [0, 1] f3 = 1 := by rw [hf3_eq]; simp
      change (if (2 : Nat) < 3 then ncCoeff (m3.take 2) f3 • 1 else _) = 1; simp [htk, hc2]
    have hb3 : extractBlock (evalMat (leftDerivQueryMat 4 m3 M3) f3) ⟨0, by omega⟩ ⟨3, by omega⟩ = 0 := by
      rw [extractBlock_leftDerivQueryMat]
      change (if (3 : Nat) < 3 then _ else evalMat M3 (homogPart 0 (leftDeriv m3 f3))) = 0; simp [hhp0]
    have hb4 : extractBlock (evalMat (leftDerivQueryMat 4 m3 M3) f3) ⟨0, by omega⟩ ⟨4, by omega⟩ = 0 := by
      rw [extractBlock_leftDerivQueryMat]
      change (if (4 : Nat) < 3 then _ else evalMat M3 (homogPart 1 (leftDeriv m3 f3))) = 0
      simp [hhp1, evalWordMat, M3]
    have hsum_bad : (∑ j ∈ Finset.univ.filter (fun j : Fin 5 => 2 ≤ j.val),
        extractBlock (evalMat (leftDerivQueryMat 4 m3 M3) f3) ⟨0, by omega⟩ j) = 1 := by
      rw [hflt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton, hb2, hb3, hb4, add_zero, add_zero]
    exact ⟨hsum_bad, hev_true, by rw [hsum_bad, hev_true]; exact h1_ne_0⟩
/-- **3-Zone Superdiagonal Slice Matrix (`threeZoneSliceMat`, `[AJR15-E3]`):** Matches prefix `m₁` with `I_t` on
Zone 1 (`0 ≤ a < |m₁|`), evaluates `M i` on Zone 2 (`|m₁| ≤ a < j - |m₂|`), and matches suffix `m₂` with `I_t`
on Zone 3 (`j - |m₂| ≤ a < j`). -/
def threeZoneSliceMat {F : Type*} [Semiring F] {n t : Nat} (j : Nat) (m₁ m₂ : List (Fin n))
    (M : Fin n → Matrix (Fin t) (Fin t) F) (i : Fin n) : Matrix (Fin (j + 1) × Fin t) (Fin (j + 1) × Fin t) F :=
  superdiagBlockMat (B := j) fun a _ =>
    if ha1 : a < m₁.length then if m₁[a] = i then 1 else 0 else if a < j - m₂.length then M i
    else if hidx : a - (j - m₂.length) < m₂.length then
      if m₂[a - (j - m₂.length)] = i then 1 else 0
    else 0
/-- Block `(0, j)` of `evalMat (threeZoneSliceMat j m₁ m₂ M) f` when `|m₁| + |m₂| ≤ j` evaluates `homogPart (j -
|m₁| - |m₂|) (leftDeriv m₁ (rightDeriv m₂ f))` at `M`. -/
theorem extractBlock_threeZoneSliceMat {F : Type*} [Semiring F] {n t : Nat} (j : Nat)
    (m₁ m₂ : List (Fin n)) (hj : m₁.length + m₂.length ≤ j)
    (M : Fin n → Matrix (Fin t) (Fin t) F) (f : NCPoly F n) :
    extractBlock (evalMat (threeZoneSliceMat j m₁ m₂ M) f) ⟨0, Nat.zero_lt_succ j⟩
      ⟨j, Nat.lt_succ_self j⟩ =
      evalMat M (homogPart (j - m₁.length - m₂.length) (leftDeriv m₁ (rightDeriv m₂ f))) := by
  have hblk_lin : extractBlock (evalMat (threeZoneSliceMat j m₁ m₂ M) f)
      ⟨0, Nat.zero_lt_succ j⟩ ⟨j, Nat.lt_succ_self j⟩ =
      ∑ w ∈ ncMonSupport f, ncCoeff w f •
        extractBlock (evalWordMat (threeZoneSliceMat j m₁ m₂ M) w)
          ⟨0, Nat.zero_lt_succ j⟩ ⟨j, Nat.lt_succ_self j⟩ := by
    ext p q; simp [extractBlock, evalMat, Matrix.sum_apply]
  rw [hblk_lin]; obtain ⟨hsplit_prod, hmatch_prod⟩ := ofFn_split_and_match_prod (F := F) (n := n) (t := t)
  set dMid := j - m₁.length - m₂.length
  have hdMid_eq : j - m₂.length - m₁.length = dMid := by dsimp [dMid]; omega
  have hword : ∀ w : List (Fin n),
      extractBlock (evalWordMat (threeZoneSliceMat j m₁ m₂ M) w)
        ⟨0, Nat.zero_lt_succ j⟩ ⟨j, Nat.lt_succ_self j⟩ =
      if w.length = j ∧ w.take m₁.length = m₁ ∧ w.drop (j - m₂.length) = m₂ then
        evalWordMat M ((w.drop m₁.length).take dMid)
      else 0 := fun w => by
    unfold threeZoneSliceMat; rw [evalWordMat_superdiagBlockMat]; simp only [Nat.zero_add]
    by_cases hlen : w.length = j
    · rw [dite_eq_left_iff.mpr fun hnot => absurd hlen hnot]; conv_rhs => simp only [hlen, true_and]
      let g : (r : Nat) → r < (m₁.length + dMid) + m₂.length → Matrix (Fin t) (Fin t) F := fun r hr =>
        if ha1 : r < m₁.length then if m₁[r] = w[r]'(by omega) then 1 else 0
        else if r < j - m₂.length then M (w[r]'(by omega))
        else if hidx : r - (j - m₂.length) < m₂.length then
          if m₂[r - (j - m₂.length)] = w[r]'(by omega) then 1 else 0
        else 0
      have hlen3 : w.length = (m₁.length + dMid) + m₂.length := by dsimp [dMid]; omega
      have hrew : (List.ofFn fun r : Fin w.length =>
          if ha1 : r.val < m₁.length then if m₁[r.val] = w[r.val] then (1 : Matrix (Fin t) (Fin t) F) else 0
          else if r.val < j - m₂.length then M w[r.val]
          else if hidx : r.val - (j - m₂.length) < m₂.length then
            if m₂[r.val - (j - m₂.length)] = w[r.val] then 1 else 0
          else 0) = List.ofFn fun r : Fin ((m₁.length + dMid) + m₂.length) => g r.val r.isLt :=
        List.ext_getElem (by simp [hlen3]) fun _ _ _ => by simp [g]
      rw [hrew, hsplit_prod (m₁.length + dMid) m₂.length g, hsplit_prod m₁.length dMid (fun r hr => g r (by omega))]
      have hp1 : (List.ofFn fun r : Fin m₁.length => g r.val (by omega)).prod =
          if w.take m₁.length = m₁ then 1 else 0 := by
        have htk : (w.take m₁.length).length = m₁.length := by rw [List.length_take]; omega
        have hf1 : (List.ofFn fun r : Fin m₁.length => g r.val (by omega)) =
            List.ofFn fun r : Fin (w.take m₁.length).length =>
              if m₁[r.val]'(by omega) = (w.take m₁.length)[r.val] then 1 else 0 :=
          List.ext_getElem (by simp [htk]) fun r h1 _ => by simp [g, List.getElem_take]
        rw [hf1, hmatch_prod m₁ (w.take m₁.length) htk]
      have hp2 : (List.ofFn fun r : Fin dMid => g (m₁.length + r.val) (by omega)) =
          ((w.drop m₁.length).take dMid).map M :=
        List.ext_getElem (by simp [List.length_take, List.length_drop, hlen]; dsimp [dMid]; omega)
          fun r h1 _ => by
            have hr_lt : r < dMid := by simpa using h1
            have hy2 : m₁.length + r < j - m₂.length := by dsimp [dMid] at hr_lt; omega
            simp [g, hy2, List.getElem_take, List.getElem_drop]
      have hp3 : (List.ofFn fun r : Fin m₂.length => g ((m₁.length + dMid) + r.val) (by omega)).prod =
          if w.drop (j - m₂.length) = m₂ then 1 else 0 := by
        have hdr : (w.drop (j - m₂.length)).length = m₂.length := by rw [List.length_drop]; omega
        have hsum_j : m₁.length + dMid = j - m₂.length := by dsimp [dMid]; omega
        have hf3 : (List.ofFn fun r : Fin m₂.length => g ((m₁.length + dMid) + r.val) (by omega)) =
            List.ofFn fun r : Fin (w.drop (j - m₂.length)).length =>
              if m₂[r.val]'(by omega) = (w.drop (j - m₂.length))[r.val] then 1 else 0 :=
          List.ext_getElem (by simp [hdr]) fun r h1 _ => by
            have hr_lt : r < m₂.length := by simpa using h1
            have hn1 : ¬ (j - m₂.length) + r < m₁.length := by omega
            simp only [List.getElem_ofFn, g, hsum_j, List.getElem_drop]
            simp [hn1, hr_lt]
        rw [hf3, hmatch_prod m₂ (w.drop (j - m₂.length)) hdr]
      rw [hp1, hp2, hp3]; change (_ * evalWordMat M ((w.drop m₁.length).take dMid)) * _ = _
      by_cases hc1 : w.take m₁.length = m₁ <;> by_cases hc2 : w.drop (j - m₂.length) = m₂ <;> simp [hc1, hc2]
    · simp [hlen]
  simp_rw [hword]; classical
  simp_rw [smul_ite, smul_zero, ← Finset.sum_filter]; unfold evalMat; symm
  refine Finset.sum_nbij' (fun u => m₁ ++ u ++ m₂) (fun w => (w.drop m₁.length).take dMid) ?_ ?_ ?_ ?_ ?_
  · intro u hu; rw [mem_ncMonSupport_iff, ncCoeff_homogPart] at hu; split_ifs at hu with hu_len
    · rw [ncCoeff_leftDeriv, ncCoeff_rightDeriv] at hu
      refine Finset.mem_filter.mpr ⟨(mem_ncMonSupport_iff _ f).mpr hu, by simp [hu_len]; omega,
        by rw [List.append_assoc, List.take_left], ?_⟩
      have hmu_len : (m₁ ++ u).length = j - m₂.length := by simp [hu_len]; omega
      rw [← hmu_len, List.drop_left]
    · exact absurd rfl hu
  · intro w hw; obtain ⟨hw_supp, hw_len, htk, hdr⟩ := Finset.mem_filter.mp hw
    set u := (w.drop m₁.length).take dMid
    have hu_len : u.length = dMid := by simp [u, List.length_take, List.length_drop, hw_len]; omega
    have hw_eq : m₁ ++ u ++ m₂ = w := by
      conv_rhs => rw [← List.take_append_drop (j - m₂.length) w,
        ← List.take_append_drop m₁.length (w.take (j - m₂.length))]
      rw [List.take_take, Nat.min_eq_left (by omega), htk, List.drop_take, hdMid_eq, hdr]
    rw [mem_ncMonSupport_iff, ncCoeff_homogPart]
    simp only [hu_len, ↓reduceIte, ncCoeff_leftDeriv, ncCoeff_rightDeriv, hw_eq]
    exact (mem_ncMonSupport_iff w f).mp hw_supp
  · intro u hu; rw [mem_ncMonSupport_iff, ncCoeff_homogPart] at hu; split_ifs at hu with hu_len
    · rw [List.append_assoc, List.drop_left, ← hu_len, List.take_left]
    · exact absurd rfl hu
  · intro w hw; obtain ⟨_, hw_len, htk, hdr⟩ := Finset.mem_filter.mp hw
    have hw_eq : m₁ ++ (w.drop m₁.length).take dMid ++ m₂ = w := by
      conv_rhs => rw [← List.take_append_drop (j - m₂.length) w,
        ← List.take_append_drop m₁.length (w.take (j - m₂.length))]
      rw [List.take_take, Nat.min_eq_left (by omega), htk, List.drop_take, hdMid_eq, hdr]
    exact hw_eq
  · intro u hu; rw [mem_ncMonSupport_iff, ncCoeff_homogPart] at hu; split_ifs at hu with hu_len
    · have hdrop : ((m₁ ++ u ++ m₂).drop m₁.length).take dMid = u := by
        rw [List.append_assoc, List.drop_left, ← hu_len, List.take_left]
      simp only [ncCoeff_homogPart, hu_len, ↓reduceIte, ncCoeff_leftDeriv, ncCoeff_rightDeriv]; rw [hdrop]
    · exact absurd rfl hu
/-- Combined block-diagonal index type `Σ j : Fin (D + 1), Fin (j.val + 1) × Fin t` for a single black-box
mixed-derivative query across all homogeneous degree slices `0 ≤ j ≤ D`. -/
abbrev MixedQueryIdx (D t : Nat) := Σ j : Fin (D + 1), Fin (j.val + 1) × Fin t
/-- **Unified Single-Query 3-Zone Block-Diagonal Query Matrix (`mixedDerivQueryMat`, `[AJR15-E3]`):** Places
`threeZoneSliceMat j m₁ m₂ M` on each diagonal slice `j : Fin (D + 1)` so **one** black-box query to `f`
evaluates `∂^l_{m₁}(∂^r_{m₂} f)(M)` across all homogeneous slices simultaneously. -/
def mixedDerivQueryMat {F : Type*} [Semiring F] {n t : Nat} (D : Nat) (m₁ m₂ : List (Fin n))
    (M : Fin n → Matrix (Fin t) (Fin t) F) (i : Fin n) : Matrix (MixedQueryIdx D t) (MixedQueryIdx D t) F :=
  fun ⟨j₁, p⟩ ⟨j₂, q⟩ => if h : j₁ = j₂ then threeZoneSliceMat j₁.val m₁ m₂ M i p (h ▸ q) else 0
/-- Extract block `(0, j)` from diagonal slice `j : Fin (D + 1)` of a `MixedQueryIdx D t` matrix. -/
def extractMixedSlice {F : Type*} {D t : Nat}
    (X : Matrix (MixedQueryIdx D t) (MixedQueryIdx D t) F) (j : Fin (D + 1)) : Matrix (Fin t) (Fin t) F :=
  fun p q => X ⟨j, (⟨0, Nat.zero_lt_succ j.val⟩, p)⟩ ⟨j, (⟨j.val, Nat.lt_succ_self j.val⟩, q)⟩
/-- Diagonal slice `j` of `evalMat (mixedDerivQueryMat D m₁ m₂ M) f` equals block `(0, j)` of `evalMat
(threeZoneSliceMat j m₁ m₂ M) f`. -/
theorem extractMixedSlice_evalMat {F : Type*} [Semiring F] {n D t : Nat}
    (m₁ m₂ : List (Fin n)) (M : Fin n → Matrix (Fin t) (Fin t) F) (f : NCPoly F n) (j : Fin (D + 1)) :
    extractMixedSlice (evalMat (mixedDerivQueryMat D m₁ m₂ M) f) j =
      extractBlock (evalMat (threeZoneSliceMat j.val m₁ m₂ M) f)
        ⟨0, Nat.zero_lt_succ j.val⟩ ⟨j.val, Nat.lt_succ_self j.val⟩ := by
  have hdiag : ∀ (w : List (Fin n)) (j₁ j₂ : Fin (D + 1))
      (p : Fin (j₁.val + 1) × Fin t) (q : Fin (j₂.val + 1) × Fin t),
      evalWordMat (mixedDerivQueryMat D m₁ m₂ M) w ⟨j₁, p⟩ ⟨j₂, q⟩ =
        if h : j₁ = j₂ then evalWordMat (threeZoneSliceMat j₁.val m₁ m₂ M) w p (h ▸ q) else 0 := by
    intro w; induction w with
    | nil =>
      intro j₁ j₂ p q; simp only [evalWordMat, List.map_nil, List.prod_nil, Matrix.one_apply]
      by_cases hj : j₁ = j₂
      · subst hj; simp
      · have hne : (⟨j₁, p⟩ : MixedQueryIdx D t) ≠ ⟨j₂, q⟩ := fun h => hj (congrArg Sigma.fst h)
        simp [hj, hne]
    | cons x tl ih =>
      intro j₁ j₂ p q
      simp only [evalWordMat, List.map_cons, List.prod_cons, Matrix.mul_apply, Fintype.sum_sigma] at ih ⊢
      rw [Finset.sum_eq_single j₁]
      · simp only [mixedDerivQueryMat, ↓reduceDIte]
        by_cases hj : j₁ = j₂ <;> [ (subst hj; simp only [↓reduceDIte, ih j₁ j₁]); simp [hj, ih j₁ j₂]]
      · intro k _ hk; refine Finset.sum_eq_zero fun r _ => ?_
        have hjk : j₁ ≠ k := hk.symm; simp [mixedDerivQueryMat, hjk]
      · intro hnot; exact absurd (Finset.mem_univ j₁) hnot
  ext p q; simp only [extractMixedSlice, extractBlock, evalMat, Matrix.sum_apply, Matrix.smul_apply]
  refine Finset.sum_congr rfl fun w _ => ?_; rw [hdiag]; simp
/-- **Single-Query Mixed & Right Black-Box Partial Derivative (`lemma2_13_mixedDeriv_single_query`):** For any
`f : NCPoly F n` with `ncDeg f ≤ D`, summing `extractMixedSlice` over `m₁.length + m₂.length ≤ j ≤ D` from a
**single** black-box evaluation `evalMat (mixedDerivQueryMat D m₁ m₂ M) f` computes `evalMat M (leftDeriv m₁
(rightDeriv m₂ f))`. -/
theorem lemma2_13_mixedDeriv_single_query {F : Type*} [Semiring F] {n D t : Nat}
    (m₁ m₂ : List (Fin n)) (M : Fin n → Matrix (Fin t) (Fin t) F) {f : NCPoly F n} (hf_deg : ncDeg f ≤ D) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin (D + 1) => m₁.length + m₂.length ≤ j.val),
      extractMixedSlice (evalMat (mixedDerivQueryMat D m₁ m₂ M) f) j) =
    evalMat M (leftDeriv m₁ (rightDeriv m₂ f)) := by
  set g := leftDeriv m₁ (rightDeriv m₂ f)
  have hcongr : (∑ j ∈ Finset.univ.filter (fun j : Fin (D + 1) => m₁.length + m₂.length ≤ j.val),
      extractMixedSlice (evalMat (mixedDerivQueryMat D m₁ m₂ M) f) j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (D + 1) => m₁.length + m₂.length ≤ j.val),
        evalMat M (homogPart (j.val - (m₁.length + m₂.length)) g) :=
    Finset.sum_congr rfl fun j hj => by
      rw [extractMixedSlice_evalMat, extractBlock_threeZoneSliceMat j.val m₁ m₂ (Finset.mem_filter.mp hj).2,
        Nat.sub_sub]
  rw [hcongr]
  refine sum_filter_homogPart_evalMat (m₁.length + m₂.length) D M g (fun hgt => ?_) (fun _ => ?_)
  · apply ncCoeff_ext; intro u; rw [ncCoeff_zero]; dsimp [g]; rw [ncCoeff_leftDeriv, ncCoeff_rightDeriv]
    by_contra hne; have := length_le_ncDeg ((mem_ncMonSupport_iff _ f).mpr hne)
    simp only [List.length_append] at this; omega
  · by_cases hg0 : g = 0 <;> [simp [hg0]; skip]
    obtain ⟨u, hu, _⟩ := exists_max_deg_word hg0
    have hm_supp : m₁ ++ u ++ m₂ ∈ ncMonSupport f :=
      (mem_ncMonSupport_iff _ f).mpr (by simpa [g] using (mem_ncMonSupport_iff u g).mp hu)
    have := length_le_ncDeg hm_supp; simp only [List.length_append] at this; omega
/-- **Single-Query Right Black-Box Partial Derivative (`lemma2_13_rightDeriv_single_query`):** Specialization of
`lemma2_13_mixedDeriv_single_query` at `m₁ = []`. -/
theorem lemma2_13_rightDeriv_single_query {F : Type*} [Semiring F] {n D t : Nat}
    (m₂ : List (Fin n)) (M : Fin n → Matrix (Fin t) (Fin t) F) {f : NCPoly F n} (hf_deg : ncDeg f ≤ D) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin (D + 1) => m₂.length ≤ j.val),
      extractMixedSlice (evalMat (mixedDerivQueryMat D [] m₂ M) f) j) =
    evalMat M (rightDeriv m₂ f) := by
  simpa using lemma2_13_mixedDeriv_single_query [] m₂ M hf_deg
/-- **Theorem 2.10 (AJR '15, Black-Box Matrix Access to Every Variable-Disjoint Factor):** Scaling the
**single** black-box matrix evaluation `evalMat (mixedDerivQueryMat D m₁ m₃ M) (g₁ * g₂ * g₃)` by
`(ncCoeff m₁ g₁ * ncCoeff m₃ g₃)⁻¹` recovers `evalMat M g₂` identically over any matrix dimension `t`. -/
theorem theorem2_10_blackbox_varDisjoint_factor_access {F : Type*} [Field F] {n D t : Nat} {g₁ g₂ g₃ : NCPoly F n}
    (hd12 : Disjoint (ncVarSupport g₁) (ncVarSupport g₂)) (hd13 : Disjoint (ncVarSupport g₁) (ncVarSupport g₃))
    (hd23 : Disjoint (ncVarSupport g₂) (ncVarSupport g₃)) {m₁ m₂ m₃ : List (Fin n)}
    (hm₁ : m₁ ∈ ncMonSupport g₁) (hdeg₁ : m₁.length = ncDeg g₁)
    (hm₂ : m₂ ∈ ncMonSupport g₂) (hdeg₂ : m₂.length = ncDeg g₂)
    (hm₃ : m₃ ∈ ncMonSupport g₃) (hdeg₃ : m₃.length = ncDeg g₃)
    (hf_deg : ncDeg (g₁ * g₂ * g₃) ≤ D) (M : Fin n → Matrix (Fin t) (Fin t) F) :
    (ncCoeff m₁ g₁ * ncCoeff m₃ g₃)⁻¹ •
      (∑ j ∈ Finset.univ.filter (fun j : Fin (D + 1) => m₁.length + m₃.length ≤ j.val),
        extractMixedSlice (evalMat (mixedDerivQueryMat D m₁ m₃ M) (g₁ * g₂ * g₃)) j) =
    evalMat M g₂ := by
  obtain ⟨_, hne, hderiv⟩ :=
    theorem2_8_inclusive_range_factor_extract hd12 hd13 hd23 hm₁ hdeg₁ hm₂ hdeg₂ hm₃ hdeg₃
  rw [lemma2_13_mixedDeriv_single_query m₁ m₃ M hf_deg, hderiv, evalMat_smul, smul_smul,
    inv_mul_cancel₀ hne, one_smul]
/-- Concrete multi-field verification of `[AJR15-E2b]` and `[AJR15-E3]` over `ℚ, 𝔽_2, 𝔽_3, 𝔽_5`. -/
theorem ajr15_core2_multi_field_witnesses : (¬ ∃ a b : Nat, 1 ≤ a ∧ a < b ∧ b < 2) ∧
    (let f3_q : NCPoly ℚ 4 := ncVar ℚ 0 * ncVar ℚ 1 + ncVar ℚ 0 * ncVar ℚ 1 * ncVar ℚ 2 * ncVar ℚ 3
     let M3_q : Fin 4 → Matrix (Fin 1) (Fin 1) ℚ := fun i => if i = 3 then 0 else 1
     (∑ j ∈ Finset.univ.filter (fun j : Fin 5 => 2 ≤ j.val),
        extractBlock (evalMat (leftDerivQueryMat 4 [0, 1, 2] M3_q) f3_q) ⟨0, by omega⟩ j) ≠
      evalMat M3_q (leftDeriv [0, 1, 2] f3_q)) ∧
    (let f3_2 : NCPoly (ZMod 2) 4 :=
        ncVar (ZMod 2) 0 * ncVar (ZMod 2) 1 +
        ncVar (ZMod 2) 0 * ncVar (ZMod 2) 1 * ncVar (ZMod 2) 2 * ncVar (ZMod 2) 3
     let M3_2 : Fin 4 → Matrix (Fin 1) (Fin 1) (ZMod 2) := fun i => if i = 3 then 0 else 1
     (∑ j ∈ Finset.univ.filter (fun j : Fin 5 => 2 ≤ j.val),
        extractBlock (evalMat (leftDerivQueryMat 4 [0, 1, 2] M3_2) f3_2) ⟨0, by omega⟩ j) ≠
      evalMat M3_2 (leftDeriv [0, 1, 2] f3_2)) ∧
    (let f3_3 : NCPoly (ZMod 3) 4 :=
        ncVar (ZMod 3) 0 * ncVar (ZMod 3) 1 +
        ncVar (ZMod 3) 0 * ncVar (ZMod 3) 1 * ncVar (ZMod 3) 2 * ncVar (ZMod 3) 3
     let M3_3 : Fin 4 → Matrix (Fin 1) (Fin 1) (ZMod 3) := fun i => if i = 3 then 0 else 1
     (∑ j ∈ Finset.univ.filter (fun j : Fin 5 => 2 ≤ j.val),
        extractBlock (evalMat (leftDerivQueryMat 4 [0, 1, 2] M3_3) f3_3) ⟨0, by omega⟩ j) ≠
      evalMat M3_3 (leftDeriv [0, 1, 2] f3_3)) ∧
    (let f3_5 : NCPoly (ZMod 5) 4 :=
        ncVar (ZMod 5) 0 * ncVar (ZMod 5) 1 +
        ncVar (ZMod 5) 0 * ncVar (ZMod 5) 1 * ncVar (ZMod 5) 2 * ncVar (ZMod 5) 3
     let M3_5 : Fin 4 → Matrix (Fin 1) (Fin 1) (ZMod 5) := fun i => if i = 3 then 0 else 1
     (∑ j ∈ Finset.univ.filter (fun j : Fin 5 => 2 ≤ j.val),
        extractBlock (evalMat (leftDerivQueryMat 4 [0, 1, 2] M3_5) f3_5) ⟨0, by omega⟩ j) ≠
      evalMat M3_5 (leftDeriv [0, 1, 2] f3_5)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨(theorem2_8_e2b_xy_empty_range_falsification ℚ).2.1,
    (lemma2_13_e3_triple_bug_falsification ℚ).2.2.2.2, (lemma2_13_e3_triple_bug_falsification (ZMod 2)).2.2.2.2,
    (lemma2_13_e3_triple_bug_falsification (ZMod 3)).2.2.2.2,
    (lemma2_13_e3_triple_bug_falsification (ZMod 5)).2.2.2.2⟩

end BlackBoxMatrixDerivatives

end PNP.AJR15NoncommPartialDerivPITCore
