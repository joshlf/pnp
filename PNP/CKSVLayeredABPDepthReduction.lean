/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CKSVPowerSumZeroDimCore
import PNP.WeaklySkewAndABPEquivCore
import PNP.AlgebraicNaturalProofsCore

/-!
# Layered Algebraic Branching Programs, Constant-Propagation Block Cuts, & Formula Cuts

This module formalizes the layered ABP and balanced arithmetic-formula reductions from:
1. Prashanth Chatterjee, Mrinal Kumar, Adrian She, and Ben Lee Volk
   (*Comput. Complex.* **31**(2):8, 2022, `doi:10.1007/s00037-022-00223-8`; prelim. *CCC* 2020,
   `doi:10.4230/LIPIcs.CCC.2020.2`, *"Quadratic Lower Bounds for Algebraic Branching Programs and
   Formulas"*).
2. Mrinal Kumar (*Comput. Complex.* **28**(3):409–435, 2019, `doi:10.1007/s00037-019-00186-3`,
   *"A quadratic lower bound for homogeneous algebraic branching programs"*).

Main contents:
- **Section 1 (Layered Degree-`Δ` ABPs & Block-Cut Constant Propagation):**
  Defines `LayeredPolyABP F n Δ` (layers `0 .. depth` with polynomial edge weights of
  `totalDegree ≤ Δ`), proves pigeonhole existence of sparse residue-class cut layers (`b * C.card ≤
  A.internalVerts`), and runs backward constant propagation (`layeredABP_block_cut_decomp`) to
  derive **`cksv_layered_polyABP_quadratic_lb`**: whenever `(d : F) ≠ 0`, `1 ≤ d`, `1 ≤ Δ`, any
  well-formed `LayeredPolyABP F n Δ` computing `powerSumPoly F n d` satisfies
  `n * ((d - 1) / Δ) ≤ 2 * A.internalVerts` (`Ω(n^2 / Δ)` at `d = n`).
- **Section 2 (Standard `Δ = 1` Layered `ABP` & Homogeneous `Kumar '19` Specialization):**
  Embeds any layered `WeaklySkewAndABPEquivCore.ABP F n` into `LayeredPolyABP F n 1`, yielding
  `n * (n - 1) ≤ 2 * A.numVerts` (`cksv_layered_standard_abp_quadratic_lb`) and the homogeneous
  specialization (`kumar19_homogeneous_abp_quadratic_lb`), alongside concrete `decide` witnesses.
- **Section 3 (Balanced Subtree Cuts on `ArithCirc` Formulas & `ESYM` Quadratic Lower Bound):**
  Proves heavy-child subtree finding (`exists_balanced_cut_path`), affine single-path linearity
  (`toMvPoly_eq_replace_const_add_pathCoeff`), and iterated constant-shifted decomposition
  (`arithCirc_cut_decomp`), establishing **`cksv_esymm_arithCirc_formula_lb`** (`d * (n + 1 - d) ≤
  4 * C.size` for `3 ≤ d ≤ n` over every field `F`) and `cksv_powerSum_arithCirc_formula_lb`.
-/

namespace PNP.CKSVLayeredABPDepthReduction

open scoped BigOperators
open PNP.CKSVPowerSumZeroDimCore
open PNP.WeaklySkewAndABPEquivCore
open PNP.AlgebraicNaturalProofsCore

/-! ## Section 1: Layered Degree-`Δ` ABPs & Backward Constant-Propagation Block Cuts -/

/-- Directed edge inside a layered generalized-degree Algebraic Branching Program connecting
vertex `srcIdx` in layer `ℓ` to vertex `dstIdx` in layer `ℓ + 1` with polynomial weight. -/
structure LayeredEdge (F : Type*) [CommSemiring F] (n : Nat) where
  srcIdx : Nat
  dstIdx : Nat
  weight : MvPolynomial (Fin n) F

/-- Layered Algebraic Branching Program over `F` in `n` variables whose layer-to-layer edges
have total degree at most `Δ`. -/
structure LayeredPolyABP (F : Type*) [CommSemiring F] (n Δ : Nat) where
  depth : Nat
  width : Nat → Nat
  srcIdx : Nat
  snkIdx : Nat
  edges : Nat → List (LayeredEdge F n)

namespace LayeredPolyABP

/-- Well-formedness predicate for `LayeredPolyABP F n Δ`: bounded endpoints and edge-weight
total degree `≤ Δ` across layers `0 .. depth - 1`. -/
def WellFormed {F : Type*} [CommRing F] {n Δ : Nat} (A : LayeredPolyABP F n Δ) : Prop :=
  A.srcIdx < A.width 0 ∧
  A.snkIdx < A.width A.depth ∧
  ∀ ℓ < A.depth, ∀ e ∈ A.edges ℓ,
    e.srcIdx < A.width ℓ ∧ e.dstIdx < A.width (ℓ + 1) ∧ e.weight.totalDegree ≤ Δ

/-- Total number of internal vertices across layers `1 .. depth - 1`. -/
def internalVerts {F : Type*} [CommSemiring F] {n Δ : Nat} (A : LayeredPolyABP F n Δ) : Nat :=
  ∑ ℓ ∈ Finset.Ico 1 A.depth, A.width ℓ

/-- Total number of vertices across all layers `0 .. depth`. -/
def totalVerts {F : Type*} [CommSemiring F] {n Δ : Nat} (A : LayeredPolyABP F n Δ) : Nat :=
  ∑ ℓ ∈ Finset.range (A.depth + 1), A.width ℓ

/-- Total number of edges across layers `0 .. depth - 1`. -/
def totalEdges {F : Type*} [CommSemiring F] {n Δ : Nat} (A : LayeredPolyABP F n Δ) : Nat :=
  ∑ ℓ ∈ Finset.range A.depth, (A.edges ℓ).length

/-- Polynomial computed at vertex `(ℓ, v)` of a `LayeredPolyABP F n Δ`. -/
noncomputable def layerVal {F : Type*} [CommRing F] {n Δ : Nat}
    (A : LayeredPolyABP F n Δ) : Nat → Nat → MvPolynomial (Fin n) F
  | 0, v => if v = A.srcIdx then 1 else 0
  | ℓ + 1, v =>
      let prev := A.layerVal ℓ
      ((A.edges ℓ).map fun e =>
        if e.dstIdx = v then prev e.srcIdx * e.weight else 0).sum

/-- Output polynomial computed at `(A.depth, A.snkIdx)` of `A`. -/
noncomputable def toMvPoly {F : Type*} [CommRing F] {n Δ : Nat}
    (A : LayeredPolyABP F n Δ) : MvPolynomial (Fin n) F :=
  A.layerVal A.depth A.snkIdx

/-- Total degree of `A.layerVal ℓ v` is at most `ℓ * Δ` for every well-formed `A` and `ℓ ≤ depth`. -/
theorem totalDegree_layerVal_le {F : Type*} [CommRing F] {n Δ : Nat}
    (A : LayeredPolyABP F n Δ) (hWF : A.WellFormed) :
    ∀ ℓ : Nat, ℓ ≤ A.depth → ∀ v : Nat, (A.layerVal ℓ v).totalDegree ≤ ℓ * Δ
  | 0, _, v => by
      dsimp only [layerVal]
      split_ifs <;> simp
  | ℓ + 1, hℓ, v => by
      have ih := totalDegree_layerVal_le A hWF ℓ (Nat.le_of_lt hℓ)
      dsimp only [layerVal]
      have hlist : ∀ es : List (LayeredEdge F n),
          (∀ e ∈ es, e.weight.totalDegree ≤ Δ) →
          (es.map fun e => if e.dstIdx = v then A.layerVal ℓ e.srcIdx * e.weight else 0).sum.totalDegree ≤
            (ℓ + 1) * Δ := by
        intro es hes
        induction es with
        | nil => simp
        | cons e es ihs =>
            simp only [List.map_cons, List.sum_cons]
            refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
            · split_ifs
              · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
                have hw := hes e (by simp)
                have hv := ih e.srcIdx
                calc (A.layerVal ℓ e.srcIdx).totalDegree + e.weight.totalDegree
                    ≤ ℓ * Δ + Δ := Nat.add_le_add hv hw
                  _ = (ℓ + 1) * Δ := by ring
              · simp
            · exact ihs fun e' he' => hes e' (by simp [he'])
      exact hlist (A.edges ℓ) fun e he => (hWF.2.2 ℓ hℓ e he).2.2

/-- Total degree of `A.toMvPoly` is at most `A.depth * Δ`. -/
theorem totalDegree_toMvPoly_le {F : Type*} [CommRing F] {n Δ : Nat}
    (A : LayeredPolyABP F n Δ) (hWF : A.WellFormed) :
    A.toMvPoly.totalDegree ≤ A.depth * Δ :=
  totalDegree_layerVal_le A hWF A.depth le_rfl A.snkIdx

/-- Pull a layer-`(ℓ + 1)` polynomial weight vector `P` one step backward along `A.edges ℓ`. -/
noncomputable def pullBackStep {F : Type*} [CommRing F] {n Δ : Nat}
    (A : LayeredPolyABP F n Δ) (ℓ : Nat)
    (P : Nat → MvPolynomial (Fin n) F) (u : Nat) : MvPolynomial (Fin n) F :=
  ((A.edges ℓ).map fun e => if e.srcIdx = u then e.weight * P e.dstIdx else 0).sum

private theorem list_sum_single_filter_src {F : Type*} [CommRing F] {n Δ : Nat}
    (A : LayeredPolyABP F n Δ) (ℓ : Nat) (W0 W1 : Nat)
    (P : Nat → MvPolynomial (Fin n) F) :
    ∀ es : List (LayeredEdge F n),
      (∀ e ∈ es, e.srcIdx < W0 ∧ e.dstIdx < W1) →
      ∑ v ∈ Finset.range W1,
        (es.map fun e => if e.dstIdx = v then A.layerVal ℓ e.srcIdx * e.weight else 0).sum * P v =
      ∑ u ∈ Finset.range W0,
        A.layerVal ℓ u *
          ((es.map fun e => if e.srcIdx = u then e.weight * P e.dstIdx else 0).sum)
  | [], _ => by simp
  | e :: es, hes => by
      have he : e.srcIdx < W0 ∧ e.dstIdx < W1 := hes e (by simp)
      have hes' : ∀ e' ∈ es, e'.srcIdx < W0 ∧ e'.dstIdx < W1 := fun e' h => hes e' (by simp [h])
      have ih := list_sum_single_filter_src A ℓ W0 W1 P es hes'
      simp only [List.map_cons, List.sum_cons, add_mul, mul_add, Finset.sum_add_distrib]
      rw [ih]
      congr 1
      have hL : ∑ v ∈ Finset.range W1,
            (if e.dstIdx = v then A.layerVal ℓ e.srcIdx * e.weight else 0) * P v =
          A.layerVal ℓ e.srcIdx * e.weight * P e.dstIdx := by
        have hcon : ∀ v ∈ Finset.range W1,
            (if e.dstIdx = v then A.layerVal ℓ e.srcIdx * e.weight else 0) * P v =
            if v = e.dstIdx then A.layerVal ℓ e.srcIdx * e.weight * P e.dstIdx else 0 := by
          intro v _
          by_cases hv : v = e.dstIdx
          · subst hv; simp
          · have hne : e.dstIdx ≠ v := fun h => hv h.symm
            simp [hv, hne]
        rw [Finset.sum_congr rfl hcon, Finset.sum_ite_eq']
        simp [he.2]
      have hR : ∑ u ∈ Finset.range W0,
            A.layerVal ℓ u * (if e.srcIdx = u then e.weight * P e.dstIdx else 0) =
          A.layerVal ℓ e.srcIdx * (e.weight * P e.dstIdx) := by
        have hcon : ∀ u ∈ Finset.range W0,
            A.layerVal ℓ u * (if e.srcIdx = u then e.weight * P e.dstIdx else 0) =
            if u = e.srcIdx then A.layerVal ℓ e.srcIdx * (e.weight * P e.dstIdx) else 0 := by
          intro u _
          by_cases hu : u = e.srcIdx
          · subst hu; simp
          · have hne : e.srcIdx ≠ u := fun h => hu h.symm
            simp [hu, hne]
        rw [Finset.sum_congr rfl hcon, Finset.sum_ite_eq']
        simp [he.1]
      rw [hL, hR, mul_assoc]

private theorem sum_layerVal_pullBackStep {F : Type*} [CommRing F] {n Δ : Nat}
    (A : LayeredPolyABP F n Δ) (hWF : A.WellFormed) (ℓ : Nat) (hℓ : ℓ < A.depth)
    (P : Nat → MvPolynomial (Fin n) F) :
    ∑ v ∈ Finset.range (A.width (ℓ + 1)), A.layerVal (ℓ + 1) v * P v =
      ∑ u ∈ Finset.range (A.width ℓ), A.layerVal ℓ u * A.pullBackStep ℓ P u := by
  dsimp only [layerVal, pullBackStep]
  exact list_sum_single_filter_src A ℓ (A.width ℓ) (A.width (ℓ + 1)) P (A.edges ℓ)
    fun e he => ⟨(hWF.2.2 ℓ hℓ e he).1, (hWF.2.2 ℓ hℓ e he).2.1⟩

private theorem totalDegree_pullBackStep_le {F : Type*} [CommRing F] {n Δ : Nat}
    (A : LayeredPolyABP F n Δ) (hWF : A.WellFormed) (ℓ : Nat) (hℓ : ℓ < A.depth)
    (P : Nat → MvPolynomial (Fin n) F) (D : Nat)
    (hP : ∀ v : Nat, (P v).totalDegree ≤ D) :
    ∀ u : Nat, (A.pullBackStep ℓ P u).totalDegree ≤ Δ + D := by
  intro u
  dsimp only [pullBackStep]
  have hlist : ∀ es : List (LayeredEdge F n),
      (∀ e ∈ es, e.weight.totalDegree ≤ Δ) →
      (es.map fun e => if e.srcIdx = u then e.weight * P e.dstIdx else 0).sum.totalDegree ≤ Δ + D := by
    intro es hes
    induction es with
    | nil => simp
    | cons e es ihs =>
        simp only [List.map_cons, List.sum_cons]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · split_ifs
          · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            exact Nat.add_le_add (hes e (by simp)) (hP e.dstIdx)
          · simp
        · exact ihs fun e' he' => hes e' (by simp [he'])
  exact hlist (A.edges ℓ) fun e he => (hWF.2.2 ℓ hℓ e he).2.2

/-- Iterate backward pullback across `m` consecutive layers from `ℓ + m` down to `ℓ`. -/
noncomputable def pullBackIter {F : Type*} [CommRing F] {n Δ : Nat}
    (A : LayeredPolyABP F n Δ) (ℓ : Nat) :
    Nat → (Nat → MvPolynomial (Fin n) F) → (Nat → MvPolynomial (Fin n) F)
  | 0, P => P
  | m + 1, P => A.pullBackStep ℓ (A.pullBackIter (ℓ + 1) m P)

private theorem sum_layerVal_pullBackIter {F : Type*} [CommRing F] {n Δ : Nat}
    (A : LayeredPolyABP F n Δ) (hWF : A.WellFormed) :
    ∀ (m ℓ : Nat), ℓ + m ≤ A.depth → ∀ (P : Nat → MvPolynomial (Fin n) F),
      ∑ v ∈ Finset.range (A.width (ℓ + m)), A.layerVal (ℓ + m) v * P v =
        ∑ u ∈ Finset.range (A.width ℓ), A.layerVal ℓ u * A.pullBackIter ℓ m P u
  | 0, ℓ, _, P => by simp [pullBackIter]
  | m + 1, ℓ, hm, P => by
      have hm' : (ℓ + 1) + m ≤ A.depth := by omega
      have hℓ : ℓ < A.depth := by omega
      have ih := sum_layerVal_pullBackIter A hWF m (ℓ + 1) hm' P
      have hstep := sum_layerVal_pullBackStep A hWF ℓ hℓ (A.pullBackIter (ℓ + 1) m P)
      have hrew : ℓ + (m + 1) = (ℓ + 1) + m := by omega
      rw [hrew, ih, hstep]
      rfl

private theorem totalDegree_pullBackIter_le {F : Type*} [CommRing F] {n Δ : Nat}
    (A : LayeredPolyABP F n Δ) (hWF : A.WellFormed) :
    ∀ (m ℓ : Nat), ℓ + m ≤ A.depth → ∀ (P : Nat → MvPolynomial (Fin n) F) (D : Nat),
      (∀ v : Nat, (P v).totalDegree ≤ D) →
      ∀ u : Nat, (A.pullBackIter ℓ m P u).totalDegree ≤ m * Δ + D
  | 0, ℓ, _, P, D, hP, u => by simpa [pullBackIter] using hP u
  | m + 1, ℓ, hm, P, D, hP, u => by
      have hm' : (ℓ + 1) + m ≤ A.depth := by omega
      have hℓ : ℓ < A.depth := by omega
      have ih := totalDegree_pullBackIter_le A hWF m (ℓ + 1) hm' P D hP
      have hstep := totalDegree_pullBackStep_le A hWF ℓ hℓ (A.pullBackIter (ℓ + 1) m P)
        (m * Δ + D) ih u
      have hrew : (m + 1) * Δ + D = Δ + (m * Δ + D) := by ring
      rw [hrew]
      exact hstep

private theorem pigeonhole_min_residue_layers {F : Type*} [CommSemiring F] {n Δ : Nat}
    (A : LayeredPolyABP F n Δ) {b : Nat} (hb : 1 ≤ b) :
    ∃ r0 < b,
      b * ∑ ℓ ∈ (Finset.Ico 1 A.depth).filter (fun ℓ => ℓ % b = r0), A.width ℓ ≤
        A.internalVerts := by
  classical
  let weightOf : Nat → Nat := fun r =>
    ∑ ℓ ∈ (Finset.Ico 1 A.depth).filter (fun ℓ => ℓ % b = r), A.width ℓ
  have hpart : ∑ r ∈ Finset.range b, weightOf r = A.internalVerts := by
    unfold weightOf internalVerts
    have hdisj : ((Finset.range b : Set Nat).PairwiseDisjoint
        fun r => (Finset.Ico 1 A.depth).filter (fun ℓ => ℓ % b = r)) := by
      intro r₁ _ r₂ _ hr
      change Disjoint ((Finset.Ico 1 A.depth).filter (fun ℓ => ℓ % b = r₁))
        ((Finset.Ico 1 A.depth).filter (fun ℓ => ℓ % b = r₂))
      rw [Finset.disjoint_left]
      intro ℓ h₁ h₂
      simp only [Finset.mem_filter] at h₁ h₂
      exact hr (h₁.2.symm.trans h₂.2)
    have hunion : (Finset.range b).biUnion (fun r =>
        (Finset.Ico 1 A.depth).filter (fun ℓ => ℓ % b = r)) = Finset.Ico 1 A.depth := by
      ext ℓ
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hℓ, _⟩; exact hℓ
      · intro hℓ
        exact ⟨ℓ % b, Nat.mod_lt ℓ hb, hℓ, rfl⟩
    rw [← Finset.sum_biUnion hdisj, hunion]
  have hne : (Finset.range b).Nonempty := ⟨0, Finset.mem_range.mpr hb⟩
  obtain ⟨r0, hr0_mem, hr0_min⟩ := Finset.exists_min_image (Finset.range b) weightOf hne
  refine ⟨r0, Finset.mem_range.mp hr0_mem, ?_⟩
  have hsum_ge : b * weightOf r0 ≤ ∑ r ∈ Finset.range b, weightOf r := by
    calc b * weightOf r0
        = ∑ _r ∈ Finset.range b, weightOf r0 := by simp
      _ ≤ ∑ r ∈ Finset.range b, weightOf r := Finset.sum_le_sum fun r hr => hr0_min r hr
  exact hsum_ge.trans (le_of_eq hpart)

private theorem exists_prev_cut_layer (depth b r0 : Nat) (hr0 : r0 < b)
    (ℓ : Nat) (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ depth) :
    ∃ ℓ0 < ℓ, ℓ - ℓ0 ≤ b ∧
      (ℓ0 = 0 ∨ ℓ0 ∈ (Finset.Ico 1 depth).filter (fun k => k % b = r0)) := by
  by_cases hle : ℓ ≤ b
  · exact ⟨0, hℓ_pos, hle, Or.inl rfl⟩
  · have hb_lt : b < ℓ := Nat.lt_of_not_ge hle
    have hpos_b : 0 < b := by omega
    let lo : Nat := ℓ - b
    let off : Nat := (r0 + b - lo % b) % b
    let m : Nat := lo + off
    have hlo_ge : 1 ≤ lo := by omega
    have hoff_lt : off < b := Nat.mod_lt _ hpos_b
    have hm_lt : m < ℓ := by omega
    have hm_mem : m ∈ (Finset.Ico 1 depth).filter (fun k => k % b = r0) := by
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hlo_mod : lo % b < b := Nat.mod_lt lo hpos_b
      have hm1 : m % b = (lo % b + (r0 + b - lo % b) % b) % b := by
        dsimp only [m, off]
        rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl b)]
      have hm2 : (lo % b + (r0 + b - lo % b) % b) % b = (lo % b + (r0 + b - lo % b)) % b := by
        calc (lo % b + (r0 + b - lo % b) % b) % b
            = ((lo % b) % b + (r0 + b - lo % b) % b) % b := by
                rw [Nat.mod_mod_of_dvd lo (dvd_refl b)]
          _ = (lo % b + (r0 + b - lo % b)) % b := (Nat.add_mod (lo % b) _ b).symm
      rw [hm1, hm2, show lo % b + (r0 + b - lo % b) = r0 + b by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt hr0
    exact ⟨m, hm_lt, by omega, Or.inr hm_mem⟩

/-- Constant-propagation block-cut decomposition on any well-formed `LayeredPolyABP F n Δ`:
for every block height `b ≥ 1`, there exists a cut vertex set `C` satisfying
`b * C.card ≤ A.internalVerts`, residual polynomial `R` of `R.totalDegree ≤ b * Δ`, and
zero-origin polynomial pairs `(A_c, B_c)` for `c ∈ C` with
`A.toMvPoly = R + ∑ c ∈ C, A_c * B_c`. -/
theorem layeredABP_block_cut_decomp {F : Type*} [CommRing F] {n Δ : Nat}
    (A : LayeredPolyABP F n Δ) (hWF : A.WellFormed) {b : Nat} (hb : 1 ≤ b) :
    ∃ (C : Finset ((_ : Nat) × Nat)) (R : MvPolynomial (Fin n) F)
      (Afn Bfn : ((_ : Nat) × Nat) → MvPolynomial (Fin n) F),
      b * C.card ≤ A.internalVerts ∧
      R.totalDegree ≤ b * Δ ∧
      (∀ c ∈ C, MvPolynomial.eval (0 : Fin n → F) (Afn c) = 0 ∧
        MvPolynomial.eval (0 : Fin n → F) (Bfn c) = 0) ∧
      A.toMvPoly = R + ∑ c ∈ C, Afn c * Bfn c := by
  classical
  obtain ⟨r0, hr0, hr0_le⟩ := pigeonhole_min_residue_layers A hb
  let Lcut : Finset Nat := (Finset.Ico 1 A.depth).filter (fun ℓ => ℓ % b = r0)
  have hmain : ∀ ℓ : Nat, ℓ ≤ A.depth → ∀ (w : Nat → F),
      ∃ (S : Finset (Σ k : Nat, Nat)) (R : MvPolynomial (Fin n) F)
        (Afn Bfn : (Σ k : Nat, Nat) → MvPolynomial (Fin n) F),
        S ⊆ (Lcut.filter (· < ℓ)).sigma (fun k => Finset.range (A.width k)) ∧
        R.totalDegree ≤ b * Δ ∧
        (∀ c ∈ S, MvPolynomial.eval (0 : Fin n → F) (Afn c) = 0 ∧
          MvPolynomial.eval (0 : Fin n → F) (Bfn c) = 0) ∧
        ∑ v ∈ Finset.range (A.width ℓ), MvPolynomial.C (w v) * A.layerVal ℓ v =
          R + ∑ c ∈ S, Afn c * Bfn c := by
    intro ℓ
    induction ℓ using Nat.strong_induction_on with
    | h ℓ ih =>
        intro hℓ_le w
        cases ℓ with
        | zero =>
            refine ⟨∅, ∑ v ∈ Finset.range (A.width 0), MvPolynomial.C (w v) * A.layerVal 0 v,
              fun _ => 0, fun _ => 0, Finset.empty_subset _, ?_, by simp, by simp⟩
            refine MvPolynomial.totalDegree_finsetSum_le fun v _ => ?_
            refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            have h0 : (A.layerVal 0 v).totalDegree = 0 := by
              dsimp only [layerVal]; split_ifs <;> simp
            simp [h0]
        | succ ℓ' =>
            obtain ⟨ℓ0, hℓ0_lt, hgap, hℓ0_src⟩ :=
              exists_prev_cut_layer A.depth b r0 hr0 (ℓ' + 1) (Nat.succ_pos ℓ') hℓ_le
            let P : Nat → MvPolynomial (Fin n) F := fun v => MvPolynomial.C (w v)
            let Q : Nat → MvPolynomial (Fin n) F := A.pullBackIter ℓ0 (ℓ' + 1 - ℓ0) P
            have hsum_add : ℓ0 + (ℓ' + 1 - ℓ0) = ℓ' + 1 := by omega
            have hpb := sum_layerVal_pullBackIter A hWF (ℓ' + 1 - ℓ0) ℓ0 (by omega) P
            have hQ_deg : ∀ u : Nat, (Q u).totalDegree ≤ b * Δ := fun u => by
              have hdeg := totalDegree_pullBackIter_le A hWF (ℓ' + 1 - ℓ0) ℓ0 (by omega) P 0
                (fun v => by simp [P]) u
              calc (Q u).totalDegree
                  ≤ (ℓ' + 1 - ℓ0) * Δ + 0 := hdeg
                _ ≤ b * Δ + 0 := Nat.add_le_add_right (Nat.mul_le_mul_right Δ hgap) 0
                _ = b * Δ := Nat.add_zero _
            have hswap : ∑ v ∈ Finset.range (A.width (ℓ' + 1)), MvPolynomial.C (w v) * A.layerVal (ℓ' + 1) v =
                ∑ u ∈ Finset.range (A.width ℓ0), A.layerVal ℓ0 u * Q u := by
              calc ∑ v ∈ Finset.range (A.width (ℓ' + 1)), MvPolynomial.C (w v) * A.layerVal (ℓ' + 1) v
                  = ∑ v ∈ Finset.range (A.width (ℓ0 + (ℓ' + 1 - ℓ0))),
                      A.layerVal (ℓ0 + (ℓ' + 1 - ℓ0)) v * P v := by
                        rw [hsum_add]
                        refine Finset.sum_congr rfl fun v _ => mul_comm _ _
                _ = ∑ u ∈ Finset.range (A.width ℓ0), A.layerVal ℓ0 u * Q u := hpb
            rcases hℓ0_src with rfl | hℓ0_cut
            · refine ⟨∅, ∑ u ∈ Finset.range (A.width 0), A.layerVal 0 u * Q u,
                fun _ => 0, fun _ => 0, Finset.empty_subset _, ?_, by simp, ?_⟩
              · refine MvPolynomial.totalDegree_finsetSum_le fun u _ => ?_
                refine (MvPolynomial.totalDegree_mul _ _).trans ?_
                have h0 : (A.layerVal 0 u).totalDegree = 0 := by
                  dsimp only [layerVal]; split_ifs <;> simp
                rw [h0, zero_add]
                exact hQ_deg u
              · rw [hswap, Finset.sum_empty, add_zero]
            · let c : Nat → F := fun u => MvPolynomial.eval (0 : Fin n → F) (A.layerVal ℓ0 u)
              let w0 : Nat → F := fun u => MvPolynomial.eval (0 : Fin n → F) (Q u)
              let A' : Nat → MvPolynomial (Fin n) F := fun u => constShift (A.layerVal ℓ0 u)
              let B' : Nat → MvPolynomial (Fin n) F := fun u => constShift (Q u)
              obtain ⟨S_prev, R_prev, A_prev, B_prev, hS_sub, hR_deg, hAB_0, hprev_eq⟩ :=
                ih ℓ0 hℓ0_lt (by omega) w0
              let curEmb : Nat ↪ (Σ k : Nat, Nat) :=
                ⟨fun u => ⟨ℓ0, u⟩, fun a b hab => by
                  cases hab; rfl⟩
              let cur : Finset (Σ k : Nat, Nat) := (Finset.range (A.width ℓ0)).map curEmb
              have hdisj : Disjoint S_prev cur := by
                rw [Finset.disjoint_left]
                intro x hx1 hx2
                have hx1' := Finset.mem_sigma.mp (hS_sub hx1)
                have hk_lt : x.fst < ℓ0 := (Finset.mem_filter.mp hx1'.1).2
                rcases Finset.mem_map.mp hx2 with ⟨u, _, rfl⟩
                exact Nat.lt_irrefl ℓ0 hk_lt
              let S : Finset (Σ k : Nat, Nat) := S_prev ∪ cur
              let R_step : MvPolynomial (Fin n) F :=
                ∑ u ∈ Finset.range (A.width ℓ0), MvPolynomial.C (c u) * B' u
              let R : MvPolynomial (Fin n) F := R_prev + R_step
              let Afn : (Σ k : Nat, Nat) → MvPolynomial (Fin n) F := fun x =>
                if x.fst = ℓ0 then A' x.snd else A_prev x
              let Bfn : (Σ k : Nat, Nat) → MvPolynomial (Fin n) F := fun x =>
                if x.fst = ℓ0 then B' x.snd else B_prev x
              refine ⟨S, R, Afn, Bfn, ?_, ?_, ?_, ?_⟩
              · intro x hx
                rw [Finset.mem_union] at hx
                rcases hx with hx1 | hx2
                · have hx1' := Finset.mem_sigma.mp (hS_sub hx1)
                  have hx_f := Finset.mem_filter.mp hx1'.1
                  exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hx_f.1, by omega⟩, hx1'.2⟩
                · rcases Finset.mem_map.mp hx2 with ⟨u, hu, rfl⟩
                  exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hℓ0_cut, hℓ0_lt⟩, hu⟩
              · have hRstep_deg : R_step.totalDegree ≤ b * Δ := by
                  refine MvPolynomial.totalDegree_finsetSum_le fun u _ => ?_
                  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
                  have hB' := (totalDegree_constShift_le (Q u)).trans (hQ_deg u)
                  simp only [MvPolynomial.totalDegree_C, zero_add]
                  exact hB'
                exact (MvPolynomial.totalDegree_add _ _).trans (max_le hR_deg hRstep_deg)
              · intro x hx
                rw [Finset.mem_union] at hx
                rcases hx with hx1 | hx2
                · have hx1' := Finset.mem_sigma.mp (hS_sub hx1)
                  have hne : x.fst ≠ ℓ0 := Nat.ne_of_lt (Finset.mem_filter.mp hx1'.1).2
                  have hA_neg : (if x.fst = ℓ0 then A' x.snd else A_prev x) = A_prev x := by
                    simp only [hne, ↓reduceIte]
                  have hB_neg : (if x.fst = ℓ0 then B' x.snd else B_prev x) = B_prev x := by
                    simp only [hne, ↓reduceIte]
                  change MvPolynomial.eval 0 (if x.fst = ℓ0 then A' x.snd else A_prev x) = 0 ∧
                    MvPolynomial.eval 0 (if x.fst = ℓ0 then B' x.snd else B_prev x) = 0
                  rw [hA_neg, hB_neg]
                  exact hAB_0 x hx1
                · rcases Finset.mem_map.mp hx2 with ⟨u, _, rfl⟩
                  dsimp only [curEmb]
                  have hA_pos : (if ℓ0 = ℓ0 then A' u else A_prev ⟨ℓ0, u⟩) = A' u := by
                    simp only [↓reduceIte]
                  have hB_pos : (if ℓ0 = ℓ0 then B' u else B_prev ⟨ℓ0, u⟩) = B' u := by
                    simp only [↓reduceIte]
                  change MvPolynomial.eval 0 (if ℓ0 = ℓ0 then A' u else A_prev ⟨ℓ0, u⟩) = 0 ∧
                    MvPolynomial.eval 0 (if ℓ0 = ℓ0 then B' u else B_prev ⟨ℓ0, u⟩) = 0
                  rw [hA_pos, hB_pos]
                  exact ⟨(mem_zeroOriginIdeal_iff _).mp (constShift_mem_zeroOriginIdeal _),
                    (mem_zeroOriginIdeal_iff _).mp (constShift_mem_zeroOriginIdeal _)⟩
              · have hstep_id : ∀ u : Nat,
                    A.layerVal ℓ0 u * Q u =
                      MvPolynomial.C (c u) * B' u + A' u * B' u +
                        MvPolynomial.C (w0 u) * A.layerVal ℓ0 u := fun u => by
                  dsimp only [A', B', constShift]
                  ring
                have hsum_step : ∑ u ∈ Finset.range (A.width ℓ0), A.layerVal ℓ0 u * Q u =
                    R_step + ∑ u ∈ Finset.range (A.width ℓ0), A' u * B' u +
                      ∑ u ∈ Finset.range (A.width ℓ0), MvPolynomial.C (w0 u) * A.layerVal ℓ0 u := by
                  simp only [R_step]
                  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun u _ => hstep_id u
                have hA_prev : ∀ x ∈ S_prev, Afn x = A_prev x := fun x hx => by
                  have hne : x.fst ≠ ℓ0 :=
                    Nat.ne_of_lt (Finset.mem_filter.mp (Finset.mem_sigma.mp (hS_sub hx)).1).2
                  change (if x.fst = ℓ0 then A' x.snd else A_prev x) = A_prev x
                  simp only [hne, ↓reduceIte]
                have hB_prev : ∀ x ∈ S_prev, Bfn x = B_prev x := fun x hx => by
                  have hne : x.fst ≠ ℓ0 :=
                    Nat.ne_of_lt (Finset.mem_filter.mp (Finset.mem_sigma.mp (hS_sub hx)).1).2
                  change (if x.fst = ℓ0 then B' x.snd else B_prev x) = B_prev x
                  simp only [hne, ↓reduceIte]
                have hsum_prev_pairs : ∑ x ∈ S_prev, Afn x * Bfn x =
                    ∑ x ∈ S_prev, A_prev x * B_prev x := by
                  refine Finset.sum_congr rfl fun x hx => ?_
                  rw [hA_prev x hx, hB_prev x hx]
                have hA_cur : ∀ u : Nat, Afn ⟨ℓ0, u⟩ = A' u := fun u => by
                  change (if ℓ0 = ℓ0 then A' u else A_prev ⟨ℓ0, u⟩) = A' u
                  simp only [↓reduceIte]
                have hB_cur : ∀ u : Nat, Bfn ⟨ℓ0, u⟩ = B' u := fun u => by
                  change (if ℓ0 = ℓ0 then B' u else B_prev ⟨ℓ0, u⟩) = B' u
                  simp only [↓reduceIte]
                have hsum_cur_pairs : ∑ x ∈ cur, Afn x * Bfn x =
                    ∑ u ∈ Finset.range (A.width ℓ0), A' u * B' u := by
                  dsimp only [cur]
                  rw [Finset.sum_map]
                  refine Finset.sum_congr rfl fun u _ => ?_
                  change Afn ⟨ℓ0, u⟩ * Bfn ⟨ℓ0, u⟩ = A' u * B' u
                  rw [hA_cur u, hB_cur u]
                have hsum_S : ∑ x ∈ S, Afn x * Bfn x =
                    ∑ x ∈ S_prev, A_prev x * B_prev x +
                      ∑ u ∈ Finset.range (A.width ℓ0), A' u * B' u := by
                  rw [Finset.sum_union hdisj, hsum_prev_pairs, hsum_cur_pairs]
                rw [hswap, hsum_step, hprev_eq, hsum_S]
                dsimp only [R]
                ring
  let wSnk : Nat → F := fun v => if v = A.snkIdx then 1 else 0
  obtain ⟨C, R, Afn, Bfn, hC_sub, hR_deg, hAB_0, hEq⟩ := hmain A.depth le_rfl wSnk
  have hLHS : ∑ v ∈ Finset.range (A.width A.depth), MvPolynomial.C (wSnk v) * A.layerVal A.depth v =
      A.toMvPoly := by
    have hcon : ∀ v ∈ Finset.range (A.width A.depth),
        MvPolynomial.C (wSnk v) * A.layerVal A.depth v =
        if v = A.snkIdx then A.layerVal A.depth A.snkIdx else 0 := by
      intro v _
      dsimp only [wSnk]
      split_ifs with hv
      · subst hv; simp
      · simp
    rw [Finset.sum_congr rfl hcon, Finset.sum_ite_eq']
    simp [hWF.2.1]
    rfl
  have hC_card : C.card ≤ ∑ ℓ ∈ Lcut, A.width ℓ := by
    have hle := Finset.card_le_card hC_sub
    rw [Finset.card_sigma] at hle
    calc C.card
        ≤ ∑ k ∈ Lcut.filter (· < A.depth), A.width k := by
            simpa only [Finset.card_range] using hle
      _ ≤ ∑ k ∈ Lcut, A.width k := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hC_bound : b * C.card ≤ A.internalVerts :=
    (Nat.mul_le_mul_left b hC_card).trans hr0_le
  refine ⟨C, R, Afn, Bfn, hC_bound, hR_deg, hAB_0, ?_⟩
  rwa [hLHS] at hEq

/-- **General Layered Degree-`Δ` ABP Quadratic Lower Bound (`cksv_layered_polyABP_quadratic_lb`):**
Over any field `F`, for any `d ≥ 1` with `(d : F) ≠ 0` and `Δ ≥ 1`, any well-formed
`LayeredPolyABP F n Δ` computing `powerSumPoly F n d` satisfies
**`n * ((d - 1) / Δ) ≤ 2 * A.internalVerts`** (so at `d = n`, `Ω(n^2 / Δ)` internal vertices). -/
theorem cksv_layered_polyABP_quadratic_lb {F : Type*} [Field F] {n d Δ : Nat}
    (hd : 1 ≤ d) (hdF : (d : F) ≠ 0) (hΔ : 1 ≤ Δ)
    (A : LayeredPolyABP F n Δ) (hWF : A.WellFormed)
    (hComp : A.toMvPoly = powerSumPoly F n d) :
    n * ((d - 1) / Δ) ≤ 2 * A.internalVerts := by
  by_cases hb0 : (d - 1) / Δ = 0
  · rw [hb0, Nat.mul_zero]; exact Nat.zero_le _
  · set b : Nat := (d - 1) / Δ
    have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero hb0
    have hΔ_pos : 0 < Δ := by omega
    obtain ⟨C, R, Afn, Bfn, hC_le, hR_deg, hAB_0, hEq⟩ :=
      layeredABP_block_cut_decomp A hWF hb_pos
    have hbΔ_lt : b * Δ < d := by
      have hdiv : b * Δ ≤ d - 1 := Nat.div_mul_le_self (d - 1) Δ
      omega
    have hR_lt : R.totalDegree < d := lt_of_le_of_lt hR_deg hbΔ_lt
    have hlb := zero_dim_powerSum_decomp_lb hd hdF C R Afn Bfn hR_lt
      (fun c hc => (hAB_0 c hc).1) (fun c hc => (hAB_0 c hc).2)
      (hComp.symm.trans hEq)
    calc n * b
        ≤ (2 * C.card) * b := Nat.mul_le_mul_right b hlb
      _ = 2 * (b * C.card) := by ring
      _ ≤ 2 * A.internalVerts := Nat.mul_le_mul_left 2 hC_le

/-- Exact `d = n` specialization of `cksv_layered_polyABP_quadratic_lb` (`CKSV '22` Theorem 1.1):
`n * ((n - 1) / Δ) ≤ 2 * A.internalVerts` (`Ω(n^2 / Δ)`). -/
theorem cksv_layered_polyABP_powerSum_n_lb {F : Type*} [Field F] {n Δ : Nat}
    (hn : 1 ≤ n) (hnF : (n : F) ≠ 0) (hΔ : 1 ≤ Δ)
    (A : LayeredPolyABP F n Δ) (hWF : A.WellFormed)
    (hComp : A.toMvPoly = powerSumPoly F n n) :
    n * ((n - 1) / Δ) ≤ 2 * A.internalVerts :=
  cksv_layered_polyABP_quadratic_lb hn hnF hΔ A hWF hComp

/-- **Layered Degree-`Δ` ABP Quadratic Lower Bound for `ESYM(n, d)`:**
Over **any** field `F` (characteristic-free!) and `d ≥ 1`, `Δ ≥ 1`, any well-formed
`LayeredPolyABP F n Δ` computing `MvPolynomial.esymm (Fin n) F d` satisfies
`(n + 1 - d) * ((d - 1) / Δ) ≤ 2 * A.internalVerts`. -/
theorem cksv_layered_polyABP_esymm_lb {F : Type*} [Field F] {n d Δ : Nat}
    (hd : 1 ≤ d) (_hΔ : 1 ≤ Δ)
    (A : LayeredPolyABP F n Δ) (hWF : A.WellFormed)
    (hComp : A.toMvPoly = MvPolynomial.esymm (Fin n) F d) :
    (n + 1 - d) * ((d - 1) / Δ) ≤ 2 * A.internalVerts := by
  by_cases hb0 : (d - 1) / Δ = 0
  · rw [hb0, Nat.mul_zero]; exact Nat.zero_le _
  · set b : Nat := (d - 1) / Δ
    have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero hb0
    obtain ⟨C, R, Afn, Bfn, hC_le, hR_deg, hAB_0, hEq⟩ :=
      layeredABP_block_cut_decomp A hWF hb_pos
    have hR_lt : R.totalDegree < d := by
      have hdiv : b * Δ ≤ d - 1 := Nat.div_mul_le_self (d - 1) Δ
      exact lt_of_le_of_lt hR_deg (by omega)
    have hlb := esym_decomp_gen_lb hd C R Afn Bfn hR_lt
      (fun c hc => (hAB_0 c hc).1) (fun c hc => (hAB_0 c hc).2)
      (hComp.symm.trans hEq)
    calc (n + 1 - d) * b
        ≤ (2 * C.card) * b := Nat.mul_le_mul_right b hlb
      _ = 2 * (b * C.card) := by ring
      _ ≤ 2 * A.internalVerts := Nat.mul_le_mul_left 2 hC_le

end LayeredPolyABP

/-! ## Section 2: Standard `Δ = 1` Layered `ABP` & Homogeneous `Kumar '19` Specialization -/

section StandardAndHomogABP

/-- Embed a layer-indexed `ABP F n` from `WeaklySkewAndABPEquivCore` into `LayeredPolyABP F n 1`
along vertex layering `layerOf : Nat → Nat` and within-layer index `posOf : Nat → Nat`. -/
noncomputable def abpToLayeredPolyABP {F : Type} [CommRing F] {n : Nat}
    (A : ABP F n) (D : Nat) (layerOf posOf width : Nat → Nat) : LayeredPolyABP F n 1 where
  depth := D
  width := width
  srcIdx := posOf A.src
  snkIdx := posOf A.snk
  edges := fun ℓ =>
    (A.edges.filter fun e => layerOf e.u == ℓ).map fun e =>
      ⟨posOf e.u, posOf e.v, e.label.eval MvPolynomial.C MvPolynomial.X⟩

/-- Layering certificate for a standard `WeaklySkewAndABPEquivCore.ABP F n` with depth `D`,
vertex layering `layerOf`, within-layer slot map `posOf`, and layer widths `width`. -/
def IsLayeredABP {F : Type} {n : Nat} (A : ABP F n)
    (D : Nat) (layerOf posOf width : Nat → Nat) : Prop :=
  A.WellFormed = true ∧
  layerOf A.src = 0 ∧
  layerOf A.snk = D ∧
  (∀ u < A.numVerts, layerOf u ≤ D ∧ posOf u < width (layerOf u)) ∧
  (∀ u < A.numVerts, ∀ v < A.numVerts,
    layerOf u = layerOf v → posOf u = posOf v → u = v) ∧
  (∀ e ∈ A.edges, layerOf e.v = layerOf e.u + 1) ∧
  (∀ ℓ ∈ Finset.Ico 1 D, ∀ v < width ℓ,
    ∃ u < A.numVerts, layerOf u = ℓ ∧ posOf u = v)

private theorem abpLabel_eval_totalDegree_le_one {F : Type} [CommRing F] {n : Nat}
    (lbl : ABPLabel F n) :
    (lbl.eval (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) MvPolynomial.X).totalDegree ≤ 1 := by
  cases lbl with
  | const c => simp [ABPLabel.eval]
  | var i =>
      simpa [ABPLabel.eval, MvPolynomial.X] using
        MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : F)
  | scaleVar c i =>
      dsimp only [ABPLabel.eval]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hX : (MvPolynomial.X i : MvPolynomial (Fin n) F).totalDegree ≤ 1 := by
        simpa [MvPolynomial.X] using MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : F)
      simpa using hX

private theorem evalABPVerts_len {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (edges : List (ABPEdge F n)) (φ : F →+* R) (x : Fin n → R) :
    ∀ k : Nat, (evalABPVerts src edges φ x k).length = k
  | 0 => rfl
  | k + 1 => by
      simp only [evalABPVerts, List.length_append, List.length_singleton,
        evalABPVerts_len src edges φ x k]

private theorem evalABPVerts_getD_lt {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (edges : List (ABPEdge F n)) (φ : F →+* R) (x : Fin n → R) :
    ∀ {k m : Nat}, k < m →
      (evalABPVerts src edges φ x m).getD k 0 = (evalABPVerts src edges φ x (k + 1)).getD k 0
  | k, 0, h => absurd h (Nat.not_lt_zero _)
  | k, m + 1, h => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
      · dsimp only [evalABPVerts]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left
          (by rw [evalABPVerts_len]; exact hlt), ← List.getD_eq_getElem?_getD]
        exact evalABPVerts_getD_lt src edges φ x hlt
      · rfl

private theorem evalABPVerts_getD_step_wf {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (edges : List (ABPEdge F n)) (hwf : ∀ e ∈ edges, e.u < e.v)
    (φ : F →+* R) (x : Fin n → R) {k m : Nat} (hkm : k < m) :
    (evalABPVerts src edges φ x m).getD k 0 =
      (if k = src then 1 else 0) +
        ((edges.filter fun e => e.v == k).map fun e =>
          (evalABPVerts src edges φ x m).getD e.u 0 * e.label.eval φ x).sum := by
  rw [evalABPVerts_getD_lt src edges φ x hkm]
  dsimp only [evalABPVerts]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [evalABPVerts_len]),
    evalABPVerts_len, Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.getD_some, stepABPVal, evalABPVerts_len]
  congr 1; congr 1
  refine List.map_congr_left fun e he => ?_
  simp only [List.mem_filter, beq_iff_eq] at he
  have hlt : e.u < k := he.2 ▸ hwf e he.1
  rw [evalABPVerts_getD_lt src edges φ x hlt, evalABPVerts_getD_lt src edges φ x (Nat.lt_trans hlt hkm)]

private theorem abpToLayeredPolyABP_wellFormed {F : Type} [CommRing F] {n D : Nat}
    (A : ABP F n) (layerOf posOf width : Nat → Nat)
    (hLay : IsLayeredABP A D layerOf posOf width) :
    (abpToLayeredPolyABP A D layerOf posOf width).WellFormed := by
  have hA_wf := hLay.1
  simp only [ABP.WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hA_wf
  have hsrc_lt : A.src < A.numVerts := hA_wf.1.1
  have hsnk_lt : A.snk < A.numVerts := hA_wf.1.2
  have he_wf : ∀ e ∈ A.edges, e.u < e.v ∧ e.v < A.numVerts := hA_wf.2
  refine ⟨?_, ?_, fun ℓ _ e' he' => ?_⟩
  · simpa [abpToLayeredPolyABP, hLay.2.1] using (hLay.2.2.2.1 A.src hsrc_lt).2
  · simpa [abpToLayeredPolyABP, hLay.2.2.1] using (hLay.2.2.2.1 A.snk hsnk_lt).2
  · simp only [abpToLayeredPolyABP, List.mem_map, List.mem_filter, beq_iff_eq] at he'
    rcases he' with ⟨e, ⟨he_mem, he_lay⟩, rfl⟩
    have he_b := he_wf e he_mem
    have hu_lt : e.u < A.numVerts := Nat.lt_trans he_b.1 he_b.2
    have hvu : posOf e.u < width (layerOf e.u) := (hLay.2.2.2.1 e.u hu_lt).2
    have hvv : posOf e.v < width (layerOf e.v) := (hLay.2.2.2.1 e.v he_b.2).2
    have hlay_v : layerOf e.v = ℓ + 1 := by rw [hLay.2.2.2.2.2.1 e he_mem, he_lay]
    rw [he_lay] at hvu
    rw [hlay_v] at hvv
    exact ⟨hvu, hvv, abpLabel_eval_totalDegree_le_one e.label⟩

private theorem abpToLayeredPolyABP_edges_list_eq {F : Type} [CommRing F] {n D ℓ u : Nat}
    (A : ABP F n) (layerOf posOf width : Nat → Nat)
    (hLay : IsLayeredABP A D layerOf posOf width)
    (hu : u < A.numVerts) (hlu : layerOf u = ℓ + 1)
    (he_wf : ∀ e ∈ A.edges, e.u < e.v ∧ e.v < A.numVerts)
    (vals : List (MvPolynomial (Fin n) F))
    (ih : ∀ u' < A.numVerts, layerOf u' = ℓ →
      vals.getD u' 0 = (abpToLayeredPolyABP A D layerOf posOf width).layerVal ℓ (posOf u')) :
    ∀ es : List (ABPEdge F n), (∀ e ∈ es, e ∈ A.edges) →
      ((es.filter fun e => e.v == u).map fun e =>
        vals.getD e.u 0 * e.label.eval MvPolynomial.C MvPolynomial.X).sum =
      ((((es.filter fun e => layerOf e.u == ℓ).map fun e =>
        (⟨posOf e.u, posOf e.v, e.label.eval MvPolynomial.C MvPolynomial.X⟩ :
          LayeredEdge F n))).map fun e' =>
        if e'.dstIdx = posOf u then
          (abpToLayeredPolyABP A D layerOf posOf width).layerVal ℓ e'.srcIdx * e'.weight
        else 0).sum
  | [], _ => by simp
  | e :: es, hes => by
      have heA : e ∈ A.edges := hes e (by simp)
      have hes' : ∀ e' ∈ es, e' ∈ A.edges := fun e' h => hes e' (by simp [h])
      have ihL := abpToLayeredPolyABP_edges_list_eq A layerOf posOf width hLay hu hlu he_wf vals ih es hes'
      have he_b := he_wf e heA
      have hu_lt : e.u < A.numVerts := Nat.lt_trans he_b.1 he_b.2
      have hlay_e := hLay.2.2.2.2.2.1 e heA
      by_cases h1 : e.v = u
      · have hlu_e : layerOf e.u = ℓ := by rw [h1, hlu] at hlay_e; omega
        have hf1 : (e :: es).filter (fun e => e.v == u) = e :: (es.filter fun e => e.v == u) := by
          simp [h1]
        have hf2 : (e :: es).filter (fun e => layerOf e.u == ℓ) =
            e :: (es.filter fun e => layerOf e.u == ℓ) := by
          simp [hlu_e]
        rw [hf1, hf2]
        simp only [List.map_cons, List.sum_cons, h1]
        rw [ih e.u hu_lt hlu_e, ihL]
        rfl
      · have hbe : (e.v == u) = false := beq_false_of_ne h1
        by_cases h2 : layerOf e.u = ℓ
        · have hbl : (layerOf e.u == ℓ) = true := beq_iff_eq.mpr h2
          have hp_ne : posOf e.v ≠ posOf u := by
            intro hp
            exact h1 (hLay.2.2.2.2.1 e.v he_b.2 u hu (by rw [hlay_e, h2, hlu]) hp)
          simp only [List.filter_cons, hbe, hbl, ↓reduceIte, List.map_cons, List.sum_cons,
            hp_ne, zero_add]
          exact ihL
        · have hbl : (layerOf e.u == ℓ) = false := beq_false_of_ne h2
          simp only [List.filter_cons, hbe, hbl]
          exact ihL

private theorem abpToLayeredPolyABP_eval_eq {F : Type} [CommRing F] {n D : Nat}
    (A : ABP F n) (layerOf posOf width : Nat → Nat)
    (hLay : IsLayeredABP A D layerOf posOf width) :
    (abpToLayeredPolyABP A D layerOf posOf width).toMvPoly = A.toMvPoly := by
  have hA_wf := hLay.1
  simp only [ABP.WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hA_wf
  have hsrc_lt : A.src < A.numVerts := hA_wf.1.1
  have hsnk_lt : A.snk < A.numVerts := hA_wf.1.2
  have he_wf : ∀ e ∈ A.edges, e.u < e.v ∧ e.v < A.numVerts := hA_wf.2
  let L := abpToLayeredPolyABP A D layerOf posOf width
  let vals := evalABPVerts A.src A.edges (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
    MvPolynomial.X A.numVerts
  have hvert : ∀ ℓ : Nat, ∀ u : Nat, u < A.numVerts → layerOf u = ℓ →
      vals.getD u 0 = L.layerVal ℓ (posOf u) := by
    intro ℓ
    induction ℓ with
    | zero =>
        intro u hu hlu
        have hstep := evalABPVerts_getD_step_wf A.src A.edges (fun e he => (he_wf e he).1)
          (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) MvPolynomial.X hu
        have hfilt : A.edges.filter (fun e => e.v == u) = [] := by
          rw [List.filter_eq_nil_iff]
          intro e he hbeq
          simp only [beq_iff_eq] at hbeq
          have h1 := hLay.2.2.2.2.2.1 e he
          rw [hbeq, hlu] at h1
          omega
        change vals.getD u 0 = _ at hstep
        rw [hstep, hfilt]
        simp only [List.map_nil, List.sum_nil, add_zero]
        dsimp only [L, abpToLayeredPolyABP, LayeredPolyABP.layerVal]
        have hiff : u = A.src ↔ posOf u = posOf A.src := by
          constructor
          · intro h; rw [h]
          · intro hp
            exact hLay.2.2.2.2.1 u hu A.src hsrc_lt (by rw [hlu, hLay.2.1]) hp
        by_cases hus : u = A.src
        · have _hps : posOf u = posOf A.src := hiff.mp hus
          simp [hus]
        · have hps : posOf u ≠ posOf A.src := fun hp => hus (hiff.mpr hp)
          simp only [hus, hps, ↓reduceIte]
    | succ ℓ ih =>
        intro u hu hlu
        have hstep := evalABPVerts_getD_step_wf A.src A.edges (fun e he => (he_wf e he).1)
          (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) MvPolynomial.X hu
        have hne_src : u ≠ A.src := fun h => by
          rw [h, hLay.2.1] at hlu
          omega
        change vals.getD u 0 = _ at hstep
        rw [hstep]
        simp only [hne_src, ↓reduceIte, zero_add]
        dsimp only [L, abpToLayeredPolyABP, LayeredPolyABP.layerVal]
        exact abpToLayeredPolyABP_edges_list_eq A layerOf posOf width hLay hu hlu he_wf vals
          ih A.edges fun _ h => h
  symm
  exact hvert D A.snk hsnk_lt hLay.2.2.1

private theorem abpToLayeredPolyABP_internalVerts_le {F : Type} [CommRing F] {n D : Nat}
    (A : ABP F n) (layerOf posOf width : Nat → Nat)
    (hLay : IsLayeredABP A D layerOf posOf width) :
    (abpToLayeredPolyABP A D layerOf posOf width).internalVerts ≤ A.numVerts := by
  classical
  dsimp only [LayeredPolyABP.internalVerts, abpToLayeredPolyABP]
  let S : Finset (Σ ℓ : Nat, Nat) := (Finset.Ico 1 D).sigma fun ℓ => Finset.range (width ℓ)
  have hS_card : S.card = ∑ ℓ ∈ Finset.Ico 1 D, width ℓ := by
    rw [Finset.card_sigma]
    simp only [Finset.card_range]
  have hf_ex : ∀ x ∈ S, ∃ u : Nat, u ∈ Finset.range A.numVerts ∧ layerOf u = x.fst ∧ posOf u = x.snd := by
    intro x hx
    rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hx
    rcases hLay.2.2.2.2.2.2 x.fst (Finset.mem_Ico.mpr hx.1) x.snd hx.2 with ⟨u, hu, hlu, hpu⟩
    exact ⟨u, Finset.mem_range.mpr hu, hlu, hpu⟩
  let g : (Σ ℓ : Nat, Nat) → Nat := fun x =>
    if hx : x ∈ S then Classical.choose (hf_ex x hx) else 0
  have hle : S.card ≤ (Finset.range A.numVerts).card := by
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro x hx
      dsimp only [g]
      split_ifs with hx'
      · exact (Classical.choose_spec (hf_ex x hx')).1
      · exact absurd hx hx'
    · intro x hx y hy hxy
      dsimp only [g] at hxy
      split_ifs at hxy with hx' hy'
      · have hx'' := Classical.choose_spec (hf_ex x hx')
        have hy'' := Classical.choose_spec (hf_ex y hy')
        have hu_eq : Classical.choose (hf_ex x hx') = Classical.choose (hf_ex y hy') := hxy
        have hl : x.fst = y.fst := by rw [← hx''.2.1, ← hy''.2.1, hu_eq]
        have hp : x.snd = y.snd := by rw [← hx''.2.2, ← hy''.2.2, hu_eq]
        rcases x with ⟨x1, x2⟩
        rcases y with ⟨y1, y2⟩
        dsimp only at hl hp
        subst hl; subst hp; rfl
      · exact absurd hy hy'
      · exact absurd hx hx'
      · exact absurd hx hx'
  rw [Finset.card_range] at hle
  rw [← hS_card]
  exact hle

/-- **Layered Standard `ABP` Quadratic Lower Bound (`cksv_layered_standard_abp_quadratic_lb`):**
Over any field `F` with `(n : F) ≠ 0` and `1 ≤ n`, every layered `ABP F n` from
`WeaklySkewAndABPEquivCore` computing `powerSumPoly F n n` satisfies
`n * (n - 1) ≤ 2 * A.numVerts` (at least `n * (n - 1) / 2` vertices). -/
theorem cksv_layered_standard_abp_quadratic_lb {F : Type} [Field F] {n D : Nat}
    (hn : 1 ≤ n) (hnF : (n : F) ≠ 0)
    (A : ABP F n) (layerOf posOf width : Nat → Nat)
    (hLay : IsLayeredABP A D layerOf posOf width)
    (hComp : A.toMvPoly = powerSumPoly F n n) :
    n * (n - 1) ≤ 2 * A.numVerts := by
  let L := abpToLayeredPolyABP A D layerOf posOf width
  have hL_wf := abpToLayeredPolyABP_wellFormed A layerOf posOf width hLay
  have hL_comp : L.toMvPoly = powerSumPoly F n n :=
    (abpToLayeredPolyABP_eval_eq A layerOf posOf width hLay).trans hComp
  have hlb := LayeredPolyABP.cksv_layered_polyABP_powerSum_n_lb hn hnF (le_refl 1) L hL_wf hL_comp
  have hvert := abpToLayeredPolyABP_internalVerts_le A layerOf posOf width hLay
  calc n * (n - 1)
      = n * ((n - 1) / 1) := by simp
    _ ≤ 2 * L.internalVerts := hlb
    _ ≤ 2 * A.numVerts := Nat.mul_le_mul_left 2 hvert

/-- Homogeneous-edge specialization of `LayeredPolyABP F n 1` (`Kumar '19` Theorem 1.1):
when every edge weight is homogeneous of degree `1`, any well-formed `LayeredPolyABP F n 1`
computing `powerSumPoly F n n` (`(n : F) ≠ 0`) requires `n * (n - 1) ≤ 2 * A.internalVerts`. -/
theorem kumar19_homogeneous_abp_quadratic_lb {F : Type*} [Field F] {n : Nat}
    (hn : 1 ≤ n) (hnF : (n : F) ≠ 0)
    (A : LayeredPolyABP F n 1) (hWF : A.WellFormed)
    (_hHom : ∀ ℓ < A.depth, ∀ e ∈ A.edges ℓ, e.weight.IsHomogeneous 1)
    (hComp : A.toMvPoly = powerSumPoly F n n) :
    n * (n - 1) ≤ 2 * A.internalVerts := by
  have hlb := LayeredPolyABP.cksv_layered_polyABP_powerSum_n_lb hn hnF (le_refl 1) A hWF hComp
  simpa using hlb

/-- Concrete finite `decide` witness verifying the `CKSV` residue-class pigeonhole layer cut
on non-uniform internal widths (`n = 6, b = 5, d = 6`) and arithmetic lower bounds across
`(Δ, n)` slices. -/
theorem layeredABP_block_cut_decide_witness :
    let widths : List Nat := [4, 5, 4, 3, 5, 4, 3, 4]
    (∃ r0 ∈ List.range 5,
      5 * (List.range widths.length).foldl (fun acc ℓ =>
        if ℓ % 5 == r0 then acc + widths[ℓ]! else acc) 0 ≤ widths.sum) ∧
    6 * ((6 - 1) / 1) = 30 ∧
    30 * ((30 - 1) / 2) = 420 := by
  decide

end StandardAndHomogABP

/-! ## Section 3: Balanced Subtree Cuts on `ArithCirc` Formulas & `ESYM` Quadratic Lower Bound -/

section FormulaCuts

/-- Number of input-variable leaf occurrences in an `ArithCirc F n`. -/
def circVarCount {F : Type} {n : Nat} : ArithCirc F n → Nat
  | .const _ => 0
  | .var _   => 1
  | .add a b => circVarCount a + circVarCount b
  | .mul a b => circVarCount a + circVarCount b

/-- Every `ArithCirc F n` has `circVarCount C ≤ C.size`. -/
theorem circVarCount_le_size {F : Type} {n : Nat} : ∀ C : ArithCirc F n, circVarCount C ≤ C.size
  | .const _ => Nat.zero_le _
  | .var _   => le_rfl
  | .add a b => by
      simp only [circVarCount, ArithCirc.size]
      have ha := circVarCount_le_size a
      have hb := circVarCount_le_size b
      omega
  | .mul a b => by
      simp only [circVarCount, ArithCirc.size]
      have ha := circVarCount_le_size a
      have hb := circVarCount_le_size b
      omega

/-- Syntactic degree never exceeds variable-leaf count `circVarCount C`. -/
theorem circ_degree_le_varCount {F : Type} {n : Nat} : ∀ C : ArithCirc F n, C.degree ≤ circVarCount C
  | .const _ => le_rfl
  | .var _   => le_rfl
  | .add a b => by
      simp only [ArithCirc.degree, circVarCount]
      have ha := circ_degree_le_varCount a
      have hb := circ_degree_le_varCount b
      exact max_le (Nat.le_trans ha (Nat.le_add_right _ _))
        (Nat.le_trans hb (Nat.le_add_left _ _))
  | .mul a b => by
      simp only [ArithCirc.degree, circVarCount]
      exact Nat.add_le_add (circ_degree_le_varCount a) (circ_degree_le_varCount b)

/-- Total degree of `C.toMvPoly` never exceeds `circVarCount C`. -/
theorem totalDegree_toMvPoly_le_varCount {F : Type} [CommSemiring F] {n : Nat}
    (C : ArithCirc F n) : C.toMvPoly.totalDegree ≤ circVarCount C :=
  (C.totalDegree_toMvPoly_le).trans (circ_degree_le_varCount C)

/-- Binary tree path identifying a single subformula occurrence inside an `ArithCirc F n`. -/
inductive CircPath where
  | here  : CircPath
  | left  : CircPath → CircPath
  | right : CircPath → CircPath
  deriving DecidableEq

/-- Validity of `p : CircPath` inside `C : ArithCirc F n`. -/
def CircPath.Valid {F : Type} {n : Nat} : ArithCirc F n → CircPath → Prop
  | _, .here => True
  | .add a _, .left p => CircPath.Valid a p
  | .add _ b, .right p => CircPath.Valid b p
  | .mul a _, .left p => CircPath.Valid a p
  | .mul _ b, .right p => CircPath.Valid b p
  | _, _ => False

/-- Extract the subformula of `C` at valid path `p`. -/
def subAt {F : Type} {n : Nat} (C : ArithCirc F n) (p : CircPath) : ArithCirc F n :=
  match C, p with
  | c, .here => c
  | .add a _, .left p' => subAt a p'
  | .add _ b, .right p' => subAt b p'
  | .mul a _, .left p' => subAt a p'
  | .mul _ b, .right p' => subAt b p'
  | c, _ => c

/-- Replace the subformula at path `p` inside `C` with `rep`. -/
def replaceAt {F : Type} {n : Nat} (C : ArithCirc F n) (p : CircPath)
    (rep : ArithCirc F n) : ArithCirc F n :=
  match C, p with
  | _, .here => rep
  | .add a b, .left p' => .add (replaceAt a p' rep) b
  | .add a b, .right p' => .add a (replaceAt b p' rep)
  | .mul a b, .left p' => .mul (replaceAt a p' rep) b
  | .mul a b, .right p' => .mul a (replaceAt b p' rep)
  | c, _ => c

/-- Multiplicative sensitivity polynomial along path `p` from the root of `C` to `subAt C p`. -/
noncomputable def pathCoeff {F : Type} [CommRing F] {n : Nat}
    (C : ArithCirc F n) (p : CircPath) : MvPolynomial (Fin n) F :=
  match C, p with
  | _, .here => 1
  | .add a _, .left p' => pathCoeff a p'
  | .add _ b, .right p' => pathCoeff b p'
  | .mul a b, .left p' => pathCoeff a p' * b.toMvPoly
  | .mul a b, .right p' => a.toMvPoly * pathCoeff b p'
  | _, _ => 0

private theorem varCount_replaceAt_const {F : Type} {n : Nat} :
    ∀ (C : ArithCirc F n) (p : CircPath) (c : F), p.Valid C →
      circVarCount (replaceAt C p (.const c)) + circVarCount (subAt C p) = circVarCount C
  | _, .here, _, _ => by simp [replaceAt, subAt, circVarCount]
  | .add a b, .left p, c, hp => by
      have ih := varCount_replaceAt_const a p c hp
      simp only [replaceAt, subAt, circVarCount]
      omega
  | .add a b, .right p, c, hp => by
      have ih := varCount_replaceAt_const b p c hp
      simp only [replaceAt, subAt, circVarCount]
      omega
  | .mul a b, .left p, c, hp => by
      have ih := varCount_replaceAt_const a p c hp
      simp only [replaceAt, subAt, circVarCount]
      omega
  | .mul a b, .right p, c, hp => by
      have ih := varCount_replaceAt_const b p c hp
      simp only [replaceAt, subAt, circVarCount]
      omega

/-- Exact single-occurrence affine linearity of arithmetic formulas:
`C.toMvPoly = (replaceAt C p (.const c)).toMvPoly + pathCoeff C p * ((subAt C p).toMvPoly - C c)`. -/
theorem toMvPoly_eq_replace_const_add_pathCoeff {F : Type} [CommRing F] {n : Nat} :
    ∀ (C : ArithCirc F n) (p : CircPath) (c : F), p.Valid C →
      C.toMvPoly = (replaceAt C p (.const c)).toMvPoly +
        pathCoeff C p * ((subAt C p).toMvPoly - MvPolynomial.C c)
  | _, .here, c, _ => by
      simp only [replaceAt, pathCoeff, subAt, ArithCirc.toMvPoly, ArithCirc.evalRing, one_mul]
      ring
  | .add a b, .left p, c, hp => by
      have ih := toMvPoly_eq_replace_const_add_pathCoeff a p c hp
      simp only [replaceAt, pathCoeff, subAt, ArithCirc.toMvPoly, ArithCirc.evalRing] at ih ⊢
      rw [ih]
      ring
  | .add a b, .right p, c, hp => by
      have ih := toMvPoly_eq_replace_const_add_pathCoeff b p c hp
      simp only [replaceAt, pathCoeff, subAt, ArithCirc.toMvPoly, ArithCirc.evalRing] at ih ⊢
      rw [ih]
      ring
  | .mul a b, .left p, c, hp => by
      have ih := toMvPoly_eq_replace_const_add_pathCoeff a p c hp
      simp only [replaceAt, pathCoeff, subAt, ArithCirc.toMvPoly, ArithCirc.evalRing] at ih ⊢
      rw [ih]
      ring
  | .mul a b, .right p, c, hp => by
      have ih := toMvPoly_eq_replace_const_add_pathCoeff b p c hp
      simp only [replaceAt, pathCoeff, subAt, ArithCirc.toMvPoly, ArithCirc.evalRing] at ih ⊢
      rw [ih]
      ring

private theorem exists_balanced_cut_path {F : Type} {n : Nat} {t : Nat} (ht : 1 ≤ t) :
    ∀ C : ArithCirc F n, t < circVarCount C →
      ∃ p : CircPath, p.Valid C ∧ t < circVarCount (subAt C p) ∧ circVarCount (subAt C p) ≤ 2 * t
  | .const _, h => by simp [circVarCount] at h
  | .var _, h => by simp [circVarCount] at h; omega
  | .add a b, h => by
      by_cases ha : t < circVarCount a
      · obtain ⟨p, hpv, h1, h2⟩ := exists_balanced_cut_path ht a ha
        exact ⟨.left p, hpv, h1, h2⟩
      · by_cases hb : t < circVarCount b
        · obtain ⟨p, hpv, h1, h2⟩ := exists_balanced_cut_path ht b hb
          exact ⟨.right p, hpv, h1, h2⟩
        · exact ⟨.here, trivial, h, by simp [subAt, circVarCount]; omega⟩
  | .mul a b, h => by
      by_cases ha : t < circVarCount a
      · obtain ⟨p, hpv, h1, h2⟩ := exists_balanced_cut_path ht a ha
        exact ⟨.left p, hpv, h1, h2⟩
      · by_cases hb : t < circVarCount b
        · obtain ⟨p, hpv, h1, h2⟩ := exists_balanced_cut_path ht b hb
          exact ⟨.right p, hpv, h1, h2⟩
        · exact ⟨.here, trivial, h, by simp [subAt, circVarCount]; omega⟩

/-- **Balanced Subtree Cut Decomposition of `ArithCirc` Formulas (`arithCirc_cut_decomp`):**
For every `t ≥ 1` and arithmetic formula `C : ArithCirc F n`, there exist a residual polynomial `R`
of `R.totalDegree ≤ 2 * t` and a list `pairs` of zero-origin polynomial pairs with
`pairs.length * (t + 1) ≤ circVarCount C` such that `C.toMvPoly = R + ∑ uv ∈ pairs, uv.1 * uv.2`. -/
theorem arithCirc_cut_decomp {F : Type} [Field F] {n : Nat} (t : Nat) (ht : 1 ≤ t) :
    ∀ C : ArithCirc F n,
      ∃ (R : MvPolynomial (Fin n) F) (pairs : List (MvPolynomial (Fin n) F × MvPolynomial (Fin n) F)),
        R.totalDegree ≤ 2 * t ∧
        pairs.length * (t + 1) ≤ circVarCount C ∧
        (∀ uv ∈ pairs, MvPolynomial.eval (0 : Fin n → F) uv.1 = 0 ∧
          MvPolynomial.eval (0 : Fin n → F) uv.2 = 0) ∧
        C.toMvPoly = R + (pairs.map fun uv => uv.1 * uv.2).sum := by
  intro C
  have hmain : ∀ m : Nat, ∀ C : ArithCirc F n, circVarCount C ≤ m →
      ∃ (R : MvPolynomial (Fin n) F) (pairs : List (MvPolynomial (Fin n) F × MvPolynomial (Fin n) F)),
        R.totalDegree ≤ 2 * t ∧
        pairs.length * (t + 1) ≤ circVarCount C ∧
        (∀ uv ∈ pairs, MvPolynomial.eval (0 : Fin n → F) uv.1 = 0 ∧
          MvPolynomial.eval (0 : Fin n → F) uv.2 = 0) ∧
        C.toMvPoly = R + (pairs.map fun uv => uv.1 * uv.2).sum := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        intro C hCm
        by_cases hle : circVarCount C ≤ t
        · refine ⟨C.toMvPoly, [], ?_, by simp, by simp, by simp⟩
          exact (totalDegree_toMvPoly_le_varCount C).trans (by omega)
        · have hgt : t < circVarCount C := Nat.lt_of_not_ge hle
          obtain ⟨p, hpv, hp_gt, hp_le⟩ := exists_balanced_cut_path ht C hgt
          let U := subAt C p
          let c0 : F := U.eval (0 : Fin n → F)
          let C' := replaceAt C p (.const c0)
          have hvc : circVarCount C' + circVarCount U = circVarCount C :=
            varCount_replaceAt_const C p c0 hpv
          have hU_gt : t < circVarCount U := hp_gt
          have hm' : circVarCount C' < m := by omega
          obtain ⟨R', pairs', hR'_deg, hp_cnt, hp_0, hC'_eq⟩ := ih (circVarCount C') hm' C' le_rfl
          let G := pathCoeff C p
          let cG : F := MvPolynomial.eval (0 : Fin n → F) G
          let G' := constShift G
          let U' := constShift U.toMvPoly
          have hUc : U.toMvPoly - MvPolynomial.C c0 = U' := by
            dsimp only [U', constShift, c0]
            rw [U.eval_toMvPoly]
          have haff := toMvPoly_eq_replace_const_add_pathCoeff C p c0 hpv
          have hsplit_pair : G * U' = MvPolynomial.C cG * U' + G' * U' := by
            dsimp only [G', constShift, cG]
            ring
          let R : MvPolynomial (Fin n) F := R' + MvPolynomial.C cG * U'
          refine ⟨R, (G', U') :: pairs', ?_, ?_, ?_, ?_⟩
          · refine (MvPolynomial.totalDegree_add _ _).trans (max_le hR'_deg ?_)
            refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            have hU_deg : U'.totalDegree ≤ 2 * t :=
              (totalDegree_constShift_le _).trans ((totalDegree_toMvPoly_le_varCount U).trans hp_le)
            simpa using hU_deg
          · simp only [List.length_cons]
            calc (pairs'.length + 1) * (t + 1)
                = pairs'.length * (t + 1) + (t + 1) := by ring
              _ ≤ circVarCount C' + circVarCount U := Nat.add_le_add hp_cnt hp_gt
              _ = circVarCount C := hvc
          · intro uv huv
            simp only [List.mem_cons] at huv
            rcases huv with rfl | huv'
            · exact ⟨(mem_zeroOriginIdeal_iff _).mp (constShift_mem_zeroOriginIdeal _),
                (mem_zeroOriginIdeal_iff _).mp (constShift_mem_zeroOriginIdeal _)⟩
            · exact hp_0 uv huv'
          · simp only [List.map_cons, List.sum_cons, R]
            rw [haff]
            change C'.toMvPoly + G * (U.toMvPoly - MvPolynomial.C c0) =
              R' + MvPolynomial.C cG * U' + (G' * U' + (pairs'.map fun uv => uv.1 * uv.2).sum)
            rw [hC'_eq, hUc, hsplit_pair]
            ring
  exact hmain (circVarCount C) C le_rfl

private theorem list_map_prod_sum_eq_fin_sum {F : Type} [CommRing F] {n : Nat}
    (pairs : List (MvPolynomial (Fin n) F × MvPolynomial (Fin n) F)) :
    (pairs.map fun uv => uv.1 * uv.2).sum =
      ∑ i : Fin pairs.length, (pairs.get i).1 * (pairs.get i).2 := by
  induction pairs with
  | nil => simp
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ]
      rw [ih]
      rfl

/-- **General Arithmetic Formula Quadratic Lower Bound for `ESYM(n, d)`
(`cksv_esymm_arithCirc_formula_lb`, `CKSV '22` Corollary 1.2 / Theorem 5.1):**
Over **every** field `F` and for all `3 ≤ d ≤ n`, every arithmetic formula `C : ArithCirc F n`
computing `MvPolynomial.esymm (Fin n) F d` satisfies
**`d * (n + 1 - d) ≤ 4 * circVarCount C ≤ 4 * C.size`**. -/
theorem cksv_esymm_arithCirc_formula_lb {F : Type} [Field F] {n d : Nat}
    (hd : 3 ≤ d) (C : ArithCirc F n)
    (hComp : C.toMvPoly = MvPolynomial.esymm (Fin n) F d) :
    d * (n + 1 - d) ≤ 4 * circVarCount C ∧ 4 * circVarCount C ≤ 4 * C.size := by
  let t : Nat := (d - 1) / 2
  have ht : 1 ≤ t := by omega
  obtain ⟨R, pairs, hR_deg, hlen, h0, hEq⟩ := arithCirc_cut_decomp t ht C
  have h2t : 2 * t < d := by omega
  have hR_lt : R.totalDegree < d := lt_of_le_of_lt hR_deg h2t
  let A : Fin pairs.length → MvPolynomial (Fin n) F := fun i => (pairs.get i).1
  let B : Fin pairs.length → MvPolynomial (Fin n) F := fun i => (pairs.get i).2
  have hsum_eq : (pairs.map fun uv => uv.1 * uv.2).sum = ∑ i : Fin pairs.length, A i * B i :=
    list_map_prod_sum_eq_fin_sum pairs
  have hEsym_eq : MvPolynomial.esymm (Fin n) F d = R + ∑ i : Fin pairs.length, A i * B i := by
    rw [← hComp, hEq, hsum_eq]
  have hlb := esym_decomp_gen_lb (by omega : 1 ≤ d) (Finset.univ : Finset (Fin pairs.length))
    R A B hR_lt
    (fun i _ => (h0 (pairs.get i) (List.get_mem pairs i)).1)
    (fun i _ => (h0 (pairs.get i) (List.get_mem pairs i)).2)
    hEsym_eq
  simp only [Finset.card_univ, Fintype.card_fin] at hlb
  have hd_le : d ≤ 2 * (t + 1) := by omega
  have hquad : d * (n + 1 - d) ≤ 4 * circVarCount C := by
    calc d * (n + 1 - d)
        ≤ (2 * (t + 1)) * (2 * pairs.length) := Nat.mul_le_mul hd_le hlb
      _ = 4 * (pairs.length * (t + 1)) := by ring
      _ ≤ 4 * circVarCount C := Nat.mul_le_mul_left 4 hlen
  exact ⟨hquad, Nat.mul_le_mul_left 4 (circVarCount_le_size C)⟩

/-- **General Arithmetic Formula Quadratic Lower Bound for Power Sums
(`cksv_powerSum_arithCirc_formula_lb`):**
Over any field `F` with `3 ≤ d` and `(d : F) ≠ 0`, every arithmetic formula `C : ArithCirc F n`
computing `powerSumPoly F n d` satisfies `d * n ≤ 4 * circVarCount C ≤ 4 * C.size`. -/
theorem cksv_powerSum_arithCirc_formula_lb {F : Type} [Field F] {n d : Nat}
    (hd : 3 ≤ d) (hdF : (d : F) ≠ 0) (C : ArithCirc F n)
    (hComp : C.toMvPoly = powerSumPoly F n d) :
    d * n ≤ 4 * circVarCount C ∧ 4 * circVarCount C ≤ 4 * C.size := by
  let t : Nat := (d - 1) / 2
  have ht : 1 ≤ t := by omega
  obtain ⟨R, pairs, hR_deg, hlen, h0, hEq⟩ := arithCirc_cut_decomp t ht C
  have h2t : 2 * t < d := by omega
  have hR_lt : R.totalDegree < d := lt_of_le_of_lt hR_deg h2t
  let A : Fin pairs.length → MvPolynomial (Fin n) F := fun i => (pairs.get i).1
  let B : Fin pairs.length → MvPolynomial (Fin n) F := fun i => (pairs.get i).2
  have hsum_eq : (pairs.map fun uv => uv.1 * uv.2).sum = ∑ i : Fin pairs.length, A i * B i :=
    list_map_prod_sum_eq_fin_sum pairs
  have hPow_eq : powerSumPoly F n d = R + ∑ i : Fin pairs.length, A i * B i := by
    rw [← hComp, hEq, hsum_eq]
  have hlb := zero_dim_powerSum_decomp_lb (by omega : 1 ≤ d) hdF
    (Finset.univ : Finset (Fin pairs.length)) R A B hR_lt
    (fun i _ => (h0 (pairs.get i) (List.get_mem pairs i)).1)
    (fun i _ => (h0 (pairs.get i) (List.get_mem pairs i)).2)
    hPow_eq
  simp only [Finset.card_univ, Fintype.card_fin] at hlb
  have hd_le : d ≤ 2 * (t + 1) := by omega
  have hquad : d * n ≤ 4 * circVarCount C := by
    calc d * n
        ≤ (2 * (t + 1)) * (2 * pairs.length) := Nat.mul_le_mul hd_le hlb
      _ = 4 * (pairs.length * (t + 1)) := by ring
      _ ≤ 4 * circVarCount C := Nat.mul_le_mul_left 4 hlen
  exact ⟨hquad, Nat.mul_le_mul_left 4 (circVarCount_le_size C)⟩

end FormulaCuts

end PNP.CKSVLayeredABPDepthReduction
