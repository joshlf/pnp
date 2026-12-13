/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.Funext
import PNP.CL24MonotoneBorderValuationCore
import PNP.MonotoneAlgebraicCore
import PNP.MonotoneHomomorphismHierarchyCore
import PNP.KPRTernaryTreeSeparationCore
import PNP.JerrumSnirMonotoneSeparations
import PNP.IdealProofSystemAndValiant
import PNP.WeaklySkewAndABPEquivCore
import PNP.MultDisjointCircuitEquivCore
import PNP.PlanarBipartiteMatchingsCore
import PNP.MultilinearCircuitVsFormulaAtlas

/-!
# Monotone Closure Hierarchy, Uniform Simple ABPs, and `Det^{≠ 1}` `VBP`-Completeness (`CL24`)

This module builds the complete monotone border-closure hierarchy and the cycle-avoiding determinant
foundation for Prasad Chaugule and Nutan Limaye, *"On the Closures of Monotone Algebraic Classes and
Variants of the Determinant"*, *ECCC* `TR24-021` (`https://eccc.weizmann.ac.il/report/2024/021/`),
*Algorithmica* 86 (2024), `doi:10.1007/s00453-024-01221-8`, *COCOON* 2022,
`doi:10.1007/978-3-031-20624-5_37`:

1. **Section 1 — Complete Monotone Closure Hierarchy & Valiant / Malod–Portier Bridges:**
   - Proves the unconditional monotone inclusion chain `InKMVF ⊆ InKMVBP ⊆ InKMVP ⊆ InKMVNP` and its
     border-closure counterpart `\overline{mVF} ⊆ \overline{mVBP} ⊆ \overline{mVP} ⊆ \overline{mVNP}`
     over every linearly ordered commutative ring `K`.
   - Proves border collapse `\overline{mVNP_{lit}^{guarded}} = mVNP_{lit}` under the `[CL24-E7]`
     no-pole-dead-literal guard for witness-literal `(b, 1 - b)` monotone `VNP`.
   - Establishes exact `ℤ`-equivalences with `PNP.MonotoneAlgebraicCore` and
     `PNP.MonotoneHomomorphismHierarchyCore`, deducing unconditional strict separations
     `\overline{mVF} ⊊ \overline{mVBP} ⊊ \overline{mVP} ⊊ \overline{mVNP_{lit}^{guarded}}` and
     `\overline{mVP} ⊊ VP` from `PNP.KPRTernaryTreeSeparationCore` and
     `PNP.JerrumSnirMonotoneSeparations`, alongside the Valiant / Malod–Portier hierarchy bridge
     `InVF ⊆ InVBP ⊆ InVP ↔ InVPmd ⊆ InVNP`.
2. **Section 2 — Valiant `p`-Projections, `Det^{≠ k}_n`, `Det^{≠ 0} = Det`, & `Det^{≠ 1} ∈ VBP`:**
   - Defines `PProjAtom`, `IsPProjection`, `IsVBPComplete`, `IsVNPComplete`, the computable `k`-cycle
     predicate `hasCycleOfLen`, `detAvoidEval`, and the polynomial family `detAvoidFamily R k`.
   - Proves `detAvoidFamily R 0` coincides pointwise with `detFamily R` and `detAvoidFamily R 1 ∈ InVBP R`
     over every commutative ring `R` via zero-diagonal substitution in `mvDetABP`.
3. **Section 3 — Uniform-Length Simple Layered Atomic-Label ABPs (`[CL24-E5]`) & `CL24 Lemma 7`:**
   - Compiles every well-formed `ABP R N` into a strictly layered, simple, atomic-label, uniform-length
     `UniformSimpleABP R N` with length `≥ minLen` and polynomial vertex count (`abpToUniformSimple`).
   - Proves **`CL24 Lemma 7` (`cl24_lem7_detAvoid_one_vbp_complete`)**: `Det^{≠ 1}_n` is `VBP`-complete
     under `p`-projections over every commutative ring `R` via the loop-free 3-vertex gadget `G`.
4. **Section 4 — Unconditional `Det^{≠ k}_n ∈ VNP` (`k ≥ 1`) Over Every `[CommRing R]`:**
   - Constructs a polynomial-size, polynomial-formal-degree `AlgCircuit` verifier multiplying the
     permutation-matrix indicator `isPerm(M)`, the `k`-cycle avoidance indicator `avoidK(M)` via matrix
     powers `M^1, …, M^k`, and Bird's determinant circuit on the Hadamard product `M ⊙ X`, proving
     `detAvoidFamily_inVNP` over every commutative ring `R` (including characteristic `2`).
-/

set_option autoImplicit false

namespace PNP.CL24MonotoneClosureHierarchyTheorem

open scoped BigOperators
open PNP.CL24MonotoneBorderValuationCore
open PNP.IdealProofSystem
open PNP.AlgebraicNaturalProofsCore
open PNP.WeaklySkewAndABPEquivCore
open PNP.MultDisjointCircuitEquivCore
open PNP.PlanarBipartiteMatchingsCore
open PNP.MultilinearCircuitVsFormulaAtlas

/-! ## Section 1: Monotone Closure Hierarchy, Guarded `mVNP_{lit}`, & `ℤ`-Bridges -/

section MonotoneHierarchy

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
private def shiftKMonoABPEdge {S : Type*} {N : Nat} (δ : Nat) (e : KMonoABPEdge S N) :
    KMonoABPEdge S N :=
  ⟨e.u + δ, e.v + δ, e.label⟩
private theorem kMonoABPVertPoly_eq_of_lt {S : Type*} [CommSemiring S] {N : Nat}
    (e₁ e₂ : List (KMonoABPEdge S N)) (bound : Nat) (h₂ : ∀ e ∈ e₂, bound < e.v) :
    ∀ v : Nat, v ≤ bound → kMonoABPVertPoly (e₁ ++ e₂) v = kMonoABPVertPoly e₁ v
  | 0, _ => by rw [kMonoABPVertPoly, kMonoABPVertPoly]
  | v + 1, hv => by
      rw [kMonoABPVertPoly, kMonoABPVertPoly, List.map_append, List.sum_append]
      have h0 : (e₂.map fun e => if e.v = v + 1 ∧ e.u < v + 1 then
          kMonoABPVertPoly (e₁ ++ e₂) e.u * e.label.toMvPoly else 0).sum = 0 := by
        apply List.sum_eq_zero; intro s hs; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
        have hlt := h₂ e he; have hne : ¬ (e.v = v + 1 ∧ e.u < v + 1) := by omega
        exact ite_eq_right hne
      rw [h0, add_zero]; congr 1; apply List.map_congr_left; intro e _
      by_cases hc : e.v = v + 1 ∧ e.u < v + 1
      · rw [ite_eq_left hc, ite_eq_left hc, kMonoABPVertPoly_eq_of_lt e₁ e₂ bound h₂ e.u (by omega)]
      · rw [ite_eq_right hc, ite_eq_right hc]
private theorem kMonoABPVertPoly_shift {S : Type*} [CommSemiring S] {N : Nat}
    (e₁ e₂ : List (KMonoABPEdge S N)) (off : Nat)
    (h₁ : ∀ e ∈ e₁, e.v ≤ off) (h₂ : ∀ e ∈ e₂, off < e.v ∧ off ≤ e.u) :
    ∀ w : Nat, kMonoABPVertPoly (e₁ ++ e₂) (off + w) =
      kMonoABPVertPoly e₁ off *
        kMonoABPVertPoly (e₂.map fun e => ⟨e.u - off, e.v - off, e.label⟩) w
  | 0 => by
      rw [Nat.add_zero, kMonoABPVertPoly, mul_one]
      exact kMonoABPVertPoly_eq_of_lt e₁ e₂ off (fun e he => (h₂ e he).1) off le_rfl
  | w + 1 => by
      have hmul : ∀ (l : List (KMonoABPEdge S N)) (c : MvPolynomial (Fin N) S)
          (f : KMonoABPEdge S N → MvPolynomial (Fin N) S),
          c * (l.map f).sum = (l.map fun e => c * f e).sum := by
        intro l c f; induction l with
        | nil => simp
        | cons _ _ ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, mul_add, ih]
      have h0 : (e₁.map fun e => if e.v = off + w + 1 ∧ e.u < off + w + 1 then
          kMonoABPVertPoly (e₁ ++ e₂) e.u * e.label.toMvPoly else 0).sum = 0 := by
        apply List.sum_eq_zero; intro s hs; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
        have hle := h₁ e he; have hne : ¬ (e.v = off + w + 1 ∧ e.u < off + w + 1) := by omega
        exact ite_eq_right hne
      change kMonoABPVertPoly (e₁ ++ e₂) (off + w + 1) = _
      rw [kMonoABPVertPoly, List.map_append, List.sum_append, h0, zero_add]
      conv_rhs => rw [kMonoABPVertPoly]
      rw [List.map_map, hmul]; congr 1; apply List.map_congr_left; intro e he
      have hb := h₂ e he; dsimp only [Function.comp_def]
      by_cases hc : e.v = off + w + 1 ∧ e.u < off + w + 1
      · have hc' : e.v - off = w + 1 ∧ e.u - off < w + 1 := by omega
        rw [ite_eq_left hc, ite_eq_left hc']
        have hu : off + (e.u - off) = e.u := by omega
        have hev := kMonoABPVertPoly_shift e₁ e₂ off h₁ h₂ (e.u - off)
        rw [hu] at hev; rw [hev, mul_assoc]
      · have hc' : ¬ (e.v - off = w + 1 ∧ e.u - off < w + 1) := by omega
        rw [ite_eq_right hc, ite_eq_right hc', mul_zero]

/-- Series concatenation of two `KMonoABP S N` programs. -/
def kMonoABPMul {S : Type*} {N : Nat} (A B : KMonoABP S N) : KMonoABP S N where
  numVerts := A.numVerts + B.numVerts - 1
  hV := by have := A.hV; have := B.hV; omega
  edges := A.edges ++ B.edges.map (shiftKMonoABPEdge (A.numVerts - 1))
  wf := by
    intro e he; have := A.hV; have := B.hV
    rcases List.mem_append.mp he with hA | hB
    · have := A.wf e hA; omega
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp hB
      have := B.wf e' he'; dsimp only [shiftKMonoABPEdge]; omega
private theorem kMonoABPMul_toMvPoly {S : Type*} [CommSemiring S] {N : Nat}
    (A B : KMonoABP S N) : (kMonoABPMul A B).toMvPoly = A.toMvPoly * B.toMvPoly := by
  have hA := A.hV; have hB := B.hV
  dsimp only [KMonoABP.toMvPoly, kMonoABPMul]
  rw [show A.numVerts + B.numVerts - 1 - 1 = (A.numVerts - 1) + (B.numVerts - 1) by omega]
  rw [kMonoABPVertPoly_shift A.edges _ (A.numVerts - 1)
    (fun e he => by have := A.wf e he; omega)
    (fun e he => by
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      have := B.wf e' he'; dsimp only [shiftKMonoABPEdge]; omega)]
  congr 2; rw [List.map_map]
  have hmap : B.edges.map ((fun e : KMonoABPEdge S N =>
      ⟨e.u - (A.numVerts - 1), e.v - (A.numVerts - 1), e.label⟩) ∘
      shiftKMonoABPEdge (A.numVerts - 1)) = B.edges := by
    induction B.edges with
    | nil => rfl
    | cons hd tl ih =>
        rw [List.map_cons]; refine congrArg₂ List.cons ?_ ih
        cases hd; simp [shiftKMonoABPEdge]
  rw [hmap]

/-- Parallel union of two `KMonoABP S N` programs via fresh source and sink. -/
def kMonoABPAdd {S : Type*} [One S] {N : Nat} (A B : KMonoABP S N) : KMonoABP S N where
  numVerts := A.numVerts + B.numVerts + 2
  hV := by have := A.hV; have := B.hV; omega
  edges :=
    [⟨0, 1, .const 1⟩, ⟨0, A.numVerts + 1, .const 1⟩] ++
    A.edges.map (shiftKMonoABPEdge 1) ++
    B.edges.map (shiftKMonoABPEdge (A.numVerts + 1)) ++
    [⟨A.numVerts, A.numVerts + B.numVerts + 1, .const 1⟩,
     ⟨A.numVerts + B.numVerts, A.numVerts + B.numVerts + 1, .const 1⟩]
  wf := by
    intro e he; have := A.hV; have := B.hV
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at he
    rcases he with (((rfl | rfl) | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩) | (rfl | rfl)
    · exact ⟨by dsimp; omega, by dsimp; omega⟩
    · exact ⟨by dsimp; omega, by dsimp; omega⟩
    · have := A.wf e' he'; dsimp only [shiftKMonoABPEdge]; omega
    · have := B.wf e' he'; dsimp only [shiftKMonoABPEdge]; omega
    · exact ⟨by dsimp; omega, by dsimp; omega⟩
    · exact ⟨by dsimp; omega, by dsimp; omega⟩
private theorem kMonoABPVertPoly_list_zero {S : Type*} [CommSemiring S] {N : Nat}
    (es : List (KMonoABPEdge S N)) (f : KMonoABPEdge S N → MvPolynomial (Fin N) S) (tgt : Nat)
    (h : ∀ e ∈ es, e.v ≠ tgt) :
    (es.map fun e => if e.v = tgt ∧ e.u < tgt then f e else 0).sum = 0 := by
  apply List.sum_eq_zero; intro s hs; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
  exact ite_eq_right (fun hc => h e he hc.1)
private theorem sum_map_append4 {α M : Type*} [AddCommMonoid M]
    (a b c d : List α) (f : α → M) :
    ((a ++ b ++ c ++ d).map f).sum =
      (a.map f).sum + (b.map f).sum + (c.map f).sum + (d.map f).sum := by
  simp only [List.map_append, List.sum_append]
private theorem kMonoABPAdd_toMvPoly {S : Type*} [CommSemiring S] {N : Nat}
    (A B : KMonoABP S N) : (kMonoABPAdd A B).toMvPoly = A.toMvPoly + B.toMvPoly := by
  have hA := A.hV; have hB := B.hV
  let eHead : List (KMonoABPEdge S N) := [⟨0, 1, .const 1⟩, ⟨0, A.numVerts + 1, .const 1⟩]
  let eA : List (KMonoABPEdge S N) := A.edges.map (shiftKMonoABPEdge 1)
  let eB : List (KMonoABPEdge S N) := B.edges.map (shiftKMonoABPEdge (A.numVerts + 1))
  let eTail : List (KMonoABPEdge S N) :=
    [⟨A.numVerts, A.numVerts + B.numVerts + 1, .const 1⟩,
     ⟨A.numVerts + B.numVerts, A.numVerts + B.numVerts + 1, .const 1⟩]
  let es : List (KMonoABPEdge S N) := eHead ++ eA ++ eB ++ eTail
  have hes_eq : (kMonoABPAdd A B).edges = es := rfl
  have hAvert : ∀ w, w < A.numVerts → kMonoABPVertPoly es (1 + w) = kMonoABPVertPoly A.edges w := by
    intro w; induction w using Nat.strong_induction_on with
    | h w ih =>
      intro hw
      cases w with
      | zero =>
          rw [Nat.add_zero, kMonoABPVertPoly, kMonoABPVertPoly]
          rw [show (es.map fun e => if e.v = 1 ∧ e.u < 1 then kMonoABPVertPoly es e.u * e.label.toMvPoly
              else 0).sum = _ from sum_map_append4 eHead eA eB eTail _]
          have hA0 : ∀ e ∈ eA, e.v ≠ 1 := by
            intro e he; obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
            have := A.wf e' he'; dsimp [shiftKMonoABPEdge]; omega
          have hB0 : ∀ e ∈ eB, e.v ≠ 1 := by
            intro e he; obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
            have := B.wf e' he'; dsimp [shiftKMonoABPEdge]; omega
          have hT0 : ∀ e ∈ eTail, e.v ≠ 1 := by
            intro e he; simp only [eTail, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl <;> dsimp <;> omega
          rw [kMonoABPVertPoly_list_zero eA _ 1 hA0, kMonoABPVertPoly_list_zero eB _ 1 hB0,
            kMonoABPVertPoly_list_zero eTail _ 1 hT0, add_zero, add_zero, add_zero]
          dsimp only [eHead]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have hne0 : A.numVerts ≠ 0 := by omega
          simp [hne0, kMonoABPVertPoly, KMonoABPLabel.toMvPoly]
      | succ k =>
          rw [show 1 + (k + 1) = k + 2 by omega, kMonoABPVertPoly, kMonoABPVertPoly]
          rw [show (es.map fun e => if e.v = k + 2 ∧ e.u < k + 2 then
              kMonoABPVertPoly es e.u * e.label.toMvPoly else 0).sum = _ from
              sum_map_append4 eHead eA eB eTail _]
          have hH0 : ∀ e ∈ eHead, e.v ≠ k + 2 := by
            intro e he; simp only [eHead, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl <;> dsimp <;> omega
          have hB0 : ∀ e ∈ eB, e.v ≠ k + 2 := by
            intro e he; obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
            have := B.wf e' he'; dsimp [shiftKMonoABPEdge]; omega
          have hT0 : ∀ e ∈ eTail, e.v ≠ k + 2 := by
            intro e he; simp only [eTail, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl <;> dsimp <;> omega
          rw [kMonoABPVertPoly_list_zero eHead _ (k + 2) hH0,
            kMonoABPVertPoly_list_zero eB _ (k + 2) hB0,
            kMonoABPVertPoly_list_zero eTail _ (k + 2) hT0, zero_add, add_zero, add_zero]
          dsimp only [eA]; rw [List.map_map]
          congr 1; apply List.map_congr_left; intro e _; dsimp only [Function.comp_def, shiftKMonoABPEdge]
          by_cases hc : e.v = k + 1 ∧ e.u < k + 1
          · have hc' : e.v + 1 = k + 2 ∧ e.u + 1 < k + 2 := by omega
            simp only [hc', and_self, ite_true]
            simp only [hc, and_self, ite_true]
            have := ih e.u (by omega) (by omega)
            rw [show 1 + e.u = e.u + 1 by omega] at this; rw [this]
          · have hc' : ¬ (e.v + 1 = k + 2 ∧ e.u + 1 < k + 2) := by omega
            simp only [hc', ite_false]; simp only [hc, ite_false]
  have hBvert : ∀ w, w < B.numVerts →
      kMonoABPVertPoly es (A.numVerts + 1 + w) = kMonoABPVertPoly B.edges w := by
    intro w; induction w using Nat.strong_induction_on with
    | h w ih =>
      intro hw
      cases w with
      | zero =>
          rw [Nat.add_zero, kMonoABPVertPoly, kMonoABPVertPoly]
          rw [show (es.map fun e => if e.v = A.numVerts + 1 ∧ e.u < A.numVerts + 1 then
              kMonoABPVertPoly es e.u * e.label.toMvPoly else 0).sum = _ from
              sum_map_append4 eHead eA eB eTail _]
          have hA0 : ∀ e ∈ eA, e.v ≠ A.numVerts + 1 := by
            intro e he; obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
            have := A.wf e' he'; dsimp [shiftKMonoABPEdge]; omega
          have hB0 : ∀ e ∈ eB, e.v ≠ A.numVerts + 1 := by
            intro e he; obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
            have := B.wf e' he'; dsimp [shiftKMonoABPEdge]; omega
          have hT0 : ∀ e ∈ eTail, e.v ≠ A.numVerts + 1 := by
            intro e he; simp only [eTail, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl <;> dsimp <;> omega
          rw [kMonoABPVertPoly_list_zero eA _ _ hA0, kMonoABPVertPoly_list_zero eB _ _ hB0,
            kMonoABPVertPoly_list_zero eTail _ _ hT0, add_zero, add_zero, add_zero]
          dsimp only [eHead]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have hne0 : A.numVerts ≠ 0 := by omega
          have hlt : 0 < A.numVerts + 1 := by omega
          simp [hne0, hlt, kMonoABPVertPoly, KMonoABPLabel.toMvPoly]
      | succ k =>
          change kMonoABPVertPoly es (A.numVerts + 1 + k + 1) = kMonoABPVertPoly B.edges (k + 1)
          rw [kMonoABPVertPoly, kMonoABPVertPoly]
          rw [show (es.map fun e => if e.v = A.numVerts + 1 + k + 1 ∧ e.u < A.numVerts + 1 + k + 1 then
              kMonoABPVertPoly es e.u * e.label.toMvPoly else 0).sum = _ from
              sum_map_append4 eHead eA eB eTail _]
          have hH0 : ∀ e ∈ eHead, e.v ≠ A.numVerts + 1 + k + 1 := by
            intro e he; simp only [eHead, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl <;> dsimp <;> omega
          have hA0 : ∀ e ∈ eA, e.v ≠ A.numVerts + 1 + k + 1 := by
            intro e he; obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
            have := A.wf e' he'; dsimp [shiftKMonoABPEdge]; omega
          have hT0 : ∀ e ∈ eTail, e.v ≠ A.numVerts + 1 + k + 1 := by
            intro e he; simp only [eTail, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl <;> dsimp <;> omega
          rw [kMonoABPVertPoly_list_zero eHead _ _ hH0, kMonoABPVertPoly_list_zero eA _ _ hA0,
            kMonoABPVertPoly_list_zero eTail _ _ hT0, zero_add, zero_add, add_zero]
          dsimp only [eB]; rw [List.map_map]
          congr 1; apply List.map_congr_left; intro e _; dsimp only [Function.comp_def, shiftKMonoABPEdge]
          by_cases hc : e.v = k + 1 ∧ e.u < k + 1
          · have hc' : e.v + (A.numVerts + 1) = A.numVerts + 1 + k + 1 ∧
                e.u + (A.numVerts + 1) < A.numVerts + 1 + k + 1 := by omega
            simp only [hc', and_self, ite_true]
            simp only [hc, and_self, ite_true]
            have := ih e.u (by omega) (by omega)
            rw [show A.numVerts + 1 + e.u = e.u + (A.numVerts + 1) by omega] at this; rw [this]
          · have hc' : ¬ (e.v + (A.numVerts + 1) = A.numVerts + 1 + k + 1 ∧
                e.u + (A.numVerts + 1) < A.numVerts + 1 + k + 1) := by omega
            simp only [hc', ite_false]; simp only [hc, ite_false]
  dsimp only [KMonoABP.toMvPoly]
  rw [hes_eq, show (kMonoABPAdd A B).numVerts - 1 = A.numVerts + B.numVerts + 1 by dsimp [kMonoABPAdd]]
  rw [kMonoABPVertPoly]
  rw [show (es.map fun e => if e.v = A.numVerts + B.numVerts + 1 ∧ e.u < A.numVerts + B.numVerts + 1 then
      kMonoABPVertPoly es e.u * e.label.toMvPoly else 0).sum = _ from
      sum_map_append4 eHead eA eB eTail _]
  have hH0 : ∀ e ∈ eHead, e.v ≠ A.numVerts + B.numVerts + 1 := by
    intro e he; simp only [eHead, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> dsimp <;> omega
  have hA0 : ∀ e ∈ eA, e.v ≠ A.numVerts + B.numVerts + 1 := by
    intro e he; obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    have := A.wf e' he'; dsimp [shiftKMonoABPEdge]; omega
  have hB0 : ∀ e ∈ eB, e.v ≠ A.numVerts + B.numVerts + 1 := by
    intro e he; obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    have := B.wf e' he'; dsimp [shiftKMonoABPEdge]; omega
  rw [kMonoABPVertPoly_list_zero eHead _ _ hH0, kMonoABPVertPoly_list_zero eA _ _ hA0,
    kMonoABPVertPoly_list_zero eB _ _ hB0, zero_add, zero_add, zero_add]
  dsimp only [eTail]
  have hlt1 : A.numVerts < A.numVerts + B.numVerts + 1 := by omega
  have hlt2 : A.numVerts + B.numVerts < A.numVerts + B.numVerts + 1 := by omega
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    KMonoABPLabel.toMvPoly, map_one, mul_one, hlt1, hlt2, and_self, ↓reduceIte]
  have h1 := hAvert (A.numVerts - 1) (by omega)
  have h2 := hBvert (B.numVerts - 1) (by omega)
  rw [show 1 + (A.numVerts - 1) = A.numVerts by omega] at h1
  rw [show A.numVerts + 1 + (B.numVerts - 1) = A.numVerts + B.numVerts by omega] at h2
  rw [h1, h2]

/-- Compile a `KMonoFormula S N` into an equivalent `KMonoABP S N` of size `≤ 6 * Φ.size`. -/
def kMonoFormulaToABP {S : Type*} [One S] {N : Nat} : KMonoFormula S N → KMonoABP S N
  | .const c => ⟨2, le_rfl, [⟨0, 1, .const c⟩], fun e he => by
      simp only [List.mem_singleton] at he; subst he; exact ⟨Nat.zero_lt_one, by dsimp; omega⟩⟩
  | .var i => ⟨2, le_rfl, [⟨0, 1, .scaleVar 1 i⟩], fun e he => by
      simp only [List.mem_singleton] at he; subst he; exact ⟨Nat.zero_lt_one, by dsimp; omega⟩⟩
  | .add a b => kMonoABPAdd (kMonoFormulaToABP a) (kMonoFormulaToABP b)
  | .mul a b => kMonoABPMul (kMonoFormulaToABP a) (kMonoFormulaToABP b)

/-- Size and exact formal polynomial specification of `kMonoFormulaToABP`. -/
theorem kMonoFormulaToABP_spec {S : Type*} [CommSemiring S] {N : Nat} (Φ : KMonoFormula S N) :
    (kMonoFormulaToABP Φ).size ≤ 6 * Φ.size ∧ (kMonoFormulaToABP Φ).toMvPoly = Φ.toMvPoly := by
  induction Φ with
  | const c =>
      refine ⟨by simp [kMonoFormulaToABP, KMonoABP.size, KMonoFormula.size], ?_⟩
      simp [kMonoFormulaToABP, KMonoABP.toMvPoly, kMonoABPVertPoly, KMonoABPLabel.toMvPoly,
        KMonoFormula.toMvPoly]
  | var i =>
      refine ⟨by simp [kMonoFormulaToABP, KMonoABP.size, KMonoFormula.size], ?_⟩
      simp [kMonoFormulaToABP, KMonoABP.toMvPoly, kMonoABPVertPoly, KMonoABPLabel.toMvPoly,
        KMonoFormula.toMvPoly]
  | add a b iha ihb =>
      refine ⟨?_, by rw [kMonoFormulaToABP, kMonoABPAdd_toMvPoly, iha.2, ihb.2]; rfl⟩
      dsimp only [kMonoFormulaToABP, kMonoABPAdd, KMonoABP.size, KMonoFormula.size]
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
      have h1 := iha.1; have h2 := ihb.1; dsimp only [KMonoABP.size] at h1 h2; omega
  | mul a b iha ihb =>
      refine ⟨?_, by rw [kMonoFormulaToABP, kMonoABPMul_toMvPoly, iha.2, ihb.2]; rfl⟩
      dsimp only [kMonoFormulaToABP, kMonoABPMul, KMonoABP.size, KMonoFormula.size]
      simp only [List.length_append, List.length_map]
      have h1 := iha.1; have h2 := ihb.1; dsimp only [KMonoABP.size] at h1 h2; omega

/-- **`mVF ⊆ mVBP` over every linearly ordered commutative ring `K`.** -/
theorem inKMVF_subset_inKMVBP {F : KPolyFamily K} (h : InKMVF K F) : InKMVBP K F := by
  obtain ⟨hv, hd, Φ, ⟨c, k, hsz⟩, heq⟩ := h
  refine ⟨hv, hd, fun n => kMonoFormulaToABP (Φ n), ⟨6 * c, k, fun n => by
    have h1 := (kMonoFormulaToABP_spec (Φ n)).1; have h2 := hsz n
    dsimp only; calc (kMonoFormulaToABP (Φ n)).size ≤ 6 * (Φ n).size := h1
      _ ≤ 6 * (c * (n + 2) ^ k) := Nat.mul_le_mul_left 6 h2
      _ = 6 * c * (n + 2) ^ k := (Nat.mul_assoc _ _ _).symm⟩,
    fun n => by rw [(kMonoFormulaToABP_spec (Φ n)).2, heq n]⟩
private def emitKMonoABPLabel {S : Type*} {N : Nat} (gs : List (KMonoGate S N)) :
    KMonoABPLabel S N → List (KMonoGate S N) × KMonoWire S N
  | .const c => (gs, .const c)
  | .scaleVar c i => (gs ++ [.mul (.const c) (.var i)], .gate gs.length)
private def emitKMonoABPVertEdges {S : Type*} [Zero S] {N : Nat} (tgt : Nat)
    (vw : List (KMonoWire S N)) :
    List (KMonoABPEdge S N) → List (KMonoGate S N) → KMonoWire S N →
      List (KMonoGate S N) × KMonoWire S N
  | [], gs, acc => (gs, acc)
  | e :: es, gs, acc =>
      if e.v = tgt ∧ e.u < tgt then
        let (gs1, wl) := emitKMonoABPLabel gs e.label
        let wu := vw.getD e.u (.const 0)
        let gs2 := gs1 ++ [.mul wu wl]
        let gs3 := gs2 ++ [.add acc (.gate gs1.length)]
        emitKMonoABPVertEdges tgt vw es gs3 (.gate gs2.length)
      else emitKMonoABPVertEdges tgt vw es gs acc
private def emitKMonoABPVerts {S : Type*} [Zero S] [One S] {N : Nat}
    (edges : List (KMonoABPEdge S N)) :
    Nat → List (KMonoGate S N) × List (KMonoWire S N)
  | 0 => ([], [.const 1])
  | v + 1 =>
      let (gs, vw) := emitKMonoABPVerts edges v
      let (gs', wv) := emitKMonoABPVertEdges (v + 1) vw edges gs (.const 0)
      (gs', vw ++ [wv])

/-- Compile a `KMonoABP S N` into an equivalent well-formed `KMonoCirc S N`. -/
def kMonoABPToCirc {S : Type*} [Zero S] [One S] {N : Nat} (A : KMonoABP S N) :
    KMonoCirc S N :=
  let (gs, vw) := emitKMonoABPVerts A.edges (A.numVerts - 1)
  ⟨gs, vw.getD (A.numVerts - 1) (.const 0)⟩
private theorem evalKMonoGates_append_prefix {S : Type*} [CommSemiring S] {N : Nat}
    (gs₁ gs₂ : List (KMonoGate S N)) (acc : List (MvPolynomial (Fin N) S)) :
    ∃ ext, evalKMonoGates (gs₁ ++ gs₂) acc = evalKMonoGates gs₁ acc ++ ext := by
  have h1 : ∀ (gs : List (KMonoGate S N)) (a : List (MvPolynomial (Fin N) S)),
      ∃ ext, evalKMonoGates gs a = a ++ ext := by
    intro gs; induction gs with
    | nil => intro a; exact ⟨[], by simp [evalKMonoGates]⟩
    | cons g gs ih =>
        intro a; obtain ⟨ext, hext⟩ := ih (a ++ [g.toMvPoly a])
        exact ⟨g.toMvPoly a :: ext, by simpa [evalKMonoGates, List.append_assoc] using hext⟩
  have hfold : evalKMonoGates (gs₁ ++ gs₂) acc = evalKMonoGates gs₂ (evalKMonoGates gs₁ acc) :=
    List.foldl_append
  rw [hfold]; exact h1 gs₂ _
private theorem evalKMonoGates_len {S : Type*} [CommSemiring S] {N : Nat}
    (gs : List (KMonoGate S N)) (acc : List (MvPolynomial (Fin N) S)) :
    (evalKMonoGates gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [evalKMonoGates]
  | cons g gs ih =>
      simp only [evalKMonoGates, List.foldl_cons] at ih ⊢
      rw [ih]; simp; omega
private theorem kMonoWire_toMvPoly_append {S : Type*} [CommSemiring S] {N : Nat}
    (vs ext : List (MvPolynomial (Fin N) S)) (w : KMonoWire S N) (hw : w.valid vs.length = true) :
    w.toMvPoly (vs ++ ext) = w.toMvPoly vs := by
  cases w with
  | const _ | var _ => rfl
  | gate idx =>
      simp only [KMonoWire.valid, decide_eq_true_eq] at hw
      simp only [KMonoWire.toMvPoly, List.getD_eq_getElem?_getD, List.getElem?_append_left hw]
private theorem kMonoWire_valid_mono {S : Type*} {N : Nat} {a b : Nat} (hab : a ≤ b)
    (w : KMonoWire S N) (hw : w.valid a = true) : w.valid b = true := by
  cases w with
  | const _ | var _ => rfl
  | gate idx =>
      simp only [KMonoWire.valid, decide_eq_true_eq] at hw ⊢; omega
private theorem emitKMonoABPLabel_spec {S : Type*} [CommSemiring S] {N : Nat}
    (gs : List (KMonoGate S N)) (lbl : KMonoABPLabel S N)
    (hgwf : ∀ i (hi : i < gs.length), gs[i].valid i = true) :
    let p := emitKMonoABPLabel gs lbl
    (∃ ex, p.1 = gs ++ ex) ∧ p.1.length ≤ gs.length + 1 ∧
    p.2.valid p.1.length = true ∧
    (∀ i (hi : i < p.1.length), p.1[i].valid i = true) ∧
    p.2.toMvPoly (evalKMonoGates p.1 []) = lbl.toMvPoly := by
  cases lbl with
  | const c =>
      exact ⟨⟨[], by simp [emitKMonoABPLabel]⟩, by simp [emitKMonoABPLabel], rfl, hgwf, rfl⟩
  | scaleVar c i =>
      refine ⟨⟨[.mul (.const c) (.var i)], rfl⟩, by simp [emitKMonoABPLabel],
        by simp [emitKMonoABPLabel, KMonoWire.valid], fun idx hidx => ?_, ?_⟩
      · dsimp only [emitKMonoABPLabel] at hidx ⊢
        by_cases hlt : idx < gs.length
        · rw [List.getElem_append_left hlt]; exact hgwf idx hlt
        · have heq : idx = gs.length := by simp at hidx; omega
          subst heq
          simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
          rfl
      · dsimp only [emitKMonoABPLabel, KMonoWire.toMvPoly, KMonoABPLabel.toMvPoly]
        have hfold : evalKMonoGates (gs ++ [.mul (.const c) (.var i)]) [] =
            evalKMonoGates gs [] ++ [MvPolynomial.C c * MvPolynomial.X i] := by
          rw [evalKMonoGates, List.foldl_append]; rfl
        rw [hfold, List.getD_eq_getElem?_getD,
          show gs.length = (evalKMonoGates gs []).length by simp [evalKMonoGates_len]]
        simp
private theorem emitKMonoABPVertEdges_spec {S : Type*} [CommSemiring S] {N : Nat}
    (tgt : Nat) (vw : List (KMonoWire S N)) (es : List (KMonoABPEdge S N))
    (gs : List (KMonoGate S N)) (acc : KMonoWire S N)
    (hgwf : ∀ i (hi : i < gs.length), gs[i].valid i = true)
    (hacc : acc.valid gs.length = true)
    (hvw : ∀ w ∈ vw, w.valid gs.length = true) :
    let res := emitKMonoABPVertEdges tgt vw es gs acc
    (∃ ext, res.1 = gs ++ ext) ∧
    res.1.length ≤ gs.length + 3 * es.length ∧
    res.2.valid res.1.length = true ∧
    (∀ i (hi : i < res.1.length), res.1[i].valid i = true) ∧
    res.2.toMvPoly (evalKMonoGates res.1 []) =
      acc.toMvPoly (evalKMonoGates gs []) +
        (es.map fun e => if e.v = tgt ∧ e.u < tgt then
          (vw.getD e.u (.const 0)).toMvPoly (evalKMonoGates gs []) * e.label.toMvPoly else 0).sum := by
  induction es generalizing gs acc with
  | nil =>
      refine ⟨⟨[], by simp [emitKMonoABPVertEdges]⟩, by simp [emitKMonoABPVertEdges], hacc, hgwf,
        by simp [emitKMonoABPVertEdges]⟩
  | cons e es ih =>
      dsimp only [emitKMonoABPVertEdges]
      by_cases hc : e.v = tgt ∧ e.u < tgt
      · rw [ite_eq_left hc]
        have hsp1 := emitKMonoABPLabel_spec gs e.label hgwf
        rcases hp1 : emitKMonoABPLabel gs e.label with ⟨gs1, wl⟩
        rw [hp1] at hsp1
        dsimp only at hsp1 ⊢
        obtain ⟨⟨ex1, hex1⟩, hlen1, hwl_v, hwf1, hwl_ev⟩ := hsp1
        have hle1 : gs.length ≤ gs1.length := by rw [hex1, List.length_append]; omega
        let wu := vw.getD e.u (.const 0)
        have hwu_v : wu.valid gs.length = true := by
          by_cases hu : e.u < vw.length
          · dsimp only [wu]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
            exact hvw vw[e.u] (List.getElem_mem hu)
          · dsimp only [wu]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_of_not_gt hu)]; rfl
        let gs2 : List (KMonoGate S N) := gs1 ++ [.mul wu wl]
        let gs3 : List (KMonoGate S N) := gs2 ++ [.add acc (.gate gs1.length)]
        have hwf2 : ∀ i (hi : i < gs2.length), gs2[i].valid i = true := fun i hi => by
          by_cases hlt : i < gs1.length
          · dsimp only [gs2]; rw [List.getElem_append_left hlt]; exact hwf1 i hlt
          · have heq : i = gs1.length := by simp [gs2] at hi; omega
            subst heq
            have hge : gs2[gs1.length] = .mul wu wl := by
              simp only [gs2, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
            rw [hge]; simp only [KMonoGate.valid, Bool.and_eq_true]
            exact ⟨kMonoWire_valid_mono hle1 wu hwu_v, hwl_v⟩
        have hwf3 : ∀ i (hi : i < gs3.length), gs3[i].valid i = true := fun i hi => by
          by_cases hlt : i < gs2.length
          · dsimp only [gs3]; rw [List.getElem_append_left hlt]; exact hwf2 i hlt
          · have heq : i = gs2.length := by simp [gs3] at hi; omega
            subst heq
            have hle2 : gs.length ≤ gs2.length := by simp [gs2]; omega
            have hge : gs3[gs2.length] = .add acc (.gate gs1.length) := by
              simp only [gs3, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
            rw [hge]; simp only [KMonoGate.valid, Bool.and_eq_true, KMonoWire.valid, decide_eq_true_eq]
            exact ⟨kMonoWire_valid_mono hle2 acc hacc, by simp [gs2]⟩
        have hlen3 : gs3.length = gs1.length + 2 := by simp [gs3, gs2]
        have hle3 : gs.length ≤ gs3.length := by omega
        have hres := ih gs3 (.gate gs2.length) hwf3
          (by simp [KMonoWire.valid, gs3])
          (fun w hw => kMonoWire_valid_mono hle3 w (hvw w hw))
        obtain ⟨⟨exR, hexR⟩, hlenR, hvR, hwfR, hevR⟩ := hres
        refine ⟨⟨ex1 ++ [.mul wu wl, .add acc (.gate gs1.length)] ++ exR, by
            rw [hexR]; simp [gs3, gs2, hex1, List.append_assoc]⟩,
          by
            have hbound : gs3.length + 3 * es.length ≤ gs.length + 3 * (e :: es).length := by
              simp only [List.length_cons]; omega
            exact hlenR.trans hbound,
          hvR, hwfR, ?_⟩
        have hEv1 : ∃ ex, evalKMonoGates gs1 [] = evalKMonoGates gs [] ++ ex := by
          rw [hex1]; exact evalKMonoGates_append_prefix gs ex1 []
        obtain ⟨exV1, hexV1⟩ := hEv1
        have hEv2 : evalKMonoGates gs2 [] =
            evalKMonoGates gs1 [] ++ [wu.toMvPoly (evalKMonoGates gs1 []) *
              wl.toMvPoly (evalKMonoGates gs1 [])] := by
          rw [evalKMonoGates, List.foldl_append]; rfl
        have hEv3 : evalKMonoGates gs3 [] =
            evalKMonoGates gs2 [] ++ [acc.toMvPoly (evalKMonoGates gs2 []) +
              (KMonoWire.gate gs1.length).toMvPoly (evalKMonoGates gs2 [])] := by
          rw [evalKMonoGates, List.foldl_append]; rfl
        have hEv3_gate : (KMonoWire.gate gs2.length).toMvPoly (evalKMonoGates gs3 []) =
            acc.toMvPoly (evalKMonoGates gs []) +
              wu.toMvPoly (evalKMonoGates gs []) * e.label.toMvPoly := by
          rw [KMonoWire.toMvPoly, hEv3, List.getD_eq_getElem?_getD,
            show gs2.length = (evalKMonoGates gs2 []).length by simp [evalKMonoGates_len]]
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            Option.getD_some]
          have hacc2 : acc.toMvPoly (evalKMonoGates gs2 []) = acc.toMvPoly (evalKMonoGates gs []) := by
            rw [hEv2, hexV1, List.append_assoc]
            exact kMonoWire_toMvPoly_append _ _ acc (by simpa [evalKMonoGates_len] using hacc)
          have hwu1 : wu.toMvPoly (evalKMonoGates gs1 []) = wu.toMvPoly (evalKMonoGates gs []) := by
            rw [hexV1]; exact kMonoWire_toMvPoly_append _ _ wu (by simpa [evalKMonoGates_len] using hwu_v)
          have hmul2 : (KMonoWire.gate gs1.length).toMvPoly (evalKMonoGates gs2 []) =
              wu.toMvPoly (evalKMonoGates gs []) * e.label.toMvPoly := by
            rw [KMonoWire.toMvPoly, hEv2, List.getD_eq_getElem?_getD,
              show gs1.length = (evalKMonoGates gs1 []).length by simp [evalKMonoGates_len]]
            simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
              Option.getD_some]
            rw [hwu1, hwl_ev]
          rw [hacc2, hmul2]
        rw [hevR, hEv3_gate, List.map_cons, List.sum_cons, ite_eq_left hc]
        have htail : (es.map fun e' => if e'.v = tgt ∧ e'.u < tgt then
            (vw.getD e'.u (.const 0)).toMvPoly (evalKMonoGates gs3 []) * e'.label.toMvPoly else 0).sum =
            (es.map fun e' => if e'.v = tgt ∧ e'.u < tgt then
              (vw.getD e'.u (.const 0)).toMvPoly (evalKMonoGates gs []) * e'.label.toMvPoly else 0).sum := by
          congr 1; apply List.map_congr_left; intro e' _; split_ifs
          · congr 1
            have h3 : ∃ ex, evalKMonoGates gs3 [] = evalKMonoGates gs [] ++ ex := by
              rw [show gs3 = gs ++ (ex1 ++ [.mul wu wl, .add acc (.gate gs1.length)]) by
                simp [gs3, gs2, hex1, List.append_assoc]]
              exact evalKMonoGates_append_prefix gs _ []
            obtain ⟨ex3, hex3⟩ := h3; rw [hex3]
            apply kMonoWire_toMvPoly_append
            by_cases hu' : e'.u < vw.length
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu', Option.getD_some]
              simpa [evalKMonoGates_len] using hvw vw[e'.u] (List.getElem_mem hu')
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_of_not_gt hu')]; rfl
          · rfl
        rw [htail, add_assoc]
      · rw [ite_eq_right hc]
        have hres := ih gs acc hgwf hacc hvw
        refine ⟨hres.1, by simp only [List.length_cons]; have := hres.2.1; omega,
          hres.2.2.1, hres.2.2.2.1, ?_⟩
        rw [hres.2.2.2.2, List.map_cons, List.sum_cons, ite_eq_right hc, zero_add]
private theorem emitKMonoABPVerts_spec {S : Type*} [CommSemiring S] {N : Nat}
    (edges : List (KMonoABPEdge S N)) (v : Nat) :
    let res := emitKMonoABPVerts edges v
    res.1.length ≤ 3 * v * edges.length ∧
    res.2.length = v + 1 ∧
    (∀ w ∈ res.2, w.valid res.1.length = true) ∧
    (∀ i (hi : i < res.1.length), res.1[i].valid i = true) ∧
    ∀ u ≤ v, (res.2.getD u (.const 0)).toMvPoly (evalKMonoGates res.1 []) =
      kMonoABPVertPoly edges u := by
  induction v with
  | zero =>
      refine ⟨by simp [emitKMonoABPVerts], rfl,
        fun w hw => by simp [emitKMonoABPVerts] at hw; subst hw; rfl,
        fun _ hi => absurd hi (Nat.not_lt_zero _),
        fun u hu => by
          have h0 : u = 0 := by omega
          subst h0; simp [emitKMonoABPVerts, KMonoWire.toMvPoly, kMonoABPVertPoly]⟩
  | succ v ih =>
      dsimp only [emitKMonoABPVerts]
      rcases hp : emitKMonoABPVerts edges v with ⟨gsp, vwp⟩
      rw [hp] at ih; dsimp only at ih ⊢
      obtain ⟨hlen, hvwlen, hvwv, hwf, hev⟩ := ih
      have hstep := emitKMonoABPVertEdges_spec (v + 1) vwp edges gsp (.const 0) hwf rfl hvwv
      rcases hs : emitKMonoABPVertEdges (v + 1) vwp edges gsp (.const 0) with ⟨gs', wv⟩
      rw [hs] at hstep; dsimp only at hstep ⊢
      obtain ⟨⟨ex, hex⟩, hlen', hwv', hwf', hev'⟩ := hstep
      have hle : gsp.length ≤ gs'.length := by rw [hex, List.length_append]; omega
      refine ⟨by
          have h1 : 3 * (v + 1) * edges.length = 3 * v * edges.length + 3 * edges.length := by ring
          omega,
        by simp [hvwlen],
        fun w hw => by
          rcases List.mem_append.mp hw with h1 | h2
          · exact kMonoWire_valid_mono hle w (hvwv w h1)
          · simp only [List.mem_singleton] at h2; subst h2; exact hwv',
        hwf', fun u hu => ?_⟩
      by_cases hlt : u ≤ v
      · have hu_lt : u < vwp.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hu_lt, ← List.getD_eq_getElem?_getD]
        have hEx : ∃ exV, evalKMonoGates gs' [] = evalKMonoGates gsp [] ++ exV := by
          rw [hex]; exact evalKMonoGates_append_prefix gsp ex []
        obtain ⟨exV, hexV⟩ := hEx; rw [hexV]
        rw [kMonoWire_toMvPoly_append _ _ _ (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_lt, Option.getD_some]
          simpa [evalKMonoGates_len] using hvwv vwp[u] (List.getElem_mem hu_lt))]
        exact hev u hlt
      · have hueq : u = v + 1 := by omega
        subst hueq
        conv_lhs =>
          rw [List.getD_eq_getElem?_getD, show v + 1 = vwp.length from hvwlen.symm,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            Option.getD_some]
        rw [hev', KMonoWire.toMvPoly, map_zero, zero_add, kMonoABPVertPoly]
        congr 1; apply List.map_congr_left; intro e _
        by_cases hc : e.v = v + 1 ∧ e.u < v + 1
        · simp only [hc, and_self, ite_true, hev e.u (by omega)]
        · simp only [hc, ite_false]

/-- Size, well-formedness, and exact polynomial specification of `kMonoABPToCirc`. -/
theorem kMonoABPToCirc_spec {S : Type*} [CommSemiring S] {N : Nat} (A : KMonoABP S N) :
    (kMonoABPToCirc A).WellFormed ∧ (kMonoABPToCirc A).size ≤ 3 * A.size ^ 2 ∧
    (kMonoABPToCirc A).toMvPoly = A.toMvPoly := by
  have hsp := emitKMonoABPVerts_spec A.edges (A.numVerts - 1)
  obtain ⟨hlen, hvwlen, hvwv, hwf, hev⟩ := hsp
  have hlt : A.numVerts - 1 < (emitKMonoABPVerts A.edges (A.numVerts - 1)).2.length := by omega
  refine ⟨⟨?_, hwf⟩, ?_, ?_⟩
  · dsimp only [kMonoABPToCirc]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact hvwv _ (List.getElem_mem hlt)
  · dsimp only [kMonoABPToCirc, KMonoCirc.size, KMonoABP.size]
    have hsq : (A.numVerts - 1) * A.edges.length ≤ (A.numVerts + A.edges.length) ^ 2 := by
      have : (A.numVerts + A.edges.length) ^ 2 =
          A.numVerts ^ 2 + 2 * (A.numVerts * A.edges.length) + A.edges.length ^ 2 := by ring
      have : (A.numVerts - 1) * A.edges.length ≤ A.numVerts * A.edges.length :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      omega
    exact hlen.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 hsq)
  · exact hev (A.numVerts - 1) le_rfl

/-- **`mVBP ⊆ mVP` over every linearly ordered commutative ring `K`.** -/
theorem inKMVBP_subset_inKMVP {F : KPolyFamily K} (h : InKMVBP K F) : InKMVP K F := by
  obtain ⟨hv, hd, A, ⟨c, k, hsz⟩, heq⟩ := h
  refine ⟨hv, hd, fun n => kMonoABPToCirc (A n), fun n => (kMonoABPToCirc_spec (A n)).1,
    ⟨3 * c ^ 2, 2 * k, fun n => by
      dsimp only
      have h1 := (kMonoABPToCirc_spec (A n)).2.1
      have h2 := Nat.pow_le_pow_left (hsz n) 2
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k 2] at h2
      have h3 := Nat.mul_le_mul_left 3 h2
      rw [← Nat.mul_assoc] at h3; exact h1.trans h3⟩,
    fun n => by rw [(kMonoABPToCirc_spec (A n)).2.2, heq n]⟩

/-- **`mVP ⊆ mVNP` over every linearly ordered commutative ring `K` (`w = 0`).** -/
theorem inKMVP_subset_inKMVNP {F : KPolyFamily K} (h : InKMVP K F) : InKMVNP K F := by
  obtain ⟨hv, hd, C, hwf, hsz, heq⟩ := h
  refine ⟨hv, hd, fun _ => 0, C, ⟨0, 0, fun _ => Nat.zero_le _⟩, hwf, hsz, fun n => ?_⟩
  have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {fun i => i.elim0} := by
    ext b; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact funext fun i => i.elim0
  rw [boolHypercubeSum, huniq, Finset.sum_singleton]
  have hid : substBoolWitness (MvPolynomial.map nnToRing (C n).toMvPoly) (fun i : Fin 0 => i.elim0) =
      MvPolynomial.map nnToRing (C n).toMvPoly := by
    unfold substBoolWitness
    have hX : (fun idx : Fin (F.numVars n + 0) =>
        if h : idx.val < F.numVars n then (MvPolynomial.X ⟨idx.val, h⟩ : MvPolynomial (Fin (F.numVars n)) K)
        else if (fun i : Fin 0 => i.elim0) ⟨idx.val - F.numVars n, by omega⟩ = true then 1 else 0) =
        MvPolynomial.X := by
      funext idx; simp
    rw [hX]
    have hId : ∀ q : MvPolynomial (Fin (F.numVars n)) K,
        MvPolynomial.eval₂Hom MvPolynomial.C MvPolynomial.X q = q := fun q => by
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add p q ihp ihq => rw [map_add, ihp, ihq]
      | mul_X p i ihp => rw [map_mul, MvPolynomial.eval₂Hom_X', ihp]
    exact hId _
  rw [hid, heq n]

/-- **Complete Border-Closure Inclusion Chain (`\overline{mVF} ⊆ \overline{mVBP} ⊆ \overline{mVP} ⊆ \overline{mVNP}`):**
Unconditional over every linearly ordered commutative ring `K`. -/
theorem cl24_monotone_closure_inclusion_chain (F : KPolyFamily K) :
    (InKMVFBar K F → InKMVBPBar K F) ∧ (InKMVBPBar K F → InKMVPBar K F) ∧
    (InKMVPBar K F → InKMVNPBar K F) :=
  ⟨fun h => (cl24_mVBP_eq_mVBPBar F).mpr (inKMVF_subset_inKMVBP ((cl24_mVF_eq_mVFBar F).mp h)),
   fun h => (cl24_mVP_eq_mVPBar F).mpr (inKMVBP_subset_inKMVP ((cl24_mVBP_eq_mVBPBar F).mp h)),
   fun h => (cl24_mVNP_eq_mVNPBar F).mpr (inKMVP_subset_inKMVNP ((cl24_mVP_eq_mVPBar F).mp h))⟩

/-- Substitute witness literals `(b_j, 1 - b_j)` into `P : MvPolynomial (Fin (N + 2 * w)) S`. -/
noncomputable def substBoolLitWitness {S : Type*} [CommSemiring S] {N w : Nat}
    (P : MvPolynomial (Fin (N + 2 * w)) S) (b : Fin w → Bool) : MvPolynomial (Fin N) S :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun idx : Fin (N + 2 * w) =>
    if h : idx.val < N then MvPolynomial.X ⟨idx.val, h⟩
    else if h2 : idx.val - N < w then if b ⟨idx.val - N, h2⟩ then 1 else 0
    else if b ⟨idx.val - N - w, by omega⟩ then 0 else 1) P

/-- Witness-literal hypercube sum `∑_{b ∈ {0, 1}^w} P(x, b, 1 - b)`. -/
noncomputable def boolLitHypercubeSum {S : Type*} [CommSemiring S] {N w : Nat}
    (P : MvPolynomial (Fin (N + 2 * w)) S) : MvPolynomial (Fin N) S :=
  ∑ b : Fin w → Bool, substBoolLitWitness P b

/-- Witness-literal monotone `VNP` (`mVNP_{lit}`, matching Valiant / Bürgisser / `MonotoneAlgebraicCore`). -/
def InKMVNPLit (K : Type*) [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (F : KPolyFamily K) : Prop :=
  IsPolyBound F.numVars ∧ IsPolyBound (fun n => (F.poly n).totalDegree) ∧
  ∃ (w : Nat → Nat) (C : (n : Nat) → KMonoCirc (NN K) (F.numVars n + 2 * w n)),
    IsPolyBound w ∧ (∀ n, (C n).WellFormed) ∧ IsPolyBound (fun n => (C n).size) ∧
    ∀ n, boolLitHypercubeSum (MvPolynomial.map nnToRing (C n).toMvPoly) = F.poly n

/-- `[CL24-E7]` no-pole-dead-literal guard: every monomial of `g` is either realized by some Boolean
witness `b` or carries non-negative `ε`-valuation `0 ≤ val (g.coeff m)`. -/
def NoPoleDeadLiteral {N w : Nat} (g : MvPolynomial (Fin (N + 2 * w)) (PosLaurent K)) : Prop :=
  ∀ m ∈ g.support,
    (∃ b : Fin w → Bool, ∀ j : Fin w,
      (b j = false → m ⟨N + j.val, by omega⟩ = 0) ∧
      (b j = true → m ⟨N + w + j.val, by omega⟩ = 0)) ∨
    (0 : WithTop ℤ) ≤ val (g.coeff m)

/-- Guarded witness-literal border monotone `VNP` (`[CL24-E7]` repaired). -/
def InKMVNPLitBarGuarded (K : Type*) [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (F : KPolyFamily K) : Prop :=
  IsPolyBound F.numVars ∧ IsPolyBound (fun n => (F.poly n).totalDegree) ∧
  ∃ (w : Nat → Nat) (C : (n : Nat) → KMonoCirc (PosLaurent K) (F.numVars n + 2 * w n)),
    IsPolyBound w ∧ (∀ n, (C n).WellFormed) ∧ IsPolyBound (fun n => (C n).size) ∧
    (∀ n, NoPoleDeadLiteral (C n).toMvPoly) ∧
    ∀ n, IsBorderApprox (boolLitHypercubeSum (C n).toMvPoly) (F.poly n)
private theorem substBoolLitWitness_monomial_eq {S : Type*} [CommSemiring S] {N w : Nat}
    (m : Fin (N + 2 * w) →₀ ℕ) (c : S) (b : Fin w → Bool) :
    substBoolLitWitness (MvPolynomial.monomial m c) b =
      if ∀ (j : Fin (N + 2 * w)), j ∈ m.support → (h : ¬ j.val < N) →
          (if h2 : j.val - N < w then b ⟨j.val - N, h2⟩ = true
           else b ⟨j.val - N - w, by omega⟩ = false) then
        MvPolynomial.monomial (Finsupp.comapDomain (Fin.castAdd (2 * w)) m
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))) c
      else 0 := by
  unfold substBoolLitWitness; rw [MvPolynomial.eval₂Hom_monomial]
  split_ifs with hall
  · rw [Finsupp.prod, ← Finset.prod_filter_mul_prod_filter_not m.support (fun j => j.val < N)]
    have htail : (∏ j ∈ m.support.filter (fun j => ¬ j.val < N),
        (if h : j.val < N then (MvPolynomial.X ⟨j.val, h⟩ : MvPolynomial (Fin N) S)
         else if h2 : j.val - N < w then if b ⟨j.val - N, h2⟩ then 1 else 0
         else if b ⟨j.val - N - w, by omega⟩ then 0 else 1) ^ m j) = 1 :=
      Finset.prod_eq_one fun j hj => by
        have hm := Finset.mem_filter.mp hj
        have hok := hall j hm.1 hm.2
        simp only [hm.2, ↓reduceDIte]
        split_ifs at hok ⊢ with h2 <;> simp_all
    rw [htail, mul_one, MvPolynomial.monomial_eq, Finsupp.prod]; congr 1
    refine Finset.prod_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin N))
      (fun j hj => by
        rw [Finsupp.mem_support_iff]
        change m (Fin.castAdd (2 * w) ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ≠ 0
        have h1 : m j ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hj).1
        have h2 : Fin.castAdd (2 * w) ⟨j.val, (Finset.mem_filter.mp hj).2⟩ = j := Fin.ext rfl
        rwa [h2])
      (fun a _ b _ h => Fin.ext (by simpa using h))
      (fun i hi => ⟨Fin.castAdd (2 * w) i, Finset.mem_filter.mpr ⟨by
        rw [Finsupp.mem_support_iff] at hi ⊢; exact hi, i.isLt⟩, Fin.ext rfl⟩)
      (fun j hj => by
        have hlt : j.val < N := (Finset.mem_filter.mp hj).2
        simp only [hlt, ↓reduceDIte]
        change _ ^ m j = _ ^ m (Fin.castAdd (2 * w) ⟨j.val, hlt⟩); rfl)
  · push Not at hall; obtain ⟨j, hj, hnot, hbad⟩ := hall
    rw [Finsupp.prod, Finset.prod_eq_zero hj ?_, mul_zero]
    have hnz : m j ≠ 0 := Finsupp.mem_support_iff.mp hj
    have hnot' : ¬ j.val < N := Nat.not_lt.mpr hnot
    rw [dite_eq_right hnot']
    by_cases h2 : j.val - N < w
    · rw [dite_eq_left h2] at hbad ⊢
      rw [ite_eq_right hbad]; exact zero_pow hnz
    · rw [dite_eq_right h2] at hbad ⊢
      have hbt : b ⟨j.val - N - w, by omega⟩ = true := by
        cases hb : b ⟨j.val - N - w, by omega⟩
        · exact absurd hb hbad
        · rfl
      rw [ite_eq_left hbt]; exact zero_pow hnz
private theorem substBoolLitWitness_map_comm {R T : Type*} [CommSemiring R] [CommSemiring T]
    {N w' : Nat} (f : R →+* T) (b : Fin w' → Bool) (Q : MvPolynomial (Fin (N + 2 * w')) R) :
    substBoolLitWitness (MvPolynomial.map f Q) b = MvPolynomial.map f (substBoolLitWitness Q b) := by
  induction Q using MvPolynomial.induction_on with
  | C a => unfold substBoolLitWitness; simp only [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C]
  | add p q ihp ihq =>
      unfold substBoolLitWitness at ihp ihq ⊢
      rw [map_add, map_add, map_add, map_add, ihp, ihq]
  | mul_X p idx ihp =>
      unfold substBoolLitWitness at ihp ⊢
      rw [map_mul, MvPolynomial.map_X, map_mul, MvPolynomial.eval₂Hom_X',
        map_mul, MvPolynomial.eval₂Hom_X', map_mul, ihp]
      congr 1; split_ifs <;> simp
private theorem boolLitHypercubeSum_map_comm {R T : Type*} [CommSemiring R] [CommSemiring T]
    {N w' : Nat} (f : R →+* T) (Q : MvPolynomial (Fin (N + 2 * w')) R) :
    boolLitHypercubeSum (MvPolynomial.map f Q) = MvPolynomial.map f (boolLitHypercubeSum Q) := by
  unfold boolLitHypercubeSum; rw [map_sum]
  exact Finset.sum_congr rfl fun b _ => substBoolLitWitness_map_comm f b Q
private theorem sliceAt_add_cl24 {N : Nat} (v : ℤ)
    (P Q : MvPolynomial (Fin N) (PosLaurent K)) :
    sliceAt v (P + Q) = sliceAt v P + sliceAt v Q := by
  ext m; rw [coeff_sliceAt, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sliceAt, coeff_sliceAt]
  change ((P.coeff m).1 + (Q.coeff m).1).coeff v = _
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
private theorem sliceAt_zero_substBoolLitWitness {N w : Nat}
    (P : MvPolynomial (Fin (N + 2 * w)) (PosLaurent K)) (b : Fin w → Bool) :
    sliceAt 0 (substBoolLitWitness P b) = substBoolLitWitness (sliceAt 0 P) b := by
  have hlin : ∀ (s : Finset (Fin (N + 2 * w) →₀ ℕ))
      (f : (Fin (N + 2 * w) →₀ ℕ) → MvPolynomial (Fin N) (PosLaurent K)),
      sliceAt 0 (∑ m ∈ s, f m) = ∑ m ∈ s, sliceAt 0 (f m) := by
    intro s f; induction s using Finset.induction with
    | empty => ext m; simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sliceAt_add_cl24, ih]
  conv_lhs => rw [P.as_sum]; unfold substBoolLitWitness; rw [map_sum, hlin]
  conv_rhs => unfold sliceAt substBoolLitWitness; rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  change sliceAt 0 (substBoolLitWitness (MvPolynomial.monomial m (P.coeff m)) b) =
    substBoolLitWitness (MvPolynomial.monomial m ((P.coeff m).1.coeff 0)) b
  rw [substBoolLitWitness_monomial_eq, substBoolLitWitness_monomial_eq]; split_ifs
  · ext m'; rw [coeff_sliceAt, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs <;> simp
  · ext m'; simp
private theorem kMonoCirc_mapConst_spec {S T : Type*} [CommSemiring S] [CommSemiring T] {N : Nat}
    (f : S →+* T) (C : KMonoCirc S N) (hwf : C.WellFormed) :
    (C.mapConst f).WellFormed ∧ (C.mapConst f).size = C.size ∧
    (C.mapConst f).toMvPoly = MvPolynomial.map f C.toMvPoly := by
  have hwv : ∀ b (w : KMonoWire S N), (w.mapConst f).valid b = w.valid b := fun _ w => by cases w <;> rfl
  have hgv : ∀ b (g : KMonoGate S N), (g.mapConst f).valid b = g.valid b := fun b g => by
    cases g <;> simp [KMonoGate.mapConst, KMonoGate.valid, hwv]
  have hwe : ∀ (vals : List (MvPolynomial (Fin N) S)) (w : KMonoWire S N),
      (w.mapConst f).toMvPoly (vals.map (MvPolynomial.map f)) = MvPolynomial.map f (w.toMvPoly vals) := by
    intro vals w; cases w with
    | const _ => simp [KMonoWire.mapConst, KMonoWire.toMvPoly]
    | var _ => simp [KMonoWire.mapConst, KMonoWire.toMvPoly]
    | gate idx =>
        dsimp [KMonoWire.mapConst, KMonoWire.toMvPoly]
        by_cases h : idx < vals.length
        · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem h]; simp
        · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_none (le_of_not_gt h)]; simp
  have hfold : ∀ (gs : List (KMonoGate S N)) (acc : List (MvPolynomial (Fin N) S)),
      evalKMonoGates (gs.map (KMonoGate.mapConst f)) (acc.map (MvPolynomial.map f)) =
        (evalKMonoGates gs acc).map (MvPolynomial.map f) := by
    intro gs; induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro acc
        have hs : (g.mapConst f).toMvPoly (acc.map (MvPolynomial.map f)) = MvPolynomial.map f (g.toMvPoly acc) := by
          cases g <;> simp [KMonoGate.mapConst, KMonoGate.toMvPoly, hwe]
        change evalKMonoGates (gs.map (KMonoGate.mapConst f))
          (acc.map (MvPolynomial.map f) ++ [(g.mapConst f).toMvPoly (acc.map (MvPolynomial.map f))]) = _
        rw [hs, ← List.map_singleton, ← List.map_append, ih]; rfl
  refine ⟨⟨by dsimp [KMonoCirc.mapConst]; rw [List.length_map, hwv]; exact hwf.1,
    fun i hi => by
      dsimp [KMonoCirc.mapConst] at hi ⊢; rw [List.getElem_map, hgv]
      exact hwf.2 i (by simpa using hi)⟩,
    by simp [KMonoCirc.mapConst, KMonoCirc.size], ?_⟩
  dsimp [KMonoCirc.mapConst, KMonoCirc.toMvPoly]
  rw [show evalKMonoGates (C.gates.map (KMonoGate.mapConst f)) [] =
    (evalKMonoGates C.gates []).map (MvPolynomial.map f) from hfold C.gates [], hwe]

/-- **Guarded Witness-Literal `mVNP_{lit}` Border Collapse (`[CL24-E7]` repair):**
`\overline{mVNP_{lit}^{guarded}} = mVNP_{lit}` over every linearly ordered commutative ring `K`. -/
theorem cl24_mVNPLit_eq_mVNPLitBar_guarded (F : KPolyFamily K) :
    InKMVNPLitBarGuarded K F ↔ InKMVNPLit K F := by
  have hsum_sl : ∀ {N w : Nat} (P : MvPolynomial (Fin (N + 2 * w)) (PosLaurent K)),
      sliceAt 0 (boolLitHypercubeSum P) = boolLitHypercubeSum (sliceAt 0 P) := by
    intro N w P; unfold boolLitHypercubeSum
    have hlin : ∀ (s : Finset (Fin w → Bool)),
        sliceAt 0 (∑ b ∈ s, substBoolLitWitness P b) = ∑ b ∈ s, sliceAt 0 (substBoolLitWitness P b) := by
      intro s; induction s using Finset.induction with
      | empty => ext m; simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sliceAt_add_cl24, ih]
    rw [hlin]; exact Finset.sum_congr rfl fun b _ => sliceAt_zero_substBoolLitWitness P b
  constructor
  · rintro ⟨hv, hd, w, C, hw, hwf, ⟨c, k, hsz⟩, hguard, hba⟩
    have hconvC : ∀ n, (0 : WithTop ℤ) ≤ polyVal (C n).toMvPoly := fun n => by
      unfold polyVal; refine Finset.le_inf fun m hm => ?_
      rcases hguard n m hm with ⟨b, hb⟩ | hge
      · have h1 : (0 : WithTop ℤ) ≤ polyVal (substBoolLitWitness (C n).toMvPoly b) := by
          have hc := (hba n).1; unfold boolLitHypercubeSum at hc
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), polyVal_add] at hc
          exact le_trans hc (min_le_left _ _)
        let projX (m' : Fin (F.numVars n + 2 * w n) →₀ ℕ) :=
          Finsupp.comapDomain (Fin.castAdd (2 * w n)) m'
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        have hle := le_trans h1 (polyVal_le_coeff (substBoolLitWitness (C n).toMvPoly b) (projX m))
        have hc : (substBoolLitWitness (C n).toMvPoly b).coeff (projX m) =
            ∑ m' ∈ (C n).toMvPoly.support,
              (substBoolLitWitness (MvPolynomial.monomial m' ((C n).toMvPoly.coeff m')) b).coeff (projX m) := by
          unfold substBoolLitWitness
          conv_lhs => rw [(C n).toMvPoly.as_sum, map_sum, MvPolynomial.coeff_sum]
        have hmt : (substBoolLitWitness (MvPolynomial.monomial m ((C n).toMvPoly.coeff m)) b).coeff (projX m) =
            (C n).toMvPoly.coeff m := by
          rw [substBoolLitWitness_monomial_eq, ite_eq_left ?_, MvPolynomial.coeff_monomial, ite_eq_left rfl]
          intro j hj hnot; have hnz : m j ≠ 0 := Finsupp.mem_support_iff.mp hj
          split_ifs with h2
          · by_contra hbf
            exact hnz ((show j = ⟨F.numVars n + (j.val - F.numVars n), by omega⟩ from
              Fin.ext (by dsimp; omega)) ▸ (hb ⟨j.val - F.numVars n, h2⟩).1 (Bool.eq_false_iff.mpr hbf))
          · by_contra hbt
            have htr : b ⟨j.val - F.numVars n - w n, by omega⟩ = true := by
              cases hb' : b ⟨j.val - F.numVars n - w n, by omega⟩ <;> simp_all
            exact hnz ((show j = ⟨F.numVars n + w n + (j.val - F.numVars n - w n), by omega⟩ from
              Fin.ext (by dsimp; omega)) ▸ (hb ⟨j.val - F.numVars n - w n, by omega⟩).2 htr)
        rw [hc, ← Finset.add_sum_erase _ _ hm, hmt, val_add] at hle
        exact le_trans hle (min_le_left _ _)
      · exact hge
    let zeroC (N : Nat) : KMonoCirc (NN K) N := ⟨[], .const 0⟩
    refine ⟨hv, hd, w, fun n => if sliceAt 0 (C n).toMvPoly = 0 then zeroC (F.numVars n + 2 * w n)
        else rescaleKMonoCirc (C n), hw,
      fun n => by
        dsimp only; split_ifs
        · exact ⟨rfl, fun _ h => by cases h⟩
        · exact (rescaleKMonoCirc_spec (C n) (hwf n)).1,
      ⟨c, k, fun n => by
        dsimp only; split_ifs
        · exact Nat.zero_le _
        · rw [(rescaleKMonoCirc_spec (C n) (hwf n)).2.1]; exact hsz n⟩, fun n => ?_⟩
    have hEqC : MvPolynomial.map nnToRing (if sliceAt 0 (C n).toMvPoly = 0 then zeroC (F.numVars n + 2 * w n)
        else rescaleKMonoCirc (C n)).toMvPoly = sliceAt 0 (C n).toMvPoly := by
      split_ifs with h0
      · rw [h0]; simp [zeroC, KMonoCirc.toMvPoly, KMonoWire.toMvPoly]
      · exact (rescaleKMonoCirc_spec (C n) (hwf n)).2.2.trans ((borderApprox_dichotomy ⟨hconvC n, rfl⟩).1 h0).2
    dsimp only; rw [hEqC, ← hsum_sl, (hba n).2]
  · rintro ⟨hv, hd, w, C, hw, hwf, ⟨c, k, hsz⟩, heq⟩
    refine ⟨hv, hd, w, fun n => (C n).mapConst ofNN, hw,
      fun n => (kMonoCirc_mapConst_spec ofNN (C n) (hwf n)).1,
      ⟨c, k, fun n => by dsimp only; rw [(kMonoCirc_mapConst_spec ofNN (C n) (hwf n)).2.1]; exact hsz n⟩,
      fun n m _ => Or.inr (by
        rw [(kMonoCirc_mapConst_spec ofNN (C n) (hwf n)).2.2]
        exact le_trans (isBorderApprox_map_ofNN (C n).toMvPoly).1 (polyVal_le_coeff _ m)),
      fun n => by
        dsimp only
        rw [(kMonoCirc_mapConst_spec ofNN (C n) (hwf n)).2.2, boolLitHypercubeSum_map_comm ofNN (C n).toMvPoly,
          ← heq n, boolLitHypercubeSum_map_comm nnToRing (C n).toMvPoly]
        exact isBorderApprox_map_ofNN _⟩

end MonotoneHierarchy

/-! ### Exact `ℤ`-Bridges to `MonotoneAlgebraicCore`, `KPR`, `Jerrum–Snir`, & Valiant/Malod–Portier -/

/-- Formal integer polynomial entry of `F` at index `n` as an `MvPolynomial (Fin (F.numVars n)) ℤ`. -/
noncomputable def toKPolyInt (F : PNP.MonotoneAlgebraicCore.PolyFamily) (n : Nat) :
    MvPolynomial (Fin (F.numVars n)) ℤ :=
  ∑ m ∈ F.supp n, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m.exp) (F.coeff n m)

/-- Convert a committed `MonotoneAlgebraicCore.PolyFamily` into a `KPolyFamily ℤ`. -/
noncomputable def toKPolyFamilyInt (F : PNP.MonotoneAlgebraicCore.PolyFamily) : KPolyFamily ℤ where
  numVars := F.numVars
  poly := toKPolyInt F
private theorem totalDegree_toKPolyInt (F : PNP.MonotoneAlgebraicCore.PolyFamily) (n : Nat) :
    (toKPolyInt F n).totalDegree = F.degree n := by
  dsimp only [toKPolyInt, PNP.MonotoneAlgebraicCore.PolyFamily.degree, MvPolynomial.totalDegree]
  have hsupp : (∑ m ∈ F.supp n,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m.exp) (F.coeff n m)).support =
      (F.supp n).image (fun m => Finsupp.equivFunOnFinite.symm m.exp) := by
    ext d; simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
      Finset.mem_image]
    constructor
    · intro hne
      by_contra hno; push Not at hno
      apply hne; apply Finset.sum_eq_zero; intro m hm; rw [ite_eq_right (hno m hm)]
    · rintro ⟨m, hm, rfl⟩
      rw [Finset.sum_eq_single m]
      · rw [ite_eq_left rfl]; exact (F.mem_supp_iff n m).mp hm
      · intro m' _ hne; rw [ite_eq_right (fun h => hne (by
          ext i; exact congrArg (fun f : Fin (F.numVars n) →₀ ℕ => f i) h))]
      · intro hnot; exact absurd hm hnot
  rw [hsupp, Finset.sup_image]
  refine Finset.sup_congr rfl fun m _ => ?_
  change (Finsupp.equivFunOnFinite.symm m.exp).sum (fun _ e => e) = ∑ i : Fin (F.numVars n), m.exp i
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; rfl
private theorem eval_toKPolyInt (F : PNP.MonotoneAlgebraicCore.PolyFamily) (n : Nat)
    (x : Fin (F.numVars n) → ℤ) :
    MvPolynomial.eval x (toKPolyInt F n) = F.eval n x := by
  dsimp only [toKPolyInt, PNP.MonotoneAlgebraicCore.PolyFamily.eval]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl
private theorem isPolyBounded_iff_kPolyBound (f : Nat → Nat) :
    PNP.MonotoneAlgebraicCore.IsPolyBounded f ↔ IsPolyBound f := by
  constructor
  · rintro ⟨c, k, h⟩
    exact ⟨c, k, fun n => (h n).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k))⟩
  · rintro ⟨c, k, h⟩
    refine ⟨c * 2 ^ k, k, fun n => ?_⟩
    have h1 : (n + 2) ^ k ≤ (2 * (n + 1)) ^ k := Nat.pow_le_pow_left (by omega) k
    rw [Nat.mul_pow] at h1
    exact (h n).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c h1)
private def nnIntOfNat (c : Nat) : NN ℤ := ⟨(c : ℤ), Int.natCast_nonneg c⟩
private def monoFormulaToK {N : Nat} :
    PNP.MonotoneHomomorphismHierarchyCore.MonoAlgFormula N → KMonoFormula (NN ℤ) N
  | .constNat c => .const (nnIntOfNat c)
  | .var i => .var i
  | .add a b => .add (monoFormulaToK a) (monoFormulaToK b)
  | .mul a b => .mul (monoFormulaToK a) (monoFormulaToK b)
private def kFormulaToMono {N : Nat} :
    KMonoFormula (NN ℤ) N → PNP.MonotoneHomomorphismHierarchyCore.MonoAlgFormula N
  | .const c => .constNat c.1.toNat
  | .var i => .var i
  | .add a b => .add (kFormulaToMono a) (kFormulaToMono b)
  | .mul a b => .mul (kFormulaToMono a) (kFormulaToMono b)
private theorem monoFormulaToK_spec {N : Nat}
    (Φ : PNP.MonotoneHomomorphismHierarchyCore.MonoAlgFormula N) :
    (monoFormulaToK Φ).size = Φ.size ∧
    ∀ x : Fin N → ℤ, MvPolynomial.eval x (MvPolynomial.map nnToRing (monoFormulaToK Φ).toMvPoly) =
      Φ.eval x := by
  induction Φ with
  | constNat c => exact ⟨rfl, fun _ => by simp [monoFormulaToK, KMonoFormula.toMvPoly, nnIntOfNat,
      nnToRing, PNP.MonotoneHomomorphismHierarchyCore.MonoAlgFormula.eval]⟩
  | var i => exact ⟨rfl, fun _ => by simp [monoFormulaToK, KMonoFormula.toMvPoly,
      PNP.MonotoneHomomorphismHierarchyCore.MonoAlgFormula.eval]⟩
  | add a b iha ihb =>
      exact ⟨by simp [monoFormulaToK, KMonoFormula.size,
          PNP.MonotoneHomomorphismHierarchyCore.MonoAlgFormula.size, iha.1, ihb.1],
        fun x => by simp [monoFormulaToK, KMonoFormula.toMvPoly,
          PNP.MonotoneHomomorphismHierarchyCore.MonoAlgFormula.eval, iha.2 x, ihb.2 x]⟩
  | mul a b iha ihb =>
      exact ⟨by simp [monoFormulaToK, KMonoFormula.size,
          PNP.MonotoneHomomorphismHierarchyCore.MonoAlgFormula.size, iha.1, ihb.1],
        fun x => by simp [monoFormulaToK, KMonoFormula.toMvPoly,
          PNP.MonotoneHomomorphismHierarchyCore.MonoAlgFormula.eval, iha.2 x, ihb.2 x]⟩
private theorem kFormulaToMono_spec {N : Nat} (Φ : KMonoFormula (NN ℤ) N) :
    (kFormulaToMono Φ).size = Φ.size ∧
    ∀ x : Fin N → ℤ, (kFormulaToMono Φ).eval x =
      MvPolynomial.eval x (MvPolynomial.map nnToRing Φ.toMvPoly) := by
  induction Φ with
  | const c =>
      refine ⟨rfl, fun _ => ?_⟩
      simp only [kFormulaToMono, PNP.MonotoneHomomorphismHierarchyCore.MonoAlgFormula.eval,
        KMonoFormula.toMvPoly, MvPolynomial.map_C, MvPolynomial.eval_C, nnToRing]
      exact Int.toNat_of_nonneg c.2
  | var i => exact ⟨rfl, fun _ => by simp [kFormulaToMono, KMonoFormula.toMvPoly,
      PNP.MonotoneHomomorphismHierarchyCore.MonoAlgFormula.eval]⟩
  | add a b iha ihb =>
      exact ⟨by simp [kFormulaToMono, KMonoFormula.size,
          PNP.MonotoneHomomorphismHierarchyCore.MonoAlgFormula.size, iha.1, ihb.1],
        fun x => by simp [kFormulaToMono, KMonoFormula.toMvPoly,
          PNP.MonotoneHomomorphismHierarchyCore.MonoAlgFormula.eval, iha.2 x, ihb.2 x]⟩
  | mul a b iha ihb =>
      exact ⟨by simp [kFormulaToMono, KMonoFormula.size,
          PNP.MonotoneHomomorphismHierarchyCore.MonoAlgFormula.size, iha.1, ihb.1],
        fun x => by simp [kFormulaToMono, KMonoFormula.toMvPoly,
          PNP.MonotoneHomomorphismHierarchyCore.MonoAlgFormula.eval, iha.2 x, ihb.2 x]⟩

/-- Exact `ℤ`-equivalence `InMVF F ↔ InKMVF ℤ (toKPolyFamilyInt F)`. -/
theorem inMVF_iff_inKMVF_int (F : PNP.MonotoneAlgebraicCore.PolyFamily) :
    PNP.MonotoneHomomorphismHierarchyCore.InMVF F ↔ InKMVF ℤ (toKPolyFamilyInt F) := by
  dsimp only [PNP.MonotoneHomomorphismHierarchyCore.InMVF, InKMVF, toKPolyFamilyInt]
  constructor
  · rintro ⟨hv, hd, Φ, hsz, hev⟩
    refine ⟨(isPolyBounded_iff_kPolyBound _).mp hv,
      (isPolyBounded_iff_kPolyBound _).mp (by simpa [totalDegree_toKPolyInt] using hd),
      fun n => monoFormulaToK (Φ n), ?_, fun n => MvPolynomial.funext fun x => by
        rw [(monoFormulaToK_spec (Φ n)).2 x, hev n x, ← eval_toKPolyInt]⟩
    have h1 : (fun n => (monoFormulaToK (Φ n)).size) = fun n => (Φ n).size :=
      funext fun n => (monoFormulaToK_spec (Φ n)).1
    rw [h1]; exact (isPolyBounded_iff_kPolyBound _).mp hsz
  · rintro ⟨hv, hd, Φ, hsz, heq⟩
    refine ⟨(isPolyBounded_iff_kPolyBound _).mpr hv,
      (isPolyBounded_iff_kPolyBound _).mpr (by simpa [totalDegree_toKPolyInt] using hd),
      fun n => kFormulaToMono (Φ n), ?_, fun n x => by
        rw [(kFormulaToMono_spec (Φ n)).2 x, heq n, eval_toKPolyInt]⟩
    have h1 : (fun n => (kFormulaToMono (Φ n)).size) = fun n => (Φ n).size :=
      funext fun n => (kFormulaToMono_spec (Φ n)).1
    rw [h1]; exact (isPolyBounded_iff_kPolyBound _).mpr hsz
private def monoABPLabelToK {N : Nat} :
    PNP.MonotoneHomomorphismHierarchyCore.MonoABPLabel N → KMonoABPLabel (NN ℤ) N
  | .constNat c => .const (nnIntOfNat c)
  | .var i => .scaleVar 1 i
  | .scaleVar c i => .scaleVar (nnIntOfNat c) i
private def kABPLabelToMono {N : Nat} :
    KMonoABPLabel (NN ℤ) N → PNP.MonotoneHomomorphismHierarchyCore.MonoABPLabel N
  | .const c => .constNat c.1.toNat
  | .scaleVar c i => .scaleVar c.1.toNat i
private def monoABPToK {N : Nat} (A : PNP.MonotoneHomomorphismHierarchyCore.MonoABP N) :
    KMonoABP (NN ℤ) N where
  numVerts := A.numVerts; hV := A.hV
  edges := A.edges.map fun e => ⟨e.u, e.v, monoABPLabelToK e.label⟩
  wf := fun e he => by obtain ⟨e', he', rfl⟩ := List.mem_map.mp he; exact A.wf e' he'
private def kABPToMono {N : Nat} (A : KMonoABP (NN ℤ) N) :
    PNP.MonotoneHomomorphismHierarchyCore.MonoABP N where
  numVerts := A.numVerts; hV := A.hV
  edges := A.edges.map fun e => ⟨e.u, e.v, kABPLabelToMono e.label⟩
  wf := fun e he => by obtain ⟨e', he', rfl⟩ := List.mem_map.mp he; exact A.wf e' he'
private theorem monoABPToK_eval {N : Nat} (A : PNP.MonotoneHomomorphismHierarchyCore.MonoABP N)
    (x : Fin N → ℤ) :
    MvPolynomial.eval x (MvPolynomial.map nnToRing (monoABPToK A).toMvPoly) = A.eval x := by
  have hv : ∀ v, MvPolynomial.eval x (MvPolynomial.map nnToRing
      (kMonoABPVertPoly (monoABPToK A).edges v)) =
      PNP.MonotoneHomomorphismHierarchyCore.monoABPEvalVert A.edges x v := by
    intro v; induction v using Nat.strong_induction_on with
    | h v ih =>
      cases v with
      | zero => simp [kMonoABPVertPoly, PNP.MonotoneHomomorphismHierarchyCore.monoABPEvalVert]
      | succ k =>
          rw [kMonoABPVertPoly, PNP.MonotoneHomomorphismHierarchyCore.monoABPEvalVert,
            map_list_sum, map_list_sum]
          dsimp only [monoABPToK]
          simp only [List.map_map]
          congr 1; apply List.map_congr_left; intro e _; dsimp only [Function.comp_def]
          by_cases hc : e.v = k + 1 ∧ e.u < k + 1
          · simp only [hc, and_self, ite_true, map_mul]
            congr 1
            · exact ih e.u hc.2
            · cases e.label <;> simp [monoABPLabelToK, KMonoABPLabel.toMvPoly,
                PNP.MonotoneHomomorphismHierarchyCore.MonoABPLabel.eval, nnIntOfNat, nnToRing]
          · simp only [hc, ite_false, map_zero]
  exact hv (A.numVerts - 1)
private theorem kABPToMono_eval {N : Nat} (A : KMonoABP (NN ℤ) N) (x : Fin N → ℤ) :
    (kABPToMono A).eval x = MvPolynomial.eval x (MvPolynomial.map nnToRing A.toMvPoly) := by
  have hv : ∀ v, PNP.MonotoneHomomorphismHierarchyCore.monoABPEvalVert (kABPToMono A).edges x v =
      MvPolynomial.eval x (MvPolynomial.map nnToRing (kMonoABPVertPoly A.edges v)) := by
    intro v; induction v using Nat.strong_induction_on with
    | h v ih =>
      cases v with
      | zero => simp [kMonoABPVertPoly, PNP.MonotoneHomomorphismHierarchyCore.monoABPEvalVert]
      | succ k =>
          rw [kMonoABPVertPoly, PNP.MonotoneHomomorphismHierarchyCore.monoABPEvalVert,
            map_list_sum, map_list_sum]
          dsimp only [kABPToMono]
          simp only [List.map_map]
          congr 1; apply List.map_congr_left; intro e _; dsimp only [Function.comp_def]
          by_cases hc : e.v = k + 1 ∧ e.u < k + 1
          · simp only [hc, and_self, ite_true, map_mul]
            congr 1
            · exact ih e.u hc.2
            · cases e.label with
              | const c =>
                  simp only [kABPLabelToMono, KMonoABPLabel.toMvPoly,
                    PNP.MonotoneHomomorphismHierarchyCore.MonoABPLabel.eval,
                    MvPolynomial.map_C, MvPolynomial.eval_C, nnToRing]
                  exact Int.toNat_of_nonneg c.2
              | scaleVar c i =>
                  simp only [kABPLabelToMono, KMonoABPLabel.toMvPoly,
                    PNP.MonotoneHomomorphismHierarchyCore.MonoABPLabel.eval,
                    map_mul, MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.eval_C,
                    MvPolynomial.eval_X, nnToRing]
                  rw [Int.toNat_of_nonneg c.2]; rfl
          · simp only [hc, ite_false, map_zero]
  exact hv (A.numVerts - 1)

/-- Exact `ℤ`-equivalence `InMVBP F ↔ InKMVBP ℤ (toKPolyFamilyInt F)`. -/
theorem inMVBP_iff_inKMVBP_int (F : PNP.MonotoneAlgebraicCore.PolyFamily) :
    PNP.MonotoneHomomorphismHierarchyCore.InMVBP F ↔ InKMVBP ℤ (toKPolyFamilyInt F) := by
  dsimp only [PNP.MonotoneHomomorphismHierarchyCore.InMVBP, InKMVBP, toKPolyFamilyInt]
  constructor
  · rintro ⟨hv, hd, A, hsz, hev⟩
    refine ⟨(isPolyBounded_iff_kPolyBound _).mp hv,
      (isPolyBounded_iff_kPolyBound _).mp (by simpa [totalDegree_toKPolyInt] using hd),
      fun n => monoABPToK (A n), ?_, fun n => MvPolynomial.funext fun x => by
        rw [monoABPToK_eval, hev n x, ← eval_toKPolyInt]⟩
    have h1 : (fun n => (monoABPToK (A n)).size) = fun n => (A n).size :=
      funext fun n => by simp [monoABPToK, KMonoABP.size, PNP.MonotoneHomomorphismHierarchyCore.MonoABP.size]
    rw [h1]; exact (isPolyBounded_iff_kPolyBound _).mp hsz
  · rintro ⟨hv, hd, A, hsz, heq⟩
    refine ⟨(isPolyBounded_iff_kPolyBound _).mpr hv,
      (isPolyBounded_iff_kPolyBound _).mpr (by simpa [totalDegree_toKPolyInt] using hd),
      fun n => kABPToMono (A n), ?_, fun n x => by
        rw [kABPToMono_eval, heq n, eval_toKPolyInt]⟩
    have h1 : (fun n => (kABPToMono (A n)).size) = fun n => (A n).size :=
      funext fun n => by simp [kABPToMono, KMonoABP.size, PNP.MonotoneHomomorphismHierarchyCore.MonoABP.size]
    rw [h1]; exact (isPolyBounded_iff_kPolyBound _).mpr hsz
private def monoWireToK {N : Nat} :
    PNP.MonotoneAlgebraicCore.MonoAlgWire N → KMonoWire (NN ℤ) N
  | .const c => .const (nnIntOfNat c) | .var i => .var i | .gate idx => .gate idx
private def kWireToMono {N : Nat} :
    KMonoWire (NN ℤ) N → PNP.MonotoneAlgebraicCore.MonoAlgWire N
  | .const c => .const c.1.toNat | .var i => .var i | .gate idx => .gate idx
private def monoGateToK {N : Nat} :
    PNP.MonotoneAlgebraicCore.MonoAlgGate N → KMonoGate (NN ℤ) N
  | .add l r => .add (monoWireToK l) (monoWireToK r)
  | .mul l r => .mul (monoWireToK l) (monoWireToK r)
private def kGateToMono {N : Nat} :
    KMonoGate (NN ℤ) N → PNP.MonotoneAlgebraicCore.MonoAlgGate N
  | .add l r => .add (kWireToMono l) (kWireToMono r)
  | .mul l r => .mul (kWireToMono l) (kWireToMono r)
private def monoCircToK {N : Nat} (C : PNP.MonotoneAlgebraicCore.MonotoneAlgCirc N) :
    KMonoCirc (NN ℤ) N :=
  ⟨C.gates.map monoGateToK, monoWireToK C.output⟩
private def kCircToMono {N : Nat} (C : KMonoCirc (NN ℤ) N) :
    PNP.MonotoneAlgebraicCore.MonotoneAlgCirc N :=
  ⟨C.gates.map kGateToMono, kWireToMono C.output⟩
private theorem monoCircToK_spec {N : Nat} (C : PNP.MonotoneAlgebraicCore.MonotoneAlgCirc N) :
    (C.WellFormed → (monoCircToK C).WellFormed) ∧ (monoCircToK C).size = C.size ∧
    ∀ x : Fin N → ℤ, MvPolynomial.eval x (MvPolynomial.map nnToRing (monoCircToK C).toMvPoly) =
      PNP.MonotoneAlgebraicCore.evalMonotone C x := by
  have hwv : ∀ b (w : PNP.MonotoneAlgebraicCore.MonoAlgWire N), (monoWireToK w).valid b = w.valid b := by
    intro b w; cases w <;> rfl
  have hgv : ∀ b (g : PNP.MonotoneAlgebraicCore.MonoAlgGate N), (monoGateToK g).valid b = g.valid b := by
    intro b g; cases g <;> simp [monoGateToK, KMonoGate.valid, PNP.MonotoneAlgebraicCore.MonoAlgGate.valid, hwv]
  refine ⟨fun hwf => ⟨by simpa [monoCircToK, hwv] using hwf.1, fun i hi => by
      simp only [monoCircToK, List.length_map] at hi ⊢; rw [List.getElem_map, hgv]; exact hwf.2 i hi⟩,
    by simp [monoCircToK, KMonoCirc.size, PNP.MonotoneAlgebraicCore.MonotoneAlgCirc.size], fun x => ?_⟩
  have hevw : ∀ (vs : List (MvPolynomial (Fin N) (NN ℤ))) (w : PNP.MonotoneAlgebraicCore.MonoAlgWire N),
      MvPolynomial.eval x (MvPolynomial.map nnToRing ((monoWireToK w).toMvPoly vs)) =
        w.eval x (vs.map (fun p => MvPolynomial.eval x (MvPolynomial.map nnToRing p))) := by
    intro vs w; cases w with
    | const c => simp [monoWireToK, KMonoWire.toMvPoly, PNP.MonotoneAlgebraicCore.MonoAlgWire.eval,
        nnIntOfNat, nnToRing]
    | var i => simp [monoWireToK, KMonoWire.toMvPoly, PNP.MonotoneAlgebraicCore.MonoAlgWire.eval]
    | gate idx =>
        dsimp only [monoWireToK, KMonoWire.toMvPoly, PNP.MonotoneAlgebraicCore.MonoAlgWire.eval]
        by_cases h : idx < vs.length
        · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem h]; simp
        · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_none (le_of_not_gt h)]; simp
  have hfold : ∀ (gs : List (PNP.MonotoneAlgebraicCore.MonoAlgGate N))
      (acc : List (MvPolynomial (Fin N) (NN ℤ))),
      (evalKMonoGates (gs.map monoGateToK) acc).map (fun p => MvPolynomial.eval x (MvPolynomial.map nnToRing p)) =
        PNP.MonotoneAlgebraicCore.evalMonoAlgGates x gs
          (acc.map (fun p => MvPolynomial.eval x (MvPolynomial.map nnToRing p))) := by
    intro gs; induction gs with
    | nil => intro acc; rfl
    | cons g gs ih =>
        intro acc; simp only [List.map_cons, evalKMonoGates, List.foldl_cons,
          PNP.MonotoneAlgebraicCore.evalMonoAlgGates]
        rw [← evalKMonoGates, ih]
        congr 1; simp only [List.map_append, List.map_singleton]; congr 2
        cases g with
        | add l r => simp [monoGateToK, KMonoGate.toMvPoly, PNP.MonotoneAlgebraicCore.MonoAlgGate.eval, hevw]
        | mul l r => simp [monoGateToK, KMonoGate.toMvPoly, PNP.MonotoneAlgebraicCore.MonoAlgGate.eval, hevw]
  dsimp only [KMonoCirc.toMvPoly, monoCircToK, PNP.MonotoneAlgebraicCore.evalMonotone]
  rw [hevw, hfold]; rfl
private theorem kCircToMono_spec {N : Nat} (C : KMonoCirc (NN ℤ) N) :
    (C.WellFormed → (kCircToMono C).WellFormed) ∧ (kCircToMono C).size = C.size ∧
    ∀ x : Fin N → ℤ, PNP.MonotoneAlgebraicCore.evalMonotone (kCircToMono C) x =
      MvPolynomial.eval x (MvPolynomial.map nnToRing C.toMvPoly) := by
  have hwv : ∀ b (w : KMonoWire (NN ℤ) N), (kWireToMono w).valid b = w.valid b := by
    intro b w; cases w <;> rfl
  have hgv : ∀ b (g : KMonoGate (NN ℤ) N), (kGateToMono g).valid b = g.valid b := by
    intro b g; cases g <;> simp [kGateToMono, KMonoGate.valid, PNP.MonotoneAlgebraicCore.MonoAlgGate.valid, hwv]
  refine ⟨fun hwf => ⟨by simpa [kCircToMono, hwv] using hwf.1, fun i hi => by
      simp only [kCircToMono, List.length_map] at hi ⊢; rw [List.getElem_map, hgv]; exact hwf.2 i hi⟩,
    by simp [kCircToMono, KMonoCirc.size, PNP.MonotoneAlgebraicCore.MonotoneAlgCirc.size], fun x => ?_⟩
  have hevw : ∀ (vs : List (MvPolynomial (Fin N) (NN ℤ))) (w : KMonoWire (NN ℤ) N),
      (kWireToMono w).eval x (vs.map (fun p => MvPolynomial.eval x (MvPolynomial.map nnToRing p))) =
        MvPolynomial.eval x (MvPolynomial.map nnToRing (w.toMvPoly vs)) := by
    intro vs w; cases w with
    | const c =>
        simp only [kWireToMono, KMonoWire.toMvPoly, PNP.MonotoneAlgebraicCore.MonoAlgWire.eval,
          MvPolynomial.map_C, MvPolynomial.eval_C, nnToRing]
        exact Int.toNat_of_nonneg c.2
    | var i => simp [kWireToMono, KMonoWire.toMvPoly, PNP.MonotoneAlgebraicCore.MonoAlgWire.eval]
    | gate idx =>
        dsimp only [kWireToMono, KMonoWire.toMvPoly, PNP.MonotoneAlgebraicCore.MonoAlgWire.eval]
        by_cases h : idx < vs.length
        · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem h]; simp
        · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_none (le_of_not_gt h)]; simp
  have hfold : ∀ (gs : List (KMonoGate (NN ℤ) N)) (acc : List (MvPolynomial (Fin N) (NN ℤ))),
      PNP.MonotoneAlgebraicCore.evalMonoAlgGates x (gs.map kGateToMono)
          (acc.map (fun p => MvPolynomial.eval x (MvPolynomial.map nnToRing p))) =
        (evalKMonoGates gs acc).map (fun p => MvPolynomial.eval x (MvPolynomial.map nnToRing p)) := by
    intro gs; induction gs with
    | nil => intro acc; rfl
    | cons g gs ih =>
        intro acc; simp only [List.map_cons, evalKMonoGates, List.foldl_cons,
          PNP.MonotoneAlgebraicCore.evalMonoAlgGates]
        rw [← evalKMonoGates, ← ih]
        congr 1; simp only [List.map_append, List.map_singleton]; congr 2
        cases g with
        | add l r =>
            dsimp only [kGateToMono, KMonoGate.toMvPoly, PNP.MonotoneAlgebraicCore.MonoAlgGate.eval]
            rw [map_add, map_add, hevw, hevw]
        | mul l r =>
            dsimp only [kGateToMono, KMonoGate.toMvPoly, PNP.MonotoneAlgebraicCore.MonoAlgGate.eval]
            rw [map_mul, map_mul, hevw, hevw]
  dsimp only [KMonoCirc.toMvPoly, kCircToMono, PNP.MonotoneAlgebraicCore.evalMonotone]
  rw [show ([] : List ℤ) = ([] : List (MvPolynomial (Fin N) (NN ℤ))).map
      (fun p => MvPolynomial.eval x (MvPolynomial.map nnToRing p)) from rfl, hfold, hevw]

/-- Exact `ℤ`-equivalence `InMVP F ↔ InKMVP ℤ (toKPolyFamilyInt F)`. -/
theorem inMVP_iff_inKMVP_int (F : PNP.MonotoneAlgebraicCore.PolyFamily) :
    PNP.MonotoneAlgebraicCore.InMVP F ↔ InKMVP ℤ (toKPolyFamilyInt F) := by
  dsimp only [PNP.MonotoneAlgebraicCore.InMVP, InKMVP, toKPolyFamilyInt]
  constructor
  · rintro ⟨hv, hd, C, hwf, hsz, hev⟩
    refine ⟨(isPolyBounded_iff_kPolyBound _).mp hv,
      (isPolyBounded_iff_kPolyBound _).mp (by simpa [totalDegree_toKPolyInt] using hd),
      fun n => monoCircToK (C n), fun n => (monoCircToK_spec (C n)).1 (hwf n), ?_,
      fun n => MvPolynomial.funext fun x => by
        rw [(monoCircToK_spec (C n)).2.2 x, hev n x, ← eval_toKPolyInt]⟩
    have h1 : (fun n => (monoCircToK (C n)).size) = fun n => (C n).size :=
      funext fun n => (monoCircToK_spec (C n)).2.1
    rw [h1]; exact (isPolyBounded_iff_kPolyBound _).mp hsz
  · rintro ⟨hv, hd, C, hwf, hsz, heq⟩
    refine ⟨(isPolyBounded_iff_kPolyBound _).mpr hv,
      (isPolyBounded_iff_kPolyBound _).mpr (by simpa [totalDegree_toKPolyInt] using hd),
      fun n => kCircToMono (C n), fun n => (kCircToMono_spec (C n)).1 (hwf n), ?_,
      fun n x => by
        rw [(kCircToMono_spec (C n)).2.2 x, heq n, eval_toKPolyInt]⟩
    have h1 : (fun n => (kCircToMono (C n)).size) = fun n => (C n).size :=
      funext fun n => (kCircToMono_spec (C n)).2.1
    rw [h1]; exact (isPolyBounded_iff_kPolyBound _).mpr hsz
private theorem eval_substBoolLitWitness {N w : Nat} (P : MvPolynomial (Fin (N + 2 * w)) ℤ)
    (x : Fin N → ℤ) (b : Fin w → Bool) :
    MvPolynomial.eval x (substBoolLitWitness P b) =
      MvPolynomial.eval (PNP.MonotoneAlgebraicCore.packWitnessLiterals x b) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [substBoolLitWitness]
  | add p q ihp ihq => simp [substBoolLitWitness] at ihp ihq ⊢; rw [ihp, ihq]
  | mul_X p idx ihp =>
      unfold substBoolLitWitness at ihp ⊢
      rw [map_mul, map_mul, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X, ihp]
      congr 1; unfold PNP.MonotoneAlgebraicCore.packWitnessLiterals
      split_ifs <;> simp

/-- Exact `ℤ`-equivalence `InMVNP F ↔ InKMVNPLit ℤ (toKPolyFamilyInt F)`. -/
theorem inMVNP_iff_inKMVNPLit_int (F : PNP.MonotoneAlgebraicCore.PolyFamily) :
    PNP.MonotoneAlgebraicCore.InMVNP F ↔ InKMVNPLit ℤ (toKPolyFamilyInt F) := by
  dsimp only [PNP.MonotoneAlgebraicCore.InMVNP, InKMVNPLit, toKPolyFamilyInt]
  constructor
  · rintro ⟨hv, hd, w, C, hw, hwf, hsz, hev⟩
    refine ⟨(isPolyBounded_iff_kPolyBound _).mp hv,
      (isPolyBounded_iff_kPolyBound _).mp (by simpa [totalDegree_toKPolyInt] using hd),
      w, fun n => monoCircToK (C n), (isPolyBounded_iff_kPolyBound _).mp hw,
      fun n => (monoCircToK_spec (C n)).1 (hwf n), ?_,
      fun n => MvPolynomial.funext fun x => by
        dsimp only; rw [boolLitHypercubeSum, map_sum, eval_toKPolyInt, ← hev n x]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [eval_substBoolLitWitness, (monoCircToK_spec (C n)).2.2]⟩
    have h1 : (fun n => (monoCircToK (C n)).size) = fun n => (C n).size :=
      funext fun n => (monoCircToK_spec (C n)).2.1
    rw [h1]; exact (isPolyBounded_iff_kPolyBound _).mp hsz
  · rintro ⟨hv, hd, w, C, hw, hwf, hsz, heq⟩
    refine ⟨(isPolyBounded_iff_kPolyBound _).mpr hv,
      (isPolyBounded_iff_kPolyBound _).mpr (by simpa [totalDegree_toKPolyInt] using hd),
      w, fun n => kCircToMono (C n), (isPolyBounded_iff_kPolyBound _).mpr hw,
      fun n => (kCircToMono_spec (C n)).1 (hwf n), ?_,
      fun n x => by
        dsimp only; rw [← eval_toKPolyInt, ← heq n, boolLitHypercubeSum, map_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [eval_substBoolLitWitness, (kCircToMono_spec (C n)).2.2]⟩
    have h1 : (fun n => (kCircToMono (C n)).size) = fun n => (C n).size :=
      funext fun n => (kCircToMono_spec (C n)).2.1
    rw [h1]; exact (isPolyBounded_iff_kPolyBound _).mpr hsz

/-- **Unconditional Strict Monotone Border Hierarchy:**
`\overline{mVF} ⊊ \overline{mVBP} ⊊ \overline{mVP} ⊊ \overline{mVNP_{lit}^{guarded}}` and
`\overline{mVP} ⊊ VP`, combining `CL24` border collapse with KPR and Jerrum–Snir separations. -/
theorem cl24_strict_monotone_border_hierarchy :
    (InKMVBPBar ℤ (toKPolyFamilyInt PNP.KPRHomomorphismSeparationsCore.lhomPathFamily) ∧
      ¬ InKMVFBar ℤ (toKPolyFamilyInt PNP.KPRHomomorphismSeparationsCore.lhomPathFamily)) ∧
    (InKMVPBar ℤ (toKPolyFamilyInt PNP.KPRTernaryTreeSeparationCore.lhomTernaryTreeFamily) ∧
      ¬ InKMVBPBar ℤ (toKPolyFamilyInt PNP.KPRTernaryTreeSeparationCore.lhomTernaryTreeFamily)) ∧
    (InKMVNPLitBarGuarded ℤ (toKPolyFamilyInt PNP.JerrumSnirMonotoneSeparations.permFamily) ∧
      ¬ InKMVPBar ℤ (toKPolyFamilyInt PNP.JerrumSnirMonotoneSeparations.permFamily)) ∧
    (PNP.MonotoneAlgebraicCore.InVP PNP.JerrumSnirMonotoneSeparations.arborescenceFamily ∧
      ¬ InKMVPBar ℤ (toKPolyFamilyInt PNP.JerrumSnirMonotoneSeparations.arborescenceFamily)) := by
  have hkpr := PNP.KPRTernaryTreeSeparationCore.kpr_monotone_hierarchy_separations
  refine ⟨⟨(cl24_mVBP_eq_mVBPBar _).mpr ((inMVBP_iff_inKMVBP_int _).mp hkpr.2.2.2.1.1),
      fun h => hkpr.2.2.2.1.2 ((inMVF_iff_inKMVF_int _).mpr ((cl24_mVF_eq_mVFBar _).mp h))⟩,
    ⟨(cl24_mVP_eq_mVPBar _).mpr ((inMVP_iff_inKMVP_int _).mp hkpr.2.2.2.2.1),
      fun h => hkpr.2.2.2.2.2 ((inMVBP_iff_inKMVBP_int _).mpr ((cl24_mVBP_eq_mVBPBar _).mp h))⟩,
    ⟨(cl24_mVNPLit_eq_mVNPLitBar_guarded _).mpr ((inMVNP_iff_inKMVNPLit_int _).mp
        PNP.JerrumSnirMonotoneSeparations.permFamily_inMVNP),
      fun h => PNP.JerrumSnirMonotoneSeparations.permFamily_not_inMVP
        ((inMVP_iff_inKMVP_int _).mpr ((cl24_mVP_eq_mVPBar _).mp h))⟩,
    ⟨PNP.JerrumSnirMonotoneSeparations.arborescenceFamily_inVP,
      fun h => PNP.JerrumSnirMonotoneSeparations.arborescenceFamily_not_inMVP
        ((inMVP_iff_inKMVP_int _).mpr ((cl24_mVP_eq_mVPBar _).mp h))⟩⟩

/-- **Valiant & Malod–Portier Algebraic Hierarchy Bridge (`VF ⊆ VBP ⊆ VP = VP_{md} ⊆ VNP`):**
Links `IdealProofSystemAndValiant`, `WeaklySkewAndABPEquivCore`, and `MultDisjointCircuitEquivCore`. -/
theorem cl24_valiant_and_malod_portier_hierarchy (R : Type) [CommRing R]
    (P : PNP.IdealProofSystem.PolyFamily R) :
    (InVF R P → InVBP R P) ∧ (InVBP R P → PNP.IdealProofSystem.InVP R P) ∧
    (InVPmd R P ↔ PNP.IdealProofSystem.InVP R P) ∧
    (PNP.IdealProofSystem.InVP R P → PNP.IdealProofSystem.InVNP R P) :=
  ⟨inVF_subset_inVBP, inVBP_subset_inVP, inVPmd_iff_inVP R P, inVP_subset_inVNP⟩

/-! ## Section 2: Valiant `p`-Projections, `Det^{≠ k}_n`, `Det^{≠ 0} = Det`, & `Det^{≠ 1} ∈ VBP` -/

/-- Atomic `p`-projection entry: either a constant `c : R` or a single variable `X_i`. -/
inductive PProjAtom (R : Type) (N : Nat) where
  | const (c : R)
  | var (i : Fin N)
  deriving DecidableEq, Repr

/-- Evaluate a `PProjAtom R N` in any commutative `R`-algebra `(S, ι)`. -/
def PProjAtom.eval {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (ι : R →+* S) (x : Fin N → S) : PProjAtom R N → S
  | .const c => ι c
  | .var i => x i

/-- **Valiant `p`-Projection (`P ≤_p Q`):** `P_n(x)` equals `Q_{m(n)}(σ_n(x))` for polynomially
bounded `m(n)` and atomic variable/constant substitution `σ_n`. -/
def IsPProjection (R : Type) [CommRing R] (P Q : PNP.IdealProofSystem.PolyFamily R) : Prop :=
  ∃ (m : Nat → Nat) (σ : (n : Nat) → Fin (Q.numVars (m n)) → PProjAtom R (P.numVars n)),
    PNP.IdealProofSystem.IsPolyBounded m ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (n : Nat) (x : Fin (P.numVars n) → S),
      Q.evalHom ι (m n) (fun j => (σ n j).eval ι x) = P.evalHom ι n x

/-- `VBP`-hardness under Valiant `p`-projections over `R`. -/
def IsVBPHard (R : Type) [CommRing R] (Q : PNP.IdealProofSystem.PolyFamily R) : Prop :=
  ∀ P : PNP.IdealProofSystem.PolyFamily R, InVBP R P → IsPProjection R P Q

/-- `VBP`-completeness under Valiant `p`-projections over `R`. -/
def IsVBPComplete (R : Type) [CommRing R] (Q : PNP.IdealProofSystem.PolyFamily R) : Prop :=
  InVBP R Q ∧ IsVBPHard R Q

/-- `VNP`-hardness under Valiant `p`-projections over `R`. -/
def IsVNPHard (R : Type) [CommRing R] (Q : PNP.IdealProofSystem.PolyFamily R) : Prop :=
  ∀ P : PNP.IdealProofSystem.PolyFamily R, PNP.IdealProofSystem.InVNP R P → IsPProjection R P Q

/-- `VNP`-completeness under Valiant `p`-projections over `R`. -/
def IsVNPComplete (R : Type) [CommRing R] (Q : PNP.IdealProofSystem.PolyFamily R) : Prop :=
  PNP.IdealProofSystem.InVNP R Q ∧ IsVNPHard R Q

/-- Computable test checking whether permutation `σ : Equiv.Perm (Fin n)` contains a cycle of
exact length `k` (returns `false` when `k = 0`). -/
def hasCycleOfLen (k : Nat) {n : Nat} (σ : Equiv.Perm (Fin n)) : Bool :=
  if k == 0 then false
  else (List.finRange n).any fun i =>
    decide ((σ ^ k) i = i) && (List.range k).all fun r => decide (r = 0 ∨ (σ ^ r) i ≠ i)

/-- Exact logical characterization of `hasCycleOfLen k σ = true`. -/
theorem hasCycleOfLen_eq_true_iff (k : Nat) {n : Nat} (σ : Equiv.Perm (Fin n)) :
    hasCycleOfLen k σ = true ↔
      k ≠ 0 ∧ ∃ i : Fin n, (σ ^ k) i = i ∧ ∀ r : Nat, 0 < r → r < k → (σ ^ r) i ≠ i := by
  unfold hasCycleOfLen
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, beq_iff_eq, ↓reduceIte, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, ne_eq, not_false_eq_true]
    constructor
    · rintro ⟨i, hik, hall⟩; exact ⟨i, hik, fun r hr0 hrk => (hall r hrk).resolve_left (by omega)⟩
    · rintro ⟨i, hik, hall⟩
      exact ⟨i, hik, fun r hrk => if hr0 : r = 0 then Or.inl hr0 else Or.inr (hall r (by omega) hrk)⟩

/-- At `k = 1`, `hasCycleOfLen 1 σ = true` iff `σ` has a fixed point (`∃ i, σ i = i`). -/
theorem hasCycleOfLen_one_iff {n : Nat} (σ : Equiv.Perm (Fin n)) :
    hasCycleOfLen 1 σ = true ↔ ∃ i : Fin n, σ i = i := by
  rw [hasCycleOfLen_eq_true_iff]; simp only [ne_eq, one_ne_zero, not_false_eq_true, pow_one, true_and]
  exact ⟨fun ⟨i, hi, _⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, hi, fun _ h0 h1 => by omega⟩⟩

/-- **Cycle-Avoiding Determinant Polynomial Evaluation (`Det^{≠ k}_n`):**
Sum of `sign(σ) * ∏_i M i (σ i)` over all permutations `σ` with no cycle of length `k`. -/
def detAvoidEval {R : Type} [CommRing R] (k n : Nat) (M : Matrix (Fin n) (Fin n) R) : R :=
  ∑ σ : Equiv.Perm (Fin n),
    if hasCycleOfLen k σ then 0 else ((σ.sign : Int) : R) * ∏ i : Fin n, M i (σ i)

/-- Ring-homomorphism naturality of `detAvoidEval`. -/
theorem detAvoidEval_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (k n : Nat)
    (M : Matrix (Fin n) (Fin n) R) :
    φ (detAvoidEval k n M) = detAvoidEval k n (M.map φ) := by
  unfold detAvoidEval; rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs
  · exact map_zero φ
  · rw [map_mul, map_intCast, map_prod]; rfl

/-- **Cycle-Avoiding Determinant Polynomial Family (`detAvoidFamily R k` = `Det^{≠ k}_n`):**
Yoneda-natural polynomial family over `n * n` variables `X_{i, j}` in any commutative ring `R`. -/
def detAvoidFamily (R : Type) [CommRing R] (k : Nat) : PNP.IdealProofSystem.PolyFamily R where
  numVars n := n * n
  evalHom := fun _ n X => detAvoidEval k n (Matrix.of fun i j : Fin n => X (flatMatIdx i j))
  map_evalHom := fun _ φ n X => by
    rw [detAvoidEval_map]; congr 1

/-- **`Det^{≠ 0}_n = Det_n` identically** over every commutative ring `R`. -/
theorem detAvoidFamily_zero_eq_det (R : Type) [CommRing R] :
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (n : Nat) (x : Fin (n * n) → S),
      (detAvoidFamily R 0).evalHom ι n x = (detFamily R).evalHom ι n x := by
  intro S _ ι n x
  dsimp only [detAvoidFamily, detFamily, detAvoidEval]
  have h0 : ∀ σ : Equiv.Perm (Fin n), hasCycleOfLen 0 σ = false := fun _ => rfl
  simp only [h0, Bool.false_eq_true, ↓reduceIte]
  let M : Matrix (Fin n) (Fin n) S := Matrix.of fun i j => x (flatMatIdx i j)
  rw [← Matrix.det_transpose M, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]; rfl
private def zeroDiagLabel (R : Type) [Zero R] (n : Nat) (idx : Fin (n * n)) : ABPLabel R (n * n) :=
  if idx.val / n = idx.val % n then .const 0 else .var idx
private theorem substABP_spec_cl24 {F S : Type} [CommRing F] [CommRing S] {M n : Nat}
    (A : ABP F M) (mat : Fin M → ABPLabel F n) (φ : F →+* S) (x : Fin n → S) :
    (A.WellFormed = true → (substABP A mat).WellFormed = true) ∧
    (substABP A mat).size = A.size ∧
    (substABP A mat).evalRing φ x = A.evalRing φ (fun k => (mat k).eval φ x) := by
  refine ⟨fun h => by
      simp only [ABP.WellFormed, substABP, Bool.and_eq_true, List.all_eq_true, List.mem_map] at h ⊢
      exact ⟨h.1, fun e ⟨e₀, he₀, heq⟩ => heq ▸ h.2 e₀ he₀⟩,
    by simp [ABP.size, substABP], ?_⟩
  have hlbl : ∀ lbl : ABPLabel F M,
      (substABPLabel mat lbl).eval φ x = lbl.eval φ (fun k => (mat k).eval φ x) := fun lbl => by
    cases lbl with
    | const c => rfl
    | var k => rfl
    | scaleVar c k =>
        dsimp only [substABPLabel, ABPLabel.eval]
        cases mat k <;> simp [map_mul, mul_assoc]
  have hv : ∀ t : Nat, evalABPVerts A.src
      (A.edges.map fun e => { u := e.u, v := e.v, label := substABPLabel mat e.label }) φ x t =
      evalABPVerts A.src A.edges φ (fun k => (mat k).eval φ x) t := fun t => by
    induction t with
    | zero => rfl
    | succ t ih =>
        dsimp only [evalABPVerts]; rw [ih]; congr 1; congr 1
        dsimp only [stepABPVal]; congr 1
        rw [List.filter_map]; simp only [Function.comp_def, List.map_map]
        congr 1; exact List.map_congr_left fun e _ => by rw [hlbl]
  exact congrArg (fun l => l.getD A.snk 0) (hv A.numVerts)

/-- **`Det^{≠ 1}_n ∈ VBP` (`detAvoidFamily_one_inVBP`):**
Setting diagonal entries to `0` in `PlanarBipartiteMatchingsCore.mvDetABP` computes `Det^{≠ 1}_n`
in `VBP` over every commutative ring `R`. -/
theorem detAvoidFamily_one_inVBP (R : Type) [CommRing R] :
    InVBP R (detAvoidFamily R 1) := by
  have hdet := detFamily_inVBP R
  dsimp only [InVBP, detFamily, detAvoidFamily] at hdet ⊢
  obtain ⟨hv, A, cs, ks, hwf, hsz, hev⟩ := hdet
  refine ⟨hv, fun n => substABP (A n) (zeroDiagLabel R n), cs, ks,
    fun n => (substABP_spec_cl24 (A n) (zeroDiagLabel R n) (RingHom.id R) (fun _ => 0)).1 (hwf n),
    fun n => by
      dsimp only
      rw [(substABP_spec_cl24 (A n) (zeroDiagLabel R n) (RingHom.id R) (fun _ => 0)).2.1]
      exact hsz n,
    fun {S} _ ι n x => ?_⟩
  dsimp only
  rw [(substABP_spec_cl24 (A n) (zeroDiagLabel R n) ι x).2.2, hev ι n]
  dsimp only [detAvoidEval]
  let M : Matrix (Fin n) (Fin n) S :=
    Matrix.of fun i j => (zeroDiagLabel R n (flatMatIdx i j)).eval ι x
  rw [← Matrix.det_transpose M, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hEntry : ∀ i j : Fin n, M i j = if i = j then 0 else x (flatMatIdx i j) := by
    intro i j; dsimp only [M, Matrix.of_apply, zeroDiagLabel, flatMatIdx]
    have hdiv : (i.val * n + j.val) / n = i.val := by
      have hn : 0 < n := by have := i.isLt; omega
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn,
        Nat.div_eq_of_lt j.isLt, Nat.zero_add]
    have hmod : (i.val * n + j.val) % n = j.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
    rw [hdiv, hmod]
    by_cases hij : i = j
    · subst hij; simp [ABPLabel.eval]
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hne, hij, ABPLabel.eval]
  by_cases hc : hasCycleOfLen 1 σ = true
  · rw [ite_eq_left hc]
    obtain ⟨i₀, hi₀⟩ := (hasCycleOfLen_one_iff σ).mp hc
    rw [Units.smul_def, zsmul_eq_mul]
    have hp0 : (∏ i : Fin n, M.transpose (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by
        change M i₀ (σ i₀) = 0; rw [hEntry, hi₀, ite_eq_left rfl])
    rw [hp0, mul_zero]
  · rw [ite_eq_right hc, Units.smul_def, zsmul_eq_mul]
    have hno : ∀ i : Fin n, i ≠ σ i := fun i h => hc ((hasCycleOfLen_one_iff σ).mpr ⟨i, h.symm⟩)
    congr 1; refine Finset.prod_congr rfl fun i _ => ?_
    change M i (σ i) = x (flatMatIdx i (σ i))
    rw [hEntry, ite_eq_right (hno i)]

/-! ## Section 3: Uniform-Length Simple Layered ABPs (`[CL24-E5]`) & `CL24 Lemma 7` (`Det^{≠ 1}`) -/

/-- **Uniform-Length Simple Layered Atomic-Label ABP (`UniformSimpleABP`, `[CL24-E5]`):**
Strictly layered simple DAG from source `0` (layer `0`) to sink `numVerts - 1` (layer `len ≥ 1`),
with at most one edge `(u, v)` carrying an atomic `PProjAtom R N` label (`.const c | .var i`). -/
structure UniformSimpleABP (R : Type) (N : Nat) where
  numVerts : Nat
  hV : 2 ≤ numVerts
  len : Nat
  hlen : 1 ≤ len
  layer : Fin numVerts → Nat
  hSrc : layer ⟨0, by omega⟩ = 0
  hSnk : layer ⟨numVerts - 1, by omega⟩ = len
  edgeLabel : Fin numVerts → Fin numVerts → Option (PProjAtom R N)
  hLayer : ∀ u v a, edgeLabel u v = some a → layer v = layer u + 1
  hTopo : ∀ u v a, edgeLabel u v = some a → u.val < v.val

/-- Source vertex `0` of a `UniformSimpleABP`. -/
def UniformSimpleABP.srcVert {R : Type} {N : Nat} (B : UniformSimpleABP R N) : Fin B.numVerts :=
  ⟨0, by have := B.hV; omega⟩

/-- Sink vertex `numVerts - 1` of a `UniformSimpleABP`. -/
def UniformSimpleABP.snkVert {R : Type} {N : Nat} (B : UniformSimpleABP R N) : Fin B.numVerts :=
  ⟨B.numVerts - 1, by have := B.hV; omega⟩

/-- Edge weight `u → v` of `B : UniformSimpleABP R N` (`0` if absent). -/
def UniformSimpleABP.edgeWeight {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (B : UniformSimpleABP R N) (ι : R →+* S) (x : Fin N → S) (u v : Fin B.numVerts) : S :=
  match B.edgeLabel u v with
  | some a => a.eval ι x
  | none => 0

/-- Exact `k`-step layer-DP evaluation from source `0` to vertex `v` in `B : UniformSimpleABP R N`. -/
def UniformSimpleABP.evalLayer {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (B : UniformSimpleABP R N) (ι : R →+* S) (x : Fin N → S) : Nat → Fin B.numVerts → S
  | 0, v => if v.val = 0 then 1 else 0
  | k + 1, v => ∑ u : Fin B.numVerts, B.evalLayer ι x k u * B.edgeWeight ι x u v

/-- Evaluation of `B : UniformSimpleABP R N` at its sink at step `B.len`. -/
def UniformSimpleABP.evalRing {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (B : UniformSimpleABP R N) (ι : R →+* S) (x : Fin N → S) : S :=
  B.evalLayer ι x B.len B.snkVert

/-- Product of edge weights along a `k`-step vertex sequence `p : Fin (k + 1) → Fin B.numVerts`. -/
def UniformSimpleABP.pathWeight {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (B : UniformSimpleABP R N) (ι : R →+* S) (x : Fin N → S) {k : Nat}
    (p : Fin (k + 1) → Fin B.numVerts) : S :=
  ∏ t : Fin k, B.edgeWeight ι x (p t.castSucc) (p t.succ)

/-- Exact path-sum characterization of `UniformSimpleABP.evalLayer` for every step `k` and vertex `v`. -/
theorem UniformSimpleABP.evalLayer_eq_sum_paths {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (B : UniformSimpleABP R N) (ι : R →+* S) (x : Fin N → S) (k : Nat) (v : Fin B.numVerts) :
    B.evalLayer ι x k v =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 1) → Fin B.numVerts =>
          p 0 = B.srcVert ∧ p ⟨k, Nat.lt_succ_self k⟩ = v), B.pathWeight ι x p := by
  induction k generalizing v with
  | zero =>
      dsimp only [evalLayer, pathWeight]
      by_cases hv : v.val = 0
      · have hveq : v = B.srcVert := Fin.ext hv
        rw [ite_eq_left hv]
        have huniq : Finset.univ.filter (fun p : Fin 1 → Fin B.numVerts =>
            p 0 = B.srcVert ∧ p ⟨0, Nat.zero_lt_one⟩ = v) = {fun _ => B.srcVert} := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨h0, _⟩; funext i; rw [Fin.eq_zero i]; exact h0
          · rintro rfl; exact ⟨rfl, hveq.symm⟩
        rw [huniq, Finset.sum_singleton]; simp
      · rw [ite_eq_right hv]
        have hemp : Finset.univ.filter (fun p : Fin 1 → Fin B.numVerts =>
            p 0 = B.srcVert ∧ p ⟨0, Nat.zero_lt_one⟩ = v) = ∅ := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨h0, h1⟩; exact hv (congrArg Fin.val (h1.symm.trans h0))
        rw [hemp, Finset.sum_empty]
  | succ k ih =>
      dsimp only [evalLayer]
      simp_rw [ih, Finset.sum_mul]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun (up : Σ _ : Fin B.numVerts, Fin (k + 1) → Fin B.numVerts) _ =>
          Fin.snoc up.2 v) ?_ ?_ ?_ ?_
      · intro up hup
        rw [Finset.mem_sigma] at hup
        have hp := (Finset.mem_filter.mp hup.2).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, by simp [Fin.snoc]⟩
        rw [show (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc from rfl, Fin.snoc_castSucc]
        exact hp.1
      · intro a ha b hb heq
        rw [Finset.mem_sigma] at ha hb
        have hpa := (Finset.mem_filter.mp ha.2).2
        have hpb := (Finset.mem_filter.mp hb.2).2
        have h2 : a.2 = b.2 := funext fun i => by
          have := congrFun heq i.castSucc; simpa [Fin.snoc_castSucc] using this
        have h1 : a.1 = b.1 := hpa.2.symm.trans ((congrFun h2 ⟨k, Nat.lt_succ_self k⟩).trans hpb.2)
        cases a; cases b; dsimp only at h1 h2; subst h1; subst h2; rfl
      · intro p hp
        have hpc := (Finset.mem_filter.mp hp).2
        refine ⟨⟨p ⟨k, by omega⟩, Fin.init p⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, rfl⟩⟩, ?_⟩
        · exact hpc.1
        · funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [Fin.snoc_last]; exact hpc.2.symm
          · rw [Fin.snoc_castSucc]; rfl
      · intro up hup
        rw [Finset.mem_sigma] at hup
        have hpu := (Finset.mem_filter.mp hup.2).2.2
        dsimp only [pathWeight]
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun t _ => ?_
          have h1 : (t.castSucc : Fin (k + 1)).castSucc = t.castSucc.castSucc := rfl
          have h2 : (t.succ : Fin (k + 1)).castSucc = t.castSucc.succ := rfl
          rw [← h1, ← h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
        · have hsn : (Fin.last k).succ = Fin.last (k + 1) := rfl
          rw [hsn, Fin.snoc_last, Fin.snoc_castSucc]
          exact congrArg (fun u => B.edgeWeight ι x u v) hpu.symm

/-- Exact path-sum characterization of `UniformSimpleABP.evalRing`. -/
theorem UniformSimpleABP.evalRing_eq_sum_paths {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (B : UniformSimpleABP R N) (ι : R →+* S) (x : Fin N → S) :
    B.evalRing ι x =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (B.len + 1) → Fin B.numVerts =>
          p 0 = B.srcVert ∧ p ⟨B.len, Nat.lt_succ_self B.len⟩ = B.snkVert), B.pathWeight ι x p :=
  B.evalLayer_eq_sum_paths ι x B.len B.snkVert

/-- Every valid path (`∀ t, (B.edgeLabel (p t.castSucc) (p t.succ)).isSome`) satisfies
`B.layer (p t) = t` and is strictly injective in vertex index. -/
theorem UniformSimpleABP.validPath_layer_and_inj {R : Type} {N : Nat} (B : UniformSimpleABP R N)
    (p : Fin (B.len + 1) → Fin B.numVerts) (hp0 : p 0 = B.srcVert)
    (hsteps : ∀ t : Fin B.len, (B.edgeLabel (p t.castSucc) (p t.succ)).isSome = true) :
    (∀ t : Fin (B.len + 1), B.layer (p t) = t.val) ∧ Function.Injective p := by
  have hlay : ∀ k (hk : k < B.len + 1), B.layer (p ⟨k, hk⟩) = k := by
    intro k; induction k with
    | zero => intro _; rw [show (⟨0, _⟩ : Fin (B.len + 1)) = 0 from rfl, hp0]; exact B.hSrc
    | succ k ih =>
        intro hk
        have htk : k < B.len := by omega
        have hs := hsteps ⟨k, htk⟩
        cases hlbl : B.edgeLabel (p ⟨k, by omega⟩) (p ⟨k + 1, hk⟩) with
        | none =>
            have h1 : (⟨k, htk⟩ : Fin B.len).castSucc = ⟨k, by omega⟩ := rfl
            have h2 : (⟨k, htk⟩ : Fin B.len).succ = ⟨k + 1, hk⟩ := rfl
            rw [h1, h2, hlbl] at hs; cases hs
        | some a =>
            rw [B.hLayer _ _ a hlbl, ih (by omega)]
  exact ⟨fun t => hlay t.val t.isLt, fun t₁ t₂ h => Fin.ext (by
    have h1 : B.layer (p t₁) = t₁.val := hlay t₁.val t₁.isLt
    have h2 : B.layer (p t₂) = t₂.val := hlay t₂.val t₂.isLt
    rw [h] at h1; omega)⟩
private def firstAtomOfABPLabel {R : Type} {N : Nat} : ABPLabel R N → PProjAtom R N
  | .const c => .const c
  | .var i => .var i
  | .scaleVar c _ => .const c
private def secondAtomOfABPLabel {R : Type} [One R] {N : Nat} : ABPLabel R N → PProjAtom R N
  | .scaleVar _ i => .var i
  | _ => .const 1
private theorem first_mul_second_abpLabel {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (ι : R →+* S) (x : Fin N → S) (lbl : ABPLabel R N) :
    (firstAtomOfABPLabel lbl).eval ι x * (secondAtomOfABPLabel lbl).eval ι x = lbl.eval ι x := by
  cases lbl <;> simp [firstAtomOfABPLabel, secondAtomOfABPLabel, PProjAtom.eval, ABPLabel.eval]
private def trivialZeroUniformABP (R : Type) (N minLen : Nat) : UniformSimpleABP R N :=
  { numVerts := max 1 minLen + 1, hV := by omega, len := max 1 minLen, hlen := by omega,
    layer := fun v => v.val, hSrc := rfl, hSnk := Nat.add_sub_cancel _ 1,
    edgeLabel := fun _ _ => none, hLayer := (fun _ _ _ h => by cases h),
    hTopo := (fun _ _ _ h => by cases h) }
private def trivialOneUniformABP (R : Type) [One R] (N minLen : Nat) : UniformSimpleABP R N :=
  { numVerts := max 1 minLen + 1, hV := by omega, len := max 1 minLen, hlen := by omega,
    layer := fun v => v.val, hSrc := rfl, hSnk := Nat.add_sub_cancel _ 1,
    edgeLabel := fun u v => if v.val = u.val + 1 then some (.const 1) else none,
    hLayer := (fun _ _ _ h => by split_ifs at h with hc; exact hc),
    hTopo := (fun _ _ _ h => by split_ifs at h with hc; omega) }
private def layeredEdgeOfABP {R : Type} [One R] {N : Nat} (A : ABP R N) (minLen : Nat)
    (u v : Fin ((2 * (A.snk - A.src) + minLen) * (1 + A.edges.length) + 1)) :
    Option (PProjAtom R N) :=
  let d := A.snk - A.src
  let W := 1 + A.edges.length
  let lx := u.val / W; let sx := u.val % W
  let ly := v.val / W; let sy := v.val % W
  if ly = lx + 1 then
    if sx = 0 ∧ sy = 0 ∧ 2 * d ≤ lx then some (.const 1)
    else if sx = 0 ∧ 1 ≤ sy then
      if hidx : sy - 1 < A.edges.length then
        let e := A.edges[sy - 1]'hidx
        if A.src ≤ e.u ∧ e.u < e.v ∧ e.v ≤ A.snk ∧ lx = 2 * (e.u - A.src) then
          some (firstAtomOfABPLabel e.label)
        else none
      else none
    else if 1 ≤ sx ∧ sy = sx then
      if hidx : sx - 1 < A.edges.length then
        let e := A.edges[sx - 1]'hidx
        if A.src ≤ e.u ∧ e.u < e.v ∧ e.v ≤ A.snk ∧
            2 * (e.u - A.src) < lx ∧ lx + 1 < 2 * (e.v - A.src) then
          if lx = 2 * (e.u - A.src) + 1 then some (secondAtomOfABPLabel e.label)
          else some (.const 1)
        else none
      else none
    else if 1 ≤ sx ∧ sy = 0 then
      if hidx : sx - 1 < A.edges.length then
        let e := A.edges[sx - 1]'hidx
        if A.src ≤ e.u ∧ e.u < e.v ∧ e.v ≤ A.snk ∧ lx + 1 = 2 * (e.v - A.src) then
          if lx = 2 * (e.u - A.src) + 1 then some (secondAtomOfABPLabel e.label)
          else some (.const 1)
        else none
      else none
    else none
  else none
private def abpToUniformSimpleCore {R : Type} [One R] {N : Nat} (A : ABP R N) (minLen : Nat)
    (hlt : A.src < A.snk) : UniformSimpleABP R N where
  numVerts := (2 * (A.snk - A.src) + minLen) * (1 + A.edges.length) + 1
  hV := by
    have hW : 1 ≤ 1 + A.edges.length := Nat.le_add_right 1 _
    have hL : 2 ≤ 2 * (A.snk - A.src) + minLen := by omega
    have : 2 ≤ (2 * (A.snk - A.src) + minLen) * (1 + A.edges.length) := by nlinarith
    omega
  len := 2 * (A.snk - A.src) + minLen
  hlen := by omega
  layer := fun v => v.val / (1 + A.edges.length)
  hSrc := Nat.zero_div _
  hSnk := by
    dsimp only
    have hW : 0 < 1 + A.edges.length := by omega
    rw [Nat.add_sub_cancel, Nat.mul_div_cancel _ hW]
  edgeLabel := layeredEdgeOfABP A minLen
  hLayer := fun u v a h => by
    dsimp only [layeredEdgeOfABP] at h
    by_cases hly : v.val / (1 + A.edges.length) = u.val / (1 + A.edges.length) + 1
    · exact hly
    · rw [ite_eq_right hly] at h; cases h
  hTopo := fun u v a h => by
    dsimp only [layeredEdgeOfABP] at h
    by_cases hly : v.val / (1 + A.edges.length) = u.val / (1 + A.edges.length) + 1
    · have hW : 0 < 1 + A.edges.length := by omega
      have hu : u.val < (1 + A.edges.length) * (u.val / (1 + A.edges.length) + 1) := by
        have hdm := Nat.div_add_mod u.val (1 + A.edges.length)
        have hltm := Nat.mod_lt u.val hW
        have hmul : (1 + A.edges.length) * (u.val / (1 + A.edges.length) + 1) =
            (1 + A.edges.length) * (u.val / (1 + A.edges.length)) + (1 + A.edges.length) := by ring
        omega
      have hv : (1 + A.edges.length) * (v.val / (1 + A.edges.length)) ≤ v.val := by
        have hdm := Nat.div_add_mod v.val (1 + A.edges.length); omega
      rw [hly] at hv; omega
    · rw [ite_eq_right hly] at h; cases h

/-- **Compile Any Well-Formed `ABP R N` into a `UniformSimpleABP R N` (`[CL24-E5]`):**
Produces a strictly layered, simple, atomic-label, uniform-length ABP with `len ≥ max 1 minLen`
and `numVerts ≤ (2 * A.numVerts + minLen + 2) * (A.edges.length + 1) + 1`. -/
def abpToUniformSimple {R : Type} [One R] {N : Nat} (A : ABP R N) (minLen : Nat) :
    UniformSimpleABP R N :=
  if hlt : A.src < A.snk then abpToUniformSimpleCore A minLen hlt
  else if A.snk = A.src then trivialOneUniformABP R N minLen
  else trivialZeroUniformABP R N minLen
private theorem evalABPVerts_len_cl24 {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (edges : List (ABPEdge F n)) (φ : F →+* R) (x : Fin n → R) :
    ∀ k : Nat, (evalABPVerts src edges φ x k).length = k
  | 0 => rfl
  | k + 1 => by simp [evalABPVerts, evalABPVerts_len_cl24 src edges φ x k]
private theorem evalABPVerts_prefix_getD {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (edges : List (ABPEdge F n)) (φ : F →+* R) (x : Fin n → R) :
    ∀ (k v : Nat), v < k →
      (evalABPVerts src edges φ x k).getD v 0 = (evalABPVerts src edges φ x (v + 1)).getD v 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, v, h => by
      by_cases hv : v = k
      · subst hv; rfl
      · have hlt : v < k := by omega
        dsimp only [evalABPVerts]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [evalABPVerts_len_cl24]; exact hlt),
          ← List.getD_eq_getElem?_getD]
        exact evalABPVerts_prefix_getD src edges φ x k v hlt
private theorem evalABPVerts_at_v {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (edges : List (ABPEdge F n)) (φ : F →+* R) (x : Fin n → R)
    (hwf : ∀ e ∈ edges, e.u < e.v) (v k : Nat) (hvk : v < k) :
    (evalABPVerts src edges φ x k).getD v 0 =
      (if v = src then 1 else 0) +
        ((edges.filter fun e => e.v == v).map fun e =>
          (evalABPVerts src edges φ x k).getD e.u 0 * e.label.eval φ x).sum := by
  rw [evalABPVerts_prefix_getD src edges φ x k v hvk]
  dsimp only [evalABPVerts]
  have hlen := evalABPVerts_len_cl24 src edges φ x v
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self, List.getElem?_cons_zero,
    Option.getD_some]
  dsimp only [stepABPVal]
  rw [evalABPVerts_len_cl24]
  congr 1; congr 1; apply List.map_congr_left; intro e he
  have hev : e.v = v := beq_iff_eq.mp (List.mem_filter.mp he).2
  have heu : e.u < v := hev ▸ hwf e (List.mem_filter.mp he).1
  rw [evalABPVerts_prefix_getD src edges φ x v e.u heu,
    evalABPVerts_prefix_getD src edges φ x k e.u (by omega)]
private theorem evalABPVerts_zero_lt_src {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (edges : List (ABPEdge F n)) (φ : F →+* R) (x : Fin n → R)
    (hwf : ∀ e ∈ edges, e.u < e.v) (k : Nat) :
    ∀ v < src, (evalABPVerts src edges φ x k).getD v 0 = 0 := by
  intro v; induction v using Nat.strong_induction_on with
  | h v ih =>
      intro hv
      by_cases hvk : v < k
      · rw [evalABPVerts_at_v src edges φ x hwf v k hvk, ite_eq_right (by omega), zero_add]
        apply List.sum_eq_zero; intro s hs
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
        have hev : e.v = v := beq_iff_eq.mp (List.mem_filter.mp he).2
        have heu : e.u < v := hev ▸ hwf e (List.mem_filter.mp he).1
        rw [ih e.u heu (by omega), zero_mul]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [evalABPVerts_len_cl24]; omega)]; rfl
private theorem list_sum_filter_fin {α M : Type*} [AddCommMonoid M] (l : List α)
    (p : α → Bool) (f : α → M) :
    ((l.filter p).map f).sum = ∑ idx : Fin l.length, if p l[idx] then f l[idx] else 0 := by
  induction l with
  | nil => simp
  | cons a as ih =>
      rw [List.filter_cons]; dsimp only [List.length_cons]; rw [Fin.sum_univ_succ]
      simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
        List.getElem_cons_succ]
      by_cases hpa : p a = true <;> simp [hpa, ih]
private theorem layeredEdgeOfABP_tail_slot0 {R : Type} [One R] {N : Nat} (A : ABP R N) (minLen : Nat)
    (u v : Fin ((2 * (A.snk - A.src) + minLen) * (1 + A.edges.length) + 1))
    (hly : v.val / (1 + A.edges.length) = u.val / (1 + A.edges.length) + 1)
    (hsy : v.val % (1 + A.edges.length) = 0)
    (htail : 2 * (A.snk - A.src) ≤ u.val / (1 + A.edges.length)) :
    layeredEdgeOfABP A minLen u v =
      if u.val % (1 + A.edges.length) = 0 then some (.const 1) else none := by
  dsimp only [layeredEdgeOfABP]
  rw [ite_eq_left hly, hsy]
  by_cases hsx : u.val % (1 + A.edges.length) = 0
  · rw [ite_eq_left hsx, ite_eq_left ⟨hsx, rfl, htail⟩]
  · rw [ite_eq_right hsx, ite_eq_right (fun h => hsx h.1), ite_eq_right (fun h => hsx h.1),
      ite_eq_right (fun h => hsx h.2.symm)]
    have hge1 : 1 ≤ u.val % (1 + A.edges.length) := by omega
    rw [ite_eq_left ⟨hge1, rfl⟩]
    by_cases hidx : u.val % (1 + A.edges.length) - 1 < A.edges.length
    · rw [dite_eq_left hidx]
      have hbad : ¬ (A.src ≤ A.edges[u.val % (1 + A.edges.length) - 1].u ∧
          A.edges[u.val % (1 + A.edges.length) - 1].u < A.edges[u.val % (1 + A.edges.length) - 1].v ∧
          A.edges[u.val % (1 + A.edges.length) - 1].v ≤ A.snk ∧
          u.val / (1 + A.edges.length) + 1 =
            2 * (A.edges[u.val % (1 + A.edges.length) - 1].v - A.src)) := by omega
      rw [ite_eq_right hbad]
    · rw [dite_eq_right hidx]
private theorem layeredEdgeOfABP_slot0_lt_zero {R : Type} [One R] {N : Nat} (A : ABP R N) (minLen : Nat)
    (u v : Fin ((2 * (A.snk - A.src) + minLen) * (1 + A.edges.length) + 1))
    (hly : v.val / (1 + A.edges.length) = u.val / (1 + A.edges.length) + 1)
    (hsx : u.val % (1 + A.edges.length) = 0) (hsy : v.val % (1 + A.edges.length) = 0)
    (hnt : ¬ (2 * (A.snk - A.src) ≤ u.val / (1 + A.edges.length))) :
    layeredEdgeOfABP A minLen u v = none := by
  dsimp only [layeredEdgeOfABP]
  rw [ite_eq_left hly, hsx, hsy, ite_eq_right (fun h => hnt h.2.2)]
  simp
private theorem layeredEdgeOfABP_slot0_edge {R : Type} [One R] {N : Nat} (A : ABP R N) (minLen : Nat)
    (u v : Fin ((2 * (A.snk - A.src) + minLen) * (1 + A.edges.length) + 1))
    (eIdx : Fin A.edges.length)
    (hly : v.val / (1 + A.edges.length) = u.val / (1 + A.edges.length) + 1)
    (hsx : u.val % (1 + A.edges.length) = 1 + eIdx.val) (hsy : v.val % (1 + A.edges.length) = 0) :
    let e := A.edges[eIdx]
    layeredEdgeOfABP A minLen u v =
      if A.src ≤ e.u ∧ e.u < e.v ∧ e.v ≤ A.snk ∧
          u.val / (1 + A.edges.length) + 1 = 2 * (e.v - A.src) then
        if u.val / (1 + A.edges.length) = 2 * (e.u - A.src) + 1 then
          some (secondAtomOfABPLabel e.label)
        else some (.const 1)
      else none := by
  dsimp only [layeredEdgeOfABP]
  rw [ite_eq_left hly, hsx, hsy]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]
  have hidx : 1 + eIdx.val - 1 < A.edges.length := by omega
  rw [dite_eq_left hidx]
  have he : A.edges[1 + eIdx.val - 1]'hidx = A.edges[eIdx] := by
    congr 1; omega
  rw [he]
private theorem layeredEdgeOfABP_slot0_odd_none {R : Type} [One R] {N : Nat} (A : ABP R N) (minLen : Nat)
    (u v : Fin ((2 * (A.snk - A.src) + minLen) * (1 + A.edges.length) + 1))
    (hly : v.val / (1 + A.edges.length) = u.val / (1 + A.edges.length) + 1)
    (hsy : v.val % (1 + A.edges.length) = 0)
    (hnt : ¬ (2 * (A.snk - A.src) ≤ u.val / (1 + A.edges.length)))
    (hodd : (u.val / (1 + A.edges.length) + 1) % 2 ≠ 0) :
    layeredEdgeOfABP A minLen u v = none := by
  by_cases hsx : u.val % (1 + A.edges.length) = 0
  · exact layeredEdgeOfABP_slot0_lt_zero A minLen u v hly hsx hsy hnt
  · have hlt : u.val % (1 + A.edges.length) < 1 + A.edges.length := Nat.mod_lt _ (by omega)
    let eIdx : Fin A.edges.length := ⟨u.val % (1 + A.edges.length) - 1, by omega⟩
    have hmod : u.val % (1 + A.edges.length) = 1 + eIdx.val := by dsimp [eIdx]; omega
    rw [layeredEdgeOfABP_slot0_edge A minLen u v eIdx hly hmod hsy]
    rw [ite_eq_right (by omega)]
private theorem layeredEdgeOfABP_edge_slot {R : Type} [One R] {N : Nat} (A : ABP R N) (minLen : Nat)
    (u v : Fin ((2 * (A.snk - A.src) + minLen) * (1 + A.edges.length) + 1))
    (eIdx : Fin A.edges.length)
    (hly : v.val / (1 + A.edges.length) = u.val / (1 + A.edges.length) + 1)
    (hsy : v.val % (1 + A.edges.length) = 1 + eIdx.val) :
    let e := A.edges[eIdx]
    layeredEdgeOfABP A minLen u v =
      if u.val % (1 + A.edges.length) = 0 then
        if A.src ≤ e.u ∧ e.u < e.v ∧ e.v ≤ A.snk ∧
            u.val / (1 + A.edges.length) = 2 * (e.u - A.src) then
          some (firstAtomOfABPLabel e.label)
        else none
      else if u.val % (1 + A.edges.length) = 1 + eIdx.val then
        if A.src ≤ e.u ∧ e.u < e.v ∧ e.v ≤ A.snk ∧
            2 * (e.u - A.src) < u.val / (1 + A.edges.length) ∧
            u.val / (1 + A.edges.length) + 1 < 2 * (e.v - A.src) then
          if u.val / (1 + A.edges.length) = 2 * (e.u - A.src) + 1 then
            some (secondAtomOfABPLabel e.label)
          else some (.const 1)
        else none
      else none := by
  dsimp only [layeredEdgeOfABP]
  rw [ite_eq_left hly, hsy, ite_eq_right (by omega)]
  have hidx : 1 + eIdx.val - 1 < A.edges.length := by omega
  have he : A.edges[1 + eIdx.val - 1]'hidx = A.edges[eIdx] := by congr 1; omega
  by_cases hsx0 : u.val % (1 + A.edges.length) = 0
  · rw [ite_eq_left hsx0, ite_eq_left ⟨hsx0, by omega⟩, dite_eq_left hidx, he]
  · rw [ite_eq_right hsx0, ite_eq_right (fun h => hsx0 h.1)]
    by_cases hsxe : u.val % (1 + A.edges.length) = 1 + eIdx.val
    · rw [ite_eq_left hsxe, ite_eq_left ⟨by omega, hsxe.symm⟩, hsxe, dite_eq_left hidx, he]
    · rw [ite_eq_right hsxe, ite_eq_right (fun h => hsxe h.2.symm), ite_eq_right (by omega)]
private theorem abpToUniformSimpleCore_edgeWeight {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (A : ABP R N) (minLen : Nat) (hlt : A.src < A.snk) (ι : R →+* S) (x : Fin N → S) (ℓ : Nat)
    (u v : Fin (abpToUniformSimpleCore A minLen hlt).numVerts)
    (eIdx : Fin A.edges.length)
    (hu : u.val / (1 + A.edges.length) = ℓ)
    (hlv : v.val / (1 + A.edges.length) = ℓ + 1)
    (hse : v.val % (1 + A.edges.length) = 1 + eIdx.val) :
    (abpToUniformSimpleCore A minLen hlt).edgeWeight ι x u v =
      if u.val % (1 + A.edges.length) = 0 then
        if A.src ≤ A.edges[eIdx].u ∧ A.edges[eIdx].u < A.edges[eIdx].v ∧
            A.edges[eIdx].v ≤ A.snk ∧ ℓ = 2 * (A.edges[eIdx].u - A.src) then
          (firstAtomOfABPLabel A.edges[eIdx].label).eval ι x else 0
      else if u.val % (1 + A.edges.length) = 1 + eIdx.val then
        if A.src ≤ A.edges[eIdx].u ∧ A.edges[eIdx].u < A.edges[eIdx].v ∧
            A.edges[eIdx].v ≤ A.snk ∧ 2 * (A.edges[eIdx].u - A.src) < ℓ ∧
            ℓ + 1 < 2 * (A.edges[eIdx].v - A.src) then
          if ℓ = 2 * (A.edges[eIdx].u - A.src) + 1 then
            (secondAtomOfABPLabel A.edges[eIdx].label).eval ι x else 1
        else 0
      else 0 := by
  change (match layeredEdgeOfABP A minLen ⟨u.val, u.isLt⟩ ⟨v.val, v.isLt⟩ with
    | some a => a.eval ι x | none => 0) = _
  rw [layeredEdgeOfABP_edge_slot A minLen ⟨u.val, u.isLt⟩ ⟨v.val, v.isLt⟩ eIdx (by rw [hlv, hu]) hse]
  change (match (if u.val % (1 + A.edges.length) = 0 then
        if A.src ≤ A.edges[eIdx].u ∧ A.edges[eIdx].u < A.edges[eIdx].v ∧
            A.edges[eIdx].v ≤ A.snk ∧ u.val / (1 + A.edges.length) = 2 * (A.edges[eIdx].u - A.src) then
          some (firstAtomOfABPLabel A.edges[eIdx].label) else none
      else if u.val % (1 + A.edges.length) = 1 + eIdx.val then
        if A.src ≤ A.edges[eIdx].u ∧ A.edges[eIdx].u < A.edges[eIdx].v ∧
            A.edges[eIdx].v ≤ A.snk ∧ 2 * (A.edges[eIdx].u - A.src) < u.val / (1 + A.edges.length) ∧
            u.val / (1 + A.edges.length) + 1 < 2 * (A.edges[eIdx].v - A.src) then
          if u.val / (1 + A.edges.length) = 2 * (A.edges[eIdx].u - A.src) + 1 then
            some (secondAtomOfABPLabel A.edges[eIdx].label) else some (.const 1)
        else none
      else none) with | some a => a.eval ι x | none => 0) = _
  rw [hu]
  by_cases h0 : u.val % (1 + A.edges.length) = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
    by_cases c1 : A.src ≤ A.edges[eIdx].u ∧ A.edges[eIdx].u < A.edges[eIdx].v ∧
        A.edges[eIdx].v ≤ A.snk ∧ ℓ = 2 * (A.edges[eIdx].u - A.src)
    · rw [ite_eq_left c1, ite_eq_left c1]
    · rw [ite_eq_right c1, ite_eq_right c1]
  · rw [ite_eq_right h0, ite_eq_right h0]
    by_cases h1 : u.val % (1 + A.edges.length) = 1 + eIdx.val
    · rw [ite_eq_left h1, ite_eq_left h1]
      by_cases c2 : A.src ≤ A.edges[eIdx].u ∧ A.edges[eIdx].u < A.edges[eIdx].v ∧
          A.edges[eIdx].v ≤ A.snk ∧ 2 * (A.edges[eIdx].u - A.src) < ℓ ∧
          ℓ + 1 < 2 * (A.edges[eIdx].v - A.src)
      · rw [ite_eq_left c2, ite_eq_left c2]
        by_cases c3 : ℓ = 2 * (A.edges[eIdx].u - A.src) + 1
        · rw [ite_eq_left c3, ite_eq_left c3]
        · rw [ite_eq_right c3, ite_eq_right c3]; simp [PProjAtom.eval]
      · rw [ite_eq_right c2, ite_eq_right c2]
    · rw [ite_eq_right h1, ite_eq_right h1]
private theorem abpToUniformSimpleCore_edge_cont {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (A : ABP R N) (minLen : Nat) (hlt : A.src < A.snk) (ι : R →+* S) (x : Fin N → S)
    (ℓ : Nat) (hℓ : ℓ + 1 ≤ 2 * (A.snk - A.src) + minLen)
    (v : Fin (abpToUniformSimpleCore A minLen hlt).numVerts)
    (hlv : v.val / (1 + A.edges.length) = ℓ + 1)
    (eIdx : Fin A.edges.length) (hse : v.val % (1 + A.edges.length) = 1 + eIdx.val)
    (evalA : Nat → S)
    (hc : A.src ≤ A.edges[eIdx].u ∧ A.edges[eIdx].u < A.edges[eIdx].v ∧
        A.edges[eIdx].v ≤ A.snk ∧ 2 * (A.edges[eIdx].u - A.src) < ℓ + 1 ∧
        ℓ + 1 < 2 * (A.edges[eIdx].v - A.src))
    (hfirst : ℓ + 1 ≠ 2 * (A.edges[eIdx].u - A.src) + 1)
    (ihE : ∀ (u : Fin (abpToUniformSimpleCore A minLen hlt).numVerts),
      u.val / (1 + A.edges.length) = ℓ → u.val % (1 + A.edges.length) = 1 + eIdx.val →
        (abpToUniformSimpleCore A minLen hlt).evalLayer ι x ℓ u =
          if A.src ≤ A.edges[eIdx].u ∧ A.edges[eIdx].u < A.edges[eIdx].v ∧ A.edges[eIdx].v ≤ A.snk ∧
              2 * (A.edges[eIdx].u - A.src) < ℓ ∧ ℓ < 2 * (A.edges[eIdx].v - A.src) then
            if ℓ = 2 * (A.edges[eIdx].u - A.src) + 1 then
              evalA A.edges[eIdx].u * (firstAtomOfABPLabel A.edges[eIdx].label).eval ι x
            else evalA A.edges[eIdx].u * A.edges[eIdx].label.eval ι x else 0) :
    (∑ u ∈ Finset.univ.filter (fun u : Fin (abpToUniformSimpleCore A minLen hlt).numVerts =>
        u.val / (1 + A.edges.length) = ℓ),
      (abpToUniformSimpleCore A minLen hlt).evalLayer ι x ℓ u *
        (abpToUniformSimpleCore A minLen hlt).edgeWeight ι x u v) =
      evalA A.edges[eIdx].u * A.edges[eIdx].label.eval ι x := by
  have hWpos : 0 < 1 + A.edges.length := Nat.add_pos_left Nat.zero_lt_one _
  have he_lt_W : 1 + eIdx.val < 1 + A.edges.length := Nat.add_lt_add_left eIdx.isLt 1
  have hu1_lt : ℓ * (1 + A.edges.length) + (1 + eIdx.val) <
      (abpToUniformSimpleCore A minLen hlt).numVerts := by
    change ℓ * (1 + A.edges.length) + (1 + eIdx.val) <
      (2 * (A.snk - A.src) + minLen) * (1 + A.edges.length) + 1
    have hstep : ℓ * (1 + A.edges.length) + (1 + eIdx.val) < (ℓ + 1) * (1 + A.edges.length) := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left he_lt_W _
    exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt hstep) (Nat.mul_le_mul_right _ hℓ))
  let u1 : Fin (abpToUniformSimpleCore A minLen hlt).numVerts :=
    ⟨ℓ * (1 + A.edges.length) + (1 + eIdx.val), hu1_lt⟩
  have hu1_div : u1.val / (1 + A.edges.length) = ℓ := by
    change (ℓ * (1 + A.edges.length) + (1 + eIdx.val)) / (1 + A.edges.length) = ℓ
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hWpos, Nat.div_eq_of_lt he_lt_W, Nat.zero_add]
  have hu1_mod : u1.val % (1 + A.edges.length) = 1 + eIdx.val := by
    change (ℓ * (1 + A.edges.length) + (1 + eIdx.val)) % (1 + A.edges.length) = 1 + eIdx.val
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he_lt_W]
  rw [Finset.sum_eq_single u1]
  · have hu1_ne0 : u1.val % (1 + A.edges.length) ≠ 0 := by
      rw [hu1_mod]; exact (Nat.add_pos_left Nat.zero_lt_one eIdx.val).ne'
    rw [ihE u1 hu1_div hu1_mod,
      abpToUniformSimpleCore_edgeWeight A minLen hlt ι x ℓ u1 v eIdx hu1_div hlv hse,
      ite_eq_right hu1_ne0, ite_eq_left hu1_mod]
    have hc_lt : 2 * (A.edges[eIdx].u - A.src) < ℓ :=
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc.2.2.2.1) (fun h => hfirst (congrArg Nat.succ h).symm)
    have hc' : A.src ≤ A.edges[eIdx].u ∧ A.edges[eIdx].u < A.edges[eIdx].v ∧
        A.edges[eIdx].v ≤ A.snk ∧ 2 * (A.edges[eIdx].u - A.src) < ℓ ∧
        ℓ < 2 * (A.edges[eIdx].v - A.src) :=
      ⟨hc.1, hc.2.1, hc.2.2.1, hc_lt, Nat.lt_of_succ_lt hc.2.2.2.2⟩
    have hcond : A.src ≤ A.edges[eIdx].u ∧ A.edges[eIdx].u < A.edges[eIdx].v ∧
        A.edges[eIdx].v ≤ A.snk ∧ 2 * (A.edges[eIdx].u - A.src) < ℓ ∧
        ℓ + 1 < 2 * (A.edges[eIdx].v - A.src) :=
      ⟨hc.1, hc.2.1, hc.2.2.1, hc_lt, hc.2.2.2.2⟩
    rw [ite_eq_left hc', ite_eq_left hcond]
    by_cases h2 : ℓ = 2 * (A.edges[eIdx].u - A.src) + 1
    · rw [ite_eq_left h2, ite_eq_left h2, mul_assoc, first_mul_second_abpLabel]
    · rw [ite_eq_right h2, ite_eq_right h2, mul_one]
  · intro u hu hne
    have hud := (Finset.mem_filter.mp hu).2
    have hum : u.val % (1 + A.edges.length) ≠ 1 + eIdx.val := fun h0 => hne (Fin.ext (by
      have hdm := Nat.div_add_mod u.val (1 + A.edges.length)
      change u.val = ℓ * (1 + A.edges.length) + (1 + eIdx.val)
      rw [← hdm, hud, h0, Nat.mul_comm]))
    rw [abpToUniformSimpleCore_edgeWeight A minLen hlt ι x ℓ u v eIdx hud hlv hse]
    by_cases h0 : u.val % (1 + A.edges.length) = 0
    · have hne0 : ¬ (A.src ≤ A.edges[eIdx].u ∧ A.edges[eIdx].u < A.edges[eIdx].v ∧
          A.edges[eIdx].v ≤ A.snk ∧ ℓ = 2 * (A.edges[eIdx].u - A.src)) :=
        fun h => hfirst (congrArg Nat.succ h.2.2.2)
      rw [ite_eq_left h0, ite_eq_right hne0, mul_zero]
    · rw [ite_eq_right h0, ite_eq_right hum, mul_zero]
  · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u1, hu1_div⟩) hnot
private theorem abpToUniformSimpleCore_edge_step {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (A : ABP R N) (minLen : Nat) (hlt : A.src < A.snk) (ι : R →+* S) (x : Fin N → S)
    (ℓ : Nat) (hℓ : ℓ + 1 ≤ 2 * (A.snk - A.src) + minLen)
    (v : Fin (abpToUniformSimpleCore A minLen hlt).numVerts)
    (hlv : v.val / (1 + A.edges.length) = ℓ + 1)
    (eIdx : Fin A.edges.length) (hse : v.val % (1 + A.edges.length) = 1 + eIdx.val)
    (evalA : Nat → S)
    (hZeroLayer : ∀ (k : Nat) (u : Fin (abpToUniformSimpleCore A minLen hlt).numVerts),
      (abpToUniformSimpleCore A minLen hlt).layer u ≠ k →
        (abpToUniformSimpleCore A minLen hlt).evalLayer ι x k u = 0)
    (ihℓ : ∀ (u : Fin (abpToUniformSimpleCore A minLen hlt).numVerts),
      u.val / (1 + A.edges.length) = ℓ →
        (u.val % (1 + A.edges.length) = 0 →
          (abpToUniformSimpleCore A minLen hlt).evalLayer ι x ℓ u =
            if ℓ ≤ 2 * (A.snk - A.src) then (if ℓ % 2 = 0 then evalA (A.src + ℓ / 2) else 0)
            else evalA A.snk) ∧
        (∀ (eI : Fin A.edges.length), u.val % (1 + A.edges.length) = 1 + eI.val →
          (abpToUniformSimpleCore A minLen hlt).evalLayer ι x ℓ u =
            if A.src ≤ A.edges[eI].u ∧ A.edges[eI].u < A.edges[eI].v ∧ A.edges[eI].v ≤ A.snk ∧
                2 * (A.edges[eI].u - A.src) < ℓ ∧ ℓ < 2 * (A.edges[eI].v - A.src) then
              if ℓ = 2 * (A.edges[eI].u - A.src) + 1 then
                evalA A.edges[eI].u * (firstAtomOfABPLabel A.edges[eI].label).eval ι x
              else evalA A.edges[eI].u * A.edges[eI].label.eval ι x else 0)) :
    (abpToUniformSimpleCore A minLen hlt).evalLayer ι x (ℓ + 1) v =
      if A.src ≤ A.edges[eIdx].u ∧ A.edges[eIdx].u < A.edges[eIdx].v ∧ A.edges[eIdx].v ≤ A.snk ∧
          2 * (A.edges[eIdx].u - A.src) < ℓ + 1 ∧ ℓ + 1 < 2 * (A.edges[eIdx].v - A.src) then
        if ℓ + 1 = 2 * (A.edges[eIdx].u - A.src) + 1 then
          evalA A.edges[eIdx].u * (firstAtomOfABPLabel A.edges[eIdx].label).eval ι x
        else evalA A.edges[eIdx].u * A.edges[eIdx].label.eval ι x else 0 := by
  let B := abpToUniformSimpleCore A minLen hlt
  set d := A.snk - A.src; set W := 1 + A.edges.length; set L := 2 * d + minLen
  have hWpos : 0 < W := Nat.add_pos_left Nat.zero_lt_one _
  have hsum_layer : B.evalLayer ι x (ℓ + 1) v =
      ∑ u ∈ Finset.univ.filter (fun u : Fin B.numVerts => u.val / W = ℓ),
        B.evalLayer ι x ℓ u * B.edgeWeight ι x u v := by
    dsimp only [UniformSimpleABP.evalLayer]
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun u : Fin B.numVerts => u.val / W = ℓ) Finset.univ)]
    intro u _ hu
    have hne : B.layer u ≠ ℓ := by
      rw [Finset.mem_filter] at hu; push Not at hu; exact hu (Finset.mem_univ u)
    rw [hZeroLayer ℓ u hne, zero_mul]
  have hEdgeSlot := fun u (hu : u.val / W = ℓ) =>
    abpToUniformSimpleCore_edgeWeight A minLen hlt ι x ℓ u v eIdx hu hlv hse
  change B.evalLayer ι x (ℓ + 1) v = _
  rw [hsum_layer]
  by_cases hc : A.src ≤ A.edges[eIdx].u ∧ A.edges[eIdx].u < A.edges[eIdx].v ∧
      A.edges[eIdx].v ≤ A.snk ∧ 2 * (A.edges[eIdx].u - A.src) < ℓ + 1 ∧
      ℓ + 1 < 2 * (A.edges[eIdx].v - A.src)
  · rw [ite_eq_left hc]
    by_cases hfirst : ℓ + 1 = 2 * (A.edges[eIdx].u - A.src) + 1
    · rw [ite_eq_left hfirst]
      have hℓeq : ℓ = 2 * (A.edges[eIdx].u - A.src) := Nat.succ.inj hfirst
      have hu0_lt : ℓ * W < B.numVerts :=
        Nat.lt_succ_of_le (Nat.mul_le_mul_right W (Nat.le_of_succ_le hℓ))
      let u0 : Fin B.numVerts := ⟨ℓ * W, hu0_lt⟩
      have hu0_div : u0.val / W = ℓ := Nat.mul_div_cancel _ hWpos
      have hu0_mod : u0.val % W = 0 := Nat.mul_mod_left ℓ W
      rw [Finset.sum_eq_single u0]
      · rw [(ihℓ u0 hu0_div).1 hu0_mod, hEdgeSlot u0 hu0_div, ite_eq_left hu0_mod]
        have hcond : A.src ≤ A.edges[eIdx].u ∧ A.edges[eIdx].u < A.edges[eIdx].v ∧
            A.edges[eIdx].v ≤ A.snk ∧ ℓ = 2 * (A.edges[eIdx].u - A.src) :=
          ⟨hc.1, hc.2.1, hc.2.2.1, hℓeq⟩
        have hle2d : ℓ ≤ 2 * d := by
          rw [hℓeq]
          exact Nat.mul_le_mul_left 2
            (Nat.sub_le_sub_right (Nat.le_trans (Nat.le_of_lt hc.2.1) hc.2.2.1) _)
        have hmod2 : ℓ % 2 = 0 := by rw [hℓeq]; exact Nat.mul_mod_right 2 _
        have hsrc_add : A.src + ℓ / 2 = A.edges[eIdx].u := by
          rw [hℓeq, Nat.mul_div_right _ (by decide : 0 < 2), Nat.add_sub_of_le hc.1]
        rw [ite_eq_left hcond, ite_eq_left hle2d, ite_eq_left hmod2, hsrc_add]
      · intro u hu hne
        have hud := (Finset.mem_filter.mp hu).2
        have hum : u.val % W ≠ 0 := fun h0 => hne (Fin.ext (by
          have hdm := Nat.div_add_mod u.val W; change u.val = ℓ * W
          rw [← hdm, hud, h0, Nat.add_zero, Nat.mul_comm]))
        rw [hEdgeSlot u hud, ite_eq_right hum]
        by_cases hme : u.val % W = 1 + eIdx.val
        · have hne_rng : ¬ (A.src ≤ A.edges[eIdx].u ∧ A.edges[eIdx].u < A.edges[eIdx].v ∧
              A.edges[eIdx].v ≤ A.snk ∧ 2 * (A.edges[eIdx].u - A.src) < ℓ ∧
              ℓ + 1 < 2 * (A.edges[eIdx].v - A.src)) :=
            fun h => Nat.lt_irrefl ℓ (hℓeq ▸ h.2.2.2.1)
          rw [ite_eq_left hme, ite_eq_right hne_rng, mul_zero]
        · rw [ite_eq_right hme, mul_zero]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u0, hu0_div⟩) hnot
    · rw [ite_eq_right hfirst]
      exact abpToUniformSimpleCore_edge_cont A minLen hlt ι x ℓ hℓ v hlv eIdx hse evalA hc hfirst
        (fun u hd hm => (ihℓ u hd).2 eIdx hm)
  · rw [ite_eq_right hc]
    apply Finset.sum_eq_zero; intro u hu
    have hud := (Finset.mem_filter.mp hu).2
    rw [hEdgeSlot u hud]
    by_cases h0 : u.val % W = 0
    · have hne0 : ¬ (A.src ≤ A.edges[eIdx].u ∧ A.edges[eIdx].u < A.edges[eIdx].v ∧
          A.edges[eIdx].v ≤ A.snk ∧ ℓ = 2 * (A.edges[eIdx].u - A.src)) := fun h => by
        have hlt_sub : A.edges[eIdx].u - A.src < A.edges[eIdx].v - A.src :=
          Nat.sub_lt_sub_right h.1 h.2.1
        have hlt2 : ℓ + 1 < 2 * (A.edges[eIdx].v - A.src) := by
          rw [h.2.2.2]
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
            (Nat.le_trans (Nat.le_of_eq (Nat.mul_succ 2 _).symm) (Nat.mul_le_mul_left 2 hlt_sub))
        exact hc ⟨h.1, h.2.1, h.2.2.1, by rw [h.2.2.2]; exact Nat.lt_succ_self _, hlt2⟩
      rw [ite_eq_left h0, ite_eq_right hne0, mul_zero]
    · rw [ite_eq_right h0]
      by_cases hme : u.val % W = 1 + eIdx.val
      · have hne1 : ¬ (A.src ≤ A.edges[eIdx].u ∧ A.edges[eIdx].u < A.edges[eIdx].v ∧
            A.edges[eIdx].v ≤ A.snk ∧ 2 * (A.edges[eIdx].u - A.src) < ℓ ∧
            ℓ + 1 < 2 * (A.edges[eIdx].v - A.src)) := fun h =>
          hc ⟨h.1, h.2.1, h.2.2.1, Nat.lt_succ_of_lt h.2.2.2.1, h.2.2.2.2⟩
        rw [ite_eq_left hme, ite_eq_right hne1, mul_zero]
      · rw [ite_eq_right hme, mul_zero]

/-- **Exact Specification of `abpToUniformSimple` (`[CL24-E5]`):**
Preserves exact ring evaluation for every well-formed `ABP`, ensures uniform path length `≥ max 1 minLen`,
and bounds vertices by `(2 * A.numVerts + minLen + 2) * (A.edges.length + 1) + 1`. -/
theorem abpToUniformSimple_spec {R : Type} [CommRing R] {N : Nat} (A : ABP R N) (minLen : Nat)
    (hwf : A.WellFormed = true) :
    let B := abpToUniformSimple A minLen
    minLen ≤ B.len ∧ B.numVerts ≤ (2 * A.numVerts + minLen + 2) * (A.edges.length + 1) + 1 ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin N → S), B.evalRing ι x = A.evalRing ι x := by
  have hwfP : A.src < A.numVerts ∧ A.snk < A.numVerts ∧
      ∀ e ∈ A.edges, e.u < e.v ∧ e.v < A.numVerts := by
    simp only [ABP.WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hwf
    exact ⟨hwf.1.1, hwf.1.2, hwf.2⟩
  have hwfE : ∀ e ∈ A.edges, e.u < e.v := fun e he => (hwfP.2.2 e he).1
  dsimp only [abpToUniformSimple]
  split_ifs with hlt heq
  · set d := A.snk - A.src
    set W := 1 + A.edges.length
    set L := 2 * d + minLen
    have hWpos : 0 < W := by omega
    refine ⟨by dsimp [abpToUniformSimpleCore]; omega, ?_, fun {S} _ ι x => ?_⟩
    · dsimp only [abpToUniformSimpleCore]
      have hsnk : A.snk < A.numVerts := hwfP.2.1
      have h1 : L ≤ 2 * A.numVerts + minLen + 2 := by omega
      have h2 : W = A.edges.length + 1 := by omega
      change L * W + 1 ≤ _
      rw [h2]; have := Nat.mul_le_mul_right (A.edges.length + 1) h1; omega
    · let B : UniformSimpleABP R N := abpToUniformSimpleCore A minLen hlt
      let evalA (v : Nat) : S := (evalABPVerts A.src A.edges ι x A.numVerts).getD v 0
      have hZeroLayer : ∀ (k : Nat) (v : Fin B.numVerts), B.layer v ≠ k → B.evalLayer ι x k v = 0 := by
        intro k; induction k with
        | zero =>
            intro v hv; dsimp only [UniformSimpleABP.evalLayer]
            have hne : v.val ≠ 0 := fun h0 => hv (by rw [show v = B.srcVert from Fin.ext h0]; exact B.hSrc)
            exact ite_eq_right hne
        | succ k ih =>
            intro v hv; dsimp only [UniformSimpleABP.evalLayer]
            apply Finset.sum_eq_zero; intro u _
            by_cases hu : B.layer u = k
            · have hnone : B.edgeLabel u v = none := by
                cases h : B.edgeLabel u v with
                | none => rfl
                | some a => exact absurd (by rw [B.hLayer u v a h, hu]) hv
              simp [UniformSimpleABP.edgeWeight, hnone]
            · rw [ih u hu, zero_mul]
      have hInv : ∀ (ℓ : Nat) (hℓ : ℓ ≤ L),
          (∀ (v : Fin B.numVerts), v.val / W = ℓ →
            (v.val % W = 0 →
              B.evalLayer ι x ℓ v =
                if ℓ ≤ 2 * d then (if ℓ % 2 = 0 then evalA (A.src + ℓ / 2) else 0)
                else evalA A.snk) ∧
            (∀ (eIdx : Fin A.edges.length), v.val % W = 1 + eIdx.val →
              let e := A.edges[eIdx]
              B.evalLayer ι x ℓ v =
                if A.src ≤ e.u ∧ e.u < e.v ∧ e.v ≤ A.snk ∧
                    2 * (e.u - A.src) < ℓ ∧ ℓ < 2 * (e.v - A.src) then
                  if ℓ = 2 * (e.u - A.src) + 1 then evalA e.u * (firstAtomOfABPLabel e.label).eval ι x
                  else evalA e.u * e.label.eval ι x
                else 0)) := by
        intro ℓ; induction ℓ with
        | zero =>
            intro _ v hlv
            refine ⟨fun hs0 => ?_, fun eIdx hse => ?_⟩
            · have hv0 : v.val = 0 := by
                have hdm := Nat.div_add_mod v.val W; rw [hlv, hs0] at hdm; omega
              dsimp only [UniformSimpleABP.evalLayer]; rw [ite_eq_left hv0]
              simp only [Nat.zero_le, ↓reduceIte, Nat.zero_mod, Nat.zero_div, Nat.add_zero]
              dsimp only [evalA]
              rw [evalABPVerts_at_v A.src A.edges ι x hwfE A.src A.numVerts hwfP.1, ite_eq_left rfl]
              have h0 : ((A.edges.filter fun e => e.v == A.src).map fun e =>
                  (evalABPVerts A.src A.edges ι x A.numVerts).getD e.u 0 * e.label.eval ι x).sum = 0 := by
                apply List.sum_eq_zero; intro s hs; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
                have hev : e.v = A.src := beq_iff_eq.mp (List.mem_filter.mp he).2
                have heu : e.u < A.src := hev ▸ hwfE e (List.mem_filter.mp he).1
                rw [evalABPVerts_zero_lt_src A.src A.edges ι x hwfE A.numVerts e.u heu, zero_mul]
              rw [h0, add_zero]
            · have hne : v.val ≠ 0 := by
                have hdm := Nat.div_add_mod v.val W; rw [hlv, hse] at hdm; omega
              dsimp only [UniformSimpleABP.evalLayer]; rw [ite_eq_right hne]
              simp
        | succ ℓ ih =>
            intro hℓ v hlv
            have ihℓ := ih (by omega)
            have hsum_layer : B.evalLayer ι x (ℓ + 1) v =
                ∑ u ∈ Finset.univ.filter (fun u : Fin B.numVerts => u.val / W = ℓ),
                  B.evalLayer ι x ℓ u * B.edgeWeight ι x u v := by
              dsimp only [UniformSimpleABP.evalLayer]
              rw [← Finset.sum_subset
                (Finset.filter_subset (fun u : Fin B.numVerts => u.val / W = ℓ) Finset.univ)]
              intro u _ hu
              have hne : B.layer u ≠ ℓ := by
                rw [Finset.mem_filter] at hu; push Not at hu
                exact hu (Finset.mem_univ u)
              rw [hZeroLayer ℓ u hne, zero_mul]
            have hEdgeEq : ∀ u : Fin B.numVerts, B.edgeWeight ι x u v =
                match layeredEdgeOfABP A minLen u v with
                | some a => a.eval ι x | none => 0 := fun u => rfl
            refine ⟨fun hs0 => ?_, fun eIdx hse => ?_⟩
            · -- Slot `0` at layer `ℓ + 1`:
              by_cases htail : 2 * d ≤ ℓ
              · have hu0_lt : ℓ * W < B.numVerts := by
                  change ℓ * W < L * W + 1
                  exact Nat.lt_succ_of_le (Nat.mul_le_mul_right W (by omega))
                let u0 : Fin B.numVerts := ⟨ℓ * W, hu0_lt⟩
                have hu0_div : u0.val / W = ℓ := by dsimp [u0]; exact Nat.mul_div_cancel _ hWpos
                have hu0_mod : u0.val % W = 0 := by dsimp [u0]; exact Nat.mul_mod_left ℓ W
                rw [hsum_layer, Finset.sum_eq_single u0]
                · rw [(ihℓ u0 hu0_div).1 hu0_mod, hEdgeEq u0,
                    layeredEdgeOfABP_tail_slot0 A minLen u0 v (by rw [hlv, hu0_div]) hs0 (by rw [hu0_div]; exact htail),
                    ite_eq_left hu0_mod]
                  simp only [PProjAtom.eval, map_one, mul_one]
                  by_cases h2d : ℓ = 2 * d
                  · subst h2d; simp [show A.src + d = A.snk by omega,
                      show ¬ (2 * d + 1 ≤ 2 * d) by omega]
                  · simp [show ¬ (ℓ ≤ 2 * d) by omega, show ¬ (ℓ + 1 ≤ 2 * d) by omega]
                · intro u hu hne
                  have hud : u.val / W = ℓ := (Finset.mem_filter.mp hu).2
                  have hum : u.val % W ≠ 0 := fun h0 => hne (Fin.ext (by
                    have hdm := Nat.div_add_mod u.val W; rw [hud, h0] at hdm; dsimp [u0]; nlinarith))
                  rw [hEdgeEq u,
                    layeredEdgeOfABP_tail_slot0 A minLen u v (by rw [hlv, hud]) hs0 (by rw [hud]; exact htail),
                    ite_eq_right hum, mul_zero]
                · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u0, hu0_div⟩) hnot
              · by_cases hodd : (ℓ + 1) % 2 = 0
                · have hle2d : ℓ + 1 ≤ 2 * d := by omega
                  rw [ite_eq_left hle2d, ite_eq_left hodd, hsum_layer]
                  have hbij : (∑ u ∈ Finset.univ.filter (fun u : Fin B.numVerts => u.val / W = ℓ),
                      B.evalLayer ι x ℓ u * B.edgeWeight ι x u v) =
                      ∑ eIdx : Fin A.edges.length,
                        if A.edges[eIdx].v == A.src + (ℓ + 1) / 2 then
                          evalA A.edges[eIdx].u * A.edges[eIdx].label.eval ι x else 0 := by
                    have hdrop0 : (∑ u ∈ Finset.univ.filter (fun u : Fin B.numVerts => u.val / W = ℓ),
                        B.evalLayer ι x ℓ u * B.edgeWeight ι x u v) =
                        ∑ u ∈ Finset.univ.filter (fun u : Fin B.numVerts => u.val / W = ℓ ∧ 1 ≤ u.val % W),
                          B.evalLayer ι x ℓ u * B.edgeWeight ι x u v := by
                      symm; apply Finset.sum_subset
                      · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩
                      · intro u hu hnot
                        have hud := (Finset.mem_filter.mp hu).2
                        have hum : u.val % W = 0 := by
                          rw [Finset.mem_filter] at hnot; push Not at hnot
                          have := hnot (Finset.mem_univ _) hud; omega
                        rw [hEdgeEq u,
                          layeredEdgeOfABP_slot0_lt_zero A minLen u v (by rw [hlv, hud]) hum hs0
                            (by rw [hud]; exact htail),
                          mul_zero]
                    rw [hdrop0]
                    refine Finset.sum_bij (fun u hu =>
                        (⟨u.val % W - 1, by
                          have hm := Nat.mod_lt u.val hWpos
                          have h1 := (Finset.mem_filter.mp hu).2.2; omega⟩ : Fin A.edges.length))
                      (fun _ _ => Finset.mem_univ _)
                      (fun a ha b hb heq => Fin.ext (by
                        have ha' := (Finset.mem_filter.mp ha).2
                        have hb' := (Finset.mem_filter.mp hb).2
                        have hmod : a.val % W = b.val % W := by
                          have := congrArg Fin.val heq; dsimp at this; omega
                        have hda := Nat.div_add_mod a.val W; have hdb := Nat.div_add_mod b.val W
                        rw [ha'.1] at hda; rw [hb'.1, ← hmod] at hdb; omega))
                      (fun eIdx _ => by
                        have hltU : ℓ * W + (1 + eIdx.val) < B.numVerts := by
                          change ℓ * W + (1 + eIdx.val) < L * W + 1
                          have h1 : ℓ + 1 ≤ L := by omega
                          have h2 : (ℓ + 1) * W ≤ L * W := Nat.mul_le_mul_right W h1
                          rw [Nat.add_mul, Nat.one_mul] at h2; omega
                        refine ⟨⟨ℓ * W + (1 + eIdx.val), hltU⟩,
                          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
                        · dsimp only
                          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hWpos,
                            Nat.div_eq_of_lt (by omega : 1 + eIdx.val < W), Nat.zero_add]
                        · dsimp only
                          rw [Nat.add_comm, Nat.add_mul_mod_self_right,
                            Nat.mod_eq_of_lt (by omega : 1 + eIdx.val < W)]; omega
                        · apply Fin.ext; dsimp only
                          rw [Nat.add_comm, Nat.add_mul_mod_self_right,
                            Nat.mod_eq_of_lt (by omega : 1 + eIdx.val < W)]; omega)
                      (fun u hu => by
                        have hu' := (Finset.mem_filter.mp hu).2
                        let eIdx : Fin A.edges.length := ⟨u.val % W - 1, by
                          have := Nat.mod_lt u.val hWpos; omega⟩
                        have hmod : u.val % W = 1 + eIdx.val := by dsimp [eIdx]; omega
                        have heu_val := (ihℓ u hu'.1).2 eIdx hmod
                        have hdiv_u : u.val / (1 + A.edges.length) = ℓ := hu'.1
                        rw [heu_val, hEdgeEq u,
                          layeredEdgeOfABP_slot0_edge A minLen u v eIdx (by rw [hlv, hu'.1]) hmod hs0]
                        simp only [hdiv_u]
                        set e := A.edges[eIdx]
                        by_cases hev : e.v = A.src + (ℓ + 1) / 2
                        · have hbeq : (e.v == A.src + (ℓ + 1) / 2) = true := beq_iff_eq.mpr hev
                          rw [ite_eq_left hbeq]
                          have hltv : e.u < e.v := hwfE e (List.getElem_mem eIdx.isLt)
                          by_cases hge : A.src ≤ e.u
                          · have hc1 : A.src ≤ e.u ∧ e.u < e.v ∧ e.v ≤ A.snk ∧
                                2 * (e.u - A.src) < ℓ ∧ ℓ < 2 * (e.v - A.src) := by omega
                            have hc2 : A.src ≤ e.u ∧ e.u < e.v ∧ e.v ≤ A.snk ∧
                                ℓ + 1 = 2 * (e.v - A.src) := by omega
                            rw [ite_eq_left hc1, ite_eq_left hc2]
                            by_cases h1 : ℓ = 2 * (e.u - A.src) + 1
                            · simp only [h1, ite_true]; rw [mul_assoc, first_mul_second_abpLabel]
                            · simp only [h1, ite_false, PProjAtom.eval, map_one, mul_one]
                          · have h0 : evalA e.u = 0 :=
                              evalABPVerts_zero_lt_src A.src A.edges ι x hwfE A.numVerts e.u (by omega)
                            have hc1 : ¬ (A.src ≤ e.u ∧ e.u < e.v ∧ e.v ≤ A.snk ∧
                                2 * (e.u - A.src) < ℓ ∧ ℓ < 2 * (e.v - A.src)) := by omega
                            rw [ite_eq_right hc1, h0, zero_mul, zero_mul]
                        · have hbeq : ¬ ((e.v == A.src + (ℓ + 1) / 2) = true) := by simp [hev]
                          change _ = if (e.v == A.src + (ℓ + 1) / 2) = true then
                            evalA e.u * e.label.eval ι x else 0
                          rw [ite_eq_right hbeq]
                          have hc2 : ¬ (A.src ≤ e.u ∧ e.u < e.v ∧ e.v ≤ A.snk ∧
                              ℓ + 1 = 2 * (e.v - A.src)) := by omega
                          rw [ite_eq_right hc2]; simp)
                  rw [hbij, ← list_sum_filter_fin A.edges (fun e => e.v == A.src + (ℓ + 1) / 2)
                    (fun e => evalA e.u * e.label.eval ι x)]
                  dsimp only [evalA]
                  have hsnk := hwfP.2.1
                  rw [evalABPVerts_at_v A.src A.edges ι x hwfE (A.src + (ℓ + 1) / 2) A.numVerts (by omega),
                    ite_eq_right (by omega), zero_add]
                · rw [ite_eq_left (by omega : ℓ + 1 ≤ 2 * d), ite_eq_right hodd, hsum_layer]
                  apply Finset.sum_eq_zero; intro u hu
                  have hud := (Finset.mem_filter.mp hu).2
                  rw [hEdgeEq u,
                    layeredEdgeOfABP_slot0_odd_none A minLen u v (by rw [hlv, hud]) hs0
                      (by rw [hud]; exact htail) (by rw [hud]; exact hodd),
                    mul_zero]
            · -- Slot `1 + eIdx` at layer `ℓ + 1`:
              exact abpToUniformSimpleCore_edge_step A minLen hlt ι x ℓ hℓ v hlv eIdx hse evalA hZeroLayer ihℓ
      change B.evalRing ι x = evalA A.snk
      dsimp only [UniformSimpleABP.evalRing]
      have hsnk_val : B.snkVert.val = L * W := by
        change L * W + 1 - 1 = L * W; exact Nat.add_sub_cancel _ 1
      have hsnk_div : B.snkVert.val / W = L := by rw [hsnk_val, Nat.mul_div_cancel _ hWpos]
      have hsnk_mod : B.snkVert.val % W = 0 := by rw [hsnk_val, Nat.mul_mod_left]
      have hres := (hInv L le_rfl B.snkVert hsnk_div).1 hsnk_mod
      have hlenB : B.len = L := rfl
      rw [hlenB, hres]
      by_cases hm0 : minLen = 0
      · simp [L, hm0, show A.src + d = A.snk by omega]
      · simp [L, show ¬ (2 * d + minLen ≤ 2 * d) by omega]
  · -- Case `A.snk = A.src`:
    refine ⟨le_max_right 1 minLen, ?_, fun {S} _ ι x => ?_⟩
    · have hmax : max 1 minLen ≤ 2 * A.numVerts + minLen + 2 := by omega
      have hpos : 1 ≤ A.edges.length + 1 := by omega
      dsimp [trivialOneUniformABP]; nlinarith
    · let T := trivialOneUniformABP R N minLen
      have h1 : ∀ (k : Nat) (hk : k ≤ max 1 minLen) (v : Fin T.numVerts),
          T.evalLayer ι x k v = if v.val = k then 1 else 0 := by
        intro k; induction k with
        | zero => intro _ v; rfl
        | succ k ih =>
            intro hk v; dsimp only [UniformSimpleABP.evalLayer]
            have hkT : k < T.numVerts := by dsimp [T, trivialOneUniformABP]; omega
            rw [Finset.sum_eq_single ⟨k, hkT⟩]
            · rw [ih (by omega), ite_eq_left rfl, one_mul]
              dsimp only [UniformSimpleABP.edgeWeight, T, trivialOneUniformABP]
              split_ifs with h <;> simp [PProjAtom.eval]
            · intro u _ hne; rw [ih (by omega), ite_eq_right (fun h => hne (Fin.ext h)), zero_mul]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
      change T.evalLayer ι x T.len T.snkVert = A.evalRing ι x
      rw [h1 T.len le_rfl T.snkVert, ite_eq_left (by dsimp [T, UniformSimpleABP.snkVert, trivialOneUniformABP])]
      dsimp only [ABP.evalRing]; rw [heq]
      rw [evalABPVerts_at_v A.src A.edges ι x hwfE A.src A.numVerts hwfP.1, ite_eq_left rfl]
      have h0 : ((A.edges.filter fun e => e.v == A.src).map fun e =>
          (evalABPVerts A.src A.edges ι x A.numVerts).getD e.u 0 * e.label.eval ι x).sum = 0 := by
        apply List.sum_eq_zero; intro s hs; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
        have hev : e.v = A.src := beq_iff_eq.mp (List.mem_filter.mp he).2
        have heu : e.u < A.src := hev ▸ hwfE e (List.mem_filter.mp he).1
        rw [evalABPVerts_zero_lt_src A.src A.edges ι x hwfE A.numVerts e.u heu, zero_mul]
      rw [h0, add_zero]
  · -- Case `A.snk < A.src`:
    refine ⟨le_max_right 1 minLen, ?_, fun {S} _ ι x => ?_⟩
    · have hmax : max 1 minLen ≤ 2 * A.numVerts + minLen + 2 := by omega
      have hpos : 1 ≤ A.edges.length + 1 := by omega
      dsimp [trivialZeroUniformABP]; nlinarith
    · let T := trivialZeroUniformABP R N minLen
      have h0 : ∀ (k : Nat) (v : Fin T.numVerts), 1 ≤ k → T.evalLayer ι x k v = 0 := by
        intro k v hk; cases k with
        | zero => omega
        | succ k =>
            dsimp only [UniformSimpleABP.evalLayer, UniformSimpleABP.edgeWeight, T, trivialZeroUniformABP]
            simp
      change T.evalLayer ι x T.len T.snkVert = A.evalRing ι x
      rw [h0 T.len T.snkVert T.hlen]
      exact (evalABPVerts_zero_lt_src A.src A.edges ι x hwfE A.numVerts A.snk (by omega)).symm

/-- **Loop-Free 3-Vertex Gadget Matrix for `CL24 Lemma 7` (`lem7Matrix`):**
Vertices `0..V-1` (original `B`), `V..2V-1` (`u_2`), `2V..3V-1` (`u_3`), and `3V` (`α`). -/
def lem7Matrix {R : Type} [Zero R] [One R] {N : Nat} (B : UniformSimpleABP R N)
    (i j : Fin (3 * B.numVerts + 1)) : PProjAtom R N :=
  let V := B.numVerts
  if hi : i.val < V then
    if hj : j.val < V then
      match B.edgeLabel ⟨i.val, hi⟩ ⟨j.val, hj⟩ with
      | some a => a
      | none => .const 0
    else if j.val = V + i.val then .const 1
    else if i.val = V - 1 ∧ j.val = 3 * V then .const 1
    else .const 0
  else if i.val < 2 * V then
    if j.val = V + i.val then .const 1 else .const 0
  else if i.val < 3 * V then
    if j.val = i.val - V ∨ j.val = i.val - 2 * V then .const 1 else .const 0
  else
    if j.val = 0 then .const 1 else .const 0
private def lem7CyclePerm {V L : Nat} (p : Fin (L + 1) → Fin V) : Equiv.Perm (Fin (3 * V + 1)) :=
  (List.finRange (L + 1)).foldl
    (fun acc t => Equiv.swap ⟨3 * V, by omega⟩ ⟨(p t).val, by have := (p t).isLt; omega⟩ * acc) 1
private theorem lem7CyclePerm_sign {V L : Nat} (p : Fin (L + 1) → Fin V) :
    Equiv.Perm.sign (lem7CyclePerm p) = (-1 : Units ℤ) ^ (L + 1) := by
  have hfold : ∀ (ts : List (Fin (L + 1))) (acc : Equiv.Perm (Fin (3 * V + 1))),
      Equiv.Perm.sign (ts.foldl (fun a t =>
        Equiv.swap ⟨3 * V, by omega⟩ ⟨(p t).val, by have := (p t).isLt; omega⟩ * a) acc) =
      (-1 : Units ℤ) ^ ts.length * Equiv.Perm.sign acc := by
    intro ts; induction ts with
    | nil => intro acc; simp
    | cons t ts ih =>
        intro acc; simp only [List.foldl_cons, List.length_cons, ih, map_mul]
        have hne : (⟨3 * V, by omega⟩ : Fin (3 * V + 1)) ≠ ⟨(p t).val, by have := (p t).isLt; omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; have := (p t).isLt; omega
        rw [Equiv.Perm.sign_swap hne, pow_succ, mul_assoc]
  simpa [lem7CyclePerm] using hfold (List.finRange (L + 1)) 1
private def lem7FullPerm {V L : Nat} (p : Fin (L + 1) → Fin V) : Equiv.Perm (Fin (3 * V + 1)) :=
  let u2 (u : Fin V) : Fin (3 * V + 1) := ⟨V + u.val, by omega⟩
  let u3 (u : Fin V) : Fin (3 * V + 1) := ⟨2 * V + u.val, by omega⟩
  let emb (u : Fin V) : Fin (3 * V + 1) := ⟨u.val, by omega⟩
  let onSwaps : Equiv.Perm (Fin (3 * V + 1)) :=
    (List.finRange (L + 1)).foldl (fun acc t => Equiv.swap (u2 (p t)) (u3 (p t)) * acc) 1
  let offCycles : Equiv.Perm (Fin (3 * V + 1)) :=
    ((List.finRange V).filter fun u => (List.finRange (L + 1)).all fun t => decide (p t ≠ u)).foldl
      (fun acc u => (Equiv.swap (emb u) (u3 u) * Equiv.swap (emb u) (u2 u)) * acc) 1
  lem7CyclePerm p * onSwaps * offCycles
private theorem lem7FullPerm_sign {V L : Nat} (p : Fin (L + 1) → Fin V) :
    Equiv.Perm.sign (lem7FullPerm p) = 1 := by
  let u2 (u : Fin V) : Fin (3 * V + 1) := ⟨V + u.val, by omega⟩
  let u3 (u : Fin V) : Fin (3 * V + 1) := ⟨2 * V + u.val, by omega⟩
  let emb (u : Fin V) : Fin (3 * V + 1) := ⟨u.val, by omega⟩
  have h1 : ∀ (ts : List (Fin (L + 1))) (acc : Equiv.Perm (Fin (3 * V + 1))),
      Equiv.Perm.sign (ts.foldl (fun a t => Equiv.swap (u2 (p t)) (u3 (p t)) * a) acc) =
      (-1 : Units ℤ) ^ ts.length * Equiv.Perm.sign acc := by
    intro ts; induction ts with
    | nil => intro _; simp
    | cons t ts ih =>
        intro acc; simp only [List.foldl_cons, List.length_cons, ih, map_mul]
        have hne : u2 (p t) ≠ u3 (p t) := by
          intro h; have := congrArg Fin.val h; dsimp [u2, u3] at this; have := (p t).isLt; omega
        rw [Equiv.Perm.sign_swap hne, pow_succ, mul_assoc]
  have h2 : ∀ (us : List (Fin V)) (acc : Equiv.Perm (Fin (3 * V + 1))),
      Equiv.Perm.sign (us.foldl (fun a u => (Equiv.swap (emb u) (u3 u) * Equiv.swap (emb u) (u2 u)) * a) acc) =
      Equiv.Perm.sign acc := by
    intro us; induction us with
    | nil => intro _; simp
    | cons u us ih =>
        intro acc; simp only [List.foldl_cons, ih, map_mul]
        have hne1 : emb u ≠ u3 u := by
          intro h; have := congrArg Fin.val h; dsimp [emb, u3] at this; have := u.isLt; omega
        have hne2 : emb u ≠ u2 u := by
          intro h; have := congrArg Fin.val h; dsimp [emb, u2] at this; have := u.isLt; omega
        rw [Equiv.Perm.sign_swap hne1, Equiv.Perm.sign_swap hne2]; simp
  dsimp only [lem7FullPerm]
  rw [map_mul, map_mul, lem7CyclePerm_sign, h1, h2, map_one, mul_one, mul_one,
    List.length_finRange, ← mul_pow]; simp
private theorem lem7FullPerm_apply {V L : Nat} (p : Fin (L + 1) → Fin V) (hinj : Function.Injective p) :
    let α : Fin (3 * V + 1) := ⟨3 * V, by omega⟩
    let emb (u : Fin V) : Fin (3 * V + 1) := ⟨u.val, by omega⟩
    let u2 (u : Fin V) : Fin (3 * V + 1) := ⟨V + u.val, by omega⟩
    let u3 (u : Fin V) : Fin (3 * V + 1) := ⟨2 * V + u.val, by omega⟩
    lem7FullPerm p α = emb (p 0) ∧
    (∀ t : Fin L, lem7FullPerm p (emb (p t.castSucc)) = emb (p t.succ)) ∧
    lem7FullPerm p (emb (p ⟨L, Nat.lt_succ_self L⟩)) = α ∧
    (∀ t : Fin (L + 1), lem7FullPerm p (u2 (p t)) = u3 (p t) ∧ lem7FullPerm p (u3 (p t)) = u2 (p t)) ∧
    ∀ u : Fin V, (∀ t : Fin (L + 1), p t ≠ u) →
      lem7FullPerm p (emb u) = u2 u ∧ lem7FullPerm p (u2 u) = u3 u ∧ lem7FullPerm p (u3 u) = emb u := by
  let α : Fin (3 * V + 1) := ⟨3 * V, by omega⟩
  let emb (u : Fin V) : Fin (3 * V + 1) := ⟨u.val, by omega⟩
  let u2 (u : Fin V) : Fin (3 * V + 1) := ⟨V + u.val, by omega⟩
  let u3 (u : Fin V) : Fin (3 * V + 1) := ⟨2 * V + u.val, by omega⟩
  have hcyc : lem7CyclePerm p α = emb (p 0) ∧
      (∀ t : Fin L, lem7CyclePerm p (emb (p t.castSucc)) = emb (p t.succ)) ∧
      lem7CyclePerm p (emb (p ⟨L, Nat.lt_succ_self L⟩)) = α ∧
      ∀ x : Fin (3 * V + 1), x ≠ α → (∀ t : Fin (L + 1), x ≠ emb (p t)) →
        lem7CyclePerm p x = x := by
    have hgen : ∀ (k : Nat) (hk : k ≤ L + 1),
        let τ := ((List.finRange (L + 1)).take k).foldl (fun a t => Equiv.swap α (emb (p t)) * a) 1
        (∀ (t : Fin (L + 1)) (ht : t.val + 1 < k), τ (emb (p t)) = emb (p ⟨t.val + 1, by omega⟩)) ∧
        (∀ _ : 0 < k, τ α = emb (p 0) ∧ τ (emb (p ⟨k - 1, by omega⟩)) = α) ∧
        (∀ x : Fin (3 * V + 1), x ≠ α → (∀ t : Fin (L + 1), t.val < k → x ≠ emb (p t)) → τ x = x) := by
      intro k; induction k with
      | zero => intro _; exact ⟨fun _ h => by omega, fun h => by omega, fun _ _ _ => rfl⟩
      | succ k ih =>
          intro hk
          obtain ⟨ih1, ih2, ih3⟩ := ih (by omega)
          set τ₀ := ((List.finRange (L + 1)).take k).foldl (fun a t => Equiv.swap α (emb (p t)) * a) 1
          have htake : (List.finRange (L + 1)).take (k + 1) =
              (List.finRange (L + 1)).take k ++ [⟨k, by omega⟩] := by
            have hk' : k < (List.finRange (L + 1)).length := by simp; omega
            rw [List.take_succ_eq_append_getElem hk']; simp
          have hτ : ((List.finRange (L + 1)).take (k + 1)).foldl
              (fun a t => Equiv.swap α (emb (p t)) * a) 1 =
              Equiv.swap α (emb (p ⟨k, by omega⟩)) * τ₀ := by
            rw [htake, List.foldl_append]; rfl
          have hne_emb : ∀ t₁ t₂ : Fin (L + 1), t₁ ≠ t₂ → emb (p t₁) ≠ emb (p t₂) :=
            fun t₁ t₂ hne h => hne (hinj (Fin.ext (congrArg (Fin.val : Fin (3 * V + 1) → Nat) h)))
          have hne_α : ∀ t : Fin (L + 1), emb (p t) ≠ α := fun t h => by
            have := congrArg Fin.val h; dsimp [emb, α] at this; have := (p t).isLt; omega
          refine ⟨fun t ht => ?_, fun _ => ?_, fun x hxα hxt => ?_⟩
          · rw [hτ, Equiv.Perm.mul_apply]
            by_cases htk : t.val + 1 < k
            · rw [ih1 t htk, Equiv.swap_apply_of_ne_of_ne (hne_α _)
                (hne_emb _ _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega))]
            · have hteq : t = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              conv_lhs => rw [hteq]
              rw [(ih2 (by omega)).2, Equiv.swap_apply_left]
              congr 1; congr 1; apply Fin.ext; dsimp only; omega
          · constructor
            · rw [hτ, Equiv.Perm.mul_apply]
              cases k with
              | zero => change Equiv.swap α (emb (p 0)) α = emb (p 0); exact Equiv.swap_apply_left _ _
              | succ j =>
                  rw [(ih2 (Nat.succ_pos j)).1,
                    Equiv.swap_apply_of_ne_of_ne (hne_α _)
                      (hne_emb 0 ⟨j + 1, by omega⟩ (by intro h; have := congrArg Fin.val h; simp at this))]
            · rw [hτ, Equiv.Perm.mul_apply,
                show (⟨k + 1 - 1, by omega⟩ : Fin (L + 1)) = ⟨k, by omega⟩ from Fin.ext rfl,
                ih3 _ (hne_α _) (fun t ht => hne_emb _ _
                  (by intro h; have := congrArg Fin.val h; dsimp at this; omega)),
                Equiv.swap_apply_right]
          · rw [hτ, Equiv.Perm.mul_apply, ih3 x hxα (fun t ht => hxt t (by omega)),
              Equiv.swap_apply_of_ne_of_ne hxα (hxt ⟨k, by omega⟩ (Nat.lt_succ_self k))]
    obtain ⟨h1, h2, h3⟩ := hgen (L + 1) le_rfl
    have hfull : (List.finRange (L + 1)).take (L + 1) = List.finRange (L + 1) := by
      rw [List.take_of_length_le]; simp
    simp only [hfull] at h1 h2 h3
    exact ⟨(h2 (Nat.succ_pos L)).1, fun t => h1 t.castSucc (by dsimp; omega),
      (h2 (Nat.succ_pos L)).2, fun x hxα hxt => h3 x hxα (fun t _ => hxt t)⟩
  have hon_fix : ∀ (ts : List (Fin (L + 1))) (x : Fin (3 * V + 1)),
      (∀ t ∈ ts, x ≠ u2 (p t) ∧ x ≠ u3 (p t)) →
      (ts.foldl (fun a t => Equiv.swap (u2 (p t)) (u3 (p t)) * a) 1) x = x := by
    intro ts x hx
    have : ∀ (l : List (Fin (L + 1))) (acc : Equiv.Perm (Fin (3 * V + 1))),
        (∀ t ∈ l, x ≠ u2 (p t) ∧ x ≠ u3 (p t)) → acc x = x →
        (l.foldl (fun a t => Equiv.swap (u2 (p t)) (u3 (p t)) * a) acc) x = x := by
      intro l; induction l with
      | nil => intro _ _ h; exact h
      | cons t l ih =>
          intro acc hl hacc; simp only [List.foldl_cons]
          exact ih _ (fun t' ht' => hl t' (List.mem_cons_of_mem t ht'))
            (by rw [Equiv.Perm.mul_apply, hacc, Equiv.swap_apply_of_ne_of_ne
              (hl t List.mem_cons_self).1 (hl t List.mem_cons_self).2])
    exact this ts 1 hx rfl
  have hon_hit : ∀ (ts : List (Fin (L + 1))) (t₀ : Fin (L + 1)),
      ts.Nodup → t₀ ∈ ts →
      let σ := ts.foldl (fun a t => Equiv.swap (u2 (p t)) (u3 (p t)) * a) 1
      σ (u2 (p t₀)) = u3 (p t₀) ∧ σ (u3 (p t₀)) = u2 (p t₀) := by
    have hstep : ∀ (l : List (Fin (L + 1))) (acc : Equiv.Perm (Fin (3 * V + 1))) (y : Fin (3 * V + 1)),
        (∀ t ∈ l, acc y ≠ u2 (p t) ∧ acc y ≠ u3 (p t)) →
        (l.foldl (fun a t => Equiv.swap (u2 (p t)) (u3 (p t)) * a) acc) y = acc y := by
      intro l; induction l with
      | nil => intro _ _ _; rfl
      | cons t l ih =>
          intro acc y hl; simp only [List.foldl_cons]
          have h1 : (Equiv.swap (u2 (p t)) (u3 (p t)) * acc) y = acc y := by
            rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
              (hl t List.mem_cons_self).1 (hl t List.mem_cons_self).2]
          rw [ih _ y (fun t' ht' => h1.symm ▸ hl t' (List.mem_cons_of_mem t ht')), h1]
    intro ts t₀ hnd hmem
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
    have hnd' := List.nodup_append.mp hnd
    have hnot1 : t₀ ∉ l₁ := fun h => hnd'.2.2 t₀ h t₀ List.mem_cons_self rfl
    have hnot2 : t₀ ∉ l₂ := (List.nodup_cons.mp hnd'.2.1).1
    have hdisj : ∀ (l : List (Fin (L + 1))), t₀ ∉ l → ∀ t ∈ l,
        (u2 (p t₀) ≠ u2 (p t) ∧ u2 (p t₀) ≠ u3 (p t)) ∧
        (u3 (p t₀) ≠ u2 (p t) ∧ u3 (p t₀) ≠ u3 (p t)) := fun l hnl t ht => by
      have hne : p t₀ ≠ p t := fun h => hnl (hinj h ▸ ht)
      refine ⟨⟨fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [u2] at this; omega)),
          fun h => by have := congrArg Fin.val h; dsimp [u2, u3] at this; have := (p t₀).isLt; omega⟩,
        ⟨fun h => by have := congrArg Fin.val h; dsimp [u2, u3] at this; have := (p t).isLt; omega,
          fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [u3] at this; omega))⟩⟩
    constructor
    · simp only [List.foldl_append, List.foldl_cons]
      have hpre := hon_fix l₁ (u2 (p t₀)) (fun t ht => (hdisj l₁ hnot1 t ht).1)
      have hmid : (Equiv.swap (u2 (p t₀)) (u3 (p t₀)) *
          l₁.foldl (fun a t => Equiv.swap (u2 (p t)) (u3 (p t)) * a) 1) (u2 (p t₀)) = u3 (p t₀) := by
        rw [Equiv.Perm.mul_apply, hpre, Equiv.swap_apply_left]
      rw [hstep l₂ _ (u2 (p t₀)) (fun t ht => hmid.symm ▸ (hdisj l₂ hnot2 t ht).2), hmid]
    · simp only [List.foldl_append, List.foldl_cons]
      have hpre := hon_fix l₁ (u3 (p t₀)) (fun t ht => (hdisj l₁ hnot1 t ht).2)
      have hmid : (Equiv.swap (u2 (p t₀)) (u3 (p t₀)) *
          l₁.foldl (fun a t => Equiv.swap (u2 (p t)) (u3 (p t)) * a) 1) (u3 (p t₀)) = u2 (p t₀) := by
        rw [Equiv.Perm.mul_apply, hpre, Equiv.swap_apply_right]
      rw [hstep l₂ _ (u3 (p t₀)) (fun t ht => hmid.symm ▸ (hdisj l₂ hnot2 t ht).1), hmid]
  have hoff_fix : ∀ (us : List (Fin V)) (x : Fin (3 * V + 1)),
      (∀ u ∈ us, x ≠ emb u ∧ x ≠ u2 u ∧ x ≠ u3 u) →
      (us.foldl (fun a u => (Equiv.swap (emb u) (u3 u) * Equiv.swap (emb u) (u2 u)) * a) 1) x = x := by
    intro us x hx
    have : ∀ (l : List (Fin V)) (acc : Equiv.Perm (Fin (3 * V + 1))),
        (∀ u ∈ l, x ≠ emb u ∧ x ≠ u2 u ∧ x ≠ u3 u) → acc x = x →
        (l.foldl (fun a u => (Equiv.swap (emb u) (u3 u) * Equiv.swap (emb u) (u2 u)) * a) acc) x = x := by
      intro l; induction l with
      | nil => intro _ _ h; exact h
      | cons u l ih =>
          intro acc hl hacc; simp only [List.foldl_cons]
          have h0 := hl u List.mem_cons_self
          exact ih _ (fun u' hu' => hl u' (List.mem_cons_of_mem u hu')) (by
            rw [Equiv.Perm.mul_apply, hacc, Equiv.Perm.mul_apply,
              Equiv.swap_apply_of_ne_of_ne h0.1 h0.2.1, Equiv.swap_apply_of_ne_of_ne h0.1 h0.2.2])
    exact this us 1 hx rfl
  have hoff_hit : ∀ (us : List (Fin V)) (u₀ : Fin V), us.Nodup → u₀ ∈ us →
      let σ := us.foldl (fun a u => (Equiv.swap (emb u) (u3 u) * Equiv.swap (emb u) (u2 u)) * a) 1
      σ (emb u₀) = u2 u₀ ∧ σ (u2 u₀) = u3 u₀ ∧ σ (u3 u₀) = emb u₀ := by
    have hstep : ∀ (l : List (Fin V)) (acc : Equiv.Perm (Fin (3 * V + 1))) (y : Fin (3 * V + 1)),
        (∀ u ∈ l, acc y ≠ emb u ∧ acc y ≠ u2 u ∧ acc y ≠ u3 u) →
        (l.foldl (fun a u => (Equiv.swap (emb u) (u3 u) * Equiv.swap (emb u) (u2 u)) * a) acc) y = acc y := by
      intro l; induction l with
      | nil => intro _ _ _; rfl
      | cons u l ih =>
          intro acc y hl; simp only [List.foldl_cons]
          have h0 := hl u List.mem_cons_self
          have h1 : ((Equiv.swap (emb u) (u3 u) * Equiv.swap (emb u) (u2 u)) * acc) y = acc y := by
            rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
              Equiv.swap_apply_of_ne_of_ne h0.1 h0.2.1, Equiv.swap_apply_of_ne_of_ne h0.1 h0.2.2]
          rw [ih _ y (fun u' hu' => h1.symm ▸ hl u' (List.mem_cons_of_mem u hu')), h1]
    intro us u₀ hnd hmem
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
    have hnd' := List.nodup_append.mp hnd
    have hnot1 : u₀ ∉ l₁ := fun h => hnd'.2.2 u₀ h u₀ List.mem_cons_self rfl
    have hnot2 : u₀ ∉ l₂ := (List.nodup_cons.mp hnd'.2.1).1
    have hdisj : ∀ (l : List (Fin V)), u₀ ∉ l → ∀ u ∈ l,
        (emb u₀ ≠ emb u ∧ emb u₀ ≠ u2 u ∧ emb u₀ ≠ u3 u) ∧
        (u2 u₀ ≠ emb u ∧ u2 u₀ ≠ u2 u ∧ u2 u₀ ≠ u3 u) ∧
        (u3 u₀ ≠ emb u ∧ u3 u₀ ≠ u2 u ∧ u3 u₀ ≠ u3 u) := fun l hnl u hu => by
      have hne : u₀ ≠ u := fun h => hnl (h ▸ hu)
      have h1 := u₀.isLt; have h2 := u.isLt
      refine ⟨⟨fun h => hne (Fin.ext (congrArg (Fin.val : Fin (3 * V + 1) → Nat) h)),
          fun h => by have := congrArg Fin.val h; dsimp [emb, u2] at this; omega,
          fun h => by have := congrArg Fin.val h; dsimp [emb, u3] at this; omega⟩,
        ⟨fun h => by have := congrArg Fin.val h; dsimp [emb, u2] at this; omega,
          fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [u2] at this; omega)),
          fun h => by have := congrArg Fin.val h; dsimp [u2, u3] at this; omega⟩,
        ⟨fun h => by have := congrArg Fin.val h; dsimp [emb, u3] at this; omega,
          fun h => by have := congrArg Fin.val h; dsimp [u2, u3] at this; omega,
          fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [u3] at this; omega))⟩⟩
    have hc3_e : (Equiv.swap (emb u₀) (u3 u₀) * Equiv.swap (emb u₀) (u2 u₀)) (emb u₀) = u2 u₀ := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne]
      · intro h; have := congrArg Fin.val h; dsimp [emb, u2] at this; have := u₀.isLt; omega
      · intro h; have := congrArg Fin.val h; dsimp [u2, u3] at this; have := u₀.isLt; omega
    have hc3_2 : (Equiv.swap (emb u₀) (u3 u₀) * Equiv.swap (emb u₀) (u2 u₀)) (u2 u₀) = u3 u₀ := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
    have hc3_3 : (Equiv.swap (emb u₀) (u3 u₀) * Equiv.swap (emb u₀) (u2 u₀)) (u3 u₀) = emb u₀ := by
      have hne1 : u3 u₀ ≠ emb u₀ := by
        intro h; have := congrArg Fin.val h; dsimp [emb, u3] at this; have := u₀.isLt; omega
      have hne2 : u3 u₀ ≠ u2 u₀ := by
        intro h; have := congrArg Fin.val h; dsimp [u2, u3] at this; have := u₀.isLt; omega
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_right]
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.foldl_append, List.foldl_cons]
      have hpre := hoff_fix l₁ (emb u₀) (fun u hu => (hdisj l₁ hnot1 u hu).1)
      have hmid : ((Equiv.swap (emb u₀) (u3 u₀) * Equiv.swap (emb u₀) (u2 u₀)) *
          l₁.foldl (fun a u => (Equiv.swap (emb u) (u3 u) * Equiv.swap (emb u) (u2 u)) * a) 1) (emb u₀) = u2 u₀ := by
        rw [Equiv.Perm.mul_apply, hpre]; exact hc3_e
      rw [hstep l₂ _ (emb u₀) (fun u hu => hmid.symm ▸ (hdisj l₂ hnot2 u hu).2.1), hmid]
    · simp only [List.foldl_append, List.foldl_cons]
      have hpre := hoff_fix l₁ (u2 u₀) (fun u hu => (hdisj l₁ hnot1 u hu).2.1)
      have hmid : ((Equiv.swap (emb u₀) (u3 u₀) * Equiv.swap (emb u₀) (u2 u₀)) *
          l₁.foldl (fun a u => (Equiv.swap (emb u) (u3 u) * Equiv.swap (emb u) (u2 u)) * a) 1) (u2 u₀) = u3 u₀ := by
        rw [Equiv.Perm.mul_apply, hpre]; exact hc3_2
      rw [hstep l₂ _ (u2 u₀) (fun u hu => hmid.symm ▸ (hdisj l₂ hnot2 u hu).2.2), hmid]
    · simp only [List.foldl_append, List.foldl_cons]
      have hpre := hoff_fix l₁ (u3 u₀) (fun u hu => (hdisj l₁ hnot1 u hu).2.2)
      have hmid : ((Equiv.swap (emb u₀) (u3 u₀) * Equiv.swap (emb u₀) (u2 u₀)) *
          l₁.foldl (fun a u => (Equiv.swap (emb u) (u3 u) * Equiv.swap (emb u) (u2 u)) * a) 1) (u3 u₀) = emb u₀ := by
        rw [Equiv.Perm.mul_apply, hpre]; exact hc3_3
      rw [hstep l₂ _ (u3 u₀) (fun u hu => hmid.symm ▸ (hdisj l₂ hnot2 u hu).1), hmid]
  obtain ⟨hcα, hcs, hcl, hcfix⟩ := hcyc
  let offList := (List.finRange V).filter fun u => (List.finRange (L + 1)).all fun t => decide (p t ≠ u)
  have hmem_off : ∀ u : Fin V, u ∈ offList ↔ ∀ t : Fin (L + 1), p t ≠ u := fun u => by
    simp [offList]
  have hnd_off : offList.Nodup := (List.nodup_finRange V).filter _
  refine ⟨?_, fun t => ?_, ?_, fun t => ?_, fun u hu => ?_⟩
  · dsimp only [lem7FullPerm]; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    rw [hoff_fix offList α (fun u _ =>
        ⟨by intro h; have := congrArg Fin.val h; dsimp [α, emb] at this; have := u.isLt; omega,
         by intro h; have := congrArg Fin.val h; dsimp [α, u2] at this; have := u.isLt; omega,
         by intro h; have := congrArg Fin.val h; dsimp [α, u3] at this; have := u.isLt; omega⟩),
      hon_fix _ α (fun t _ =>
        ⟨by intro h; have := congrArg Fin.val h; dsimp [α, u2] at this; have := (p t).isLt; omega,
         by intro h; have := congrArg Fin.val h; dsimp [α, u3] at this; have := (p t).isLt; omega⟩), hcα]
  · dsimp only [lem7FullPerm]; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    rw [hoff_fix offList (emb (p t.castSucc)) (fun u hu =>
        ⟨fun h => ((hmem_off u).mp hu t.castSucc)
          (Fin.ext (congrArg (Fin.val : Fin (3 * V + 1) → Nat) h)),
         fun h => by have := congrArg Fin.val h; dsimp [emb, u2] at this; have := (p t.castSucc).isLt; omega,
         fun h => by have := congrArg Fin.val h; dsimp [emb, u3] at this; have := (p t.castSucc).isLt; omega⟩),
      hon_fix _ (emb (p t.castSucc)) (fun _ _ =>
        ⟨fun h => by have := congrArg Fin.val h; dsimp [emb, u2] at this; have := (p t.castSucc).isLt; omega,
         fun h => by have := congrArg Fin.val h; dsimp [emb, u3] at this; have := (p t.castSucc).isLt; omega⟩), hcs t]
  · dsimp only [lem7FullPerm]; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    let tL : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
    rw [hoff_fix offList (emb (p tL)) (fun u hu =>
        ⟨fun h => ((hmem_off u).mp hu tL)
          (Fin.ext (congrArg (Fin.val : Fin (3 * V + 1) → Nat) h)),
         fun h => by have := congrArg Fin.val h; dsimp [emb, u2] at this; have := (p tL).isLt; omega,
         fun h => by have := congrArg Fin.val h; dsimp [emb, u3] at this; have := (p tL).isLt; omega⟩),
      hon_fix _ (emb (p tL)) (fun _ _ =>
        ⟨fun h => by have := congrArg Fin.val h; dsimp [emb, u2] at this; have := (p tL).isLt; omega,
         fun h => by have := congrArg Fin.val h; dsimp [emb, u3] at this; have := (p tL).isLt; omega⟩), hcl]
  · have hhit := hon_hit (List.finRange (L + 1)) t (List.nodup_finRange (L + 1)) (List.mem_finRange t)
    constructor
    · dsimp only [lem7FullPerm]; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      rw [hoff_fix offList (u2 (p t)) (fun u hu =>
          ⟨fun h => by have := congrArg Fin.val h; dsimp [emb, u2] at this; have := u.isLt; omega,
           fun h => ((hmem_off u).mp hu t) (Fin.ext (by have := congrArg Fin.val h; dsimp [u2] at this; omega)),
           fun h => by have := congrArg Fin.val h; dsimp [u2, u3] at this; have := (p t).isLt; omega⟩),
        hhit.1,
        hcfix (u3 (p t)) (fun h => by have := congrArg Fin.val h; dsimp [α, u3] at this; have := (p t).isLt; omega)
          (fun t' h => by have := congrArg Fin.val h; dsimp [emb, u3] at this; have := (p t').isLt; omega)]
    · dsimp only [lem7FullPerm]; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      rw [hoff_fix offList (u3 (p t)) (fun u hu =>
          ⟨fun h => by have := congrArg Fin.val h; dsimp [emb, u3] at this; have := u.isLt; omega,
           fun h => by have := congrArg Fin.val h; dsimp [u2, u3] at this; have := u.isLt; omega,
           fun h => ((hmem_off u).mp hu t) (Fin.ext (by have := congrArg Fin.val h; dsimp [u3] at this; omega))⟩),
        hhit.2,
        hcfix (u2 (p t)) (fun h => by have := congrArg Fin.val h; dsimp [α, u2] at this; have := (p t).isLt; omega)
          (fun t' h => by have := congrArg Fin.val h; dsimp [emb, u2] at this; have := (p t').isLt; omega)]
  · have hhit := hoff_hit offList u hnd_off ((hmem_off u).mpr hu)
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [lem7FullPerm]; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hhit.1,
        hon_fix _ (u2 u) (fun t _ =>
          ⟨fun h => hu t (Fin.ext (by have := congrArg Fin.val h; dsimp [u2] at this; omega)).symm,
           fun h => by have := congrArg Fin.val h; dsimp [u2, u3] at this; have := u.isLt; omega⟩),
        hcfix (u2 u) (fun h => by have := congrArg Fin.val h; dsimp [α, u2] at this; have := u.isLt; omega)
          (fun t h => by have := congrArg Fin.val h; dsimp [emb, u2] at this; have := (p t).isLt; omega)]
    · dsimp only [lem7FullPerm]; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hhit.2.1,
        hon_fix _ (u3 u) (fun t _ =>
          ⟨fun h => by have := congrArg Fin.val h; dsimp [u2, u3] at this; have := (p t).isLt; omega,
           fun h => hu t (Fin.ext (by have := congrArg Fin.val h; dsimp [u3] at this; omega)).symm⟩),
        hcfix (u3 u) (fun h => by have := congrArg Fin.val h; dsimp [α, u3] at this; have := u.isLt; omega)
          (fun t h => by have := congrArg Fin.val h; dsimp [emb, u3] at this; have := (p t).isLt; omega)]
    · dsimp only [lem7FullPerm]; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hhit.2.2,
        hon_fix _ (emb u) (fun t _ =>
          ⟨fun h => by have := congrArg Fin.val h; dsimp [emb, u2] at this; have := u.isLt; omega,
           fun h => by have := congrArg Fin.val h; dsimp [emb, u3] at this; have := u.isLt; omega⟩),
        hcfix (emb u) (fun h => by have := congrArg Fin.val h; dsimp [α, emb] at this; have := u.isLt; omega)
          (fun t h => hu t (Fin.ext (congrArg (Fin.val : Fin (3 * V + 1) → Nat) h.symm)))]

/-- **Exact `Det^{≠ 1}` Identity on `lem7Matrix B` (`CL24 Lemma 7`):**
For every `UniformSimpleABP R N` `B`, `Det^{≠ 1}_{3 V + 1}(lem7Matrix B) = B.evalRing` over every
commutative `R`-algebra `(S, ι)`. -/
theorem lem7_detAvoid_one_eq_evalRing {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (B : UniformSimpleABP R N) (ι : R →+* S) (x : Fin N → S) :
    detAvoidEval 1 (3 * B.numVerts + 1) (Matrix.of fun i j => (lem7Matrix B i j).eval ι x) =
      B.evalRing ι x := by
  let V := B.numVerts; let L := B.len
  let M : Matrix (Fin (3 * V + 1)) (Fin (3 * V + 1)) S :=
    Matrix.of fun i j => (lem7Matrix B i j).eval ι x
  let α : Fin (3 * V + 1) := ⟨3 * V, by omega⟩
  let emb (u : Fin V) : Fin (3 * V + 1) := ⟨u.val, by omega⟩
  let u2 (u : Fin V) : Fin (3 * V + 1) := ⟨V + u.val, by omega⟩
  let u3 (u : Fin V) : Fin (3 * V + 1) := ⟨2 * V + u.val, by omega⟩
  -- Support of `lem7Matrix` in `detAvoidEval 1`:
  let ValidP := Finset.univ.filter fun p : Fin (L + 1) → Fin V =>
    p 0 = B.srcVert ∧ p ⟨L, Nat.lt_succ_self L⟩ = B.snkVert ∧
    ∀ t : Fin L, (B.edgeLabel (p t.castSucc) (p t.succ)).isSome = true
  have hRHS : B.evalRing ι x = ∑ p ∈ ValidP, B.pathWeight ι x p := by
    rw [B.evalRing_eq_sum_paths]
    symm; apply Finset.sum_subset
    · intro p hp; have h := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.1⟩
    · intro p hp hnot
      have h := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_filter] at hnot; push Not at hnot
      obtain ⟨t, ht⟩ := hnot (Finset.mem_univ _) h.1 h.2
      dsimp only [UniformSimpleABP.pathWeight]
      refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
      dsimp only [UniformSimpleABP.edgeWeight]
      cases hl : B.edgeLabel (p t.castSucc) (p t.succ) with
      | none => rfl
      | some a => exact absurd (by simp [hl]) ht
  rw [hRHS]; unfold detAvoidEval
  -- Every `σ` with `∀ i, M i (σ i) ≠ 0` is `lem7FullPerm p` for a unique `p ∈ ValidP`:
  let GoodPerm := Finset.univ.filter fun σ : Equiv.Perm (Fin (3 * V + 1)) =>
    hasCycleOfLen 1 σ = false ∧
    ∀ i : Fin (3 * V + 1),
      (i = α → σ i = emb B.srcVert) ∧
      (∀ u : Fin V, i = u2 u → σ i = u3 u) ∧
      (∀ u : Fin V, i = u3 u → σ i = u2 u ∨ σ i = emb u) ∧
      (∀ u : Fin V, i = emb u →
        (∃ v : Fin V, σ i = emb v ∧ (B.edgeLabel u v).isSome = true) ∨
        σ i = u2 u ∨ (u = B.snkVert ∧ σ i = α))
  have hLHS : (∑ σ : Equiv.Perm (Fin (3 * V + 1)),
      if hasCycleOfLen 1 σ then 0 else ((σ.sign : Int) : S) * ∏ i, M i (σ i)) =
      ∑ σ ∈ GoodPerm, ((σ.sign : Int) : S) * ∏ i, M i (σ i) := by
    symm; rw [← Finset.sum_subset (Finset.subset_univ GoodPerm)]
    · refine Finset.sum_congr rfl fun σ hσ => ?_
      rw [(Finset.mem_filter.mp hσ).2.1]; simp
    · intro σ _ hnot
      by_cases hc : hasCycleOfLen 1 σ = true
      · simp [hc]
      · rw [ite_eq_right hc]
        have hcf : hasCycleOfLen 1 σ = false := Bool.eq_false_iff.mpr hc
        rw [Finset.mem_filter] at hnot
        have hbad : ∃ i : Fin (3 * V + 1), ¬ (
            (i = α → σ i = emb B.srcVert) ∧
            (∀ u : Fin V, i = u2 u → σ i = u3 u) ∧
            (∀ u : Fin V, i = u3 u → σ i = u2 u ∨ σ i = emb u) ∧
            (∀ u : Fin V, i = emb u →
              (∃ v : Fin V, σ i = emb v ∧ (B.edgeLabel u v).isSome = true) ∨
              σ i = u2 u ∨ (u = B.snkVert ∧ σ i = α))) :=
          not_forall.mp fun hall => hnot ⟨Finset.mem_univ _, hcf, hall⟩
        obtain ⟨i, hi⟩ := hbad
        suffices h0 : M i (σ i) = 0 by rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero]
        dsimp only [M, Matrix.of_apply, lem7Matrix]
        by_cases h1 : i.val < V
        · obtain ⟨u, rfl⟩ : ∃ u : Fin V, i = emb u := ⟨⟨i.val, h1⟩, Fin.ext rfl⟩
          have hfail : ¬ ((∃ v : Fin V, σ (emb u) = emb v ∧ (B.edgeLabel u v).isSome = true) ∨
              σ (emb u) = u2 u ∨ (u = B.snkVert ∧ σ (emb u) = α)) := by
            intro hok; apply hi
            refine ⟨fun h => by have := congrArg Fin.val h; dsimp [emb, α] at this; have := u.isLt; omega,
              fun u' h => by have := congrArg Fin.val h; dsimp [emb, u2] at this; have := u.isLt; omega,
              fun u' h => by have := congrArg Fin.val h; dsimp [emb, u3] at this; have := u.isLt; omega,
              fun u' h => by
                have hu' : u = u' := Fin.ext (congrArg (Fin.val : Fin (3 * V + 1) → Nat) h)
                subst hu'; exact hok⟩
          rw [dite_eq_left h1]
          by_cases hj : (σ (emb u)).val < V
          · rw [dite_eq_left hj]
            have hnone : B.edgeLabel ⟨(emb u).val, h1⟩ ⟨(σ (emb u)).val, hj⟩ = none := by
              cases hl : B.edgeLabel ⟨(emb u).val, h1⟩ ⟨(σ (emb u)).val, hj⟩ with
              | none => rfl
              | some a =>
                  exfalso; apply hfail; left
                  have hequ : (⟨(emb u).val, h1⟩ : Fin V) = u := Fin.ext rfl
                  rw [hequ] at hl
                  exact ⟨⟨(σ (emb u)).val, hj⟩, Fin.ext rfl, by simp [hl]⟩
            rw [hnone]; simp [PProjAtom.eval]
          · rw [dite_eq_right hj]
            have hne2' : (σ (emb u)).val ≠ V + (emb u).val := fun h => hfail (Or.inr (Or.inl (Fin.ext h)))
            have hne3' : ¬ ((emb u).val = V - 1 ∧ (σ (emb u)).val = 3 * V) := fun ⟨ha, hb⟩ =>
              hfail (Or.inr (Or.inr ⟨Fin.ext ha, Fin.ext hb⟩))
            simp [V, hne2', hne3', PProjAtom.eval]
        · by_cases h2 : i.val < 2 * V
          · obtain ⟨u, rfl⟩ : ∃ u : Fin V, i = u2 u := ⟨⟨i.val - V, by omega⟩, Fin.ext (by dsimp [u2]; omega)⟩
            have hne : σ (u2 u) ≠ u3 u := by
              intro hok; apply hi
              refine ⟨fun h => by have := congrArg Fin.val h; dsimp [u2, α] at this; have := u.isLt; omega,
                fun u' h => by
                  have hu' : u = u' := Fin.ext (by have := congrArg Fin.val h; dsimp [u2] at this; omega)
                  subst hu'; exact hok,
                fun u' h => by have := congrArg Fin.val h; dsimp [u2, u3] at this; have := u.isLt; omega,
                fun u' h => by have := congrArg Fin.val h; dsimp [u2, emb] at this; have := u'.isLt; omega⟩
            have hne' : (σ (u2 u)).val ≠ V + (u2 u).val := fun h => hne (Fin.ext (by dsimp [u2, u3] at h ⊢; omega))
            simp [V, h1, h2, hne', PProjAtom.eval]
          · by_cases h3 : i.val < 3 * V
            · obtain ⟨u, rfl⟩ : ∃ u : Fin V, i = u3 u :=
                ⟨⟨i.val - 2 * V, by omega⟩, Fin.ext (by dsimp [u3]; omega)⟩
              have hne : ¬ (σ (u3 u) = u2 u ∨ σ (u3 u) = emb u) := by
                intro hok; apply hi
                refine ⟨fun h => by have := congrArg Fin.val h; dsimp [u3, α] at this; have := u.isLt; omega,
                  fun u' h => by have := congrArg Fin.val h; dsimp [u3, u2] at this; have := u'.isLt; omega,
                  fun u' h => by
                    have hu' : u = u' := Fin.ext (by have := congrArg Fin.val h; dsimp [u3] at this; omega)
                    subst hu'; exact hok,
                  fun u' h => by have := congrArg Fin.val h; dsimp [u3, emb] at this; have := u'.isLt; omega⟩
              have hne1' : (σ (u3 u)).val ≠ (u3 u).val - V :=
                fun h => hne (Or.inl (Fin.ext (by dsimp [u2, u3] at h ⊢; omega)))
              have hne2' : (σ (u3 u)).val ≠ (u3 u).val - 2 * V :=
                fun h => hne (Or.inr (Fin.ext (by dsimp [emb, u3] at h ⊢; omega)))
              simp [V, h1, h2, h3, hne1', hne2', PProjAtom.eval]
            · have hiα : i = α := Fin.ext (by dsimp [α]; omega)
              subst hiα
              have hne : σ α ≠ emb B.srcVert := by
                intro hok; apply hi
                refine ⟨fun _ => hok,
                  fun u' h => by have := congrArg Fin.val h; dsimp [α, u2] at this; have := u'.isLt; omega,
                  fun u' h => by have := congrArg Fin.val h; dsimp [α, u3] at this; have := u'.isLt; omega,
                  fun u' h => by have := congrArg Fin.val h; dsimp [α, emb] at this; have := u'.isLt; omega⟩
              have hv0 : (σ α).val ≠ 0 := fun h => hne (Fin.ext h)
              simp [V, h1, h2, h3, hv0, PProjAtom.eval]
  rw [hLHS]
  -- Exact bijection `ValidP ↔ GoodPerm` via `p ↦ lem7FullPerm p`:
  symm
  refine Finset.sum_bij (fun p _ => lem7FullPerm p) ?_ ?_ ?_ ?_
  · intro p hp
    have hpc := (Finset.mem_filter.mp hp).2
    have ⟨_, hinj⟩ := B.validPath_layer_and_inj p hpc.1 hpc.2.2
    have happ := lem7FullPerm_apply p hinj
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [Bool.eq_false_iff, ne_eq, hasCycleOfLen_one_iff]; rintro ⟨i, hi⟩
      by_cases h1 : i.val < V
      · obtain ⟨u, hiu⟩ : ∃ u : Fin V, i = emb u := ⟨⟨i.val, h1⟩, Fin.ext rfl⟩
        by_cases hon : ∃ t : Fin (L + 1), p t = u
        · obtain ⟨t, rfl⟩ := hon
          rw [hiu] at hi
          by_cases htL : t.val < L
          · have hstep := happ.2.1 ⟨t.val, htL⟩
            have hteq : (⟨t.val, htL⟩ : Fin L).castSucc = t := Fin.ext rfl
            rw [hteq] at hstep
            have heq := hi.symm.trans hstep
            have := B.hTopo _ _ _ (Option.isSome_iff_exists.mp (hpc.2.2 ⟨t.val, htL⟩)).choose_spec
            have hval := congrArg Fin.val heq; simp only [emb] at hval; rw [hteq] at this; omega
          · have hteq : t = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext (by dsimp; have := t.isLt; omega)
            rw [hteq] at hi
            have hval := congrArg Fin.val (hi.symm.trans happ.2.2.1)
            simp only [emb] at hval; have := (p ⟨L, Nat.lt_succ_self L⟩).isLt; omega
        · push Not at hon
          rw [hiu] at hi
          have hval := congrArg Fin.val (hi.symm.trans (happ.2.2.2.2 u hon).1)
          simp only [emb] at hval; have := u.isLt; omega
      · by_cases h2 : i.val < 2 * V
        · obtain ⟨u, hiu⟩ : ∃ u : Fin V, i = u2 u := ⟨⟨i.val - V, by omega⟩, Fin.ext (by dsimp [u2]; omega)⟩
          rw [hiu] at hi
          by_cases hon : ∃ t : Fin (L + 1), p t = u
          · obtain ⟨t, rfl⟩ := hon
            have hval := congrArg Fin.val (hi.symm.trans (happ.2.2.2.1 t).1)
            simp only [u2] at hval; have := (p t).isLt; omega
          · push Not at hon
            have hval := congrArg Fin.val (hi.symm.trans (happ.2.2.2.2 u hon).2.1)
            simp only [u2] at hval; have := u.isLt; omega
        · by_cases h3 : i.val < 3 * V
          · obtain ⟨u, hiu⟩ : ∃ u : Fin V, i = u3 u :=
              ⟨⟨i.val - 2 * V, by omega⟩, Fin.ext (by dsimp [u3]; omega)⟩
            rw [hiu] at hi
            by_cases hon : ∃ t : Fin (L + 1), p t = u
            · obtain ⟨t, rfl⟩ := hon
              have hval := congrArg Fin.val (hi.symm.trans (happ.2.2.2.1 t).2)
              simp only [u3] at hval; have := (p t).isLt; omega
            · push Not at hon
              have hval := congrArg Fin.val (hi.symm.trans (happ.2.2.2.2 u hon).2.2)
              simp only [u3] at hval; have := u.isLt; omega
          · have hiα : i = α := Fin.ext (by dsimp [α]; omega)
            rw [hiα] at hi
            have hval := congrArg Fin.val (hi.symm.trans happ.1)
            simp only [α] at hval; have := (p 0).isLt; omega
    · intro i
      refine ⟨fun h => h ▸ happ.1.trans (congrArg emb hpc.1),
        fun u h => by
          subst h
          by_cases hon : ∃ t : Fin (L + 1), p t = u
          · obtain ⟨t, rfl⟩ := hon; exact (happ.2.2.2.1 t).1
          · push Not at hon; exact (happ.2.2.2.2 u hon).2.1,
        fun u h => by
          subst h
          by_cases hon : ∃ t : Fin (L + 1), p t = u
          · obtain ⟨t, rfl⟩ := hon; exact Or.inl (happ.2.2.2.1 t).2
          · push Not at hon; exact Or.inr (happ.2.2.2.2 u hon).2.2,
        fun u h => by
          subst h
          by_cases hon : ∃ t : Fin (L + 1), p t = u
          · obtain ⟨t, rfl⟩ := hon
            by_cases htL : t.val < L
            · left; refine ⟨p (⟨t.val, htL⟩ : Fin L).succ, ?_, ?_⟩
              · simpa only [show (⟨t.val, htL⟩ : Fin L).castSucc = t from Fin.ext rfl] using
                  happ.2.1 ⟨t.val, htL⟩
              · simpa only [show (⟨t.val, htL⟩ : Fin L).castSucc = t from Fin.ext rfl] using
                  hpc.2.2 ⟨t.val, htL⟩
            · right; right
              have hteq : t = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext (by dsimp; have := t.isLt; omega)
              rw [hteq]; exact ⟨hpc.2.1, happ.2.2.1⟩
          · push Not at hon; exact Or.inr (Or.inl (happ.2.2.2.2 u hon).1)⟩
  · -- Injectivity of `p ↦ lem7FullPerm p`:
    intro p₁ hp₁ p₂ hp₂ heq
    have hc₁ := (Finset.mem_filter.mp hp₁).2; have hc₂ := (Finset.mem_filter.mp hp₂).2
    have ⟨_, hinj₁⟩ := B.validPath_layer_and_inj p₁ hc₁.1 hc₁.2.2
    have ⟨_, hinj₂⟩ := B.validPath_layer_and_inj p₂ hc₂.1 hc₂.2.2
    have ha₁ := lem7FullPerm_apply p₁ hinj₁; have ha₂ := lem7FullPerm_apply p₂ hinj₂
    funext t; obtain ⟨k, hk⟩ := t
    induction k with
    | zero => exact hc₁.1.trans hc₂.1.symm
    | succ k ih =>
        have hkL : k < L := by omega
        have hprev := ih (by omega)
        have h1 := ha₁.2.1 ⟨k, hkL⟩; have h2 := ha₂.2.1 ⟨k, hkL⟩
        have hcs1 : p₁ (⟨k, hkL⟩ : Fin L).castSucc = p₂ (⟨k, hkL⟩ : Fin L).castSucc := hprev
        rw [heq, hcs1, h2] at h1
        exact Fin.ext (congrArg (Fin.val : Fin (3 * V + 1) → Nat) h1.symm)
  · -- Surjectivity onto `GoodPerm`:
    intro σ hσ
    have hgood := (Finset.mem_filter.mp hσ).2.2
    -- Trace the unique path starting from `srcVert = σ α` inside `B`:
    have htrace : ∀ k ≤ L, ∃ q : Fin (k + 1) → Fin V,
        q 0 = B.srcVert ∧
        (∀ t : Fin k, σ (emb (q t.castSucc)) = emb (q t.succ) ∧
          (B.edgeLabel (q t.castSucc) (q t.succ)).isSome = true) ∧
        ∀ t : Fin (k + 1), B.layer (q t) = t.val := by
      intro k; induction k with
      | zero =>
          intro _
          exact ⟨fun _ => B.srcVert, rfl, fun t => Fin.elim0 t,
            fun t => by rw [Fin.eq_zero t]; exact B.hSrc⟩
      | succ k ih =>
          intro hk
          obtain ⟨q, hq0, hqs, hql⟩ := ih (by omega)
          let u := q ⟨k, Nat.lt_succ_self k⟩
          have hu_lay : B.layer u = k := hql ⟨k, Nat.lt_succ_self k⟩
          -- Show `σ (emb u)` cannot be `u2 u` or `α`:
          have hnot_u2 : σ (emb u) ≠ u2 u := by
            intro h2
            -- `σ` sends `u2 u → u3 u`, so `σ (u3 u)` must be `emb u` (since `u2 u` is already hit by `emb u`):
            have h23 : σ (u2 u) = u3 u := (hgood (u2 u)).2.1 u rfl
            have h3_or := (hgood (u3 u)).2.2.1 u rfl
            rcases h3_or with h32 | h3e
            · exact absurd (σ.injective (h32.trans h2.symm))
                (by intro h; have := congrArg Fin.val h; dsimp [emb, u3] at this; have := u.isLt; omega)
            · -- Then `emb u` is hit by `u3 u` AND by `α` (if `k = 0`) or `q (k - 1)` (if `k > 0`):
              cases k with
              | zero =>
                  have hα : σ α = emb u := (hgood α).1 rfl |>.trans (congrArg emb hq0.symm)
                  exact absurd (σ.injective (h3e.trans hα.symm))
                    (by intro h; have := congrArg Fin.val h; dsimp [α, u3] at this; have := u.isLt; omega)
              | succ j =>
                  have hprev := (hqs ⟨j, Nat.lt_succ_self j⟩).1
                  exact absurd (σ.injective (h3e.trans hprev.symm))
                    (by intro h; have := congrArg Fin.val h; dsimp [emb, u3] at this
                        have := (q (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)).castSucc).isLt; omega)
          have hnot_α : σ (emb u) ≠ α := by
            intro hα
            rcases (hgood (emb u)).2.2.2 u rfl with ⟨v, hv, _⟩ | h2 | ⟨hsnk, _⟩
            · have := congrArg Fin.val (hv.symm.trans hα); dsimp [emb, α] at this; have := v.isLt; omega
            · exact hnot_u2 h2
            · have hL : B.layer u = L := hsnk ▸ B.hSnk; omega
          rcases (hgood (emb u)).2.2.2 u rfl with ⟨v, hv, hlbl⟩ | h2 | ⟨_, hα⟩
          · refine ⟨Fin.snoc q v, ?_, fun t => ?_, fun t => ?_⟩
            · rw [show (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc from rfl, Fin.snoc_castSucc]
              exact hq0
            · refine Fin.lastCases ?_ (fun j => ?_) t
              · have hsn : (Fin.last k).succ = Fin.last (k + 1) := rfl
                rw [hsn, Fin.snoc_last, Fin.snoc_castSucc]; exact ⟨hv, hlbl⟩
              · have h1 : j.castSucc.castSucc = (j.castSucc : Fin (k + 1)).castSucc := rfl
                have h2 : j.castSucc.succ = (j.succ : Fin (k + 1)).castSucc := rfl
                rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hqs j
            · refine Fin.lastCases ?_ (fun j => ?_) t
              · rw [Fin.snoc_last]; obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hlbl
                rw [B.hLayer u v a ha, hu_lay]; rfl
              · rw [Fin.snoc_castSucc]; exact hql j
          · exact absurd h2 hnot_u2
          · exact absurd hα hnot_α
    obtain ⟨p, hp0, hps, hpl⟩ := htrace L le_rfl
    -- Helper: any forward `B`-edge step from `w` reaches `α` in `m ≥ 1` steps with strictly increasing layers:
    have hWalkToAlpha : ∀ (w : Fin V), (∃ z : Fin V, σ (emb w) = emb z ∧ (B.edgeLabel w z).isSome = true) →
        ∃ (m : Nat), 1 ≤ m ∧ (σ ^ m) (emb w) = α ∧
          (∀ r < m, ∃ z : Fin V, (σ ^ r) (emb w) = emb z ∧ B.layer z = B.layer w + r) ∧
          B.layer w + m - 1 = L := by
      have hInd : ∀ (k : Nat) (w : Fin V), V - 1 - w.val = k →
          (∃ z : Fin V, σ (emb w) = emb z ∧ (B.edgeLabel w z).isSome = true) →
          ∃ (m : Nat), 1 ≤ m ∧ (σ ^ m) (emb w) = α ∧
            (∀ r < m, ∃ z : Fin V, (σ ^ r) (emb w) = emb z ∧ B.layer z = B.layer w + r) ∧
            B.layer w + m - 1 = L := by
        intro k; induction k using Nat.strong_induction_on with
        | h k ih =>
          intro w hwk ⟨z, hz, hlb⟩
          obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hlb
          have hwz : w.val < z.val := B.hTopo w z a ha
          have hlayz : B.layer z = B.layer w + 1 := B.hLayer w z a ha
          have hz_not_u2 : σ (emb z) ≠ u2 z := by
            intro h2'
            rcases (hgood (u3 z)).2.2.1 z rfl with h32 | h3e
            · exact absurd (σ.injective (h32.trans h2'.symm))
                (by intro h; have := congrArg Fin.val h; dsimp [emb, u3] at this; have := z.isLt; omega)
            · exact absurd (σ.injective (h3e.trans hz.symm))
                (by intro h; have := congrArg Fin.val h; dsimp [emb, u3] at this; have := w.isLt; omega)
          rcases (hgood (emb z)).2.2.2 z rfl with ⟨z2, hz2, hlb2⟩ | h2' | ⟨hsnk', hα'⟩
          · have hlt_k : V - 1 - z.val < k := by have := z.isLt; omega
            obtain ⟨m', hm1, hmα, hmr, hml⟩ := ih (V - 1 - z.val) hlt_k z rfl ⟨z2, hz2, hlb2⟩
            refine ⟨m' + 1, by omega, ?_, ?_, by omega⟩
            · rw [pow_succ, Equiv.Perm.mul_apply, hz, hmα]
            · intro r hr; cases r with
              | zero => exact ⟨w, rfl, by omega⟩
              | succ r' =>
                  obtain ⟨u', hu', hul⟩ := hmr r' (by omega)
                  refine ⟨u', ?_, by omega⟩
                  rw [pow_succ, Equiv.Perm.mul_apply, hz, hu']
          · exact absurd h2' hz_not_u2
          · refine ⟨2, by omega, ?_, ?_, by
                rw [hsnk'] at hlayz; dsimp only [UniformSimpleABP.snkVert] at hlayz
                rw [B.hSnk] at hlayz; omega⟩
            · rw [pow_two, Equiv.Perm.mul_apply, hz, hα']
            · intro r hr; cases r with
              | zero => exact ⟨w, rfl, by omega⟩
              | succ r' =>
                  have hr0 : r' = 0 := by omega
                  subst hr0; exact ⟨z, by simpa using hz, hlayz⟩
      intro w hw; exact hInd (V - 1 - w.val) w rfl hw
    -- At `p L` (layer `L`), `σ (emb (p L))` must be `α`, hence `p L = snkVert`:
    have hpL_snk : p ⟨L, Nat.lt_succ_self L⟩ = B.snkVert ∧ σ (emb (p ⟨L, Nat.lt_succ_self L⟩)) = α := by
      let u := p ⟨L, Nat.lt_succ_self L⟩
      have hnot_u2 : σ (emb u) ≠ u2 u := by
        intro h2
        rcases (hgood (u3 u)).2.2.1 u rfl with h32 | h3e
        · exact absurd (σ.injective (h32.trans h2.symm))
            (by intro h; have := congrArg Fin.val h; dsimp [emb, u3] at this; have := u.isLt; omega)
        · have hLpos := B.hlen
          have hprev := (hps ⟨L - 1, by omega⟩).1
          have hsc : (⟨L - 1, by omega⟩ : Fin L).succ = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext (by dsimp; omega)
          rw [hsc] at hprev
          exact absurd (σ.injective (h3e.trans hprev.symm))
            (by intro h; have := congrArg Fin.val h; dsimp [emb, u3] at this
                have := (p (⟨L - 1, by omega⟩ : Fin L).castSucc).isLt; omega)
      rcases (hgood (emb u)).2.2.2 u rfl with ⟨v, hv, hlbl⟩ | h2 | ⟨hsnk, hα⟩
      · exfalso
        obtain ⟨m, hm1, hmα, hmr, hml⟩ := hWalkToAlpha u ⟨v, hv, hlbl⟩
        have hm2 : 2 ≤ m := by
          by_contra hm_lt; have hm1' : m = 1 := by omega
          subst hm1'; rw [pow_one] at hmα
          have := congrArg Fin.val (hv.symm.trans hmα); dsimp [emb, α] at this; have := v.isLt; omega
        have huL : B.layer u = L := hpl ⟨L, Nat.lt_succ_self L⟩
        omega
      · exact absurd h2 hnot_u2
      · exact ⟨hsnk, hα⟩
    -- Power step along `p`:
    have hp_pow : ∀ k (hk : k ≤ L), (σ ^ k) (emb (p 0)) = emb (p ⟨k, by omega⟩) := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
          intro hk
          rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
          exact (hps ⟨k, by omega⟩).1
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0, hpL_snk.1, fun t => (hps t).2⟩, ?_⟩
    have ⟨_, hinj⟩ := B.validPath_layer_and_inj p hp0 (fun t => (hps t).2)
    have happ := lem7FullPerm_apply p hinj
    -- Every `u : Fin V` outside `range p` satisfies `σ (emb u) = u2 u`:
    have hoff_eq : ∀ u : Fin V, (∀ t : Fin (L + 1), p t ≠ u) → σ (emb u) = u2 u := by
      intro u hu
      rcases (hgood (emb u)).2.2.2 u rfl with ⟨v, hv, hlbl⟩ | h2 | ⟨hsnk, hα⟩
      · exfalso
        obtain ⟨m, hm1, hmα, hmr, hml⟩ := hWalkToAlpha u ⟨v, hv, hlbl⟩
        have hmL : m ≤ L + 1 := by omega
        have hstep1 : (σ ^ (L + 1 - m)) (emb (p 0)) = emb (p ⟨L + 1 - m, by omega⟩) := hp_pow _ (by omega)
        have hstep2 : (σ ^ m) (emb (p ⟨L + 1 - m, by omega⟩)) = α := by
          have hadd : m + (L + 1 - m) = L + 1 := by omega
          rw [← hstep1, ← Equiv.Perm.mul_apply, ← pow_add, hadd, pow_succ', Equiv.Perm.mul_apply,
            hp_pow L le_rfl, hpL_snk.2]
        have heq_emb : emb u = emb (p ⟨L + 1 - m, by omega⟩) :=
          (σ ^ m).injective (hmα.trans hstep2.symm)
        exact hu ⟨L + 1 - m, by omega⟩
          (Fin.ext (congrArg (Fin.val : Fin (3 * V + 1) → Nat) heq_emb.symm))
      · exact h2
      · exfalso
        have heq := σ.injective (hα.trans hpL_snk.2.symm)
        exact hu ⟨L, Nat.lt_succ_self L⟩
          (Fin.ext (congrArg (Fin.val : Fin (3 * V + 1) → Nat) heq.symm))
    apply Equiv.ext; intro x
    by_cases h1 : x.val < V
    · obtain ⟨u, hxu⟩ : ∃ u : Fin V, x = emb u := ⟨⟨x.val, h1⟩, Fin.ext rfl⟩
      rw [hxu]
      by_cases hon : ∃ t : Fin (L + 1), p t = u
      · obtain ⟨t, rfl⟩ := hon
        by_cases htL : t.val < L
        · have hteq : (⟨t.val, htL⟩ : Fin L).castSucc = t := Fin.ext rfl
          rw [← hteq, happ.2.1 ⟨t.val, htL⟩, (hps ⟨t.val, htL⟩).1]
        · have hteq : t = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext (by dsimp; have := t.isLt; omega)
          rw [hteq, happ.2.2.1, hpL_snk.2]
      · push Not at hon
        rw [(happ.2.2.2.2 u hon).1, hoff_eq u hon]
    · by_cases h2 : x.val < 2 * V
      · obtain ⟨u, hxu⟩ : ∃ u : Fin V, x = u2 u :=
          ⟨⟨x.val - V, by omega⟩, Fin.ext (by dsimp [u2]; omega)⟩
        rw [hxu, (hgood (u2 u)).2.1 u rfl]
        by_cases hon : ∃ t : Fin (L + 1), p t = u
        · obtain ⟨t, rfl⟩ := hon; exact (happ.2.2.2.1 t).1
        · push Not at hon; exact (happ.2.2.2.2 u hon).2.1
      · by_cases h3 : x.val < 3 * V
        · obtain ⟨u, hxu⟩ : ∃ u : Fin V, x = u3 u :=
            ⟨⟨x.val - 2 * V, by omega⟩, Fin.ext (by dsimp [u3]; omega)⟩
          rw [hxu]
          by_cases hon : ∃ t : Fin (L + 1), p t = u
          · obtain ⟨t, rfl⟩ := hon
            rw [(happ.2.2.2.1 t).2]
            rcases (hgood (u3 (p t))).2.2.1 (p t) rfl with h32 | h3e
            · exact h32.symm
            · exfalso
              cases ht : t.val with
              | zero =>
                  have ht0 : t = 0 := Fin.ext ht
                  have hα := (hgood α).1 rfl; rw [← hp0, ← ht0] at hα
                  exact absurd (σ.injective (h3e.trans hα.symm))
                    (by intro h; have := congrArg Fin.val h; dsimp [α, u3] at this; have := (p t).isLt; omega)
              | succ j =>
                  have hprev := (hps ⟨j, by omega⟩).1
                  have hsc : (⟨j, by omega⟩ : Fin L).succ = t := Fin.ext (by dsimp; omega)
                  rw [hsc] at hprev
                  exact absurd (σ.injective (h3e.trans hprev.symm))
                    (by intro h; have := congrArg Fin.val h; dsimp [emb, u3] at this
                        have := (p (⟨j, by omega⟩ : Fin L).castSucc).isLt; omega)
          · push Not at hon
            rw [(happ.2.2.2.2 u hon).2.2]
            rcases (hgood (u3 u)).2.2.1 u rfl with h32 | h3e
            · exfalso
              exact absurd (σ.injective (h32.trans (hoff_eq u hon).symm))
                (by intro h; have := congrArg Fin.val h; dsimp [emb, u3] at this; have := u.isLt; omega)
            · exact h3e.symm
        · have hxα : x = α := Fin.ext (by dsimp [α]; omega)
          rw [hxα, happ.1, (hgood α).1 rfl, hp0]
  · -- Weight × Sign agreement:
    intro p hp
    have hpc := (Finset.mem_filter.mp hp).2
    have ⟨_, hinj⟩ := B.validPath_layer_and_inj p hpc.1 hpc.2.2
    have happ := lem7FullPerm_apply p hinj
    rw [lem7FullPerm_sign p]; simp only [Units.val_one, Int.cast_one, one_mul]
    let pathVerts : Finset (Fin (3 * V + 1)) := Finset.univ.image (fun t : Fin L => emb (p t.castSucc))
    have hprod_rest : ∀ i ∈ (Finset.univ : Finset (Fin (3 * V + 1))),
        i ∉ pathVerts → M i (lem7FullPerm p i) = 1 := by
      intro i _ hnot
      by_cases h1 : i.val < V
      · obtain ⟨u, hiu⟩ : ∃ u : Fin V, i = emb u := ⟨⟨i.val, h1⟩, Fin.ext rfl⟩
        rw [hiu]
        by_cases hon : ∃ t : Fin (L + 1), p t = u
        · obtain ⟨t, rfl⟩ := hon
          have htL : t = ⟨L, Nat.lt_succ_self L⟩ := by
            by_contra hne
            have hne' : t.val ≠ L := fun h => hne (Fin.ext h)
            have hlt : t.val < L := by have := t.isLt; omega
            apply hnot; rw [Finset.mem_image]
            exact ⟨⟨t.val, hlt⟩, Finset.mem_univ _, hiu.symm⟩
          rw [htL, happ.2.2.1]
          dsimp only [M, Matrix.of_apply, lem7Matrix]
          have hsnkV : (emb (p ⟨L, Nat.lt_succ_self L⟩)).val = V - 1 := by
            dsimp [emb]; rw [hpc.2.1]; rfl
          have hVpos : 0 < B.numVerts := by have := B.hV; omega
          have h3V : ¬ (3 * B.numVerts < B.numVerts) := by omega
          simp [V, hsnkV, hVpos, h3V, PProjAtom.eval]
        · push Not at hon
          rw [(happ.2.2.2.2 u hon).1]
          dsimp only [M, Matrix.of_apply, lem7Matrix]
          have h1' : (emb u).val < V := u.isLt
          have h2' : ¬ ((u2 u).val < V) := by dsimp [u2]; omega
          simp [V, h1', h2', emb, u2, PProjAtom.eval]
      · by_cases h2 : i.val < 2 * V
        · obtain ⟨u, hiu⟩ : ∃ u : Fin V, i = u2 u :=
            ⟨⟨i.val - V, by omega⟩, Fin.ext (by dsimp [u2]; omega)⟩
          rw [hiu]
          have hstep : lem7FullPerm p (u2 u) = u3 u := by
            by_cases hon : ∃ t : Fin (L + 1), p t = u
            · obtain ⟨t, rfl⟩ := hon; exact (happ.2.2.2.1 t).1
            · push Not at hon; exact (happ.2.2.2.2 u hon).2.1
          rw [hstep]; dsimp only [M, Matrix.of_apply, lem7Matrix]
          have h1' : ¬ ((u2 u).val < V) := by dsimp [u2]; omega
          have h2' : (u2 u).val < 2 * V := by dsimp [u2]; have := u.isLt; omega
          have h3' : (u3 u).val = V + (u2 u).val := by dsimp [u2, u3]; omega
          simp [V, h1', h2', h3', PProjAtom.eval]
        · by_cases h3 : i.val < 3 * V
          · obtain ⟨u, hiu⟩ : ∃ u : Fin V, i = u3 u :=
              ⟨⟨i.val - 2 * V, by omega⟩, Fin.ext (by dsimp [u3]; omega)⟩
            rw [hiu]
            have hstep : lem7FullPerm p (u3 u) = u2 u ∨ lem7FullPerm p (u3 u) = emb u := by
              by_cases hon : ∃ t : Fin (L + 1), p t = u
              · obtain ⟨t, rfl⟩ := hon; exact Or.inl (happ.2.2.2.1 t).2
              · push Not at hon; exact Or.inr (happ.2.2.2.2 u hon).2.2
            dsimp only [M, Matrix.of_apply, lem7Matrix]
            have h1' : ¬ ((u3 u).val < V) := by dsimp [u3]; omega
            have h2' : ¬ ((u3 u).val < 2 * V) := by dsimp [u3]; omega
            have h3' : (u3 u).val < 3 * V := by dsimp [u3]; have := u.isLt; omega
            have hor : (lem7FullPerm p (u3 u)).val = (u3 u).val - V ∨
                (lem7FullPerm p (u3 u)).val = (u3 u).val - 2 * V := by
              rcases hstep with hs | hs
              · left; rw [hs]; dsimp [u2, u3]; omega
              · right; rw [hs]; dsimp [emb, u3]; omega
            simp [V, h1', h2', h3', hor, PProjAtom.eval]
          · have hiα : i = α := Fin.ext (by dsimp [α]; omega)
            rw [hiα, happ.1, hpc.1]
            dsimp only [M, Matrix.of_apply, lem7Matrix]
            have h1' : ¬ (α.val < V) := by dsimp [α]; have := B.hV; omega
            have h2' : ¬ (α.val < 2 * V) := by dsimp [α]; have := B.hV; omega
            have h3' : ¬ (α.val < 3 * V) := by dsimp [α]; omega
            simp [V, h1', h2', h3', UniformSimpleABP.srcVert, PProjAtom.eval]
    rw [← Finset.prod_subset (Finset.subset_univ pathVerts) hprod_rest]
    dsimp only [UniformSimpleABP.pathWeight]
    refine Finset.prod_bij (fun t _ => emb (p t.castSucc))
      (fun t _ => Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
      (fun t₁ _ t₂ _ h =>
        Fin.castSucc_injective L (hinj (Fin.ext (congrArg (Fin.val : Fin (3 * V + 1) → Nat) h))))
      (fun i hi => by obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨t, Finset.mem_univ _, rfl⟩)
      (fun t _ => by
        rw [happ.2.1 t]; dsimp only [M, Matrix.of_apply, lem7Matrix, UniformSimpleABP.edgeWeight]
        have hu : (emb (p t.castSucc)).val < V := (p t.castSucc).isLt
        have hv : (emb (p t.succ)).val < V := (p t.succ).isLt
        rw [dite_eq_left hu, dite_eq_left hv]
        have heq1 : (⟨(emb (p t.castSucc)).val, hu⟩ : Fin V) = p t.castSucc := Fin.ext rfl
        have heq2 : (⟨(emb (p t.succ)).val, hv⟩ : Fin V) = p t.succ := Fin.ext rfl
        rw [heq1, heq2]
        cases B.edgeLabel (p t.castSucc) (p t.succ) <;> simp [PProjAtom.eval])

/-- **`CL24 Lemma 7` (`cl24_lem7_detAvoid_one_vbp_complete`):**
Over every commutative ring `[CommRing R]`, `Det^{≠ 1}_n` is `VBP`-complete under Valiant
`p`-projections (`detAvoidFamily_one_inVBP` + loop-free 3-vertex gadget `lem7Matrix`). -/
theorem cl24_lem7_detAvoid_one_vbp_complete (R : Type) [CommRing R] :
    IsVBPComplete R (detAvoidFamily R 1) := by
  refine ⟨detAvoidFamily_one_inVBP R, fun P hP => ?_⟩
  obtain ⟨hv, A, cs, ks, hwf, hsz, hev⟩ := hP
  let B (n : Nat) : UniformSimpleABP R (P.numVars n) := abpToUniformSimple (A n) 1
  let m (n : Nat) : Nat := 3 * (B n).numVerts + 1
  let σ (n : Nat) (idx : Fin ((detAvoidFamily R 1).numVars (m n))) : PProjAtom R (P.numVars n) :=
    have hmpos : 0 < m n := Nat.succ_pos _
    lem7Matrix (B n) ⟨idx.val / m n, Nat.div_lt_of_lt_mul idx.isLt⟩
      ⟨idx.val % m n, Nat.mod_lt _ hmpos⟩
  refine ⟨m, σ, ?_, fun {S} _ ι n x => ?_⟩
  · refine ⟨9 * (cs + 1) ^ 2 + 20, 2 * ks + 1, fun n => ?_⟩
    have hsp := (abpToUniformSimple_spec (A n) 1 (hwf n)).2.1
    have hA : (A n).numVerts + (A n).edges.length + 1 ≤ cs * (n + 2) ^ ks := hsz n
    have hpow1 : 1 ≤ (n + 2) ^ ks := Nat.one_le_pow _ _ (by omega)
    have hV1 : 2 * (A n).numVerts + 1 + 2 ≤ 2 * (cs + 1) * (n + 2) ^ ks := by
      have : 2 * (cs + 1) * (n + 2) ^ ks = 2 * (cs * (n + 2) ^ ks) + 2 * (n + 2) ^ ks := by ring
      omega
    have hE1 : (A n).edges.length + 1 ≤ (cs + 1) * (n + 2) ^ ks := by
      have : (cs + 1) * (n + 2) ^ ks = cs * (n + 2) ^ ks + (n + 2) ^ ks := by ring
      omega
    have hmul : (2 * (A n).numVerts + 1 + 2) * ((A n).edges.length + 1) ≤
        2 * (cs + 1) ^ 2 * (n + 2) ^ (2 * ks) := by
      calc (2 * (A n).numVerts + 1 + 2) * ((A n).edges.length + 1)
          ≤ (2 * (cs + 1) * (n + 2) ^ ks) * ((cs + 1) * (n + 2) ^ ks) := Nat.mul_le_mul hV1 hE1
        _ = 2 * (cs + 1) ^ 2 * ((n + 2) ^ ks * (n + 2) ^ ks) := by ring
        _ = 2 * (cs + 1) ^ 2 * (n + 2) ^ (2 * ks) := by rw [← Nat.pow_add, show ks + ks = 2 * ks by omega]
    have hpow2 : (n + 2) ^ (2 * ks) ≤ (n + 2) ^ (2 * ks + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow0 : 1 ≤ (n + 2) ^ (2 * ks + 1) := Nat.one_le_pow _ _ (by omega)
    have hm_le : m n ≤ 6 * (cs + 1) ^ 2 * (n + 2) ^ (2 * ks) + 4 := by
      have h6 : 6 * (cs + 1) ^ 2 * (n + 2) ^ (2 * ks) =
          3 * (2 * (cs + 1) ^ 2 * (n + 2) ^ (2 * ks)) := by ring
      dsimp only [m, B]; omega
    have hfin : 6 * (cs + 1) ^ 2 * (n + 2) ^ (2 * ks) + 4 ≤
        (9 * (cs + 1) ^ 2 + 20) * (n + 2) ^ (2 * ks + 1) := by
      have h1 : 6 * (cs + 1) ^ 2 * (n + 2) ^ (2 * ks) ≤ 6 * (cs + 1) ^ 2 * (n + 2) ^ (2 * ks + 1) :=
        Nat.mul_le_mul_left _ hpow2
      have h2 : (9 * (cs + 1) ^ 2 + 20) * (n + 2) ^ (2 * ks + 1) =
          9 * (cs + 1) ^ 2 * (n + 2) ^ (2 * ks + 1) + 20 * (n + 2) ^ (2 * ks + 1) := by ring
      have : 6 * (cs + 1) ^ 2 * (n + 2) ^ (2 * ks + 1) ≤ 9 * (cs + 1) ^ 2 * (n + 2) ^ (2 * ks + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    exact hm_le.trans hfin
  · dsimp only [detAvoidFamily]
    have hmat : (Matrix.of fun i j : Fin (m n) => (σ n (flatMatIdx i j)).eval ι x) =
        Matrix.of fun i j : Fin (m n) => (lem7Matrix (B n) i j).eval ι x := by
      ext i j; dsimp only [Matrix.of_apply, σ, flatMatIdx]
      have hmpos : 0 < m n := Nat.succ_pos _
      have hdiv : (i.val * m n + j.val) / m n = i.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hmpos,
          Nat.div_eq_of_lt j.isLt, Nat.zero_add]
      have hmod : (i.val * m n + j.val) % m n = j.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
      congr 1; apply congrArg₂ (lem7Matrix (B n)) (Fin.ext hdiv) (Fin.ext hmod)
    rw [hmat, lem7_detAvoid_one_eq_evalRing (B n) ι x,
      (abpToUniformSimple_spec (A n) 1 (hwf n)).2.2 ι x, hev ι n x]

end PNP.CL24MonotoneClosureHierarchyTheorem
