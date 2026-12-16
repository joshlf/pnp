/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.RationalPolyhedronBitSizeCore
import PNP.FaenzaK08OrbitopeDigraphCore
import Mathlib.Tactic.NormNum

/-!
# Compact Extended Formulations for Packing and Partitioning Orbitopes

This module formalizes Section 3 (`Sections 3.1, 3.2, 3.3`) of Yuri Faenza and Volker Kaibel,
*"Extended Formulations for Packing and Partitioning Orbitopes"*, *Mathematics of Operations
Research* **34**(3):686–697 (2009), `doi:10.1287/moor.1090.0392`, `arXiv:0806.0233v1`, strictly
over `ℚ`/`ℤ`/`ℕ` anchored directly on `PNP.RationalPolyhedronBitSizeCore` (`IsRationalPolyhedron`,
`IsIntegerPolyhedron`, `farkas_homogeneous_iff`) and `PNP.FaenzaK08OrbitopeDigraphCore`:

1. **Rational Polyhedral & Farkas Integrality Bridge (`Section 1`):**
   - Packages finite rational linear inequality lists into `IsRationalPolyhedron`
     (`isRationalPolyhedron_of_list`) and proves `mem_convexHull_of_linear_max` and
     `isIntegerPolyhedron_of_linear_opt` directly from `farkas_homogeneous_iff` without any
     real-analytic separation or total-unimodularity black boxes.
   - Establishes `IsIntegerPolyhedron` for the unit `s-t`-flow polytope `F_{p,q}` via
     `dpBestPath_is_optimal`.
2. **Extended Formulation `P_{p,q}` and Integrality (`Section 2`, `Theorem 4`, `[FaenzaK08-E1]`):**
   - Defines `P_{p,q}` via constraints `(5)` and `(6)`, constructs the repaired prefix-maximum
     vector `rowPrefixMax` (`β_{q(i)} := max{0, c_{i,1}, ..., c_{i,q(i)}} ≥ 0`, fixing the
     all-negative-objective failure `[FaenzaK08-E1]`), proves Claims `(1)` and `(2)` using
     `lemma5_suffix_sum` and `remark3_col_eq_bar`, and derives `Theorem 4`
     (`IsIntegerPolyhedron P_{p,q}`).
3. **Orthogonal Projection, Partitioning Face, and `O(pq)` Optimization (`Section 3`,
   `Theorem 6`, `Corollaries 7, 8, 9`, `[FaenzaK08-E2]`):**
   - Constructs the repaired active-column trajectory `activeColCount` (`r(i)`, fixing the
     multi-one-column path failure `[FaenzaK08-E2]`), proves `Theorem 6`
     (`proj_x(P_{p,q}) = O^{\le}_{p,q}`), and establishes `Corollary 7` (`O(pq)`-size exact DP
     optimization over `O^{\le}_{p,q}`), `Corollary 8` (`proj_x(P^{=}_{p,q}) = O^{=}_{p,q}` and
     integrality of `P^{=}_{p,q}`), and `Corollary 9` (`O(pq)`-size exact DP optimization over
     `O^{=}_{p,q}` via positive row-constant shifting).
4. **Compact Formulation `P^{comp}_{p,q}` and Exact Size/Sparsity Bounds (`Section 4`,
   `Theorem 10`, `[FaenzaK08-E3]`, `[FaenzaK08-P2-1]`):**
   - Defines `P^{comp}_{p,q}` by `(14)–(19)` and the repaired partitioning face
     `P^{comp,=}_{p,q} = {(z, w) ∈ P^{comp}_{p,q} : ∀ i ∈ [p], z_{i,1} = 1}` (`[FaenzaK08-E3]`),
     proves the exact linear bijection `(x, y) ↔ (z, w)` with `P_{p,q}`, proves `Theorem 10`
     (projection and integrality of both `P^{comp}_{p,q}` and `P^{comp,=}_{p,q}`), and proves the
     sharp variable, constraint, and nonzero counts (`≤ 2pq` vars [strict `< 2pq` iff `q ≥ 2`],
     `≤ 4pq` constraints excl. `(19)` [strict `< 4pq` iff `q ≥ 2`], `< 4pq` non-nonnegativity
     constraints, and `< 10pq` nonzeros everywhere, `[FaenzaK08-P2-1]`).
-/

set_option autoImplicit false

open scoped BigOperators Matrix
open PNP.RationalPolyhedronBitSizeCore
open PNP.FaenzaK08OrbitopeDigraphCore

namespace PNP.FaenzaK08ExtendedFormulationCore

/-! ## Section 1: Rational Polyhedra, Farkas Integrality Bridge, and Coordinate Encodings -/

section PolyhedralBridge

/-- A single rational affine linear inequality `coeff ⬝ᵥ x ≤ rhs` in `ℚ^d`. -/
structure LinIneq (d : ℕ) where
  coeff : Fin d → ℚ
  rhs : ℚ

/-- A finite list of rational affine inequalities defines a rational polyhedron in the exact sense
of `PNP.RationalPolyhedronBitSizeCore.IsRationalPolyhedron`. -/
theorem isRationalPolyhedron_of_list {d : ℕ} (L : List (LinIneq d)) :
    IsRationalPolyhedron {x : Fin d → ℚ | ∀ ineq ∈ L, ineq.coeff ⬝ᵥ x ≤ ineq.rhs} := by
  refine ⟨L.length, Matrix.of (fun i => (L.get i).coeff), fun i => (L.get i).rhs, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h i
    exact h (L.get i) (List.get_mem L i)
  · intro h ineq hineq
    rcases List.mem_iff_get.mp hineq with ⟨i, rfl⟩
    exact h i

/-- Every rational polyhedron is convex over `ℚ`. -/
theorem isRationalPolyhedron_convex {d : ℕ} {P : Set (Fin d → ℚ)} (hP : IsRationalPolyhedron P) :
    Convex ℚ P := by
  rcases hP with ⟨m, A, b, rfl⟩
  intro u hu v hv a b0 ha hb hab i
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have h1 : a * (A *ᵥ u) i ≤ a * b i := mul_le_mul_of_nonneg_left (hu i) ha
  have h2 : b0 * (A *ᵥ v) i ≤ b0 * b i := mul_le_mul_of_nonneg_left (hv i) hb
  have h3 : a * b i + b0 * b i = b i := by
    calc a * b i + b0 * b i = (a + b0) * b i := by ring
      _ = b i := by rw [hab, one_mul]
  linarith

/-- **Farkas convex-hull characterization over `ℚ` (zero `Real` separation).** If a finite family
`v : Fin k → Fin d → ℚ` dominates `z0` under every linear functional `c : Fin d → ℚ`, then
`z0 ∈ convexHull ℚ (Set.range v)`. -/
theorem mem_convexHull_of_linear_max {k d : ℕ} (v : Fin k → Fin d → ℚ) (z0 : Fin d → ℚ)
    (hopt : ∀ c : Fin d → ℚ, ∃ r : Fin k, c ⬝ᵥ z0 ≤ c ⬝ᵥ v r) :
    z0 ∈ convexHull ℚ (Set.range v) := by
  let M : Matrix (Fin k) (Fin (d + 1)) ℚ :=
    Matrix.of fun r => Fin.cons (-1 : ℚ) (v r)
  let c0 : Fin (d + 1) → ℚ := Fin.cons (-1 : ℚ) z0
  have himp : ∀ u : Fin (d + 1) → ℚ, M *ᵥ u ≤ 0 → c0 ⬝ᵥ u ≤ 0 := by
    intro u hu
    obtain ⟨r, hr⟩ := hopt (tailVec u)
    have hmr := hu r
    simp only [M, Matrix.mulVec, Matrix.of_apply, Pi.zero_apply] at hmr
    rw [dotProduct_cons_split] at hmr
    simp only [Fin.cons_zero, neg_one_mul] at hmr
    have htail_vr : tailVec (Fin.cons (-1 : ℚ) (v r)) = v r := funext fun _ => rfl
    rw [htail_vr] at hmr
    rw [dotProduct_cons_split]
    simp only [c0, Fin.cons_zero, neg_one_mul]
    have htail_z0 : tailVec (Fin.cons (-1 : ℚ) z0) = z0 := funext fun _ => rfl
    rw [htail_z0]
    have hcomm1 : v r ⬝ᵥ tailVec u = tailVec u ⬝ᵥ v r := dotProduct_comm _ _
    have hcomm2 : z0 ⬝ᵥ tailVec u = tailVec u ⬝ᵥ z0 := dotProduct_comm _ _
    linarith
  obtain ⟨lam, hlam_nn, hlam_eq⟩ := (farkas_homogeneous_iff M c0).mp himp
  have hsum_one : ∑ r : Fin k, lam r = 1 := by
    have h0 := congrFun hlam_eq 0
    simp only [M, c0, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fin.cons_zero, neg_one_mul, Finset.sum_neg_distrib] at h0
    linarith
  have hcm_eq : Finset.univ.centerMass lam v = z0 := by
    ext j
    simp only [Finset.centerMass, hsum_one, inv_one, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, one_mul]
    have hj := congrFun hlam_eq j.succ
    simp only [M, c0, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fin.cons_succ] at hj
    rw [← hj]
    exact Finset.sum_congr rfl fun r _ => mul_comm (lam r) (v r j)
  rw [← hcm_eq]
  exact Finset.centerMass_mem_convexHull Finset.univ (fun r _ => hlam_nn r)
    (by linarith [hsum_one]) (fun r _ => Set.mem_range_self r)

/-- **Constructive integrality criterion via linear optimization.** If a rational polyhedron
`P ⊆ ℚ^d` has a finite family `v : Fin k → Fin d → ℚ` of integer points in `P` such that every
linear objective `c ∈ ℚ^d` is maximized over `P` at some `v r`, then `IsIntegerPolyhedron P`. -/
theorem isIntegerPolyhedron_of_linear_opt {d k : ℕ} {P : Set (Fin d → ℚ)}
    (hP : IsRationalPolyhedron P) (v : Fin k → Fin d → ℚ)
    (hv : ∀ r : Fin k, v r ∈ P ∩ integerPoints d)
    (hopt : ∀ c : Fin d → ℚ, ∃ r : Fin k, ∀ z ∈ P, c ⬝ᵥ z ≤ c ⬝ᵥ v r) :
    IsIntegerPolyhedron P := by
  refine ⟨hP, Set.Subset.antisymm ?_ ?_⟩
  · exact convexHull_min Set.inter_subset_left (isRationalPolyhedron_convex hP)
  · intro z hz
    have hmem : z ∈ convexHull ℚ (Set.range v) :=
      mem_convexHull_of_linear_max v z fun c => by
        obtain ⟨r, hr⟩ := hopt c
        exact ⟨r, hr z hz⟩
    have hsub : Set.range v ⊆ P ∩ integerPoints d := by
      rintro _ ⟨r, rfl⟩
      exact hv r
    exact convexHull_mono hsub hmem

/-- Every `{0, 1}`-valued vector in `ℚ^d` lies in `integerPoints d`. -/
theorem binary_mem_integerPoints {d : ℕ} {z : Fin d → ℚ} (hbin : ∀ i, z i = 0 ∨ z i = 1) :
    z ∈ integerPoints d := by
  refine ⟨fun i => if z i = 1 then 1 else 0, ?_⟩
  ext i
  rcases hbin i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Coordinate equivalence `Idx p q ≃ Fin (Fintype.card (Idx p q))`. -/
noncomputable def idxFinEquiv (p q : ℕ) : Idx p q ≃ Fin (Fintype.card (Idx p q)) :=
  Fintype.equivFin (Idx p q)

/-- Coordinate equivalence `Arc p q ≃ Fin (Fintype.card (Arc p q))`. -/
noncomputable def arcFinEquiv (p q : ℕ) : Arc p q ≃ Fin (Fintype.card (Arc p q)) :=
  Fintype.equivFin (Arc p q)

/-- Linear equivalence packing `Idx p q → ℚ` into `Fin (Fintype.card (Idx p q)) → ℚ`. -/
noncomputable def packIdx (p q : ℕ) :
    (Idx p q → ℚ) ≃ₗ[ℚ] (Fin (Fintype.card (Idx p q)) → ℚ) :=
  LinearEquiv.funCongrLeft ℚ ℚ (idxFinEquiv p q).symm

/-- Linear equivalence packing `Arc p q → ℚ` into `Fin (Fintype.card (Arc p q)) → ℚ`. -/
noncomputable def packArc (p q : ℕ) :
    (Arc p q → ℚ) ≃ₗ[ℚ] (Fin (Fintype.card (Arc p q)) → ℚ) :=
  LinearEquiv.funCongrLeft ℚ ℚ (arcFinEquiv p q).symm

/-- Linear equivalence packing `(x, y) ∈ ℚ^{I_{p,q}} × ℚ^{A_{p,q}}` into `ℚ^{|I| + |A|}`. -/
noncomputable def packPair (p q : ℕ) :
    ((Idx p q → ℚ) × (Arc p q → ℚ)) ≃ₗ[ℚ]
      (Fin (Fintype.card (Idx p q) + Fintype.card (Arc p q)) → ℚ) :=
  (LinearEquiv.sumArrowLequivProdArrow (Idx p q) (Arc p q) ℚ ℚ).symm.trans
    (LinearEquiv.funCongrLeft ℚ ℚ
      ((Equiv.sumCongr (idxFinEquiv p q) (arcFinEquiv p q)).trans finSumFinEquiv).symm)

/-- Linear equivalence packing `(z, w) ∈ ℚ^{I_{p,q}} × ℚ^{I_{p,q}}` into `ℚ^{|I| + |I|}`. -/
noncomputable def packCompact (p q : ℕ) :
    ((Idx p q → ℚ) × (Idx p q → ℚ)) ≃ₗ[ℚ]
      (Fin (Fintype.card (Idx p q) + Fintype.card (Idx p q)) → ℚ) :=
  (LinearEquiv.sumArrowLequivProdArrow (Idx p q) (Idx p q) ℚ ℚ).symm.trans
    (LinearEquiv.funCongrLeft ℚ ℚ
      ((Equiv.sumCongr (idxFinEquiv p q) (idxFinEquiv p q)).trans finSumFinEquiv).symm)

/-- Helper: evaluate `packPair` at an `Idx` coordinate. -/
private theorem packPair_apply_inl {p q : ℕ} (xy : (Idx p q → ℚ) × (Arc p q → ℚ)) (e : Idx p q) :
    packPair p q xy (((Equiv.sumCongr (idxFinEquiv p q) (arcFinEquiv p q)).trans finSumFinEquiv)
      (Sum.inl e)) = xy.1 e := by
  simp [packPair]; rfl

/-- Helper: evaluate `packPair` at an `Arc` coordinate. -/
private theorem packPair_apply_inr {p q : ℕ} (xy : (Idx p q → ℚ) × (Arc p q → ℚ)) (a : Arc p q) :
    packPair p q xy (((Equiv.sumCongr (idxFinEquiv p q) (arcFinEquiv p q)).trans finSumFinEquiv)
      (Sum.inr a)) = xy.2 a := by
  simp [packPair]; rfl

/-- Helper: reduce an `if` whose condition holds without deprecated `if_pos`. -/
private theorem ite_of_pos {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

/-- Helper: reduce an `if` whose condition fails without deprecated `if_neg`. -/
private theorem ite_of_neg {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-- Dot product under `packArc` matches sum over `Arc p q`. -/
theorem dotProduct_packArc {p q : ℕ} (w y : Arc p q → ℚ) :
    packArc p q w ⬝ᵥ packArc p q y = ∑ a : Arc p q, w a * y a := by
  simp only [dotProduct, packArc, LinearEquiv.funCongrLeft_apply]
  exact Equiv.sum_comp (arcFinEquiv p q).symm fun a => w a * y a

/-- Dot product under `packPair` splits into sum over `Idx p q` plus sum over `Arc p q`. -/
theorem dotProduct_packPair {p q : ℕ} (cx x : Idx p q → ℚ) (cy y : Arc p q → ℚ) :
    packPair p q (cx, cy) ⬝ᵥ packPair p q (x, y) =
      (∑ e : Idx p q, cx e * x e) + ∑ a : Arc p q, cy a * y a := by
  let eEquiv : (Idx p q ⊕ Arc p q) ≃ Fin (Fintype.card (Idx p q) + Fintype.card (Arc p q)) :=
    (Equiv.sumCongr (idxFinEquiv p q) (arcFinEquiv p q)).trans finSumFinEquiv
  have hcomp :
      packPair p q (cx, cy) ⬝ᵥ packPair p q (x, y) =
        ∑ s : Idx p q ⊕ Arc p q,
          (Sum.elim cx cy s) * (Sum.elim x y s) := by
    simp only [dotProduct]
    exact Equiv.sum_comp eEquiv.symm fun s => Sum.elim cx cy s * Sum.elim x y s
  rw [hcomp, Fintype.sum_sum_type]
  rfl

/-- Dot product under `packIdx` matches sum over `Idx p q`. -/
theorem dotProduct_packIdx {p q : ℕ} (c x : Idx p q → ℚ) :
    packIdx p q c ⬝ᵥ packIdx p q x = ∑ e : Idx p q, c e * x e := by
  simp only [dotProduct, packIdx, LinearEquiv.funCongrLeft_apply]
  exact Equiv.sum_comp (idxFinEquiv p q).symm fun e => c e * x e

/-- Dot product under `packCompact` splits into sum over `z` plus sum over `w`. -/
theorem dotProduct_packCompact {p q : ℕ} (cz z cw w : Idx p q → ℚ) :
    packCompact p q (cz, cw) ⬝ᵥ packCompact p q (z, w) =
      (∑ e : Idx p q, cz e * z e) + ∑ e : Idx p q, cw e * w e := by
  let eEquiv : (Idx p q ⊕ Idx p q) ≃ Fin (Fintype.card (Idx p q) + Fintype.card (Idx p q)) :=
    (Equiv.sumCongr (idxFinEquiv p q) (idxFinEquiv p q)).trans finSumFinEquiv
  have hcomp :
      packCompact p q (cz, cw) ⬝ᵥ packCompact p q (z, w) =
        ∑ s : Idx p q ⊕ Idx p q,
          (Sum.elim cz cw s) * (Sum.elim z w s) := by
    simp only [dotProduct]
    exact Equiv.sum_comp eEquiv.symm fun s => Sum.elim cz cw s * Sum.elim z w s
  rw [hcomp, Fintype.sum_sum_type]
  rfl

/-- A rational polyhedron defined by linear inequalities on `Arc p q → ℚ`: `F_{p,q}` is a rational
polyhedron (`IsRationalPolyhedron`). -/
theorem unitFlow_isRationalPolyhedron {p q : ℕ} (hpq : q ≤ p) :
    IsRationalPolyhedron (packArc p q '' UnitFlowPolytope hpq) := by
  let d := Fintype.card (Arc p q)
  let eA := arcFinEquiv p q
  let negUnit (a : Arc p q) : LinIneq d :=
    ⟨packArc p q (fun b => if b = a then -1 else 0), 0⟩
  let srcLe : LinIneq d := ⟨packArc p q (fun b => if b = Arc.source then 1 else 0), 1⟩
  let srcGe : LinIneq d := ⟨packArc p q (fun b => if b = Arc.source then -1 else 0), -1⟩
  let balLe (v : GridNode p q) : LinIneq d :=
    ⟨packArc p q (fun b =>
      (if b ∈ inArcsV (Vertex.grid v) then (1 : ℚ) else 0) -
      (if b ∈ outArcsV hpq (Vertex.grid v) then (1 : ℚ) else 0)), 0⟩
  let balGe (v : GridNode p q) : LinIneq d :=
    ⟨packArc p q (fun b =>
      (if b ∈ outArcsV hpq (Vertex.grid v) then (1 : ℚ) else 0) -
      (if b ∈ inArcsV (Vertex.grid v) then (1 : ℚ) else 0)), 0⟩
  let L : List (LinIneq d) :=
    (Finset.univ.toList.map negUnit) ++ [srcLe, srcGe] ++
      (Finset.univ.toList.map balLe) ++ (Finset.univ.toList.map balGe)
  have hset : packArc p q '' UnitFlowPolytope hpq =
      {z : Fin d → ℚ | ∀ ineq ∈ L, ineq.coeff ⬝ᵥ z ≤ ineq.rhs} := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩ ineq hineq
      simp only [L, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
        List.mem_cons, List.not_mem_nil, or_false] at hineq
      rcases hineq with ((⟨a, rfl⟩ | (rfl | rfl)) | ⟨v, rfl⟩) | ⟨v, rfl⟩
      · rw [dotProduct_packArc]
        have hsum : ∑ b : Arc p q, (if b = a then (-1 : ℚ) else 0) * y b = -y a := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hne; simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ a))
        rw [hsum]; linarith [hy.1 a]
      · rw [dotProduct_packArc]
        have hsum : ∑ b : Arc p q, (if b = Arc.source then (1 : ℚ) else 0) * y b = y Arc.source := by
          rw [Finset.sum_eq_single Arc.source]
          · simp
          · intro b _ hne; simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        rw [hsum]; linarith [hy.2.1]
      · rw [dotProduct_packArc]
        have hsum : ∑ b : Arc p q, (if b = Arc.source then (-1 : ℚ) else 0) * y b =
            -y Arc.source := by
          rw [Finset.sum_eq_single Arc.source]
          · simp
          · intro b _ hne; simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        rw [hsum]; linarith [hy.2.1]
      · rw [dotProduct_packArc]
        have hsum : ∑ b : Arc p q,
            ((if b ∈ inArcsV (Vertex.grid v) then (1 : ℚ) else 0) -
             (if b ∈ outArcsV hpq (Vertex.grid v) then (1 : ℚ) else 0)) * y b =
            (∑ b ∈ inArcsV (Vertex.grid v), y b) - ∑ b ∈ outArcsV hpq (Vertex.grid v), y b := by
          have h1 : ∑ b : Arc p q, (if b ∈ inArcsV (Vertex.grid v) then (1 : ℚ) else 0) * y b =
              ∑ b ∈ inArcsV (Vertex.grid v), y b := by
            have hc : ∑ b : Arc p q, (if b ∈ inArcsV (Vertex.grid v) then (1 : ℚ) else 0) * y b =
                ∑ b : Arc p q, if b ∈ inArcsV (Vertex.grid v) then y b else 0 :=
              Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
            rw [hc, ← Finset.sum_filter]
            have hf : (Finset.univ : Finset (Arc p q)).filter (fun b => b ∈ inArcsV (Vertex.grid v)) =
                inArcsV (Vertex.grid v) := by ext b; simp
            rw [hf]
          have h2 : ∑ b : Arc p q, (if b ∈ outArcsV hpq (Vertex.grid v) then (1 : ℚ) else 0) * y b =
              ∑ b ∈ outArcsV hpq (Vertex.grid v), y b := by
            have hc : ∑ b : Arc p q, (if b ∈ outArcsV hpq (Vertex.grid v) then (1 : ℚ) else 0) * y b =
                ∑ b : Arc p q, if b ∈ outArcsV hpq (Vertex.grid v) then y b else 0 :=
              Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
            rw [hc, ← Finset.sum_filter]
            have hf : (Finset.univ : Finset (Arc p q)).filter
                (fun b => b ∈ outArcsV hpq (Vertex.grid v)) = outArcsV hpq (Vertex.grid v) := by
              ext b; simp
            rw [hf]
          calc ∑ b : Arc p q,
              ((if b ∈ inArcsV (Vertex.grid v) then (1 : ℚ) else 0) -
               (if b ∈ outArcsV hpq (Vertex.grid v) then (1 : ℚ) else 0)) * y b
              = (∑ b : Arc p q, (if b ∈ inArcsV (Vertex.grid v) then (1 : ℚ) else 0) * y b) -
                (∑ b : Arc p q, (if b ∈ outArcsV hpq (Vertex.grid v) then (1 : ℚ) else 0) * y b) := by
                  rw [← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun b _ => by ring
            _ = (∑ b ∈ inArcsV (Vertex.grid v), y b) - ∑ b ∈ outArcsV hpq (Vertex.grid v), y b := by
                  rw [h1, h2]
        rw [hsum, hy.2.2 v, sub_self]
      · rw [dotProduct_packArc]
        have h1 : ∑ b : Arc p q, (if b ∈ inArcsV (Vertex.grid v) then (1 : ℚ) else 0) * y b =
            ∑ b ∈ inArcsV (Vertex.grid v), y b := by
          have hcongr : ∑ b : Arc p q, (if b ∈ inArcsV (Vertex.grid v) then (1 : ℚ) else 0) * y b =
              ∑ b : Arc p q, if b ∈ inArcsV (Vertex.grid v) then y b else 0 :=
            Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
          rw [hcongr, ← Finset.sum_filter]
          have hf : (Finset.univ : Finset (Arc p q)).filter (fun b => b ∈ inArcsV (Vertex.grid v)) =
              inArcsV (Vertex.grid v) := by ext b; simp
          rw [hf]
        have h2 : ∑ b : Arc p q, (if b ∈ outArcsV hpq (Vertex.grid v) then (1 : ℚ) else 0) * y b =
            ∑ b ∈ outArcsV hpq (Vertex.grid v), y b := by
          have hcongr : ∑ b : Arc p q,
              (if b ∈ outArcsV hpq (Vertex.grid v) then (1 : ℚ) else 0) * y b =
              ∑ b : Arc p q, if b ∈ outArcsV hpq (Vertex.grid v) then y b else 0 :=
            Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
          rw [hcongr, ← Finset.sum_filter]
          have hf : (Finset.univ : Finset (Arc p q)).filter
              (fun b => b ∈ outArcsV hpq (Vertex.grid v)) = outArcsV hpq (Vertex.grid v) := by
            ext b; simp
          rw [hf]
        have hsum : ∑ b : Arc p q,
            ((if b ∈ outArcsV hpq (Vertex.grid v) then (1 : ℚ) else 0) -
             (if b ∈ inArcsV (Vertex.grid v) then (1 : ℚ) else 0)) * y b =
            (∑ b ∈ outArcsV hpq (Vertex.grid v), y b) - ∑ b ∈ inArcsV (Vertex.grid v), y b := by
          calc _ = (∑ b : Arc p q, (if b ∈ outArcsV hpq (Vertex.grid v) then (1 : ℚ) else 0) * y b) -
                (∑ b : Arc p q, (if b ∈ inArcsV (Vertex.grid v) then (1 : ℚ) else 0) * y b) := by
                  rw [← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun b _ => by ring
            _ = _ := by rw [h1, h2]
        rw [hsum, hy.2.2 v, sub_self]
    · intro hz
      let y : Arc p q → ℚ := (packArc p q).symm z
      have hyz : packArc p q y = z := (packArc p q).apply_symm_apply z
      refine ⟨y, ?_, hyz⟩
      rw [← hyz] at hz
      have hmemL : ∀ ineq ∈ L, ineq.coeff ⬝ᵥ packArc p q y ≤ ineq.rhs := hz
      refine ⟨?_, ?_, ?_⟩
      · intro a
        have ha := hmemL (negUnit a) (by simp [L])
        rw [dotProduct_packArc] at ha
        have hsum : ∑ b : Arc p q, (if b = a then (-1 : ℚ) else 0) * y b = -y a := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hne; simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ a))
        linarith
      · have hle := hmemL srcLe (by simp [L])
        have hge := hmemL srcGe (by simp [L])
        rw [dotProduct_packArc] at hle hge
        have h1 : ∑ b : Arc p q, (if b = Arc.source then (1 : ℚ) else 0) * y b = y Arc.source := by
          rw [Finset.sum_eq_single Arc.source]
          · simp
          · intro b _ hne; simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        have h2 : ∑ b : Arc p q, (if b = Arc.source then (-1 : ℚ) else 0) * y b =
            -y Arc.source := by
          rw [Finset.sum_eq_single Arc.source]
          · simp
          · intro b _ hne; simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        linarith
      · intro v
        have hle := hmemL (balLe v) (by simp [L])
        have hge := hmemL (balGe v) (by simp [L])
        rw [dotProduct_packArc] at hle hge
        have h1 : ∑ b : Arc p q, (if b ∈ inArcsV (Vertex.grid v) then (1 : ℚ) else 0) * y b =
            ∑ b ∈ inArcsV (Vertex.grid v), y b := by
          have hc : ∑ b : Arc p q, (if b ∈ inArcsV (Vertex.grid v) then (1 : ℚ) else 0) * y b =
              ∑ b : Arc p q, if b ∈ inArcsV (Vertex.grid v) then y b else 0 :=
            Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
          rw [hc, ← Finset.sum_filter]
          have hf : (Finset.univ : Finset (Arc p q)).filter (fun b => b ∈ inArcsV (Vertex.grid v)) =
              inArcsV (Vertex.grid v) := by ext b; simp
          rw [hf]
        have h2 : ∑ b : Arc p q, (if b ∈ outArcsV hpq (Vertex.grid v) then (1 : ℚ) else 0) * y b =
            ∑ b ∈ outArcsV hpq (Vertex.grid v), y b := by
          have hc : ∑ b : Arc p q,
              (if b ∈ outArcsV hpq (Vertex.grid v) then (1 : ℚ) else 0) * y b =
              ∑ b : Arc p q, if b ∈ outArcsV hpq (Vertex.grid v) then y b else 0 :=
            Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
          rw [hc, ← Finset.sum_filter]
          have hf : (Finset.univ : Finset (Arc p q)).filter
              (fun b => b ∈ outArcsV hpq (Vertex.grid v)) = outArcsV hpq (Vertex.grid v) := by
            ext b; simp
          rw [hf]
        have hs1 : ∑ b : Arc p q,
            ((if b ∈ inArcsV (Vertex.grid v) then (1 : ℚ) else 0) -
             (if b ∈ outArcsV hpq (Vertex.grid v) then (1 : ℚ) else 0)) * y b =
            (∑ b ∈ inArcsV (Vertex.grid v), y b) - ∑ b ∈ outArcsV hpq (Vertex.grid v), y b := by
          calc _ = (∑ b : Arc p q, (if b ∈ inArcsV (Vertex.grid v) then (1 : ℚ) else 0) * y b) -
                (∑ b : Arc p q, (if b ∈ outArcsV hpq (Vertex.grid v) then (1 : ℚ) else 0) * y b) := by
                  rw [← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun b _ => by ring
            _ = _ := by rw [h1, h2]
        have hs2 : ∑ b : Arc p q,
            ((if b ∈ outArcsV hpq (Vertex.grid v) then (1 : ℚ) else 0) -
             (if b ∈ inArcsV (Vertex.grid v) then (1 : ℚ) else 0)) * y b =
            (∑ b ∈ outArcsV hpq (Vertex.grid v), y b) - ∑ b ∈ inArcsV (Vertex.grid v), y b := by
          calc _ = (∑ b : Arc p q, (if b ∈ outArcsV hpq (Vertex.grid v) then (1 : ℚ) else 0) * y b) -
                (∑ b : Arc p q, (if b ∈ inArcsV (Vertex.grid v) then (1 : ℚ) else 0) * y b) := by
                  rw [← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun b _ => by ring
            _ = _ := by rw [h1, h2]
        linarith
  rw [hset]
  exact isRationalPolyhedron_of_list L

/-- **Integrality of the unit `s-t`-flow polytope `F_{p,q}` (Section 3.1, zero TU black box).**
Proved directly from `dpBestPath_is_optimal` and `isIntegerPolyhedron_of_linear_opt`. -/
theorem unitFlow_isIntegerPolyhedron {p q : ℕ} (hpq : q ≤ p) :
    IsIntegerPolyhedron (packArc p q '' UnitFlowPolytope hpq) := by
  classical
  let BinFlow := {b : Arc p q → Bool // IsUnitFlow hpq (fun a => if b a then 1 else 0)}
  let k := Fintype.card BinFlow
  let eK : BinFlow ≃ Fin k := Fintype.equivFin BinFlow
  let v : Fin k → Fin (Fintype.card (Arc p q)) → ℚ :=
    fun r => packArc p q (fun a => if (eK.symm r).val a then 1 else 0)
  refine isIntegerPolyhedron_of_linear_opt (unitFlow_isRationalPolyhedron hpq) v ?_ ?_
  · intro r
    refine ⟨⟨_, (eK.symm r).property, rfl⟩, binary_mem_integerPoints fun i => ?_⟩
    change (if (eK.symm r).val ((arcFinEquiv p q).symm i) then (1 : ℚ) else 0) = 0 ∨
      (if (eK.symm r).val ((arcFinEquiv p q).symm i) then (1 : ℚ) else 0) = 1
    split_ifs <;> simp
  · intro c
    let w : Arc p q → ℚ := (packArc p q).symm c
    have hwc : packArc p q w = c := (packArc p q).apply_symm_apply c
    let P := dpBestPath w
    let b : Arc p q → Bool := fun a => decide (pathFlow P a = 1)
    have hb_eq : (fun a => if b a then (1 : ℚ) else 0) = pathFlow P := by
      ext a
      rcases pathFlow_zero_or_one P a with h0 | h1
      · simp [b, h0]
      · simp [b, h1]
    have hb_flow : IsUnitFlow hpq (fun a => if b a then 1 else 0) := by
      rw [hb_eq]; exact pathFlow_isUnitFlow hpq P
    let r : Fin k := eK ⟨b, hb_flow⟩
    refine ⟨r, fun z hz => ?_⟩
    rcases hz with ⟨y, hy, rfl⟩
    rw [← hwc, dotProduct_packArc]
    have hvr : v r = packArc p q (pathFlow P) := by
      simp only [v, r, Equiv.symm_apply_apply]
      congr 1
    rw [hvr, dotProduct_packArc]
    exact dpBestPath_is_optimal hpq w hy

end PolyhedralBridge

/-! ## Section 2: Extended Formulation `P_{p,q}` and Theorem 4 (Integrality) -/

section PolytopePAndTheorem4

/-- **Defining system of `P_{p,q}` (Section 3.1, Eqs. (5) and (6)).**
`y ∈ F_{p,q}`, `y((i-1, j-1)↘) ≤ x_{i,j}`, and `x(bar_{i,j}) ≤ y(in^↘(col_{i,j}))`. -/
def InP {p q : ℕ} (hpq : q ≤ p) (x : Idx p q → ℚ) (y : Arc p q → ℚ) : Prop :=
  IsUnitFlow hpq y ∧
  (∀ e : Idx p q, y (Arc.diag e) ≤ x e) ∧
  (∀ e : Idx p q,
    ∑ e' ∈ barSet p q e.row e.col, x e' ≤ ∑ e' ∈ colSet p q e.row e.col, y (Arc.diag e'))

/-- **Extended formulation polytope `P_{p,q} ⊆ ℚ^{I_{p,q}} × ℚ^{A_{p,q}}`.** -/
def PolytopeP {p q : ℕ} (hpq : q ≤ p) : Set ((Idx p q → ℚ) × (Arc p q → ℚ)) :=
  {xy | InP hpq xy.1 xy.2}

/-- Every `(x, y) ∈ P_{p,q}` satisfies `0 ≤ x e ≤ 1` and `x(row_i) ≤ 1` (Section 3.1, p. 8). -/
theorem inP_bounds {p q : ℕ} {hpq : q ≤ p} {x : Idx p q → ℚ} {y : Arc p q → ℚ}
    (hxy : InP hpq x y) :
    (∀ e : Idx p q, 0 ≤ x e ∧ x e ≤ 1) ∧ (∀ i : ℕ, ∑ e ∈ rowSet p q i, x e ≤ 1) := by
  have hxnn : ∀ e : Idx p q, 0 ≤ x e := fun e => le_trans (hxy.1.1 (Arc.diag e)) (hxy.2.1 e)
  have hrow : ∀ i : ℕ, ∑ e ∈ rowSet p q i, x e ≤ 1 := by
    intro i
    by_cases hcond : 1 ≤ i ∧ i ≤ p ∧ 1 ≤ q
    · let e1 : Idx p q := ⟨i, 1, hcond.1, hcond.2.1, le_rfl, hcond.1, hcond.2.2⟩
      have h6 := hxy.2.2 e1
      rw [remark3_col_eq_bar hxy.1 e1] at h6
      have hbar : ∑ e ∈ rowSet p q i, x e = ∑ e ∈ barSet p q e1.row e1.col, x e := by
        rw [barSet_one_eq_rowSet]
      exact le_trans (hbar.le.trans h6) (flowOnBar_le_one hxy.1 i 1)
    · have hemp : rowSet p q i = ∅ := by
        ext e; simp only [mem_rowSet, Finset.notMem_empty, iff_false]
        intro hr
        apply hcond
        exact ⟨hr ▸ e.row_pos, hr ▸ e.row_le, le_trans e.col_pos e.col_le_q⟩
      simp [hemp]
  refine ⟨fun e => ⟨hxnn e, ?_⟩, hrow⟩
  calc x e ≤ ∑ e' ∈ rowSet p q e.row, x e' :=
        Finset.single_le_sum (fun u _ => hxnn u) (mem_rowSet.mpr rfl)
    _ ≤ 1 := hrow e.row

/-- Helper: indicator sum `∑ s, (if s ∈ S then 1 else 0) * f s = ∑ s ∈ S, f s`. -/
private theorem sum_ite_one_mul {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α)
    (f : α → ℚ) : (∑ a : α, (if a ∈ S then (1 : ℚ) else 0) * f a) = ∑ a ∈ S, f a := by
  have hc : (∑ a : α, (if a ∈ S then (1 : ℚ) else 0) * f a) =
      ∑ a : α, if a ∈ S then f a else 0 :=
    Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  rw [hc, ← Finset.sum_filter]
  have hf : (Finset.univ : Finset α).filter (fun a => a ∈ S) = S := by ext a; simp
  rw [hf]

/-- `P_{p,q}` (packed into `ℚ^{|I| + |A|}`) is a rational polyhedron. -/
theorem polytopeP_isRationalPolyhedron {p q : ℕ} (hpq : q ≤ p) :
    IsRationalPolyhedron (packPair p q '' PolytopeP hpq) := by
  let d := Fintype.card (Idx p q) + Fintype.card (Arc p q)
  let negArc (a : Arc p q) : LinIneq d :=
    ⟨packPair p q (0, fun b => if b = a then -1 else 0), 0⟩
  let srcLe : LinIneq d := ⟨packPair p q (0, fun b => if b = Arc.source then 1 else 0), 1⟩
  let srcGe : LinIneq d := ⟨packPair p q (0, fun b => if b = Arc.source then -1 else 0), -1⟩
  let balLe (v : GridNode p q) : LinIneq d :=
    ⟨packPair p q (0, fun b =>
      (if b ∈ inArcsV (Vertex.grid v) then (1 : ℚ) else 0) -
      (if b ∈ outArcsV hpq (Vertex.grid v) then (1 : ℚ) else 0)), 0⟩
  let balGe (v : GridNode p q) : LinIneq d :=
    ⟨packPair p q (0, fun b =>
      (if b ∈ outArcsV hpq (Vertex.grid v) then (1 : ℚ) else 0) -
      (if b ∈ inArcsV (Vertex.grid v) then (1 : ℚ) else 0)), 0⟩
  let eq5 (e : Idx p q) : LinIneq d :=
    ⟨packPair p q (fun e' => if e' = e then -1 else 0, fun b => if b = Arc.diag e then 1 else 0), 0⟩
  let eq6 (e : Idx p q) : LinIneq d :=
    ⟨packPair p q (
      fun e' => if e' ∈ barSet p q e.row e.col then 1 else 0,
      fun b => if b ∈ (colSet p q e.row e.col).image Arc.diag then -1 else 0), 0⟩
  let L : List (LinIneq d) :=
    (Finset.univ.toList.map negArc) ++ [srcLe, srcGe] ++
    (Finset.univ.toList.map balLe) ++ (Finset.univ.toList.map balGe) ++
    (Finset.univ.toList.map eq5) ++ (Finset.univ.toList.map eq6)
  have heval_eq5 : ∀ (e : Idx p q) (x : Idx p q → ℚ) (y : Arc p q → ℚ),
      (eq5 e).coeff ⬝ᵥ packPair p q (x, y) = y (Arc.diag e) - x e := by
    intro e x y
    rw [dotProduct_packPair]
    have hx : ∑ e' : Idx p q, (if e' = e then (-1 : ℚ) else 0) * x e' = -x e := by
      rw [Finset.sum_eq_single e]
      · simp
      · intro e' _ hne; simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ e))
    have hy : ∑ b : Arc p q, (if b = Arc.diag e then (1 : ℚ) else 0) * y b = y (Arc.diag e) := by
      rw [Finset.sum_eq_single (Arc.diag e)]
      · simp
      · intro b _ hne; simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    linarith
  have heval_eq6 : ∀ (e : Idx p q) (x : Idx p q → ℚ) (y : Arc p q → ℚ),
      (eq6 e).coeff ⬝ᵥ packPair p q (x, y) =
        (∑ e' ∈ barSet p q e.row e.col, x e') - ∑ e' ∈ colSet p q e.row e.col, y (Arc.diag e') := by
    intro e x y
    rw [dotProduct_packPair, sum_ite_one_mul]
    have hy : ∑ b : Arc p q,
        (if b ∈ (colSet p q e.row e.col).image Arc.diag then (-1 : ℚ) else 0) * y b =
        -(∑ e' ∈ colSet p q e.row e.col, y (Arc.diag e')) := by
      have hneg : ∑ b : Arc p q,
          (if b ∈ (colSet p q e.row e.col).image Arc.diag then (-1 : ℚ) else 0) * y b =
          -(∑ b : Arc p q,
            (if b ∈ (colSet p q e.row e.col).image Arc.diag then (1 : ℚ) else 0) * y b) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      rw [hneg, sum_ite_one_mul, Finset.sum_image (fun a _ b _ h => Arc.diag.inj h)]
    linarith
  have heval_bal : ∀ (v : GridNode p q) (x : Idx p q → ℚ) (y : Arc p q → ℚ),
      (balLe v).coeff ⬝ᵥ packPair p q (x, y) =
        (∑ b ∈ inArcsV (Vertex.grid v), y b) - ∑ b ∈ outArcsV hpq (Vertex.grid v), y b ∧
      (balGe v).coeff ⬝ᵥ packPair p q (x, y) =
        (∑ b ∈ outArcsV hpq (Vertex.grid v), y b) - ∑ b ∈ inArcsV (Vertex.grid v), y b := by
    intro v x y
    constructor
    · rw [dotProduct_packPair]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
      calc ∑ b : Arc p q,
          ((if b ∈ inArcsV (Vertex.grid v) then (1 : ℚ) else 0) -
           (if b ∈ outArcsV hpq (Vertex.grid v) then (1 : ℚ) else 0)) * y b
          = (∑ b : Arc p q, (if b ∈ inArcsV (Vertex.grid v) then (1 : ℚ) else 0) * y b) -
            (∑ b : Arc p q, (if b ∈ outArcsV hpq (Vertex.grid v) then (1 : ℚ) else 0) * y b) := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ => by ring
        _ = _ := by rw [sum_ite_one_mul, sum_ite_one_mul]
    · rw [dotProduct_packPair]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
      calc ∑ b : Arc p q,
          ((if b ∈ outArcsV hpq (Vertex.grid v) then (1 : ℚ) else 0) -
           (if b ∈ inArcsV (Vertex.grid v) then (1 : ℚ) else 0)) * y b
          = (∑ b : Arc p q, (if b ∈ outArcsV hpq (Vertex.grid v) then (1 : ℚ) else 0) * y b) -
            (∑ b : Arc p q, (if b ∈ inArcsV (Vertex.grid v) then (1 : ℚ) else 0) * y b) := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ => by ring
        _ = _ := by rw [sum_ite_one_mul, sum_ite_one_mul]
  have hset : packPair p q '' PolytopeP hpq =
      {z : Fin d → ℚ | ∀ ineq ∈ L, ineq.coeff ⬝ᵥ z ≤ ineq.rhs} := by
    ext z
    constructor
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩ ineq hineq
      simp only [L, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
        List.mem_cons, List.not_mem_nil, or_false] at hineq
      rcases hineq with ((((⟨a, rfl⟩ | (rfl | rfl)) | ⟨v, rfl⟩) | ⟨v, rfl⟩) | ⟨e, rfl⟩) | ⟨e, rfl⟩
      · rw [dotProduct_packPair]
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
        have hs : ∑ b : Arc p q, (if b = a then (-1 : ℚ) else 0) * y b = -y a := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hne; simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ a))
        linarith [hxy.1.1 a]
      · rw [dotProduct_packPair]
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
        have hs : ∑ b : Arc p q, (if b = Arc.source then (1 : ℚ) else 0) * y b = y Arc.source := by
          rw [Finset.sum_eq_single Arc.source]
          · simp
          · intro b _ hne; simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        linarith [hxy.1.2.1]
      · rw [dotProduct_packPair]
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
        have hs : ∑ b : Arc p q, (if b = Arc.source then (-1 : ℚ) else 0) * y b =
            -y Arc.source := by
          rw [Finset.sum_eq_single Arc.source]
          · simp
          · intro b _ hne; simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        linarith [hxy.1.2.1]
      · rw [(heval_bal v x y).1, hxy.1.2.2 v, sub_self]
      · rw [(heval_bal v x y).2, hxy.1.2.2 v, sub_self]
      · rw [heval_eq5 e x y]; linarith [hxy.2.1 e]
      · rw [heval_eq6 e x y]; linarith [hxy.2.2 e]
    · intro hz
      let xy := (packPair p q).symm z
      have hxyz : packPair p q xy = z := (packPair p q).apply_symm_apply z
      refine ⟨xy, ?_, hxyz⟩
      rw [← hxyz] at hz
      rcases xy with ⟨x, y⟩
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · intro a
        have ha := hz (negArc a) (by simp [L])
        rw [dotProduct_packPair] at ha
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at ha
        have hs : ∑ b : Arc p q, (if b = a then (-1 : ℚ) else 0) * y b = -y a := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hne; simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ a))
        linarith
      · have hle := hz srcLe (by simp [L])
        have hge := hz srcGe (by simp [L])
        rw [dotProduct_packPair] at hle hge
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at hle hge
        have h1 : ∑ b : Arc p q, (if b = Arc.source then (1 : ℚ) else 0) * y b = y Arc.source := by
          rw [Finset.sum_eq_single Arc.source]
          · simp
          · intro b _ hne; simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        have h2 : ∑ b : Arc p q, (if b = Arc.source then (-1 : ℚ) else 0) * y b =
            -y Arc.source := by
          rw [Finset.sum_eq_single Arc.source]
          · simp
          · intro b _ hne; simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        linarith
      · intro v
        have hle := hz (balLe v) (by simp [L])
        have hge := hz (balGe v) (by simp [L])
        rw [(heval_bal v x y).1] at hle
        rw [(heval_bal v x y).2] at hge
        linarith
      · intro e
        have h5 := hz (eq5 e) (by simp [L])
        rw [heval_eq5 e x y] at h5
        linarith
      · intro e
        have h6 := hz (eq6 e) (by simp [L])
        rw [heval_eq6 e x y] at h6
        linarith
  rw [hset]
  exact isRationalPolyhedron_of_list L

/-- **Repaired row prefix maximum (`[FaenzaK08-E1]`):**
`rowPrefixMax cx i j = max{0, cx(i, 1), ..., cx(i, min(j, q(i)))}`, always nonnegative even when
all objective entries `cx` are strictly negative. -/
def rowPrefixMax {p q : ℕ} (cx : Idx p q → ℚ) (i : ℕ) : ℕ → ℚ
  | 0 => 0
  | j + 1 =>
      let prev := rowPrefixMax cx i j
      if h : 1 ≤ i ∧ i ≤ p ∧ 1 ≤ j + 1 ∧ j + 1 ≤ i ∧ j + 1 ≤ q then
        max prev (cx ⟨i, j + 1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
      else prev

/-- `0 ≤ rowPrefixMax cx i j` unconditionally (`[FaenzaK08-E1]` nonnegativity guarantee). -/
theorem rowPrefixMax_nonneg {p q : ℕ} (cx : Idx p q → ℚ) (i : ℕ) :
    ∀ j : ℕ, 0 ≤ rowPrefixMax cx i j
  | 0 => le_rfl
  | j + 1 => by
      dsimp only [rowPrefixMax]
      split_ifs
      · exact le_trans (rowPrefixMax_nonneg cx i j) (le_max_left _ _)
      · exact rowPrefixMax_nonneg cx i j

/-- Monotonicity of `rowPrefixMax cx i j` in `j`. -/
theorem rowPrefixMax_mono {p q : ℕ} (cx : Idx p q → ℚ) (i : ℕ) :
    ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → rowPrefixMax cx i j₁ ≤ rowPrefixMax cx i j₂ := by
  intro j₁ j₂ hle
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => exact le_rfl
  | succ k ih =>
    have hstep : rowPrefixMax cx i (j₁ + k) ≤ rowPrefixMax cx i (j₁ + k + 1) := by
      dsimp only [rowPrefixMax]
      split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    exact le_trans (ih (Nat.le_add_right j₁ k)) hstep

/-- Every entry `cx e` with `e.row = i` and `e.col ≤ j` is bounded above by `rowPrefixMax cx i j`. -/
theorem le_rowPrefixMax {p q : ℕ} (cx : Idx p q → ℚ) {i j : ℕ} (e : Idx p q)
    (hr : e.row = i) (hc : e.col ≤ j) : cx e ≤ rowPrefixMax cx i j := by
  have hAt : cx e ≤ rowPrefixMax cx i e.col := by
    obtain ⟨c', hc'⟩ := Nat.exists_eq_succ_of_ne_zero (by have := e.col_pos; omega : e.col ≠ 0)
    have hcond : 1 ≤ i ∧ i ≤ p ∧ 1 ≤ c' + 1 ∧ c' + 1 ≤ i ∧ c' + 1 ≤ q :=
      ⟨hr ▸ e.row_pos, hr ▸ e.row_le, by omega,
        by have := e.col_le_row; omega, by have := e.col_le_q; omega⟩
    rw [hc']
    dsimp only [rowPrefixMax]
    split_ifs
    have heq : (⟨i, c' + 1, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2⟩ :
        Idx p q) = e := Idx.ext hr.symm hc'.symm
    rw [heq]
    exact le_max_right _ _
  exact le_trans hAt (rowPrefixMax_mono cx i hc)

/-- Computable argmax witness for `rowPrefixMax cx i j`: returns `none` when `rowPrefixMax = 0`,
and `some e` with `e.row = i`, `e.col ≤ j`, and `cx e = rowPrefixMax cx i j > 0` otherwise. -/
def rowPrefixArgmax {p q : ℕ} (cx : Idx p q → ℚ) (i : ℕ) : ℕ → Option (Idx p q)
  | 0 => none
  | j + 1 =>
      let prev := rowPrefixMax cx i j
      if h : 1 ≤ i ∧ i ≤ p ∧ 1 ≤ j + 1 ∧ j + 1 ≤ i ∧ j + 1 ≤ q then
        let e : Idx p q := ⟨i, j + 1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
        if prev < cx e then some e else rowPrefixArgmax cx i j
      else rowPrefixArgmax cx i j

/-- Specification of `rowPrefixArgmax`: exact attainment of `rowPrefixMax`. -/
theorem rowPrefixArgmax_spec {p q : ℕ} (cx : Idx p q → ℚ) (i : ℕ) :
    ∀ j : ℕ, match rowPrefixArgmax cx i j with
      | none => rowPrefixMax cx i j = 0
      | some e => e.row = i ∧ e.col ≤ j ∧ cx e = rowPrefixMax cx i j ∧ 0 < cx e
  | 0 => rfl
  | j + 1 => by
      have ih := rowPrefixArgmax_spec cx i j
      dsimp only [rowPrefixArgmax, rowPrefixMax]
      split_ifs with h hlt
      · refine ⟨rfl, le_rfl, (max_eq_right (le_of_lt hlt)).symm,
          lt_of_le_of_lt (rowPrefixMax_nonneg cx i j) hlt⟩
      · rw [max_eq_left (not_lt.mp hlt)]
        cases hopt : rowPrefixArgmax cx i j with
        | none => rw [hopt] at ih; exact ih
        | some e =>
          rw [hopt] at ih
          exact ⟨ih.1, Nat.le_succ_of_le ih.2.1, ih.2.2.1, ih.2.2.2⟩
      · cases hopt : rowPrefixArgmax cx i j with
        | none => rw [hopt] at ih; exact ih
        | some e =>
          rw [hopt] at ih
          exact ⟨ih.1, Nat.le_succ_of_le ih.2.1, ih.2.2.1, ih.2.2.2⟩

/-- Arc weight vector `c^(1)` of Theorem 4 (p. 9): `c^(1)((i - 1, j - 1)↘) = c_x(i, j)` and `0`
on all non-diagonal arcs. -/
def c1Vec {p q : ℕ} (cx : Idx p q → ℚ) : Arc p q → ℚ
  | .diag e => cx e
  | _ => 0

/-- Repaired arc weight vector `c^(2)` of Theorem 4 (p. 9, `[FaenzaK08-E1]`):
`c^(2)((i - 1, j)↓) = max{0, c_x(i, 1), ..., c_x(i, j)}` on existing vertical arcs (so `0` on
column `0`), and `0` on all non-vertical arcs. -/
def c2Vec {p q : ℕ} (cx : Idx p q → ℚ) : Arc p q → ℚ
  | .vert v => rowPrefixMax cx (v.row + 1) v.col
  | _ => 0

/-- Combined objective arc weights `c̃ = c_y + c^(1) + c^(2)` of Theorem 4. -/
def cTildeVec {p q : ℕ} (cx : Idx p q → ℚ) (cy : Arc p q → ℚ) (a : Arc p q) : ℚ :=
  cy a + c1Vec cx a + c2Vec cx a

/-- **Theorem 4, Claim (1) (repaired — `[FaenzaK08-E1]`):** For every `(x, y) ∈ P_{p,q}` and
every objective `(cx, cy)`, `⟨cx, x⟩ + ⟨cy, y⟩ ≤ ⟨c̃, y⟩`. -/
theorem theorem4_claim1 {p q : ℕ} {hpq : q ≤ p} (cx : Idx p q → ℚ) (cy : Arc p q → ℚ)
    {x : Idx p q → ℚ} {y : Arc p q → ℚ} (hxy : InP hpq x y) :
    (∑ e : Idx p q, cx e * x e) + (∑ a : Arc p q, cy a * y a) ≤
      ∑ a : Arc p q, cTildeVec cx cy a * y a := by
  let x' : Idx p q → ℚ := fun e => x e - y (Arc.diag e)
  have hx'_nn : ∀ e : Idx p q, 0 ≤ x' e := fun e => sub_nonneg.mpr (hxy.2.1 e)
  have hc1_sum : ∑ a : Arc p q, c1Vec cx a * y a = ∑ e : Idx p q, cx e * y (Arc.diag e) := by
    rw [← Equiv.sum_comp (arcSumEquiv p q).symm]
    simp only [Fintype.sum_sum_type, arcSumEquiv, Equiv.coe_fn_symm_mk, c1Vec, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero]
  have hc2_sum : ∑ a : Arc p q, c2Vec cx a * y a =
      ∑ v : VertIdx p q, rowPrefixMax cx (v.row + 1) v.col * y (Arc.vert v) := by
    rw [← Equiv.sum_comp (arcSumEquiv p q).symm]
    simp only [Fintype.sum_sum_type, arcSumEquiv, Equiv.coe_fn_symm_mk, c2Vec, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero]
  -- Partition `Idx p q` and `VertIdx p q` by target row `i ∈ [1, p]`.
  have hrow_ineq : ∀ i ∈ Finset.Icc 1 p,
      ∑ e ∈ rowSet p q i, cx e * x' e ≤
        ∑ v ∈ (Finset.univ : Finset (VertIdx p q)).filter (fun u => u.row + 1 = i),
          rowPrefixMax cx (v.row + 1) v.col * y (Arc.vert v) := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hip⟩
    let n : ℕ := qBound q i
    let xVec : Fin n → ℚ := fun k =>
      x' ⟨i, k.val + 1, hi1, hip, by omega,
        by have := k.isLt; unfold n qBound at this; omega,
        by have := k.isLt; unfold n qBound at this; omega⟩
    let yVec : Fin n → ℚ := fun k =>
      if h : k.val + 1 ≤ i - 1 then
        y (Arc.vert ⟨i - 1, k.val + 1, by omega, h,
          by have := k.isLt; unfold n qBound at this; omega⟩)
      else 0
    let αVec : Fin n → ℚ := fun k =>
      cx ⟨i, k.val + 1, hi1, hip, by omega,
        by have := k.isLt; unfold n qBound at this; omega,
        by have := k.isLt; unfold n qBound at this; omega⟩
    let βVec : Fin n → ℚ := fun k => rowPrefixMax cx i (k.val + 1)
    have hpref : ∀ j : Fin n,
        ∑ ℓ ∈ Finset.univ.filter (fun k : Fin n => j ≤ k), xVec ℓ ≤
        ∑ ℓ ∈ Finset.univ.filter (fun k : Fin n => j ≤ k), yVec ℓ := by
      intro j
      let ej : Idx p q := ⟨i, j.val + 1, hi1, hip, by omega,
        by have := j.isLt; unfold n qBound at this; omega,
        by have := j.isLt; unfold n qBound at this; omega⟩
      have h6 := hxy.2.2 ej
      rw [remark3_col_eq_bar hxy.1 ej] at h6
      -- Map `Fin n` suffix `{k ≥ j}` bijectively to `barSet p q i (j.val + 1)`.
      let mkE : Fin n → Idx p q := fun k =>
        ⟨i, k.val + 1, hi1, hip, by omega,
          by have := k.isLt; unfold n qBound at this; omega,
          by have := k.isLt; unfold n qBound at this; omega⟩
      have hmkE_inj : Function.Injective mkE := fun a b hab =>
        Fin.ext (by have := congrArg Idx.col hab; simp only [mkE] at this; omega)
      have hbar_img : barSet p q i (j.val + 1) =
          (Finset.univ.filter (fun k : Fin n => j ≤ k)).image mkE := by
        ext e
        simp only [mem_barSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨her, hec⟩
          have hk : e.col - 1 < n := by
            unfold n qBound; have := e.col_pos; have := e.col_le_row; have := e.col_le_q; omega
          refine ⟨⟨e.col - 1, hk⟩, Fin.le_def.mpr (by dsimp; omega), ?_⟩
          ext
          · exact her.symm
          · simp only [mkE]; have := e.col_pos; omega
        · rintro ⟨k, hjk, rfl⟩
          exact ⟨rfl, by have := Fin.le_def.mp hjk; simp only [mkE]; omega⟩
      have hlhs_eq : ∑ ℓ ∈ Finset.univ.filter (fun k : Fin n => j ≤ k), xVec ℓ =
          (∑ e ∈ barSet p q i (j.val + 1), x e) -
            ∑ e ∈ barSet p q i (j.val + 1), y (Arc.diag e) := by
        rw [hbar_img, Finset.sum_image (fun a _ b _ h => hmkE_inj h),
          Finset.sum_image (fun a _ b _ h => hmkE_inj h), ← Finset.sum_sub_distrib]
      have hrhs_eq : ∑ ℓ ∈ Finset.univ.filter (fun k : Fin n => j ≤ k), yVec ℓ =
          flowOnSubset y (barSet p q i (j.val + 1)) -
            ∑ e ∈ barSet p q i (j.val + 1), y (Arc.diag e) := by
        unfold flowOnSubset
        rw [hbar_img, Finset.sum_image (fun a _ b _ h => hmkE_inj h),
          Finset.sum_image (fun a _ b _ h => hmkE_inj h), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold flowAtNode yVec
        by_cases hlt : k.val + 1 < i
        · have hle : k.val + 1 ≤ i - 1 := by omega
          simp only [hle, ↓reduceDIte]
          rw [inArcsV_idx_below_diag (mkE k) hlt, Finset.sum_pair (by intro h; cases h)]
          ring
        · have hdiag : (mkE k).col = (mkE k).row := by
            have := (mkE k).col_le_row; simp only [mkE] at this ⊢; omega
          have hnot : ¬ (k.val + 1 ≤ i - 1) := by omega
          rw [inArcsV_idx_diag (mkE k) hdiag, Finset.sum_singleton]
          simp only [hnot, ↓reduceDIte, sub_self]
      linarith
    have hlem5 := lemma5_suffix_sum xVec yVec αVec βVec
      (fun k => hx'_nn _)
      hpref
      (fun k => rowPrefixMax_nonneg cx i (k.val + 1))
      (fun k₁ k₂ hle => rowPrefixMax_mono cx i (by have := Fin.le_def.mp hle; omega))
      (fun k => le_rowPrefixMax cx _ rfl le_rfl)
    -- Match LHS with `rowSet p q i` and RHS with vertical arcs into row `i`.
    let mkE : Fin n → Idx p q := fun k =>
      ⟨i, k.val + 1, hi1, hip, by omega,
        by have := k.isLt; unfold n qBound at this; omega,
        by have := k.isLt; unfold n qBound at this; omega⟩
    have hmkE_inj : Function.Injective mkE := fun a b hab =>
      Fin.ext (by have := congrArg Idx.col hab; simp only [mkE] at this; omega)
    have hrow_img : rowSet p q i = Finset.univ.image mkE := by
      ext e
      simp only [mem_rowSet, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hr
        have hk : e.col - 1 < n := by
          unfold n qBound; have := e.col_pos; have := e.col_le_row; have := e.col_le_q; omega
        refine ⟨⟨e.col - 1, hk⟩, ?_⟩
        ext
        · exact hr.symm
        · simp only [mkE]; have := e.col_pos; omega
      · rintro ⟨k, rfl⟩; rfl
    have hlhs_row : ∑ e ∈ rowSet p q i, cx e * x' e = ∑ k : Fin n, αVec k * xVec k := by
      rw [hrow_img, Finset.sum_image (fun a _ b _ h => hmkE_inj h)]
    have hrhs_vert : ∑ k : Fin n, βVec k * yVec k =
        ∑ v ∈ (Finset.univ : Finset (VertIdx p q)).filter (fun u => u.row + 1 = i),
          rowPrefixMax cx (v.row + 1) v.col * y (Arc.vert v) := by
      let S := (Finset.univ : Finset (VertIdx p q)).filter (fun u => u.row + 1 = i)
      let Spos := S.filter (fun u => 1 ≤ u.col)
      have hS_eq : ∑ v ∈ S, rowPrefixMax cx (v.row + 1) v.col * y (Arc.vert v) =
          ∑ v ∈ Spos, rowPrefixMax cx (v.row + 1) v.col * y (Arc.vert v) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ S) fun v hv hnot => ?_
        have hc0 : v.col = 0 := by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨hv, by omega⟩)
        simp [hc0, rowPrefixMax]
      rw [hS_eq]
      let Kpos := (Finset.univ : Finset (Fin n)).filter (fun k => k.val + 1 ≤ i - 1)
      have hK_eq : ∑ k : Fin n, βVec k * yVec k = ∑ k ∈ Kpos, βVec k * yVec k := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun k _ hnot => ?_
        have hnot' : ¬ (k.val + 1 ≤ i - 1) := fun h =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
        dsimp only [yVec]
        simp only [hnot', ↓reduceDIte, mul_zero]
      rw [hK_eq]
      refine Finset.sum_nbij
        (fun k =>
          if h : k.val + 1 ≤ i - 1 then
            ⟨i - 1, k.val + 1, by omega, h, by have := k.isLt; unfold n qBound at this; omega⟩
          else ⟨i - 1, 0, by omega, Nat.zero_le _, Nat.zero_le q⟩)
        ?_ ?_ ?_ ?_
      · intro k hk
        have hle : k.val + 1 ≤ i - 1 := (Finset.mem_filter.mp hk).2
        simp only [hle, ↓reduceDIte, Spos, S, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 : k₁.val + 1 ≤ i - 1 := (Finset.mem_filter.mp hk₁).2
        have h2 : k₂.val + 1 ≤ i - 1 := (Finset.mem_filter.mp hk₂).2
        simp only [h1, h2, ↓reduceDIte] at heq
        have hc := congrArg VertIdx.col heq
        exact Fin.ext (by dsimp only at hc; omega)
      · intro v hv
        simp only [Finset.mem_coe, Spos, S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have hlt : v.col - 1 < n := by
          unfold n qBound; have := v.col_le_row; have := v.col_le_q; omega
        have hle : v.col - 1 + 1 ≤ i - 1 := by have := v.col_le_row; omega
        refine ⟨⟨v.col - 1, hlt⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩),
          ?_⟩
        simp only [hle, ↓reduceDIte]
        ext <;> dsimp only <;> omega
      · intro k hk
        have hle : k.val + 1 ≤ i - 1 := (Finset.mem_filter.mp hk).2
        simp only [hle, ↓reduceDIte, βVec, yVec]
        have hr : i - 1 + 1 = i := by omega
        rw [hr]
    linarith
  -- Sum `hrow_ineq` over `i ∈ Icc 1 p`.
  have hidx_part : ∑ e : Idx p q, cx e * x' e =
      ∑ i ∈ Finset.Icc 1 p, ∑ e ∈ rowSet p q i, cx e * x' e := by
    have huniv : (Finset.univ : Finset (Idx p q)) = (Finset.Icc 1 p).biUnion (rowSet p q) := by
      ext e; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_Icc, mem_rowSet, true_iff]
      exact ⟨e.row, ⟨e.row_pos, e.row_le⟩, rfl⟩
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 p : Set ℕ) (rowSet p q) := fun a _ b _ hab =>
      Finset.disjoint_left.mpr fun e ha hb => hab ((mem_rowSet.mp ha).symm.trans (mem_rowSet.mp hb))
    conv_lhs => rw [huniv]
    rw [Finset.sum_biUnion hdisj]
  have hvert_part : ∑ v : VertIdx p q, rowPrefixMax cx (v.row + 1) v.col * y (Arc.vert v) =
      ∑ i ∈ Finset.Icc 1 p,
        ∑ v ∈ (Finset.univ : Finset (VertIdx p q)).filter (fun u => u.row + 1 = i),
          rowPrefixMax cx (v.row + 1) v.col * y (Arc.vert v) := by
    have huniv : (Finset.univ : Finset (VertIdx p q)) =
        (Finset.Icc 1 p).biUnion (fun i => Finset.univ.filter fun u : VertIdx p q => u.row + 1 = i) := by
      ext v; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
        true_and, true_iff]
      exact ⟨v.row + 1, ⟨by omega, v.row_lt⟩, rfl⟩
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 p : Set ℕ)
        (fun i => (Finset.univ : Finset (VertIdx p q)).filter fun u => u.row + 1 = i) :=
      fun a _ b _ hab => Finset.disjoint_left.mpr fun v ha hb => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact hab (ha.symm.trans hb)
    conv_lhs => rw [huniv]
    rw [Finset.sum_biUnion hdisj]
  have hsum_x' : ∑ e : Idx p q, cx e * x' e ≤ ∑ a : Arc p q, c2Vec cx a * y a := by
    rw [hidx_part, hc2_sum, hvert_part]
    exact Finset.sum_le_sum hrow_ineq
  have hsplit_x : ∑ e : Idx p q, cx e * x e =
      (∑ a : Arc p q, c1Vec cx a * y a) + ∑ e : Idx p q, cx e * x' e := by
    rw [hc1_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by simp only [x']; ring
  have hsplit_tilde : ∑ a : Arc p q, cTildeVec cx cy a * y a =
      (∑ a : Arc p q, cy a * y a) + (∑ a : Arc p q, c1Vec cx a * y a) +
        (∑ a : Arc p q, c2Vec cx a * y a) := by
    simp only [cTildeVec]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  linarith

/-- **Theorem 4, Claim (2) witness `x⋆(P)` (p. 10).** Given an objective `cx` and an `s-t`-path
`P`, sets `x⋆(i, j) = 1` on each diagonal step `(i - 1, j - 1) → (i, j)` of `P`, and on each
vertical step `(i - 1, c) → (i, c)` with `c ≥ 1` selects `rowPrefixArgmax cx i c` if positive. -/
def theorem4_claim2_x {p q : ℕ} (cx : Idx p q → ℚ) (P : STPath p q) (e : Idx p q) : ℚ :=
  let cPrev := P.col ⟨e.row - 1, by have := e.row_le; omega⟩
  let cCur := P.col ⟨e.row, Nat.lt_succ_of_le e.row_le⟩
  if cCur = cPrev + 1 then
    if e.col = cCur then 1 else 0
  else
    if rowPrefixArgmax cx e.row cCur = some e then 1 else 0

/-- `theorem4_claim2_x cx P` is `{0, 1}`-valued. -/
theorem theorem4_claim2_x_binary {p q : ℕ} (cx : Idx p q → ℚ) (P : STPath p q) (e : Idx p q) :
    theorem4_claim2_x cx P e = 0 ∨ theorem4_claim2_x cx P e = 1 := by
  unfold theorem4_claim2_x
  dsimp only
  split_ifs <;> simp

/-- Helper: evaluate `theorem4_claim2_x` at an entry whose row equals `i`. -/
private theorem theorem4_claim2_x_row {p q : ℕ} (cx : Idx p q → ℚ) (P : STPath p q)
    (e : Idx p q) {i : ℕ} (hi : e.row = i) (hip : i ≤ p) :
    theorem4_claim2_x cx P e =
      if P.col ⟨i, Nat.lt_succ_of_le hip⟩ = P.col ⟨i - 1, by omega⟩ + 1 then
        if e.col = P.col ⟨i, Nat.lt_succ_of_le hip⟩ then 1 else 0
      else
        if rowPrefixArgmax cx i (P.col ⟨i, Nat.lt_succ_of_le hip⟩) = some e then 1 else 0 := by
  subst hi; rfl

/-- Helper: evaluate `pathFlow P` on a diagonal arc whose head row equals `i`. -/
private theorem pathFlow_diag_row {p q : ℕ} (P : STPath p q) (e : Idx p q) {i : ℕ}
    (hi : e.row = i) (hip : i ≤ p) :
    pathFlow P (Arc.diag e) =
      if P.col ⟨i - 1, by omega⟩ = e.col - 1 ∧ P.col ⟨i, Nat.lt_succ_of_le hip⟩ = e.col
      then 1 else 0 := by
  subst hi; rfl

/-- Helper: evaluate `pathFlow P` on a vertical arc whose head row equals `i`. -/
private theorem pathFlow_vert_row {p q : ℕ} (P : STPath p q) (v : VertIdx p q) {i : ℕ}
    (hi : v.row + 1 = i) (hip : i ≤ p) :
    pathFlow P (Arc.vert v) =
      if P.col ⟨i - 1, by omega⟩ = v.col ∧ P.col ⟨i, Nat.lt_succ_of_le hip⟩ = v.col
      then 1 else 0 := by
  have h0 : v.row = i - 1 := by omega
  have hf1 : (⟨v.row, Nat.lt_succ_of_lt v.row_lt⟩ : Fin (p + 1)) = ⟨i - 1, by omega⟩ :=
    Fin.ext h0
  have hf2 : (⟨v.row + 1, Nat.succ_lt_succ v.row_lt⟩ : Fin (p + 1)) =
      ⟨i, Nat.lt_succ_of_le hip⟩ := Fin.ext hi
  simp only [pathFlow, hf1, hf2]

/-- **Theorem 4, Claim (2) (exact):** For every `s-t`-path `P` and every objective `(cx, cy)`,
`(theorem4_claim2_x cx P, pathFlow P) ∈ P_{p,q}` and achieves equality
`⟨cx, x⋆⟩ + ⟨cy, y⟩ = ⟨c̃, y⟩`. -/
theorem theorem4_claim2 {p q : ℕ} (hpq : q ≤ p) (cx : Idx p q → ℚ) (cy : Arc p q → ℚ)
    (P : STPath p q) :
    InP hpq (theorem4_claim2_x cx P) (pathFlow P) ∧
    (∑ e : Idx p q, cx e * theorem4_claim2_x cx P e) +
      (∑ a : Arc p q, cy a * pathFlow P a) =
      ∑ a : Arc p q, cTildeVec cx cy a * pathFlow P a := by
  let xStar := theorem4_claim2_x cx P
  let y := pathFlow P
  have hy_flow : IsUnitFlow hpq y := pathFlow_isUnitFlow hpq P
  have h5 : ∀ e : Idx p q, y (Arc.diag e) ≤ xStar e := by
    intro e
    simp only [y, pathFlow, xStar, theorem4_claim2_x]
    split_ifs with hdiag hstep hcol harg
    · exact le_rfl
    · exfalso; exact hcol hdiag.2.symm
    · exfalso; have := e.col_pos; omega
    · exfalso; have := e.col_pos; omega
    · norm_num
    · exact le_rfl
    · norm_num
    · exact le_rfl
  have h6 : ∀ e : Idx p q,
      ∑ e' ∈ barSet p q e.row e.col, xStar e' ≤ ∑ e' ∈ colSet p q e.row e.col, y (Arc.diag e') := by
    intro e
    rw [remark3_col_eq_bar hy_flow e, pathFlow_on_bar P e.row_pos e.row_le e.col_pos]
    let cPrev := P.col ⟨e.row - 1, by have := e.row_le; omega⟩
    let cCur := P.col ⟨e.row, Nat.lt_succ_of_le e.row_le⟩
    by_cases hstep : cCur = cPrev + 1
    · by_cases hle : e.col ≤ cCur
      · rw [ite_of_pos hle]
        let eCur : Idx p q := ⟨e.row, cCur, e.row_pos, e.row_le, by omega,
          P.col_le_row ⟨e.row, Nat.lt_succ_of_le e.row_le⟩,
          P.col_le_q ⟨e.row, Nat.lt_succ_of_le e.row_le⟩⟩
        have hsum : ∑ e' ∈ barSet p q e.row e.col, xStar e' = 1 := by
          rw [Finset.sum_eq_single eCur]
          · dsimp only [xStar]
            rw [theorem4_claim2_x_row cx P eCur rfl e.row_le, ite_of_pos hstep, ite_of_pos rfl]
          · intro e' he' hne
            have hr' := (mem_barSet.mp he').1
            have hne_c : e'.col ≠ cCur := fun hc => hne (Idx.ext hr' hc)
            dsimp only [xStar]
            rw [theorem4_claim2_x_row cx P e' hr' e.row_le, ite_of_pos hstep, ite_of_neg hne_c]
          · intro hnot; exact False.elim (hnot (mem_barSet.mpr ⟨rfl, hle⟩))
        linarith
      · rw [ite_of_neg hle]
        have hsum : ∑ e' ∈ barSet p q e.row e.col, xStar e' = 0 := by
          refine Finset.sum_eq_zero fun e' he' => ?_
          rcases mem_barSet.mp he' with ⟨hr', hc'⟩
          have hne_c : e'.col ≠ cCur := by omega
          dsimp only [xStar]
          rw [theorem4_claim2_x_row cx P e' hr' e.row_le, ite_of_pos hstep, ite_of_neg hne_c]
        linarith
    · cases harg : rowPrefixArgmax cx e.row cCur with
      | none =>
        have hsum : ∑ e' ∈ barSet p q e.row e.col, xStar e' = 0 := by
          refine Finset.sum_eq_zero fun e' he' => ?_
          have hr' := (mem_barSet.mp he').1
          dsimp only [xStar]
          rw [theorem4_claim2_x_row cx P e' hr' e.row_le, ite_of_neg hstep, harg,
            ite_of_neg (by simp)]
        rw [hsum]
        split_ifs <;> norm_num
      | some eOpt =>
        have hspec := rowPrefixArgmax_spec cx e.row cCur
        rw [harg] at hspec
        by_cases hmem : eOpt ∈ barSet p q e.row e.col
        · have hle : e.col ≤ cCur := le_trans (mem_barSet.mp hmem).2 hspec.2.1
          rw [ite_of_pos hle]
          have hsum : ∑ e' ∈ barSet p q e.row e.col, xStar e' = 1 := by
            rw [Finset.sum_eq_single eOpt]
            · dsimp only [xStar]
              rw [theorem4_claim2_x_row cx P eOpt hspec.1 e.row_le, ite_of_neg hstep, harg,
                ite_of_pos rfl]
            · intro e' he' hne
              have hr' := (mem_barSet.mp he').1
              dsimp only [xStar]
              rw [theorem4_claim2_x_row cx P e' hr' e.row_le, ite_of_neg hstep, harg,
                ite_of_neg (by intro h; exact hne (Option.some.inj h).symm)]
            · intro hnot; exact False.elim (hnot hmem)
          linarith
        · have hsum : ∑ e' ∈ barSet p q e.row e.col, xStar e' = 0 := by
            refine Finset.sum_eq_zero fun e' he' => ?_
            have hr' := (mem_barSet.mp he').1
            have hne : eOpt ≠ e' := fun heq => hmem (heq ▸ he')
            dsimp only [xStar]
            rw [theorem4_claim2_x_row cx P e' hr' e.row_le, ite_of_neg hstep, harg,
              ite_of_neg (by intro h; exact hne (Option.some.inj h))]
          rw [hsum]
          split_ifs <;> norm_num
  -- Now prove objective equality row by row for `i ∈ Icc 1 p`.
  have hrow_obj : ∀ i ∈ Finset.Icc 1 p,
      ∑ e ∈ rowSet p q i, cx e * xStar e =
        (∑ e ∈ rowSet p q i, cx e * y (Arc.diag e)) +
        ∑ v ∈ (Finset.univ : Finset (VertIdx p q)).filter (fun u => u.row + 1 = i),
          rowPrefixMax cx (v.row + 1) v.col * y (Arc.vert v) := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hip⟩
    let cPrev := P.col ⟨i - 1, by omega⟩
    let cCur := P.col ⟨i, Nat.lt_succ_of_le hip⟩
    have hst := P.step ⟨i - 1, by omega⟩
    dsimp only at hst
    have hfi : (⟨i - 1 + 1, Nat.succ_lt_succ (by omega)⟩ : Fin (p + 1)) =
        ⟨i, Nat.lt_succ_of_le hip⟩ := Fin.ext (by change i - 1 + 1 = i; omega)
    rw [hfi] at hst
    rcases hst with hvert_step | hdiag_step
    · -- Vertical step at row `i`: `cCur = cPrev`.
      have hne_step : cCur ≠ cPrev + 1 := by omega
      have hdiag_zero : ∑ e ∈ rowSet p q i, cx e * y (Arc.diag e) = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        have hr := mem_rowSet.mp he
        dsimp only [y]
        rw [pathFlow_diag_row P e hr hip]
        have hnot : ¬ (cPrev = e.col - 1 ∧ cCur = e.col) := by
          rintro ⟨h1, h2⟩; have := e.col_pos; omega
        rw [ite_of_neg hnot, mul_zero]
      have hcc_le : cCur ≤ i - 1 := by
        change P.col ⟨i, Nat.lt_succ_of_le hip⟩ ≤ i - 1
        rw [hvert_step]; exact P.col_le_row ⟨i - 1, by omega⟩
      let vCur : VertIdx p q := ⟨i - 1, cCur, by omega, hcc_le,
        P.col_le_q ⟨i, Nat.lt_succ_of_le hip⟩⟩
      have hvert_val : ∑ v ∈ (Finset.univ : Finset (VertIdx p q)).filter (fun u => u.row + 1 = i),
          rowPrefixMax cx (v.row + 1) v.col * y (Arc.vert v) = rowPrefixMax cx i cCur := by
        rw [Finset.sum_eq_single vCur]
        · have hv1 : vCur.row + 1 = i := by simp only [vCur]; omega
          have hpf : y (Arc.vert vCur) = 1 := by
            dsimp only [y]
            rw [pathFlow_vert_row P vCur hv1 hip, ite_of_pos ⟨hvert_step.symm, rfl⟩]
          rw [hv1, hpf, mul_one]
        · intro v hv hne
          have hvr : v.row + 1 = i := (Finset.mem_filter.mp hv).2
          have hv0 : v.row = i - 1 := by omega
          have hne_c : v.col ≠ cCur := fun hc => hne (VertIdx.ext hv0 hc)
          have hpf : y (Arc.vert v) = 0 := by
            dsimp only [y]
            rw [pathFlow_vert_row P v hvr hip]
            have hnot : ¬ (cPrev = v.col ∧ cCur = v.col) := by
              rintro ⟨_, h2⟩; exact hne_c h2.symm
            rw [ite_of_neg hnot]
          rw [hpf, mul_zero]
        · intro hnot
          exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [vCur]; omega⟩))
      rw [hdiag_zero, zero_add, hvert_val]
      cases harg : rowPrefixArgmax cx i cCur with
      | none =>
        have hspec := rowPrefixArgmax_spec cx i cCur
        rw [harg] at hspec
        rw [hspec]
        refine Finset.sum_eq_zero fun e he => ?_
        have hr := mem_rowSet.mp he
        dsimp only [xStar]
        rw [theorem4_claim2_x_row cx P e hr hip, ite_of_neg hne_step, harg, ite_of_neg (by simp),
          mul_zero]
      | some eOpt =>
        have hspec := rowPrefixArgmax_spec cx i cCur
        rw [harg] at hspec
        rw [Finset.sum_eq_single eOpt]
        · dsimp only [xStar]
          rw [theorem4_claim2_x_row cx P eOpt hspec.1 hip, ite_of_neg hne_step, harg,
            ite_of_pos rfl, mul_one, hspec.2.2.1]
        · intro e he hne
          have hr := mem_rowSet.mp he
          dsimp only [xStar]
          rw [theorem4_claim2_x_row cx P e hr hip, ite_of_neg hne_step, harg,
            ite_of_neg (by intro h; exact hne (Option.some.inj h).symm), mul_zero]
        · intro hnot; exact False.elim (hnot (mem_rowSet.mpr hspec.1))
    · -- Diagonal step at row `i`: `cCur = cPrev + 1`.
      have hvert_zero : ∑ v ∈ (Finset.univ : Finset (VertIdx p q)).filter (fun u => u.row + 1 = i),
          rowPrefixMax cx (v.row + 1) v.col * y (Arc.vert v) = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        have hvr : v.row + 1 = i := (Finset.mem_filter.mp hv).2
        have hpf : y (Arc.vert v) = 0 := by
          dsimp only [y]
          rw [pathFlow_vert_row P v hvr hip]
          have hnot : ¬ (cPrev = v.col ∧ cCur = v.col) := by rintro ⟨h1, h2⟩; omega
          rw [ite_of_neg hnot]
        rw [hpf, mul_zero]
      rw [hvert_zero, add_zero]
      refine Finset.sum_congr rfl fun e he => ?_
      have hr := mem_rowSet.mp he
      dsimp only [xStar, y]
      rw [theorem4_claim2_x_row cx P e hr hip, pathFlow_diag_row P e hr hip, ite_of_pos hdiag_step]
      by_cases hc : e.col = cCur
      · have hpair : cPrev = e.col - 1 ∧ cCur = e.col := ⟨by omega, hc.symm⟩
        rw [ite_of_pos hc, ite_of_pos hpair]
      · have hnot : ¬ (cPrev = e.col - 1 ∧ cCur = e.col) := by rintro ⟨_, h2⟩; exact hc h2.symm
        rw [ite_of_neg hc, ite_of_neg hnot]
  -- Sum `hrow_obj` over `i ∈ Icc 1 p` to finish Claim (2).
  have hidx_part : ∀ f : Idx p q → ℚ, ∑ e : Idx p q, f e =
      ∑ i ∈ Finset.Icc 1 p, ∑ e ∈ rowSet p q i, f e := by
    intro f
    have huniv : (Finset.univ : Finset (Idx p q)) = (Finset.Icc 1 p).biUnion (rowSet p q) := by
      ext e; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_Icc, mem_rowSet, true_iff]
      exact ⟨e.row, ⟨e.row_pos, e.row_le⟩, rfl⟩
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 p : Set ℕ) (rowSet p q) := fun a _ b _ hab =>
      Finset.disjoint_left.mpr fun e ha hb => hab ((mem_rowSet.mp ha).symm.trans (mem_rowSet.mp hb))
    conv_lhs => rw [huniv]
    rw [Finset.sum_biUnion hdisj]
  have hvert_part : ∑ v : VertIdx p q, rowPrefixMax cx (v.row + 1) v.col * y (Arc.vert v) =
      ∑ i ∈ Finset.Icc 1 p,
        ∑ v ∈ (Finset.univ : Finset (VertIdx p q)).filter (fun u => u.row + 1 = i),
          rowPrefixMax cx (v.row + 1) v.col * y (Arc.vert v) := by
    have huniv : (Finset.univ : Finset (VertIdx p q)) =
        (Finset.Icc 1 p).biUnion (fun i => Finset.univ.filter fun u : VertIdx p q => u.row + 1 = i) := by
      ext v; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
        true_and, true_iff]
      exact ⟨v.row + 1, ⟨by omega, v.row_lt⟩, rfl⟩
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 p : Set ℕ)
        (fun i => (Finset.univ : Finset (VertIdx p q)).filter fun u => u.row + 1 = i) :=
      fun a _ b _ hab => Finset.disjoint_left.mpr fun v ha hb => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact hab (ha.symm.trans hb)
    conv_lhs => rw [huniv]
    rw [Finset.sum_biUnion hdisj]
  have hc1_sum : ∑ a : Arc p q, c1Vec cx a * y a = ∑ e : Idx p q, cx e * y (Arc.diag e) := by
    rw [← Equiv.sum_comp (arcSumEquiv p q).symm]
    simp only [Fintype.sum_sum_type, arcSumEquiv, Equiv.coe_fn_symm_mk, c1Vec, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero]
  have hc2_sum : ∑ a : Arc p q, c2Vec cx a * y a =
      ∑ v : VertIdx p q, rowPrefixMax cx (v.row + 1) v.col * y (Arc.vert v) := by
    rw [← Equiv.sum_comp (arcSumEquiv p q).symm]
    simp only [Fintype.sum_sum_type, arcSumEquiv, Equiv.coe_fn_symm_mk, c2Vec, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero]
  have hsplit_tilde : ∑ a : Arc p q, cTildeVec cx cy a * y a =
      (∑ a : Arc p q, cy a * y a) + (∑ a : Arc p q, c1Vec cx a * y a) +
        (∑ a : Arc p q, c2Vec cx a * y a) := by
    simp only [cTildeVec]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  refine ⟨⟨hy_flow, h5, h6⟩, ?_⟩
  have hsum_all : ∑ e : Idx p q, cx e * xStar e =
      (∑ e : Idx p q, cx e * y (Arc.diag e)) +
        ∑ v : VertIdx p q, rowPrefixMax cx (v.row + 1) v.col * y (Arc.vert v) := by
    rw [hidx_part (fun e => cx e * xStar e), hidx_part (fun e => cx e * y (Arc.diag e)),
      hvert_part, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hrow_obj
  linarith

/-- **Theorem 4 (Linear-Optimization Form):** Every rational objective `(cx, cy)` achieves its
maximum over `P_{p,q}` at an explicit `{0, 1}`-point `(x⋆, y⋆) ∈ P_{p,q}`. -/
theorem theorem4_linear_opt_integral {p q : ℕ} (hpq : q ≤ p) (cx : Idx p q → ℚ) (cy : Arc p q → ℚ) :
    ∃ (xStar : Idx p q → ℚ) (yStar : Arc p q → ℚ),
      InP hpq xStar yStar ∧
      (∀ e : Idx p q, xStar e = 0 ∨ xStar e = 1) ∧
      (∀ a : Arc p q, yStar a = 0 ∨ yStar a = 1) ∧
      ∀ (x : Idx p q → ℚ) (y : Arc p q → ℚ), InP hpq x y →
        (∑ e : Idx p q, cx e * x e) + (∑ a : Arc p q, cy a * y a) ≤
        (∑ e : Idx p q, cx e * xStar e) + (∑ a : Arc p q, cy a * yStar a) := by
  let P := dpBestPath (cTildeVec cx cy)
  let xStar := theorem4_claim2_x cx P
  let yStar := pathFlow P
  obtain ⟨hinP, heq⟩ := theorem4_claim2 hpq cx cy P
  refine ⟨xStar, yStar, hinP, theorem4_claim2_x_binary cx P, pathFlow_zero_or_one P, ?_⟩
  intro x y hxy
  have h1 := theorem4_claim1 cx cy hxy
  have hdp := dpBestPath_is_optimal hpq (cTildeVec cx cy) hxy.1
  linarith

/-- **Theorem 4 (Faenza–Kaibel 2009, p. 8 — `IsIntegerPolyhedron P_{p,q}`):**
The extended formulation polytope `P_{p,q}` is an integer polyhedron in the exact sense of
`PNP.RationalPolyhedronBitSizeCore.IsIntegerPolyhedron`, proved constructively with zero
total-unimodularity black boxes. -/
theorem theorem4_isIntegerPolyhedron {p q : ℕ} (hpq : q ≤ p) :
    IsIntegerPolyhedron (packPair p q '' PolytopeP hpq) := by
  classical
  let BinP := {ab : (Idx p q → Bool) × (Arc p q → Bool) //
    InP hpq (fun e => if ab.1 e then 1 else 0) (fun a => if ab.2 a then 1 else 0)}
  let k := Fintype.card BinP
  let eK : BinP ≃ Fin k := Fintype.equivFin BinP
  let v : Fin k → Fin (Fintype.card (Idx p q) + Fintype.card (Arc p q)) → ℚ :=
    fun r => packPair p q
      (fun e => if (eK.symm r).val.1 e then 1 else 0,
       fun a => if (eK.symm r).val.2 a then 1 else 0)
  refine isIntegerPolyhedron_of_linear_opt (polytopeP_isRationalPolyhedron hpq) v ?_ ?_
  · intro r
    refine ⟨⟨_, (eK.symm r).property, rfl⟩, binary_mem_integerPoints fun i => ?_⟩
    simp only [v, packPair, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply]
    let f : (Idx p q ⊕ Arc p q) → ℚ :=
      Sum.elim (fun e => if (eK.symm r).val.1 e then (1 : ℚ) else 0)
        (fun a => if (eK.symm r).val.2 a then (1 : ℚ) else 0)
    change f (((Equiv.sumCongr (idxFinEquiv p q) (arcFinEquiv p q)).trans finSumFinEquiv).symm i) = 0 ∨
      f (((Equiv.sumCongr (idxFinEquiv p q) (arcFinEquiv p q)).trans finSumFinEquiv).symm i) = 1
    generalize (((Equiv.sumCongr (idxFinEquiv p q) (arcFinEquiv p q)).trans finSumFinEquiv).symm i) = s
    cases s with
    | inl e => simp only [f, Sum.elim_inl]; split_ifs <;> simp
    | inr a => simp only [f, Sum.elim_inr]; split_ifs <;> simp
  · intro c
    let cpair := (packPair p q).symm c
    have hc : packPair p q cpair = c := (packPair p q).apply_symm_apply c
    obtain ⟨xStar, yStar, hxyStar, hxBin, hyBin, hopt⟩ :=
      theorem4_linear_opt_integral hpq cpair.1 cpair.2
    let bx : Idx p q → Bool := fun e => decide (xStar e = 1)
    let by_ : Arc p q → Bool := fun a => decide (yStar a = 1)
    have hbx : (fun e => if bx e then (1 : ℚ) else 0) = xStar := by
      ext e
      rcases hxBin e with h0 | h1
      · simp [bx, h0]
      · simp [bx, h1]
    have hby : (fun a => if by_ a then (1 : ℚ) else 0) = yStar := by
      ext a
      rcases hyBin a with h0 | h1
      · simp [by_, h0]
      · simp [by_, h1]
    have hbinP : InP hpq (fun e => if bx e then 1 else 0) (fun a => if by_ a then 1 else 0) := by
      rw [hbx, hby]; exact hxyStar
    let r : Fin k := eK ⟨(bx, by_), hbinP⟩
    refine ⟨r, fun z hz => ?_⟩
    rcases hz with ⟨⟨x, y⟩, hxy, rfl⟩
    rw [← hc, dotProduct_packPair]
    have hvr : v r = packPair p q (xStar, yStar) := by
      simp only [v, r, Equiv.symm_apply_apply]
      congr 1; exact Prod.ext hbx hby
    rw [hvr, dotProduct_packPair]
    exact hopt x y hxy

/-- Every `(x, y) ∈ P_{p,q}` lies in the rational convex hull of `{0, 1}`-points of `P_{p,q}`. -/
theorem polytopeP_eq_convexHull_binary {p q : ℕ} (hpq : q ≤ p) :
    PolytopeP hpq =
      convexHull ℚ {xy ∈ PolytopeP hpq |
        (∀ e : Idx p q, xy.1 e = 0 ∨ xy.1 e = 1) ∧
        (∀ a : Arc p q, xy.2 a = 0 ∨ xy.2 a = 1)} := by
  have hint := (theorem4_isIntegerPolyhedron hpq).2
  ext xy
  constructor
  · intro hxy
    have hmem : packPair p q xy ∈ integerHull (packPair p q '' PolytopeP hpq) := by
      rw [hint]; exact Set.mem_image_of_mem _ hxy
    -- Pull `convexHull` back along `(packPair p q).symm`.
    have himg : (packPair p q).symm '' ((packPair p q '' PolytopeP hpq) ∩ integerPoints _) ⊆
        {uv ∈ PolytopeP hpq |
          (∀ e : Idx p q, uv.1 e = 0 ∨ uv.1 e = 1) ∧
          (∀ a : Arc p q, uv.2 a = 0 ∨ uv.2 a = 1)} := by
      rintro uv ⟨z, ⟨⟨uv', huv', rfl⟩, ⟨intVec, hintEq⟩⟩, rfl⟩
      rw [LinearEquiv.symm_apply_apply]
      refine ⟨huv', ?_, ?_⟩
      · intro e
        have hb := (inP_bounds huv').1 e
        let idx := ((Equiv.sumCongr (idxFinEquiv p q) (arcFinEquiv p q)).trans finSumFinEquiv)
          (Sum.inl e)
        have hval : (intVec idx : ℚ) = uv'.1 e := by
          rw [← packPair_apply_inl uv' e]
          exact congrFun hintEq idx
        have h01 : intVec idx = 0 ∨ intVec idx = 1 := by
          have hlo : (0 : ℚ) ≤ (intVec idx : ℚ) := by linarith
          have hhi : (intVec idx : ℚ) ≤ 1 := by linarith
          have hlo' : (0 : ℤ) ≤ intVec idx := by exact_mod_cast hlo
          have hhi' : intVec idx ≤ 1 := by exact_mod_cast hhi
          omega
        rcases h01 with h0 | h1
        · left; rw [← hval, h0]; norm_num
        · right; rw [← hval, h1]; norm_num
      · intro a
        have ha0 := huv'.1.1 a
        have ha1 := unitFlow_le_one huv'.1 a
        let idx := ((Equiv.sumCongr (idxFinEquiv p q) (arcFinEquiv p q)).trans finSumFinEquiv)
          (Sum.inr a)
        have hval : (intVec idx : ℚ) = uv'.2 a := by
          rw [← packPair_apply_inr uv' a]
          exact congrFun hintEq idx
        have h01 : intVec idx = 0 ∨ intVec idx = 1 := by
          have hlo : (0 : ℚ) ≤ (intVec idx : ℚ) := by linarith
          have hhi : (intVec idx : ℚ) ≤ 1 := by linarith
          have hlo' : (0 : ℤ) ≤ intVec idx := by exact_mod_cast hlo
          have hhi' : intVec idx ≤ 1 := by exact_mod_cast hhi
          omega
        rcases h01 with h0 | h1
        · left; rw [← hval, h0]; norm_num
        · right; rw [← hval, h1]; norm_num
    have hpull : xy ∈ (packPair p q).symm.toLinearMap '' convexHull ℚ
        ((packPair p q '' PolytopeP hpq) ∩ integerPoints _) :=
      ⟨packPair p q xy, hmem, LinearEquiv.symm_apply_apply _ _⟩
    rw [LinearMap.image_convexHull] at hpull
    exact convexHull_mono himg hpull
  · intro hxy
    have hconv : Convex ℚ (PolytopeP hpq) := by
      have himg : Convex ℚ (packPair p q '' PolytopeP hpq) :=
        isRationalPolyhedron_convex (polytopeP_isRationalPolyhedron hpq)
      have hpre := himg.linear_preimage (packPair p q).toLinearMap
      have hsame : (packPair p q).toLinearMap ⁻¹' (packPair p q '' PolytopeP hpq) =
          PolytopeP hpq := by
        ext uv; simp [(packPair p q).injective.mem_set_image]
      rwa [hsame] at hpre
    exact convexHull_min (fun _ hu => hu.1) hconv hxy

end PolytopePAndTheorem4

/-! ## Section 3: Theorem 6, Corollaries 7, 8, 9 (Projections and `O(pq)` Optimization) -/

section Theorem6AndCorollaries

/-- **Repaired active-column count `r(i)` (`[FaenzaK08-E2]`):** tracks the number of distinct
columns activated up to row `i`, advancing from `r(i - 1)` to `r(i - 1) + 1` iff `(i, r(i-1)+1)`
is the first `1`-entry of column `r(i - 1) + 1`. -/
def activeColCount {p q : ℕ} (x : Idx p q → ℚ) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
      let prev := activeColCount x i
      if h : 1 ≤ i + 1 ∧ i + 1 ≤ p ∧ 1 ≤ prev + 1 ∧ prev + 1 ≤ i + 1 ∧ prev + 1 ≤ q then
        if x ⟨i + 1, prev + 1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩ = 1 then
          prev + 1
        else prev
      else prev

/-- `activeColCount x i ≤ q` for all `i`. -/
theorem activeColCount_le_q {p q : ℕ} (x : Idx p q → ℚ) : ∀ i, activeColCount x i ≤ q
  | 0 => Nat.zero_le q
  | i + 1 => by
      dsimp only [activeColCount]
      split_ifs with h _
      · exact h.2.2.2.2
      · exact activeColCount_le_q x i
      · exact activeColCount_le_q x i

/-- Step property of `activeColCount`: increases by `0` or `1` at each row. -/
theorem activeColCount_step {p q : ℕ} (x : Idx p q → ℚ) (i : ℕ) :
    activeColCount x (i + 1) = activeColCount x i ∨
    activeColCount x (i + 1) = activeColCount x i + 1 := by
  dsimp only [activeColCount]
  split_ifs <;> simp

/-- **Constructive `s-t`-path `packingVertexPath` for any packing vertex `x` (`[FaenzaK08-E2]`).** -/
def packingVertexPath {p q : ℕ} (x : Idx p q → ℚ) : STPath p q where
  col r := activeColCount x r.val
  col_zero := rfl
  col_le_q r := activeColCount_le_q x r.val
  step r := activeColCount_step x r.val

/-- Every packing vertex `x` lifts cleanly to `(x, pathFlow (packingVertexPath x)) ∈ P_{p,q}`
(`[FaenzaK08-E2]`). -/
theorem packingVertex_inP {p q : ℕ} (hpq : q ≤ p) {x : Idx p q → ℚ} (hx : IsPackingMatrix p q x) :
    InP hpq x (pathFlow (packingVertexPath x)) := by
  have hx' := (isPackingMatrix_iff_prevCol x).mp hx
  have hcov : ∀ i : ℕ, ∀ e : Idx p q, e.row ≤ i → x e = 1 → e.col ≤ activeColCount x i := by
    intro i
    induction i with
    | zero => intro e hle _; have := e.row_pos; omega
    | succ k ih =>
      intro e hle he1
      by_cases hk : e.row ≤ k
      · have hprev := ih e hk he1
        rcases activeColCount_step x k with h | h <;> omega
      · have hreq : e.row = k + 1 := by omega
        by_cases hgt : activeColCount x k < e.col
        · have hecol_eq : e.col = activeColCount x k + 1 := by
            by_contra hne
            have hc2 : 2 ≤ e.col := by omega
            obtain ⟨e', he'c, he'r, he'1⟩ := hx'.2.2 e hc2 he1
            have hle_prev := ih e' (by omega) he'1
            omega
          dsimp only [activeColCount]
          have hcond : 1 ≤ k + 1 ∧ k + 1 ≤ p ∧ 1 ≤ activeColCount x k + 1 ∧
              activeColCount x k + 1 ≤ k + 1 ∧ activeColCount x k + 1 ≤ q :=
            ⟨by omega, hreq ▸ e.row_le, by omega,
              by rw [← hecol_eq, ← hreq]; exact e.col_le_row,
              by rw [← hecol_eq]; exact e.col_le_q⟩
          split_ifs with hx1
          · omega
          · exfalso
            have heq : (⟨k + 1, activeColCount x k + 1, hcond.1, hcond.2.1, hcond.2.2.1,
                hcond.2.2.2.1, hcond.2.2.2.2⟩ : Idx p q) = e := Idx.ext hreq.symm hecol_eq.symm
            rw [heq] at hx1
            exact hx1 he1
        · rcases activeColCount_step x k with h | h <;> omega
  refine ⟨pathFlow_isUnitFlow hpq (packingVertexPath x), ?_, ?_⟩
  · intro e
    rw [pathFlow_diag_row (packingVertexPath x) e rfl e.row_le]
    split_ifs with hdiag
    · dsimp only [packingVertexPath] at hdiag
      rcases hdiag with ⟨h1, h2⟩
      have hrow_eq : e.row = (e.row - 1) + 1 := by have := e.row_pos; omega
      have hstep : activeColCount x ((e.row - 1) + 1) = e.col := by rw [← hrow_eq]; exact h2
      dsimp only [activeColCount] at hstep
      split_ifs at hstep with h hx1
      · have heq : (⟨e.row - 1 + 1, activeColCount x (e.row - 1) + 1, h.1, h.2.1, h.2.2.1,
            h.2.2.2.1, h.2.2.2.2⟩ : Idx p q) = e := by
          ext
          · exact hrow_eq.symm
          · have := e.col_pos; omega
        rw [heq] at hx1
        linarith
      · exfalso; have := e.col_pos; omega
      · exfalso; have := e.col_pos; omega
    · exact (isPackingMatrix_bounds hx e).1
  · intro e
    rw [remark3_col_eq_bar (pathFlow_isUnitFlow hpq _) e,
      pathFlow_on_bar (packingVertexPath x) e.row_pos e.row_le e.col_pos]
    simp only [packingVertexPath]
    by_cases hle : e.col ≤ activeColCount x e.row
    · simp only [hle, ↓reduceIte]
      calc ∑ e' ∈ barSet p q e.row e.col, x e'
          ≤ ∑ e' ∈ rowSet p q e.row, x e' :=
            Finset.sum_le_sum_of_subset_of_nonneg (barSet_subset_rowSet p q e.row e.col)
              fun u _ _ => (isPackingMatrix_bounds hx u).1
        _ ≤ 1 := hx.2.1 e.row
    · simp only [hle, ↓reduceIte]
      have hzero : ∑ e' ∈ barSet p q e.row e.col, x e' = 0 := by
        refine Finset.sum_eq_zero fun e' he' => ?_
        rcases mem_barSet.mp he' with ⟨hr', hc'⟩
        rcases hx.1 e' with h0 | h1
        · exact h0
        · exfalso
          have := hcov e.row e' (le_of_eq hr') h1
          omega
      linarith

/-- Every `{0, 1}`-point `(x, y) ∈ P_{p,q}` projects to a packing vertex `IsPackingMatrix p q x`. -/
theorem binary_inP_isPackingMatrix {p q : ℕ} {hpq : q ≤ p} {x : Idx p q → ℚ} {y : Arc p q → ℚ}
    (hxy : InP hpq x y) (hxBin : ∀ e : Idx p q, x e = 0 ∨ x e = 1) :
    IsPackingMatrix p q x := by
  rw [isPackingMatrix_iff_prevCol]
  refine ⟨hxBin, (inP_bounds hxy).2, ?_⟩
  intro e hc2 he1
  by_contra hno
  -- Show `x e' = 0` for every `e' ∈ colSet p q e.row (e.col - 1)`.
  have hcol_zero : ∀ e' ∈ colSet p q e.row (e.col - 1), x e' = 0 := by
    intro e' he'
    rcases mem_colSet.mp he' with ⟨hc', hr'⟩
    rcases hxBin e' with h0 | h1
    · exact h0
    · exfalso
      rcases eq_or_lt_of_le hr' with heq | hlt
      · have hne : e ≠ e' := fun h => by subst h; omega
        have h0 := row_unique_one hxBin (inP_bounds hxy).2 heq.symm hne he1
        linarith
      · exact hno ⟨e', hc', hlt, h1⟩
  let ePrev : Idx p q := ⟨e.row, e.col - 1, e.row_pos, e.row_le, by omega,
    by have := e.col_le_row; omega, by have := e.col_le_q; omega⟩
  have h6 := hxy.2.2 ePrev
  have hy_zero : ∑ e' ∈ colSet p q e.row (e.col - 1), y (Arc.diag e') = 0 := by
    refine Finset.sum_eq_zero fun e' he' => ?_
    have hnn := hxy.1.1 (Arc.diag e')
    have hle := hxy.2.1 e'
    have hx0 := hcol_zero e' he'
    linarith
  have hbar_ge : 1 ≤ ∑ e' ∈ barSet p q e.row (e.col - 1), x e' := by
    have hmem : e ∈ barSet p q e.row (e.col - 1) := mem_barSet.mpr ⟨rfl, by omega⟩
    calc (1 : ℚ) = x e := he1.symm
      _ ≤ ∑ e' ∈ barSet p q e.row (e.col - 1), x e' :=
          Finset.single_le_sum (fun u _ => (inP_bounds hxy).1 u |>.1) hmem
  simp only [ePrev] at h6
  linarith

/-- **Theorem 6 (Faenza–Kaibel 2009, p. 11):** The packing orbitope `O^{\le}_{p,q}` is the exact
orthogonal projection of `P_{p,q}` onto the `x`-space `ℚ^{I_{p,q}}`. -/
theorem theorem6_projection_packing {p q : ℕ} (hpq : q ≤ p) :
    Prod.fst '' PolytopeP hpq = PackingOrbitope p q := by
  ext x
  constructor
  · rintro ⟨⟨x', y⟩, hxy, rfl⟩
    rw [polytopeP_eq_convexHull_binary hpq] at hxy
    have hmem : Prod.fst (x', y) ∈
        (LinearMap.fst ℚ (Idx p q → ℚ) (Arc p q → ℚ)) ''
          convexHull ℚ {uv ∈ PolytopeP hpq |
            (∀ e : Idx p q, uv.1 e = 0 ∨ uv.1 e = 1) ∧
            (∀ a : Arc p q, uv.2 a = 0 ∨ uv.2 a = 1)} :=
      ⟨(x', y), hxy, rfl⟩
    rw [LinearMap.image_convexHull] at hmem
    refine convexHull_mono ?_ hmem
    rintro _ ⟨⟨u, v⟩, ⟨huv, huBin, _⟩, rfl⟩
    exact binary_inP_isPackingMatrix huv huBin
  · intro hx
    have hPconv : Convex ℚ (PolytopeP hpq) := by
      have himg := isRationalPolyhedron_convex (polytopeP_isRationalPolyhedron hpq)
      have hpre := himg.linear_preimage (packPair p q).toLinearMap
      have hsame : (packPair p q).toLinearMap ⁻¹' (packPair p q '' PolytopeP hpq) =
          PolytopeP hpq := by
        ext uv; simp [(packPair p q).injective.mem_set_image]
      rwa [hsame] at hpre
    have hproj_conv : Convex ℚ (Prod.fst '' PolytopeP hpq) :=
      hPconv.linear_image (LinearMap.fst ℚ (Idx p q → ℚ) (Arc p q → ℚ))
    refine convexHull_min ?_ hproj_conv hx
    intro v hv
    exact ⟨(v, pathFlow (packingVertexPath v)), packingVertex_inP hpq hv, rfl⟩

/-- **Corollary 7 algorithm (`solvePackingLP`):** computes an optimal packing vertex for
`max{⟨d, x⟩ : x ∈ O^{\le}_{p,q}}` by running `dpBestPath` on `D_{p,q}` (`O(pq)` vertices/arcs)
and recovering `x⋆` via Theorem 4 Claim (2). -/
def solvePackingLP {p q : ℕ} (d : Idx p q → ℚ) : Idx p q → ℚ :=
  theorem4_claim2_x d (dpBestPath (cTildeVec d 0))

/-- **Corollary 7 (Faenza–Kaibel 2009, p. 11):** For any objective `d ∈ ℚ^{I_{p,q}}`,
`solvePackingLP d` is a packing vertex maximizing `⟨d, x⟩` over `O^{\le}_{p,q}` using a DAG of
size `|V_{p,q}| ≤ (p + 1)(q + 1) + 2` and `|A_{p,q}| ≤ 2pq + p + q + 2`. -/
theorem corollary7_solvePackingLP {p q : ℕ} (hpq : q ≤ p) (d : Idx p q → ℚ) :
    IsPackingMatrix p q (solvePackingLP d) ∧
    solvePackingLP d ∈ PackingOrbitope p q ∧
    (∀ x ∈ PackingOrbitope p q, ∑ e : Idx p q, d e * x e ≤ ∑ e : Idx p q, d e * solvePackingLP d e) ∧
    Fintype.card (Vertex p q) ≤ (p + 1) * (q + 1) + 2 ∧
    Fintype.card (Arc p q) ≤ 2 * p * q + p + q + 2 := by
  let P := dpBestPath (cTildeVec d 0)
  obtain ⟨hinP, heq⟩ := theorem4_claim2 hpq d 0 P
  have hpack : IsPackingMatrix p q (solvePackingLP d) :=
    binary_inP_isPackingMatrix hinP (theorem4_claim2_x_binary d P)
  refine ⟨hpack, subset_convexHull ℚ _ hpack, ?_, card_vertex_le p q, card_arc_le hpq⟩
  intro x hx
  rw [← theorem6_projection_packing hpq] at hx
  rcases hx with ⟨⟨x', y⟩, hxy, rfl⟩
  have h1 := theorem4_claim1 d 0 hxy
  have hdp := dpBestPath_is_optimal hpq (cTildeVec d 0) hxy.1
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h1 heq
  change ∑ e : Idx p q, d e * x' e ≤ ∑ e : Idx p q, d e * theorem4_claim2_x d P e
  linarith

/-- **Partitioning extended formulation predicate `P^{=}_{p,q}` (Section 3.2, p. 12):**
`(x, y) ∈ P_{p,q}` with `x(row_i) = 1` for all `i ∈ [p]`. -/
def InPEq {p q : ℕ} (hpq : q ≤ p) (x : Idx p q → ℚ) (y : Arc p q → ℚ) : Prop :=
  InP hpq x y ∧ ∀ i, 1 ≤ i → i ≤ p → ∑ e ∈ rowSet p q i, x e = 1

/-- **Partitioning extended formulation polytope `P^{=}_{p,q}`.** -/
def PolytopePEq {p q : ℕ} (hpq : q ≤ p) : Set ((Idx p q → ℚ) × (Arc p q → ℚ)) :=
  {xy | InPEq hpq xy.1 xy.2}

/-- **Corollary 8 (Faenza–Kaibel 2009, p. 12):** `P^{=}_{p,q}` is an extended formulation of the
partitioning orbitope `O^{=}_{p,q}` (`proj_x(P^{=}_{p,q}) = O^{=}_{p,q}`). -/
theorem corollary8_projection_partitioning {p q : ℕ} (hpq : q ≤ p) :
    Prod.fst '' PolytopePEq hpq = PartitioningOrbitope p q := by
  rw [partitioningOrbitope_eq_face, ← theorem6_projection_packing hpq]
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, PolytopePEq, InPEq, PolytopeP]
  constructor
  · rintro ⟨⟨x', y⟩, ⟨hxy, hrows⟩, rfl⟩
    exact ⟨⟨(x', y), hxy, rfl⟩, hrows⟩
  · rintro ⟨⟨⟨x', y⟩, hxy, rfl⟩, hrows⟩
    exact ⟨(x', y), ⟨hxy, hrows⟩, rfl⟩

/-- `P^{=}_{p,q}` is an integer polyhedron (`IsIntegerPolyhedron`). -/
theorem polytopePEq_isIntegerPolyhedron {p q : ℕ} (hpq : q ≤ p) :
    IsIntegerPolyhedron (packPair p q '' PolytopePEq hpq) := by
  have hP := polytopeP_isRationalPolyhedron hpq
  rcases hP with ⟨m, A, b, hEq⟩
  let d := Fintype.card (Idx p q) + Fintype.card (Arc p q)
  let baseL : List (LinIneq d) := (List.finRange m).map fun i => ⟨A i, b i⟩
  let rowGe (i : ℕ) : LinIneq d :=
    ⟨packPair p q (fun e => if e ∈ rowSet p q i then -1 else 0, 0), -1⟩
  let L : List (LinIneq d) := baseL ++ (Finset.Icc 1 p).toList.map rowGe
  have hrat : IsRationalPolyhedron (packPair p q '' PolytopePEq hpq) := by
    have hset : packPair p q '' PolytopePEq hpq =
        {z : Fin d → ℚ | ∀ ineq ∈ L, ineq.coeff ⬝ᵥ z ≤ ineq.rhs} := by
      ext z
      constructor
      · rintro ⟨⟨x, y⟩, ⟨hxy, hrows⟩, rfl⟩ ineq hineq
        simp only [L, baseL, List.mem_append, List.mem_map, List.mem_finRange, true_and,
          Finset.mem_toList, Finset.mem_Icc] at hineq
        rcases hineq with ⟨r, rfl⟩ | ⟨i, ⟨hi1, hip⟩, rfl⟩
        · have hzP : packPair p q (x, y) ∈ {w | A *ᵥ w ≤ b} := by
            rw [← hEq]; exact ⟨(x, y), hxy, rfl⟩
          exact hzP r
        · rw [dotProduct_packPair]
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
          have hneg : ∑ e : Idx p q, (if e ∈ rowSet p q i then (-1 : ℚ) else 0) * x e =
              -(∑ e ∈ rowSet p q i, x e) := by
            calc ∑ e : Idx p q, (if e ∈ rowSet p q i then (-1 : ℚ) else 0) * x e
                = ∑ e : Idx p q, -((if e ∈ rowSet p q i then (1 : ℚ) else 0) * x e) :=
                  Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
              _ = -(∑ e : Idx p q, (if e ∈ rowSet p q i then (1 : ℚ) else 0) * x e) :=
                  Finset.sum_neg_distrib _
              _ = -(∑ e ∈ rowSet p q i, x e) := by rw [sum_ite_one_mul]
          rw [hneg, hrows i hi1 hip]
      · intro hz
        have hzP : z ∈ packPair p q '' PolytopeP hpq := by
          rw [hEq]
          intro r
          exact hz ⟨A r, b r⟩ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange r)))
        rcases hzP with ⟨⟨x, y⟩, hxy, rfl⟩
        refine ⟨(x, y), ⟨hxy, fun i hi1 hip => ?_⟩, rfl⟩
        have hle := (inP_bounds hxy).2 i
        have hge := hz (rowGe i)
          (List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.mpr
            (Finset.mem_Icc.mpr ⟨hi1, hip⟩))))
        rw [dotProduct_packPair] at hge
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at hge
        have hneg : ∑ e : Idx p q, (if e ∈ rowSet p q i then (-1 : ℚ) else 0) * x e =
            -(∑ e ∈ rowSet p q i, x e) := by
          calc ∑ e : Idx p q, (if e ∈ rowSet p q i then (-1 : ℚ) else 0) * x e
              = ∑ e : Idx p q, -((if e ∈ rowSet p q i then (1 : ℚ) else 0) * x e) :=
                Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
            _ = -(∑ e : Idx p q, (if e ∈ rowSet p q i then (1 : ℚ) else 0) * x e) :=
                Finset.sum_neg_distrib _
            _ = -(∑ e ∈ rowSet p q i, x e) := by rw [sum_ite_one_mul]
        linarith
    rw [hset]
    exact isRationalPolyhedron_of_list L
  -- Every point of face `P^{=}` is a convex combination of `{0, 1}`-points of `P^{=}` because
  -- `x(row_i) ≤ 1` holds on all of `P_{p,q}` (same face argument as `partitioningOrbitope_eq_face`).
  refine ⟨hrat, Set.Subset.antisymm ?_ ?_⟩
  · exact convexHull_min Set.inter_subset_left (isRationalPolyhedron_convex hrat)
  · rintro z ⟨⟨x, y⟩, ⟨hxy, hrows⟩, rfl⟩
    have hmemP : (x, y) ∈ convexHull ℚ {uv ∈ PolytopeP hpq |
        (∀ e : Idx p q, uv.1 e = 0 ∨ uv.1 e = 1) ∧
        (∀ a : Arc p q, uv.2 a = 0 ∨ uv.2 a = 1)} := by
      rw [← polytopeP_eq_convexHull_binary hpq]; exact hxy
    rw [convexHull_eq] at hmemP
    rcases hmemP with ⟨ι, t, w, u, hw, hwsum, hu, huEq⟩
    let tPos := t.filter fun k => 0 < w k
    have hface : ∀ k ∈ tPos, InPEq hpq (u k).1 (u k).2 := by
      intro k hk
      rw [Finset.mem_filter] at hk
      refine ⟨(hu k hk.1).1, fun i hi1 hip => ?_⟩
      have htot : ∑ m ∈ t, w m * (1 - ∑ e ∈ rowSet p q i, (u m).1 e) = 0 := by
        have hcm : ∑ e ∈ rowSet p q i, x e = ∑ m ∈ t, w m * ∑ e ∈ rowSet p q i, (u m).1 e := by
          have hx_eq : x = (t.centerMass w u).1 := congrArg Prod.fst huEq.symm
          rw [hx_eq]
          simp only [Finset.centerMass, hwsum, inv_one, one_smul, Prod.fst_sum, Prod.smul_fst,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
        calc ∑ m ∈ t, w m * (1 - ∑ e ∈ rowSet p q i, (u m).1 e)
            = (∑ m ∈ t, w m) - ∑ m ∈ t, w m * ∑ e ∈ rowSet p q i, (u m).1 e := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun m _ => by ring
          _ = 1 - ∑ e ∈ rowSet p q i, x e := by rw [hwsum, hcm]
          _ = 0 := by rw [hrows i hi1 hip]; ring
      have hnn : ∀ m ∈ t, 0 ≤ w m * (1 - ∑ e ∈ rowSet p q i, (u m).1 e) :=
        fun m hm => mul_nonneg (hw m hm) (by linarith [(inP_bounds (hu m hm).1).2 i])
      have hk0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp htot k hk.1
      have hdiff0 : 1 - ∑ e ∈ rowSet p q i, (u k).1 e = 0 :=
        (mul_eq_zero.mp hk0).resolve_left (ne_of_gt hk.2)
      linarith
    have hwpos : ∑ k ∈ tPos, w k = 1 := by
      rw [← hwsum]
      refine Finset.sum_subset (Finset.filter_subset _ t) fun k hk hnot => ?_
      rw [Finset.mem_filter] at hnot
      have := hw k hk
      have : ¬ 0 < w k := fun hp => hnot ⟨hk, hp⟩
      linarith
    have hcm_eq : t.centerMass w u = tPos.centerMass w u := by
      simp only [Finset.centerMass, hwsum, hwpos, inv_one, one_smul]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ t) fun k hk hnot => ?_
      rw [Finset.mem_filter] at hnot
      have := hw k hk
      have : ¬ 0 < w k := fun hp => hnot ⟨hk, hp⟩
      have hw0 : w k = 0 := by linarith
      rw [hw0, zero_smul]
    have hmem_face : (x, y) ∈ convexHull ℚ
        {uv ∈ PolytopePEq hpq |
          (∀ e : Idx p q, uv.1 e = 0 ∨ uv.1 e = 1) ∧
          (∀ a : Arc p q, uv.2 a = 0 ∨ uv.2 a = 1)} := by
      rw [← huEq, hcm_eq]
      exact Finset.centerMass_mem_convexHull tPos
        (fun k hk => hw k (Finset.mem_filter.mp hk).1) (by linarith [hwpos])
        (fun k hk => ⟨hface k hk, (hu k (Finset.mem_filter.mp hk).1).2⟩)
    have himg : packPair p q (x, y) ∈
        (packPair p q).toLinearMap '' convexHull ℚ
          {uv ∈ PolytopePEq hpq |
            (∀ e : Idx p q, uv.1 e = 0 ∨ uv.1 e = 1) ∧
            (∀ a : Arc p q, uv.2 a = 0 ∨ uv.2 a = 1)} :=
      ⟨(x, y), hmem_face, rfl⟩
    rw [LinearMap.image_convexHull] at himg
    refine convexHull_mono ?_ himg
    rintro _ ⟨uv, ⟨huv, huBin, hvBin⟩, rfl⟩
    refine ⟨⟨uv, huv, rfl⟩, binary_mem_integerPoints fun i => ?_⟩
    let f : (Idx p q ⊕ Arc p q) → ℚ := Sum.elim uv.1 uv.2
    change f (((Equiv.sumCongr (idxFinEquiv p q) (arcFinEquiv p q)).trans finSumFinEquiv).symm i) = 0 ∨
      f (((Equiv.sumCongr (idxFinEquiv p q) (arcFinEquiv p q)).trans finSumFinEquiv).symm i) = 1
    generalize (((Equiv.sumCongr (idxFinEquiv p q) (arcFinEquiv p q)).trans finSumFinEquiv).symm i) = s
    cases s with
    | inl e => exact huBin e
    | inr a => exact hvBin a

/-- Positive row-shift constant `M_i(d) = 1 + ∑_{e ∈ row_i} |d e|` guaranteeing `d e + M_{e.row} ≥ 1`. -/
def shiftRowConst {p q : ℕ} (d : Idx p q → ℚ) (i : ℕ) : ℚ :=
  1 + ∑ e ∈ rowSet p q i, |d e|

/-- Strictly positive row-shifted objective `d'(e) = d(e) + shiftRowConst d e.row ≥ 1`. -/
def shiftObj {p q : ℕ} (d : Idx p q → ℚ) (e : Idx p q) : ℚ :=
  d e + shiftRowConst d e.row

/-- Every entry of `shiftObj d` is at least `1 > 0`. -/
theorem one_le_shiftObj {p q : ℕ} (d : Idx p q → ℚ) (e : Idx p q) : 1 ≤ shiftObj d e := by
  unfold shiftObj shiftRowConst
  have hle : |d e| ≤ ∑ u ∈ rowSet p q e.row, |d u| :=
    Finset.single_le_sum (fun u _ => abs_nonneg (d u)) (mem_rowSet.mpr rfl)
  have hneg : -|d e| ≤ d e := neg_abs_le (d e)
  linarith

/-- On any partitioning vector (`∀ i ∈ [p], x(row_i) = 1`), `shiftObj d` shifts `⟨d, x⟩` by the
exact constant `∑_{i=1}^p shiftRowConst d i`. -/
theorem dot_shiftObj_partitioning {p q : ℕ} (d : Idx p q → ℚ) {x : Idx p q → ℚ}
    (hrows : ∀ i, 1 ≤ i → i ≤ p → ∑ e ∈ rowSet p q i, x e = 1) :
    ∑ e : Idx p q, shiftObj d e * x e =
      (∑ e : Idx p q, d e * x e) + ∑ i ∈ Finset.Icc 1 p, shiftRowConst d i := by
  have huniv : (Finset.univ : Finset (Idx p q)) = (Finset.Icc 1 p).biUnion (rowSet p q) := by
    ext e; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_Icc, mem_rowSet, true_iff]
    exact ⟨e.row, ⟨e.row_pos, e.row_le⟩, rfl⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 p : Set ℕ) (rowSet p q) := fun a _ b _ hab =>
    Finset.disjoint_left.mpr fun e ha hb => hab ((mem_rowSet.mp ha).symm.trans (mem_rowSet.mp hb))
  have hshift_part : ∑ e : Idx p q, shiftRowConst d e.row * x e =
      ∑ i ∈ Finset.Icc 1 p, shiftRowConst d i := by
    conv_lhs => rw [huniv]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hip⟩
    calc ∑ e ∈ rowSet p q i, shiftRowConst d e.row * x e
        = ∑ e ∈ rowSet p q i, shiftRowConst d i * x e :=
          Finset.sum_congr rfl fun e he => by rw [mem_rowSet.mp he]
      _ = shiftRowConst d i * ∑ e ∈ rowSet p q i, x e := (Finset.mul_sum _ _ _).symm
      _ = shiftRowConst d i := by rw [hrows i hi1 hip, mul_one]
  calc ∑ e : Idx p q, shiftObj d e * x e
      = (∑ e : Idx p q, d e * x e) + ∑ e : Idx p q, shiftRowConst d e.row * x e := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ => by unfold shiftObj; ring
    _ = (∑ e : Idx p q, d e * x e) + ∑ i ∈ Finset.Icc 1 p, shiftRowConst d i := by
        rw [hshift_part]

/-- **Corollary 9 algorithm (`solvePartitioningLP`):** runs `solvePackingLP` on the strictly
positive row-shifted objective `shiftObj d`. -/
def solvePartitioningLP {p q : ℕ} (d : Idx p q → ℚ) : Idx p q → ℚ :=
  solvePackingLP (shiftObj d)

/-- **Corollary 9 (Faenza–Kaibel 2009, p. 12):** For `1 ≤ q ≤ p` and any objective
`d ∈ ℚ^{I_{p,q}}`, `solvePartitioningLP d` is a partitioning vertex maximizing `⟨d, x⟩` over
`O^{=}_{p,q}` via the `O(pq)` DAG DP. -/
theorem corollary9_solvePartitioningLP {p q : ℕ} (hpq : q ≤ p) (hq : 1 ≤ q) (d : Idx p q → ℚ) :
    IsPartitioningMatrix p q (solvePartitioningLP d) ∧
    solvePartitioningLP d ∈ PartitioningOrbitope p q ∧
    (∀ x ∈ PartitioningOrbitope p q,
      ∑ e : Idx p q, d e * x e ≤ ∑ e : Idx p q, d e * solvePartitioningLP d e) := by
  obtain ⟨hpack, _, hopt, _, _⟩ := corollary7_solvePackingLP hpq (shiftObj d)
  let xStar := solvePartitioningLP d
  have hrows : ∀ i, 1 ≤ i → i ≤ p → ∑ e ∈ rowSet p q i, xStar e = 1 := by
    intro i hi1 hip
    have hle := hpack.2.1 i
    by_contra hne
    have hzero : ∑ e ∈ rowSet p q i, xStar e = 0 := by
      by_contra hnz
      have hex : ∃ e ∈ rowSet p q i, xStar e = 1 := by
        by_contra hnone
        apply hnz
        refine Finset.sum_eq_zero fun e he => ?_
        rcases hpack.1 e with h0 | h1
        · exact h0
        · exact False.elim (hnone ⟨e, he, h1⟩)
      rcases hex with ⟨e0, he0, h1⟩
      have hge : 1 ≤ ∑ e ∈ rowSet p q i, xStar e := by
        calc (1 : ℚ) = xStar e0 := h1.symm
          _ ≤ ∑ e ∈ rowSet p q i, xStar e :=
              Finset.single_le_sum (fun u _ => (isPackingMatrix_bounds hpack u).1) he0
      exact hne (le_antisymm hle hge)
    let e1 : Idx p q := ⟨i, 1, hi1, hip, le_rfl, hi1, hq⟩
    have hpack' : IsPackingMatrix p q (Function.update xStar e1 1) :=
      isPackingMatrix_set_col1 hpack e1 rfl hzero
    have hle_opt := hopt (Function.update xStar e1 1) (subset_convexHull ℚ _ hpack')
    have hx_e1_0 : xStar e1 = 0 := by
      have hnn : ∀ u ∈ rowSet p q i, 0 ≤ xStar u := fun u _ => (isPackingMatrix_bounds hpack u).1
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero e1 (mem_rowSet.mpr rfl)
    have hdiff : ∑ e : Idx p q, shiftObj d e * Function.update xStar e1 1 e =
        (∑ e : Idx p q, shiftObj d e * xStar e) + shiftObj d e1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e1),
        ← Finset.add_sum_erase _ (fun e => shiftObj d e * xStar e) (Finset.mem_univ e1),
        Function.update_self, hx_e1_0, mul_one, mul_zero, zero_add]
      have hrest : ∑ e ∈ Finset.univ.erase e1, shiftObj d e * Function.update xStar e1 1 e =
          ∑ e ∈ Finset.univ.erase e1, shiftObj d e * xStar e :=
        Finset.sum_congr rfl fun e he => by
          rw [Function.update_of_ne (Finset.mem_erase.mp he).1]
      rw [hrest]; ring
    have hpos := one_le_shiftObj d e1
    change ∑ e : Idx p q, shiftObj d e * Function.update xStar e1 1 e ≤
      ∑ e : Idx p q, shiftObj d e * xStar e at hle_opt
    linarith
  have hpart : IsPartitioningMatrix p q xStar := ⟨hpack, hrows⟩
  refine ⟨hpart, subset_convexHull ℚ _ hpart, fun x hx => ?_⟩
  rw [partitioningOrbitope_eq_face] at hx
  have hle_shift : ∑ e : Idx p q, shiftObj d e * x e ≤ ∑ e : Idx p q, shiftObj d e * xStar e :=
    hopt x hx.1
  rw [dot_shiftObj_partitioning d hx.2, dot_shiftObj_partitioning d hrows] at hle_shift
  linarith

end Theorem6AndCorollaries

/-! ## Section 4: Compact Extended Formulation `P^{comp}_{p,q}` and Theorem 10 -/

section CompactFormulationTheorem10

/-- Zero-extended lookup `f(i, j)` on `I_{p,q}`, returning `0` whenever `(i, j) ∉ I_{p,q}`
(matching Section 3.3's boundary convention `z_{i, q(i) + 1} = 0`, `w_{j - 1, j} = 0`,
`w_{i, q + 1} = 0`). -/
def extIdxVal {p q : ℕ} (f : Idx p q → ℚ) (i j : ℕ) : ℚ :=
  if h : 1 ≤ i ∧ i ≤ p ∧ 1 ≤ j ∧ j ≤ i ∧ j ≤ q then
    f ⟨i, j, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  else 0

/-- Evaluating `extIdxVal f` at an index `e ∈ I_{p,q}` recovers `f e`. -/
theorem extIdxVal_eq {p q : ℕ} (f : Idx p q → ℚ) (e : Idx p q) :
    extIdxVal f e.row e.col = f e := by
  unfold extIdxVal
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨e.row_pos, e.row_le, e.col_pos, e.col_le_row, e.col_le_q⟩)

/-- Evaluating `extIdxVal f i j` outside `I_{p,q}` yields `0`. -/
theorem extIdxVal_zero {p q : ℕ} (f : Idx p q → ℚ) {i j : ℕ}
    (h : ¬ (1 ≤ i ∧ i ≤ p ∧ 1 ≤ j ∧ j ≤ i ∧ j ≤ q)) :
    extIdxVal f i j = 0 := by
  unfold extIdxVal
  simp only [h, ↓reduceDIte]

/-- **Defining system `(14)–(19)` of `P^{comp}_{p,q}` (Section 3.3, p. 13).**
Uses the exact index bounds of Eqs. `(14)–(19)` with zero-extended boundary convention. -/
def InPComp {p q : ℕ} (hpq : q ≤ p) (hq : 1 ≤ q) (z w : Idx p q → ℚ) : Prop :=
  -- (14) `w_{i, j} - w_{i - 1, j} ≥ 0` for `(i, j) ∈ I_{p,q}`
  (∀ e : Idx p q, 0 ≤ w e - extIdxVal w (e.row - 1) e.col) ∧
  -- (15) `w_{i, j} - w_{i + 1, j + 1} ≥ 0` for `(i, j) ∈ I_{p,q}`, `i < p`
  (∀ e : Idx p q, e.row < p → 0 ≤ w e - extIdxVal w (e.row + 1) (e.col + 1)) ∧
  -- (16) `w_{p, 1} ≤ 1`
  (w ⟨p, 1, le_trans hq hpq, le_rfl, le_rfl, le_trans hq hpq, hq⟩ ≤ 1) ∧
  -- (17) `w_{i, j} - w_{i - 1, j} - z_{i, j} + z_{i, j + 1} ≤ 0` for `(i, j) ∈ I_{p,q}`
  (∀ e : Idx p q, w e - extIdxVal w (e.row - 1) e.col - z e + extIdxVal z e.row (e.col + 1) ≤ 0) ∧
  -- (18) `z_{i, j} - w_{i, j} ≤ 0` for `(i, j) ∈ I_{p,q}`
  (∀ e : Idx p q, z e - w e ≤ 0) ∧
  -- (19) `w_{i, q(i)} ≥ 0` for `i ∈ [p]`
  (∀ (i : ℕ) (hi1 : 1 ≤ i) (hip : i ≤ p),
    0 ≤ w ⟨i, qBound q i, hi1, hip, by unfold qBound; omega,
      Nat.min_le_left i q, Nat.min_le_right i q⟩)

/-- **Compact extended formulation polytope `P^{comp}_{p,q} ⊆ ℚ^{I_{p,q}} × ℚ^{I_{p,q}}`.** -/
def PolytopePComp {p q : ℕ} (hpq : q ≤ p) (hq : 1 ≤ q) :
    Set ((Idx p q → ℚ) × (Idx p q → ℚ)) :=
  {zw | InPComp hpq hq zw.1 zw.2}

/-- **Repaired partitioning face of `P^{comp}_{p,q}` (`[FaenzaK08-E3]`):**
`P^{comp,=}_{p,q} = {(z, w) ∈ P^{comp}_{p,q} : ∀ i ∈ [p], z_{i, 1} = 1}`, correcting the
paper's false `w_{1,1} = 1` face claim in Theorem 10. -/
def InPCompEq {p q : ℕ} (hpq : q ≤ p) (hq : 1 ≤ q) (z w : Idx p q → ℚ) : Prop :=
  InPComp hpq hq z w ∧
  ∀ (i : ℕ) (hi1 : 1 ≤ i) (hip : i ≤ p), z ⟨i, 1, hi1, hip, le_rfl, hi1, hq⟩ = 1

/-- **Repaired compact partitioning polytope `P^{comp,=}_{p,q}`.** -/
def PolytopePCompEq {p q : ℕ} (hpq : q ≤ p) (hq : 1 ≤ q) :
    Set ((Idx p q → ℚ) × (Idx p q → ℚ)) :=
  {zw | InPCompEq hpq hq zw.1 zw.2}

/-- Forward linear map `(x, y) ↦ (z, w)` of Section 3.3:
`z_{i,j} = x(bar_{i,j})` and `w_{i,j} = y(in^↘(col_{i,j}))`. -/
def toCompact {p q : ℕ} (xy : (Idx p q → ℚ) × (Arc p q → ℚ)) :
    (Idx p q → ℚ) × (Idx p q → ℚ) :=
  (fun e => ∑ e' ∈ barSet p q e.row e.col, xy.1 e',
   fun e => ∑ e' ∈ colSet p q e.row e.col, xy.2 (Arc.diag e'))

/-- Projection from compact `(z, w)` space back to original `x`-space:
`x_{i,j} = z_{i,j} - z_{i, j + 1}`. -/
def compactProjX {p q : ℕ} (zw : (Idx p q → ℚ) × (Idx p q → ℚ)) : Idx p q → ℚ :=
  fun e => zw.1 e - extIdxVal zw.1 e.row (e.col + 1)

/-- Inverse linear map `(z, w) ↦ (x, y)` of Section 3.3 reconstructing all arc variables of
`D_{p,q}` from `w`. -/
def fromCompact {p q : ℕ} (zw : (Idx p q → ℚ) × (Idx p q → ℚ)) :
    (Idx p q → ℚ) × (Arc p q → ℚ) :=
  (compactProjX zw, fun a =>
    match a with
    | .source => 1
    | .diag e => zw.2 e - extIdxVal zw.2 (e.row - 1) e.col
    | .vert v =>
        if v.col = 0 then 1 - extIdxVal zw.2 (v.row + 1) 1
        else extIdxVal zw.2 v.row v.col - extIdxVal zw.2 (v.row + 1) (v.col + 1)
    | .sink j =>
        if j.val = 0 then 1 - extIdxVal zw.2 p 1
        else extIdxVal zw.2 p j.val - extIdxVal zw.2 p (j.val + 1))

/-- Monotonicity of `w` down any column `j` from constraint `(14)`. -/
theorem w_col_mono_of_inPComp {p q : ℕ} {hpq : q ≤ p} {hq : 1 ≤ q} {z w : Idx p q → ℚ}
    (hzw : InPComp hpq hq z w) {e₁ e₂ : Idx p q} (hc : e₁.col = e₂.col) (hr : e₁.row ≤ e₂.row) :
    w e₁ ≤ w e₂ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr
  induction d generalizing e₂ with
  | zero =>
    have heq : e₁ = e₂ := Idx.ext (by omega) hc
    rw [heq]
  | succ k ih =>
    have hr_prev : e₁.row ≤ e₂.row - 1 := by omega
    let ePrev : Idx p q := ⟨e₂.row - 1, e₂.col, by have := e₁.row_pos; omega,
      by have := e₂.row_le; omega, e₂.col_pos,
      by rw [← hc]; exact le_trans e₁.col_le_row hr_prev, e₂.col_le_q⟩
    have hstep := hzw.1 e₂
    have hext : extIdxVal w (e₂.row - 1) e₂.col = w ePrev := extIdxVal_eq w ePrev
    rw [hext] at hstep
    exact le_trans (ih (e₂ := ePrev) hc hr_prev (by simp only [ePrev]; omega)) (by linarith)

/-- The repaired partitioning face `InPCompEq` automatically forces `w_{i, 1} = 1` for every
`i ∈ [p]` (in particular `w_{1, 1} = 1`). -/
theorem inPCompEq_implies_w_col1_one {p q : ℕ} {hpq : q ≤ p} {hq : 1 ≤ q} {z w : Idx p q → ℚ}
    (hzw : InPCompEq hpq hq z w) (i : ℕ) (hi1 : 1 ≤ i) (hip : i ≤ p) :
    w ⟨i, 1, hi1, hip, le_rfl, hi1, hq⟩ = 1 := by
  let ei : Idx p q := ⟨i, 1, hi1, hip, le_rfl, hi1, hq⟩
  let ep : Idx p q := ⟨p, 1, le_trans hq hpq, le_rfl, le_rfl, le_trans hq hpq, hq⟩
  have h18 := hzw.1.2.2.2.2.1 ei
  have hz1 := hzw.2 i hi1 hip
  have hmono := w_col_mono_of_inPComp hzw.1 (e₁ := ei) (e₂ := ep) rfl hip
  have h16 := hzw.1.2.2.1
  linarith

/-- Forward map preserves membership: `(x, y) ∈ P_{p,q} → toCompact (x, y) ∈ P^{comp}_{p,q}`. -/
theorem toCompact_inPComp {p q : ℕ} {hpq : q ≤ p} (hq : 1 ≤ q) {x : Idx p q → ℚ}
    {y : Arc p q → ℚ} (hxy : InP hpq x y) :
    InPComp hpq hq (toCompact (x, y)).1 (toCompact (x, y)).2 := by
  have hcol_diff : ∀ e : Idx p q,
      (toCompact (x, y)).2 e - extIdxVal (toCompact (x, y)).2 (e.row - 1) e.col =
        y (Arc.diag e) := by
    intro e
    by_cases hdiag : e.col = e.row
    · have hnot : ¬ (1 ≤ e.row - 1 ∧ e.row - 1 ≤ p ∧ 1 ≤ e.col ∧ e.col ≤ e.row - 1 ∧ e.col ≤ q) := by
        omega
      rw [extIdxVal_zero _ hnot, sub_zero]
      have hsing : colSet p q e.row e.col = {e} := by
        ext e'
        simp only [mem_colSet, Finset.mem_singleton, Idx.ext_iff]
        constructor
        · rintro ⟨hc, hr⟩; have := e'.col_le_row; exact ⟨by omega, hc⟩
        · rintro ⟨hr, hc⟩; exact ⟨hc, le_of_eq hr⟩
      simp only [toCompact, hsing, Finset.sum_singleton]
    · have hlt : e.col < e.row := lt_of_le_of_ne e.col_le_row hdiag
      let ePrev : Idx p q := ⟨e.row - 1, e.col, by have := e.col_pos; omega,
        by have := e.row_le; omega, e.col_pos, by omega, e.col_le_q⟩
      rw [extIdxVal_eq _ ePrev]
      have hsplit : colSet p q e.row e.col = insert e (colSet p q (e.row - 1) e.col) := by
        ext e'
        simp only [mem_colSet, Finset.mem_insert, Idx.ext_iff]
        constructor
        · rintro ⟨hc, hr⟩
          rcases eq_or_lt_of_le hr with heq | hlt'
          · left; exact ⟨heq, hc⟩
          · right; exact ⟨hc, by omega⟩
        · rintro (⟨hr, hc⟩ | ⟨hc, hr⟩)
          · exact ⟨hc, le_of_eq hr⟩
          · exact ⟨hc, by omega⟩
      have hnot : e ∉ colSet p q (e.row - 1) e.col := by
        simp only [mem_colSet, not_and]; intro _; have := e.row_pos; omega
      simp only [toCompact, ePrev, hsplit, Finset.sum_insert hnot]
      ring
  have hbar_diff : ∀ e : Idx p q,
      (toCompact (x, y)).1 e - extIdxVal (toCompact (x, y)).1 e.row (e.col + 1) = x e := by
    intro e
    by_cases hlt : e.col + 1 ≤ qBound q e.row
    · let eNext : Idx p q := ⟨e.row, e.col + 1, e.row_pos, e.row_le, by omega,
        by unfold qBound at hlt; omega, by unfold qBound at hlt; omega⟩
      rw [extIdxVal_eq _ eNext]
      simp only [toCompact, eNext, barSet_eq_insert_succ e,
        Finset.sum_insert (not_mem_barSet_succ e)]
      ring
    · have hnot : ¬ (1 ≤ e.row ∧ e.row ≤ p ∧ 1 ≤ e.col + 1 ∧ e.col + 1 ≤ e.row ∧ e.col + 1 ≤ q) := by
        unfold qBound at hlt; omega
      rw [extIdxVal_zero _ hnot, sub_zero]
      have hemp : barSet p q e.row (e.col + 1) = ∅ := barSet_eq_empty_of_gt (by omega)
      simp only [toCompact, barSet_eq_insert_succ e, hemp,
        Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e; rw [hcol_diff e]; exact hxy.1.1 (Arc.diag e)
  · intro e hrl
    let v : VertIdx p q := ⟨e.row, e.col, hrl, e.col_le_row, e.col_le_q⟩
    have hve := unitFlow_vert_eq_bar_sub hxy.1 v e.col_pos
    have hw_e : (toCompact (x, y)).2 e = flowOnSubset y (barSet p q e.row e.col) :=
      remark3_col_eq_bar hxy.1 e
    have hw_next : extIdxVal (toCompact (x, y)).2 (e.row + 1) (e.col + 1) =
        flowOnSubset y (barSet p q (e.row + 1) (e.col + 1)) := by
      by_cases hcq : e.col < q
      · let eNext : Idx p q := ⟨e.row + 1, e.col + 1, by omega, hrl, by omega,
          Nat.add_le_add_right e.col_le_row 1, hcq⟩
        rw [extIdxVal_eq _ eNext]
        exact remark3_col_eq_bar hxy.1 eNext
      · have hnot : ¬ (1 ≤ e.row + 1 ∧ e.row + 1 ≤ p ∧ 1 ≤ e.col + 1 ∧
            e.col + 1 ≤ e.row + 1 ∧ e.col + 1 ≤ q) := by omega
        rw [extIdxVal_zero _ hnot]
        have hemp : barSet p q (e.row + 1) (e.col + 1) = ∅ :=
          barSet_eq_empty_of_gt (by unfold qBound; omega)
        simp [flowOnSubset, hemp]
    rw [hw_e, hw_next]
    have hvnn := hxy.1.1 (Arc.vert v)
    simp only [v] at hve
    linarith
  · let ep : Idx p q := ⟨p, 1, le_trans hq hpq, le_rfl, le_rfl, le_trans hq hpq, hq⟩
    change (toCompact (x, y)).2 ep ≤ 1
    rw [show (toCompact (x, y)).2 ep = flowOnSubset y (barSet p q p 1) from
      remark3_col_eq_bar hxy.1 ep]
    exact flowOnBar_le_one hxy.1 p 1
  · intro e
    have h1 := hcol_diff e
    have h2 := hbar_diff e
    have h5 := hxy.2.1 e
    linarith
  · intro e
    have h6 := hxy.2.2 e
    simp only [toCompact]
    linarith
  · intro i hi1 hip
    simp only [toCompact]
    exact Finset.sum_nonneg fun e' _ => hxy.1.1 (Arc.diag e')

/-- Inverse map preserves membership: `(z, w) ∈ P^{comp}_{p,q} → fromCompact (z, w) ∈ P_{p,q}`. -/
theorem fromCompact_inP {p q : ℕ} {hpq : q ≤ p} {hq : 1 ≤ q} {z w : Idx p q → ℚ}
    (hzw : InPComp hpq hq z w) :
    InP hpq (fromCompact (z, w)).1 (fromCompact (z, w)).2 := by
  let x := (fromCompact (z, w)).1
  let y := (fromCompact (z, w)).2
  have hw_nn : ∀ e : Idx p q, 0 ≤ w e := by
    intro e
    let eDiag : Idx p q := ⟨e.col, e.col, e.col_pos, le_trans e.col_le_row e.row_le, e.col_pos,
      le_rfl, e.col_le_q⟩
    have h0 := hzw.1 eDiag
    have hnot : ¬ (1 ≤ e.col - 1 ∧ e.col - 1 ≤ p ∧ 1 ≤ e.col ∧ e.col ≤ e.col - 1 ∧ e.col ≤ q) := by
      omega
    rw [extIdxVal_zero w hnot, sub_zero] at h0
    exact le_trans h0 (w_col_mono_of_inPComp hzw (e₁ := eDiag) (e₂ := e) rfl e.col_le_row)
  -- (1) Nonnegativity of every arc flow `y a`.
  have hy_nn : ∀ a : Arc p q, 0 ≤ y a := by
    intro a
    cases a with
    | source => norm_num [y, fromCompact]
    | diag e => exact hzw.1 e
    | vert v =>
      simp only [y, fromCompact]
      split_ifs with hc0
      · let e1 : Idx p q := ⟨v.row + 1, 1, by omega, v.row_lt, le_rfl, by omega, hq⟩
        let ep : Idx p q := ⟨p, 1, le_trans hq hpq, le_rfl, le_rfl, le_trans hq hpq, hq⟩
        rw [extIdxVal_eq w e1]
        have hmono := w_col_mono_of_inPComp hzw (e₁ := e1) (e₂ := ep) rfl v.row_lt
        linarith [hzw.2.2.1]
      · have hc1 : 1 ≤ v.col := by omega
        let ev : Idx p q := v.tailGrid.toIdx hc1
        change 0 ≤ extIdxVal w ev.row ev.col - extIdxVal w (ev.row + 1) (ev.col + 1)
        rw [extIdxVal_eq w ev]
        exact hzw.2.1 ev v.row_lt
    | sink j =>
      simp only [y, fromCompact]
      split_ifs with hj0
      · let ep : Idx p q := ⟨p, 1, le_trans hq hpq, le_rfl, le_rfl, le_trans hq hpq, hq⟩
        rw [extIdxVal_eq w ep]
        linarith [hzw.2.2.1]
      · have hj1 : 1 ≤ j.val := by omega
        have hjp : j.val ≤ p := le_trans (Nat.le_of_lt_succ j.isLt) hpq
        have hjq : j.val ≤ q := Nat.le_of_lt_succ j.isLt
        let ej : Idx p q := ⟨p, j.val, le_trans hj1 hjp, le_rfl, hj1, hjp, hjq⟩
        rw [extIdxVal_eq w ej]
        by_cases hjlt : j.val < q
        · have hjltp : j.val < p := lt_of_lt_of_le hjlt hpq
          let ePrev : Idx p q := ⟨p - 1, j.val, by omega, by omega, hj1, by omega, hjq⟩
          let eNext : Idx p q := ⟨p, j.val + 1, le_trans hj1 hjp, le_rfl, by omega,
            by omega, hjlt⟩
          have h14 := hzw.1 ej
          have h15 := hzw.2.1 ePrev (by simp only [ePrev]; omega)
          rw [extIdxVal_eq w ePrev] at h14
          have hrow_eq : ePrev.row + 1 = p := by simp only [ePrev]; omega
          rw [hrow_eq] at h15
          rw [extIdxVal_eq w eNext] at h15 ⊢
          linarith
        · have hnot : ¬ (1 ≤ p ∧ p ≤ p ∧ 1 ≤ j.val + 1 ∧ j.val + 1 ≤ p ∧ j.val + 1 ≤ q) := by
            omega
          rw [extIdxVal_zero w hnot, sub_zero]
          exact hw_nn ej
  -- (2) Flow conservation at every grid node `v`.
  have hy_bal : ∀ v : GridNode p q,
      ∑ a ∈ inArcsV (Vertex.grid v), y a = ∑ a ∈ outArcsV hpq (Vertex.grid v), y a := by
    intro v
    rcases Nat.eq_zero_or_pos v.row with hr0 | hrpos
    · have hv0 : v = GridNode.origin p q := by
        ext
        · exact hr0
        · have := v.col_le_row; simp only [GridNode.origin]; omega
      subst hv0
      rw [inArcsV_origin, Finset.sum_singleton]
      have h0p : 0 < p := lt_of_lt_of_le hq hpq
      rw [outArcsV_grid_interior hpq (v := GridNode.origin p q) h0p hq,
        Finset.sum_pair (by intro h; cases h)]
      let e11 : Idx p q := ⟨1, 1, le_rfl, h0p, le_rfl, le_rfl, hq⟩
      have hnot0 : ¬ (1 ≤ 0 ∧ 0 ≤ p ∧ 1 ≤ 1 ∧ 1 ≤ 0 ∧ 1 ≤ q) := by omega
      simp only [y, fromCompact, GridNode.origin, ↓reduceIte]
      rw [extIdxVal_eq w e11, extIdxVal_zero w hnot0]
      ring
    · rcases Nat.eq_zero_or_pos v.col with hc0 | hcpos
      · rw [inArcsV_grid_col0 hrpos hc0, Finset.sum_singleton]
        by_cases hrp : v.row = p
        · rw [outArcsV_grid_row_p hpq hrp, Finset.sum_singleton]
          simp only [y, fromCompact, ↓reduceIte, hc0]
          have h1 : v.row - 1 + 1 = p := by omega
          rw [h1]
        · have hrl : v.row < p := lt_of_le_of_ne v.row_le hrp
          rw [outArcsV_grid_interior hpq hrl (by omega : v.col < q),
            Finset.sum_pair (by intro h; cases h)]
          simp only [y, fromCompact, ↓reduceIte, hc0]
          have h1 : v.row - 1 + 1 = v.row := by omega
          have h2 : v.row + 1 - 1 = v.row := by omega
          let eNext : Idx p q := ⟨v.row + 1, 1, by omega, hrl, le_rfl, by omega, hq⟩
          rw [h1, h2, extIdxVal_eq w eNext]
          ring
      · let e : Idx p q := v.toIdx hcpos
        have hv_eq : v = e.toGridNode := by ext <;> rfl
        rw [hv_eq]
        have hin : ∑ a ∈ inArcsV (Vertex.grid e.toGridNode), y a =
            w e - extIdxVal w e.row (e.col + 1) := by
          by_cases hdiag : e.col = e.row
          · rw [inArcsV_idx_diag e hdiag, Finset.sum_singleton]
            simp only [y, fromCompact]
            have hnot1 : ¬ (1 ≤ e.row - 1 ∧ e.row - 1 ≤ p ∧ 1 ≤ e.col ∧
                e.col ≤ e.row - 1 ∧ e.col ≤ q) := by omega
            have hnot2 : ¬ (1 ≤ e.row ∧ e.row ≤ p ∧ 1 ≤ e.col + 1 ∧
                e.col + 1 ≤ e.row ∧ e.col + 1 ≤ q) := by omega
            rw [extIdxVal_zero w hnot1, extIdxVal_zero w hnot2]
          · have hlt : e.col < e.row := lt_of_le_of_ne e.col_le_row hdiag
            rw [inArcsV_idx_below_diag e hlt, Finset.sum_pair (by intro h; cases h)]
            have hne0 : ¬ (e.col = 0) := by have := e.col_pos; omega
            have h1 : e.row - 1 + 1 = e.row := by have := e.row_pos; omega
            simp only [y, fromCompact, hne0, ↓reduceIte, h1]
            ring
        have hout : ∑ a ∈ outArcsV hpq (Vertex.grid e.toGridNode), y a =
            w e - extIdxVal w e.row (e.col + 1) := by
          by_cases hrp : e.row = p
          · rw [outArcsV_grid_row_p hpq (v := e.toGridNode) hrp, Finset.sum_singleton]
            have hne0 : ¬ (e.col = 0) := by have := e.col_pos; omega
            simp only [y, fromCompact, Idx.toGridNode, hne0, ↓reduceIte]
            have h1 : extIdxVal w p e.col = w e := by
              rw [← extIdxVal_eq w e, hrp]
            have h2 : extIdxVal w p (e.col + 1) = extIdxVal w e.row (e.col + 1) := by
              rw [hrp]
            rw [h1, h2]
          · have hrl : e.row < p := lt_of_le_of_ne e.row_le hrp
            by_cases hcq : e.col = q
            · rw [outArcsV_grid_col_q hpq (v := e.toGridNode) hrl hcq, Finset.sum_singleton]
              have hne0 : ¬ (e.col = 0) := by have := e.col_pos; omega
              simp only [y, fromCompact, Idx.toGridNode, hne0, ↓reduceIte]
              have hnot1 : ¬ (1 ≤ e.row + 1 ∧ e.row + 1 ≤ p ∧ 1 ≤ e.col + 1 ∧
                  e.col + 1 ≤ e.row + 1 ∧ e.col + 1 ≤ q) := by omega
              have hnot2 : ¬ (1 ≤ e.row ∧ e.row ≤ p ∧ 1 ≤ e.col + 1 ∧
                  e.col + 1 ≤ e.row ∧ e.col + 1 ≤ q) := by omega
              rw [extIdxVal_eq w e, extIdxVal_zero w hnot1, extIdxVal_zero w hnot2]
            · have hcl : e.col < q := lt_of_le_of_ne e.col_le_q hcq
              rw [outArcsV_grid_interior hpq (v := e.toGridNode) hrl hcl,
                Finset.sum_pair (by intro h; cases h)]
              have hne0 : ¬ (e.col = 0) := by have := e.col_pos; omega
              have h1 : e.row + 1 - 1 = e.row := by omega
              let eNext : Idx p q := ⟨e.row + 1, e.col + 1, by omega, hrl, by omega,
                Nat.add_le_add_right e.col_le_row 1, hcl⟩
              simp only [y, fromCompact, Idx.toGridNode, hne0, ↓reduceIte, h1]
              rw [extIdxVal_eq w e, extIdxVal_eq w eNext]
              ring
        rw [hin, hout]
  -- (3) Telescoping identities for `x(bar_{i,j}) = z_{i,j}` and `y(in^↘(col_{i,j})) = w_{i,j}`.
  have hbar_tel : ∀ e : Idx p q, ∑ e' ∈ barSet p q e.row e.col, x e' = z e := by
    intro e
    have hind : ∀ d : ℕ, ∀ e0 : Idx p q, qBound q e0.row - e0.col = d →
        ∑ e' ∈ barSet p q e0.row e0.col, x e' = z e0 := by
      intro d
      induction d with
      | zero =>
        intro e0 hd
        have hgt : qBound q e0.row < e0.col + 1 := by unfold qBound at hd ⊢; omega
        have hemp : barSet p q e0.row (e0.col + 1) = ∅ := barSet_eq_empty_of_gt hgt
        rw [barSet_eq_insert_succ e0, hemp, Finset.sum_insert (Finset.notMem_empty _),
          Finset.sum_empty, add_zero]
        have hnot : ¬ (1 ≤ e0.row ∧ e0.row ≤ p ∧ 1 ≤ e0.col + 1 ∧
            e0.col + 1 ≤ e0.row ∧ e0.col + 1 ≤ q) := by unfold qBound at hgt; omega
        simp only [x, fromCompact, compactProjX, extIdxVal_zero z hnot, sub_zero]
      | succ k ih =>
        intro e0 hd
        have hlt : e0.col + 1 ≤ qBound q e0.row := by unfold qBound at hd ⊢; omega
        let eNext : Idx p q := ⟨e0.row, e0.col + 1, e0.row_pos, e0.row_le, by omega,
          by unfold qBound at hlt; omega, by unfold qBound at hlt; omega⟩
        rw [barSet_eq_insert_succ e0, Finset.sum_insert (not_mem_barSet_succ e0)]
        have hrec := ih eNext (by simp only [eNext]; omega)
        simp only [eNext] at hrec
        rw [hrec]
        simp only [x, fromCompact, compactProjX]
        have heq := extIdxVal_eq z eNext
        dsimp only [eNext] at heq
        rw [heq]
        ring
    exact hind (qBound q e.row - e.col) e rfl
  have hcol_tel : ∀ e : Idx p q, ∑ e' ∈ colSet p q e.row e.col, y (Arc.diag e') = w e := by
    intro e
    have hind : ∀ d : ℕ, ∀ e0 : Idx p q, e0.row - e0.col = d →
        ∑ e' ∈ colSet p q e0.row e0.col, y (Arc.diag e') = w e0 := by
      intro d
      induction d with
      | zero =>
        intro e0 hd
        have hsing : colSet p q e0.row e0.col = {e0} := by
          ext e'; simp only [mem_colSet, Finset.mem_singleton, Idx.ext_iff]
          constructor
          · rintro ⟨hc, hr⟩; have := e'.col_le_row; exact ⟨by omega, hc⟩
          · rintro ⟨hr, hc⟩; exact ⟨hc, le_of_eq hr⟩
        have hnot : ¬ (1 ≤ e0.row - 1 ∧ e0.row - 1 ≤ p ∧ 1 ≤ e0.col ∧
            e0.col ≤ e0.row - 1 ∧ e0.col ≤ q) := by omega
        rw [hsing, Finset.sum_singleton]
        simp only [y, fromCompact, extIdxVal_zero w hnot, sub_zero]
      | succ k ih =>
        intro e0 hd
        let ePrev : Idx p q := ⟨e0.row - 1, e0.col, by have := e0.col_pos; omega,
          by have := e0.row_le; omega, e0.col_pos, by omega, e0.col_le_q⟩
        have hsplit : colSet p q e0.row e0.col = insert e0 (colSet p q (e0.row - 1) e0.col) := by
          ext e'; simp only [mem_colSet, Finset.mem_insert, Idx.ext_iff]
          constructor
          · rintro ⟨hc, hr⟩
            rcases eq_or_lt_of_le hr with heq | hlt
            · left; exact ⟨heq, hc⟩
            · right; exact ⟨hc, by omega⟩
          · rintro (⟨hr, hc⟩ | ⟨hc, hr⟩)
            · exact ⟨hc, le_of_eq hr⟩
            · exact ⟨hc, by omega⟩
        have hnot : e0 ∉ colSet p q (e0.row - 1) e0.col := by
          simp only [mem_colSet, not_and]; intro _; have := e0.row_pos; omega
        rw [hsplit, Finset.sum_insert hnot]
        have hrec := ih ePrev (by simp only [ePrev]; omega)
        simp only [ePrev] at hrec
        rw [hrec]
        simp only [y, fromCompact]
        have heq := extIdxVal_eq w ePrev
        dsimp only [ePrev] at heq
        rw [heq]
        ring
    exact hind (e.row - e.col) e rfl
  refine ⟨⟨hy_nn, rfl, hy_bal⟩, ?_, ?_⟩
  · intro e
    have h17 := hzw.2.2.2.1 e
    simp only [fromCompact, compactProjX]
    linarith
  · intro e
    rw [hbar_tel e, hcol_tel e]
    linarith [hzw.2.2.2.2.1 e]

/-- Left-inverse identity: `fromCompact (toCompact (x, y)) = (x, y)` on `P_{p,q}`. -/
theorem fromCompact_toCompact {p q : ℕ} {hpq : q ≤ p} (hq : 1 ≤ q)
    {x : Idx p q → ℚ} {y : Arc p q → ℚ} (hxy : InP hpq x y) :
    fromCompact (toCompact (x, y)) = (x, y) := by
  ext e
  · by_cases hlt : e.col + 1 ≤ qBound q e.row
    · let eNext : Idx p q := ⟨e.row, e.col + 1, e.row_pos, e.row_le, by omega,
        by unfold qBound at hlt; omega, by unfold qBound at hlt; omega⟩
      simp only [fromCompact, compactProjX, extIdxVal_eq _ eNext, toCompact, eNext,
        barSet_eq_insert_succ e, Finset.sum_insert (not_mem_barSet_succ e)]
      ring
    · have hnot : ¬ (1 ≤ e.row ∧ e.row ≤ p ∧ 1 ≤ e.col + 1 ∧ e.col + 1 ≤ e.row ∧ e.col + 1 ≤ q) := by
        unfold qBound at hlt; omega
      have hemp : barSet p q e.row (e.col + 1) = ∅ := barSet_eq_empty_of_gt (by omega)
      simp only [fromCompact, compactProjX, extIdxVal_zero _ hnot, sub_zero, toCompact,
        barSet_eq_insert_succ e, hemp, Finset.sum_insert (Finset.notMem_empty _),
        Finset.sum_empty, add_zero]
  · cases e with
    | source => exact hxy.1.2.1.symm
    | diag e =>
      by_cases hdiag : e.col = e.row
      · have hnot : ¬ (1 ≤ e.row - 1 ∧ e.row - 1 ≤ p ∧ 1 ≤ e.col ∧
            e.col ≤ e.row - 1 ∧ e.col ≤ q) := by omega
        have hsing : colSet p q e.row e.col = {e} := by
          ext e'; simp only [mem_colSet, Finset.mem_singleton, Idx.ext_iff]
          constructor
          · rintro ⟨hc, hr⟩; have := e'.col_le_row; exact ⟨by omega, hc⟩
          · rintro ⟨hr, hc⟩; exact ⟨hc, le_of_eq hr⟩
        simp only [fromCompact, extIdxVal_zero _ hnot, sub_zero, toCompact, hsing,
          Finset.sum_singleton]
      · have hlt : e.col < e.row := lt_of_le_of_ne e.col_le_row hdiag
        let ePrev : Idx p q := ⟨e.row - 1, e.col, by have := e.col_pos; omega,
          by have := e.row_le; omega, e.col_pos, by omega, e.col_le_q⟩
        have hsplit : colSet p q e.row e.col = insert e (colSet p q (e.row - 1) e.col) := by
          ext e'; simp only [mem_colSet, Finset.mem_insert, Idx.ext_iff]
          constructor
          · rintro ⟨hc, hr⟩
            rcases eq_or_lt_of_le hr with heq | hlt'
            · left; exact ⟨heq, hc⟩
            · right; exact ⟨hc, by omega⟩
          · rintro (⟨hr, hc⟩ | ⟨hc, hr⟩)
            · exact ⟨hc, le_of_eq hr⟩
            · exact ⟨hc, by omega⟩
        have hnot : e ∉ colSet p q (e.row - 1) e.col := by
          simp only [mem_colSet, not_and]; intro _; have := e.row_pos; omega
        simp only [fromCompact, extIdxVal_eq _ ePrev, toCompact, ePrev, hsplit,
          Finset.sum_insert hnot]
        ring
    | vert v =>
      simp only [fromCompact]
      split_ifs with hc0
      · let e1 : Idx p q := ⟨v.row + 1, 1, by omega, v.row_lt, le_rfl, by omega, hq⟩
        rw [extIdxVal_eq _ e1]
        have hrem := remark3_col_eq_bar hxy.1 e1
        have hcol0 := unitFlow_vert_col0_eq hxy.1 v hc0
        simp only [toCompact, e1] at hrem ⊢
        linarith
      · have hc1 : 1 ≤ v.col := by omega
        let ev : Idx p q := v.tailGrid.toIdx hc1
        change extIdxVal (toCompact (x, y)).2 ev.row ev.col -
          extIdxVal (toCompact (x, y)).2 (v.row + 1) (v.col + 1) = y (Arc.vert v)
        rw [extIdxVal_eq _ ev]
        have h1 := remark3_col_eq_bar hxy.1 ev
        have hve := unitFlow_vert_eq_bar_sub hxy.1 v hc1
        have h2 : extIdxVal (toCompact (x, y)).2 (v.row + 1) (v.col + 1) =
            flowOnSubset y (barSet p q (v.row + 1) (v.col + 1)) := by
          by_cases hcq : v.col < q
          · let eNext : Idx p q := ⟨v.row + 1, v.col + 1, by omega, v.row_lt, by omega,
              Nat.add_le_add_right v.col_le_row 1, hcq⟩
            rw [extIdxVal_eq _ eNext]
            exact remark3_col_eq_bar hxy.1 eNext
          · have hnot : ¬ (1 ≤ v.row + 1 ∧ v.row + 1 ≤ p ∧ 1 ≤ v.col + 1 ∧
                v.col + 1 ≤ v.row + 1 ∧ v.col + 1 ≤ q) := by omega
            rw [extIdxVal_zero _ hnot]
            have hemp : barSet p q (v.row + 1) (v.col + 1) = ∅ :=
              barSet_eq_empty_of_gt (by unfold qBound; omega)
            simp [flowOnSubset, hemp]
        rw [h2]
        simp only [toCompact, ev, VertIdx.tailGrid, GridNode.toIdx] at h1 ⊢
        linarith
    | sink j =>
      simp only [fromCompact]
      have hsk := unitFlow_sink_eq hxy.1 j
      split_ifs with hj0
      · simp only [hj0, ↓reduceIte] at hsk
        let ep : Idx p q := ⟨p, 1, le_trans hq hpq, le_rfl, le_rfl, le_trans hq hpq, hq⟩
        rw [extIdxVal_eq _ ep]
        have hrem := remark3_col_eq_bar hxy.1 ep
        simp only [toCompact, ep] at hrem ⊢
        linarith
      · simp only [hj0, ↓reduceIte] at hsk
        have hj1 : 1 ≤ j.val := by omega
        have hjp : j.val ≤ p := le_trans (Nat.le_of_lt_succ j.isLt) hpq
        have hjq : j.val ≤ q := Nat.le_of_lt_succ j.isLt
        let ej : Idx p q := ⟨p, j.val, le_trans hj1 hjp, le_rfl, hj1, hjp, hjq⟩
        rw [extIdxVal_eq _ ej]
        have h1 := remark3_col_eq_bar hxy.1 ej
        have h2 : extIdxVal (toCompact (x, y)).2 p (j.val + 1) =
            flowOnSubset y (barSet p q p (j.val + 1)) := by
          by_cases hjlt : j.val < q
          · let eNext : Idx p q := ⟨p, j.val + 1, le_trans hj1 hjp, le_rfl, by omega,
              by omega, hjlt⟩
            rw [extIdxVal_eq _ eNext]
            exact remark3_col_eq_bar hxy.1 eNext
          · have hnot : ¬ (1 ≤ p ∧ p ≤ p ∧ 1 ≤ j.val + 1 ∧ j.val + 1 ≤ p ∧ j.val + 1 ≤ q) := by
              omega
            rw [extIdxVal_zero _ hnot]
            have hemp : barSet p q p (j.val + 1) = ∅ :=
              barSet_eq_empty_of_gt (by unfold qBound; omega)
            simp [flowOnSubset, hemp]
        rw [h2]
        simp only [toCompact, ej] at h1 ⊢
        linarith

/-- Right-inverse identity: `toCompact (fromCompact (z, w)) = (z, w)` for all `(z, w)`. -/
theorem toCompact_fromCompact {p q : ℕ} (zw : (Idx p q → ℚ) × (Idx p q → ℚ)) :
    toCompact (fromCompact zw) = zw := by
  ext e
  · have hind : ∀ d : ℕ, ∀ e0 : Idx p q, qBound q e0.row - e0.col = d →
        ∑ e' ∈ barSet p q e0.row e0.col, compactProjX zw e' = zw.1 e0 := by
      intro d
      induction d with
      | zero =>
        intro e0 hd
        have hgt : qBound q e0.row < e0.col + 1 := by unfold qBound at hd ⊢; omega
        have hemp : barSet p q e0.row (e0.col + 1) = ∅ := barSet_eq_empty_of_gt hgt
        rw [barSet_eq_insert_succ e0, hemp, Finset.sum_insert (Finset.notMem_empty _),
          Finset.sum_empty, add_zero]
        have hnot : ¬ (1 ≤ e0.row ∧ e0.row ≤ p ∧ 1 ≤ e0.col + 1 ∧
            e0.col + 1 ≤ e0.row ∧ e0.col + 1 ≤ q) := by unfold qBound at hgt; omega
        simp only [compactProjX, extIdxVal_zero zw.1 hnot, sub_zero]
      | succ k ih =>
        intro e0 hd
        have hlt : e0.col + 1 ≤ qBound q e0.row := by unfold qBound at hd ⊢; omega
        let eNext : Idx p q := ⟨e0.row, e0.col + 1, e0.row_pos, e0.row_le, by omega,
          by unfold qBound at hlt; omega, by unfold qBound at hlt; omega⟩
        rw [barSet_eq_insert_succ e0, Finset.sum_insert (not_mem_barSet_succ e0)]
        have hrec := ih eNext (by simp only [eNext]; omega)
        simp only [eNext] at hrec
        rw [hrec]
        simp only [compactProjX]
        have heq := extIdxVal_eq zw.1 eNext
        dsimp only [eNext] at heq
        rw [heq]
        ring
    exact hind (qBound q e.row - e.col) e rfl
  · have hind : ∀ d : ℕ, ∀ e0 : Idx p q, e0.row - e0.col = d →
        ∑ e' ∈ colSet p q e0.row e0.col, (fromCompact zw).2 (Arc.diag e') = zw.2 e0 := by
      intro d
      induction d with
      | zero =>
        intro e0 hd
        have hsing : colSet p q e0.row e0.col = {e0} := by
          ext e'; simp only [mem_colSet, Finset.mem_singleton, Idx.ext_iff]
          constructor
          · rintro ⟨hc, hr⟩; have := e'.col_le_row; exact ⟨by omega, hc⟩
          · rintro ⟨hr, hc⟩; exact ⟨hc, le_of_eq hr⟩
        have hnot : ¬ (1 ≤ e0.row - 1 ∧ e0.row - 1 ≤ p ∧ 1 ≤ e0.col ∧
            e0.col ≤ e0.row - 1 ∧ e0.col ≤ q) := by omega
        rw [hsing, Finset.sum_singleton]
        simp only [fromCompact, extIdxVal_zero zw.2 hnot, sub_zero]
      | succ k ih =>
        intro e0 hd
        let ePrev : Idx p q := ⟨e0.row - 1, e0.col, by have := e0.col_pos; omega,
          by have := e0.row_le; omega, e0.col_pos, by omega, e0.col_le_q⟩
        have hsplit : colSet p q e0.row e0.col = insert e0 (colSet p q (e0.row - 1) e0.col) := by
          ext e'; simp only [mem_colSet, Finset.mem_insert, Idx.ext_iff]
          constructor
          · rintro ⟨hc, hr⟩
            rcases eq_or_lt_of_le hr with heq | hlt
            · left; exact ⟨heq, hc⟩
            · right; exact ⟨hc, by omega⟩
          · rintro (⟨hr, hc⟩ | ⟨hc, hr⟩)
            · exact ⟨hc, le_of_eq hr⟩
            · exact ⟨hc, by omega⟩
        have hnot : e0 ∉ colSet p q (e0.row - 1) e0.col := by
          simp only [mem_colSet, not_and]; intro _; have := e0.row_pos; omega
        rw [hsplit, Finset.sum_insert hnot]
        have hrec := ih ePrev (by simp only [ePrev]; omega)
        simp only [ePrev] at hrec
        rw [hrec]
        simp only [fromCompact]
        have heq := extIdxVal_eq zw.2 ePrev
        dsimp only [ePrev] at heq
        rw [heq]
        ring
    exact hind (e.row - e.col) e rfl

/-- Exact variable count `2 * |I_{p,q}|` of `P^{comp}_{p,q}`. -/
def compactVarCount (p q : ℕ) : ℕ :=
  2 * idxCard p q

/-- Exact total constraint count `4 * |I_{p,q}| + p - q + 1` of system `(14)–(19)`. -/
def compactConstraintCountAll (p q : ℕ) : ℕ :=
  4 * idxCard p q + p - q + 1

/-- Exact constraint count `4 * |I_{p,q}| - q + 1` of system `(14)–(18)` (excluding explicit
nonnegativity constraints `(19)`). -/
def compactConstraintCountExcl19 (p q : ℕ) : ℕ :=
  4 * idxCard p q - q + 1

/-- Exact constraint count `4 * |I_{p,q}| - p - q + 1` excluding all single-variable nonnegativity
constraints (`(19)`, diagonal `(14)`, and column-`q` `(15)`). -/
def compactConstraintCountNonNonneg (p q : ℕ) : ℕ :=
  4 * idxCard p q - p - q + 1

/-- Exact total nonzero coefficient count `10 * |I_{p,q}| - p - 3 * q + 1` across `(14)–(19)`. -/
def compactNonzeroCountAll (p q : ℕ) : ℕ :=
  10 * idxCard p q - p - 3 * q + 1

/-- Exact nonzero coefficient count `10 * |I_{p,q}| - 2 * p - 3 * q + 1` across `(14)–(18)`. -/
def compactNonzeroCountExcl19 (p q : ℕ) : ℕ :=
  10 * idxCard p q - 2 * p - 3 * q + 1

/-- **Theorem 10 size & sparsity bounds (repaired — `[FaenzaK08-P2-1]`):**
Exact counts and tight bounds for `P^{comp}_{p,q}` across all `1 ≤ q ≤ p`, highlighting the exact
`q = 1` equality boundary for `< 2pq` variables and `< 4pq` constraints while `< 10pq` nonzeros
holds strictly everywhere. -/
theorem theorem10_size_bounds {p q : ℕ} (hpq : q ≤ p) (hq : 1 ≤ q) :
    Fintype.card (Idx p q) + Fintype.card (Idx p q) = compactVarCount p q ∧
    compactVarCount p q ≤ 2 * p * q ∧
    (2 ≤ q → compactVarCount p q < 2 * p * q) ∧
    compactConstraintCountExcl19 p q ≤ 4 * p * q ∧
    (2 ≤ q → compactConstraintCountExcl19 p q < 4 * p * q) ∧
    compactConstraintCountNonNonneg p q < 4 * p * q ∧
    compactNonzeroCountAll p q < 10 * p * q ∧
    compactNonzeroCountExcl19 p q < 10 * p * q := by
  have hcard : Fintype.card (Idx p q) = idxCard p q := card_idx_eq hpq
  have hle : idxCard p q ≤ p * q := idxCard_le_mul p q
  have hqpos : 0 < q * (q - 1) / 2 → idxCard p q < p * q := by
    intro hpos
    unfold idxCard
    have hmul : q * (q - 1) / 2 ≤ p * q := by
      have h1 : q * (q - 1) ≤ p * q := by
        calc q * (q - 1) = (q - 1) * q := mul_comm _ _
          _ ≤ p * q := Nat.mul_le_mul_right q (by omega)
      omega
    omega
  have hstrict_idx : 2 ≤ q → idxCard p q < p * q := by
    intro hq2
    apply hqpos
    have : 2 ≤ q * (q - 1) := by
      calc 2 = 2 * 1 := by norm_num
        _ ≤ q * (q - 1) := Nat.mul_le_mul hq2 (by omega)
    omega
  have hvar_eq : Fintype.card (Idx p q) + Fintype.card (Idx p q) = compactVarCount p q := by
    rw [hcard]; unfold compactVarCount; omega
  have hvar_le : compactVarCount p q ≤ 2 * p * q := by
    unfold compactVarCount
    have : 2 * (p * q) = 2 * p * q := by ring
    omega
  have hvar_lt : 2 ≤ q → compactVarCount p q < 2 * p * q := by
    intro hq2
    have hlt := hstrict_idx hq2
    unfold compactVarCount
    have : 2 * (p * q) = 2 * p * q := by ring
    omega
  have hidx_pos : 1 ≤ idxCard p q := by
    rw [← hcard]
    exact Fintype.card_pos_iff.mpr ⟨⟨1, 1, le_rfl, le_trans hq hpq, le_rfl, le_rfl, hq⟩⟩
  have hpq_pos : 1 ≤ p * q := Nat.mul_pos (le_trans hq hpq) hq
  have hcon19_le : compactConstraintCountExcl19 p q ≤ 4 * p * q := by
    unfold compactConstraintCountExcl19
    have : 4 * (p * q) = 4 * p * q := by ring
    omega
  have hcon19_lt : 2 ≤ q → compactConstraintCountExcl19 p q < 4 * p * q := by
    intro hq2
    have hlt := hstrict_idx hq2
    unfold compactConstraintCountExcl19
    have : 4 * (p * q) = 4 * p * q := by ring
    omega
  have hconNN_lt : compactConstraintCountNonNonneg p q < 4 * p * q := by
    unfold compactConstraintCountNonNonneg
    have : 4 * (p * q) = 4 * p * q := by ring
    have hp1 : 1 ≤ p := le_trans hq hpq
    omega
  have hnz_all : compactNonzeroCountAll p q < 10 * p * q := by
    unfold compactNonzeroCountAll
    have : 10 * (p * q) = 10 * p * q := by ring
    have hp1 : 1 ≤ p := le_trans hq hpq
    omega
  have hnz_19 : compactNonzeroCountExcl19 p q < 10 * p * q := by
    unfold compactNonzeroCountExcl19
    have : 10 * (p * q) = 10 * p * q := by ring
    have hp1 : 1 ≤ p := le_trans hq hpq
    omega
  exact ⟨hvar_eq, hvar_le, hvar_lt, hcon19_le, hcon19_lt, hconNN_lt, hnz_all, hnz_19⟩

/-- **Theorem 10 (Faenza–Kaibel 2009, p. 13, repaired — `[FaenzaK08-E3]`, `[FaenzaK08-P2-1]`):**
`P^{comp}_{p,q}` is a compact extended formulation of `O^{\le}_{p,q}`, and its repaired face
`P^{comp,=}_{p,q}` (`∀ i ∈ [p], z_{i,1} = 1`) is a compact extended formulation of `O^{=}_{p,q}`,
both rational polyhedra equal to their integer hulls (`IsIntegerPolyhedron`). -/
theorem theorem10_compact_ef {p q : ℕ} (hpq : q ≤ p) (hq : 1 ≤ q) :
    compactProjX '' PolytopePComp hpq hq = PackingOrbitope p q ∧
    compactProjX '' PolytopePCompEq hpq hq = PartitioningOrbitope p q ∧
    IsIntegerPolyhedron (packCompact p q '' PolytopePComp hpq hq) ∧
    IsIntegerPolyhedron (packCompact p q '' PolytopePCompEq hpq hq) := by
  have hproj_pack : compactProjX '' PolytopePComp hpq hq = PackingOrbitope p q := by
    rw [← theorem6_projection_packing hpq]
    ext x
    constructor
    · rintro ⟨zw, hzw, rfl⟩
      exact ⟨fromCompact zw, fromCompact_inP hzw, rfl⟩
    · rintro ⟨xy, hxy, rfl⟩
      refine ⟨toCompact xy, toCompact_inPComp hq hxy, ?_⟩
      exact congrArg Prod.fst (fromCompact_toCompact hq hxy)
  have hproj_part : compactProjX '' PolytopePCompEq hpq hq = PartitioningOrbitope p q := by
    rw [← corollary8_projection_partitioning hpq]
    ext x
    constructor
    · rintro ⟨zw, ⟨hzw, hz1⟩, rfl⟩
      refine ⟨fromCompact zw, ⟨fromCompact_inP hzw, fun i hi1 hip => ?_⟩, rfl⟩
      let e1 : Idx p q := ⟨i, 1, hi1, hip, le_rfl, hi1, hq⟩
      have htel : ∑ e' ∈ rowSet p q i, compactProjX zw e' = zw.1 e1 := by
        rw [← barSet_one_eq_rowSet p q i]
        exact congrFun (congrArg Prod.fst (toCompact_fromCompact zw)) e1
      change ∑ e' ∈ rowSet p q i, compactProjX zw e' = 1
      rw [htel]
      exact hz1 i hi1 hip
    · rintro ⟨xy, ⟨hxy, hrows⟩, rfl⟩
      refine ⟨toCompact xy, ⟨toCompact_inPComp hq hxy, fun i hi1 hip => ?_⟩, ?_⟩
      · simp only [toCompact, barSet_one_eq_rowSet]
        exact hrows i hi1 hip
      · exact congrArg Prod.fst (fromCompact_toCompact hq hxy)
  -- Rational polyhedron + integrality for `P^{comp}` and `P^{comp,=}` via explicit integer matrix
  -- preservation under `toCompact` (whose entries are all `{0, 1}`).
  let d := Fintype.card (Idx p q) + Fintype.card (Idx p q)
  let c14 (e : Idx p q) : LinIneq d :=
    ⟨packCompact p q (0, fun u =>
      (if u = e then (-1 : ℚ) else 0) +
      if u.row = e.row - 1 ∧ u.col = e.col then 1 else 0), 0⟩
  let c15 (e : Idx p q) : LinIneq d :=
    ⟨packCompact p q (0, fun u =>
      (if u = e then (-1 : ℚ) else 0) +
      if u.row = e.row + 1 ∧ u.col = e.col + 1 then 1 else 0), 0⟩
  let ep : Idx p q := ⟨p, 1, le_trans hq hpq, le_rfl, le_rfl, le_trans hq hpq, hq⟩
  let c16 : LinIneq d := ⟨packCompact p q (0, fun u => if u = ep then 1 else 0), 1⟩
  let c17 (e : Idx p q) : LinIneq d :=
    ⟨packCompact p q (
      fun u => (if u = e then (-1 : ℚ) else 0) +
        if u.row = e.row ∧ u.col = e.col + 1 then 1 else 0,
      fun u => (if u = e then (1 : ℚ) else 0) -
        if u.row = e.row - 1 ∧ u.col = e.col then 1 else 0), 0⟩
  let c18 (e : Idx p q) : LinIneq d :=
    ⟨packCompact p q (fun u => if u = e then 1 else 0, fun u => if u = e then -1 else 0), 0⟩
  let c19 (i : ℕ) (hi1 : 1 ≤ i) (hip : i ≤ p) : LinIneq d :=
    let eqi : Idx p q := ⟨i, qBound q i, hi1, hip, by unfold qBound; omega,
      Nat.min_le_left i q, Nat.min_le_right i q⟩
    ⟨packCompact p q (0, fun u => if u = eqi then -1 else 0), 0⟩
  -- Helper: evaluate indicator sum for a single optional neighbor `(r, c)`.
  have hsum_rc : ∀ (f : Idx p q → ℚ) (r c : ℕ),
      ∑ u : Idx p q, (if u.row = r ∧ u.col = c then (1 : ℚ) else 0) * f u = extIdxVal f r c := by
    intro f r c
    by_cases h : 1 ≤ r ∧ r ≤ p ∧ 1 ≤ c ∧ c ≤ r ∧ c ≤ q
    · let e0 : Idx p q := ⟨r, c, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
      rw [extIdxVal_eq f e0, Finset.sum_eq_single e0]
      · simp [e0]
      · intro u _ hne
        have hnot : ¬ (u.row = r ∧ u.col = c) := fun hc => hne (Idx.ext hc.1 hc.2)
        simp [hnot]
      · intro hm; exact False.elim (hm (Finset.mem_univ e0))
    · rw [extIdxVal_zero f h]
      refine Finset.sum_eq_zero fun u _ => ?_
      have hnot : ¬ (u.row = r ∧ u.col = c) := by
        rintro ⟨hr, hc⟩; apply h
        exact ⟨hr ▸ u.row_pos, hr ▸ u.row_le, hc ▸ u.col_pos,
          hr ▸ hc ▸ u.col_le_row, hc ▸ u.col_le_q⟩
      simp [hnot]
  have hsum_pt : ∀ (f : Idx p q → ℚ) (e : Idx p q) (s : ℚ),
      ∑ u : Idx p q, (if u = e then s else 0) * f u = s * f e := by
    intro f e s
    rw [Finset.sum_eq_single e]
    · simp
    · intro u _ hne; simp [hne]
    · intro hm; exact False.elim (hm (Finset.mem_univ e))
  let Lcomp : List (LinIneq d) :=
    (Finset.univ.toList.map c14) ++
    ((Finset.univ.filter fun e : Idx p q => e.row < p).toList.map c15) ++
    [c16] ++
    (Finset.univ.toList.map c17) ++
    (Finset.univ.toList.map c18) ++
    ((Finset.Icc 1 p).toList.filterMap fun i =>
      if h : 1 ≤ i ∧ i ≤ p then some (c19 i h.1 h.2) else none)
  have hrat_comp : IsRationalPolyhedron (packCompact p q '' PolytopePComp hpq hq) := by
    have hset : packCompact p q '' PolytopePComp hpq hq =
        {v : Fin d → ℚ | ∀ ineq ∈ Lcomp, ineq.coeff ⬝ᵥ v ≤ ineq.rhs} := by
      ext v
      have heval14 : ∀ (e : Idx p q) (z w : Idx p q → ℚ),
          (c14 e).coeff ⬝ᵥ packCompact p q (z, w) = extIdxVal w (e.row - 1) e.col - w e := by
        intro e z w
        rw [dotProduct_packCompact]
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
        calc ∑ u : Idx p q, ((if u = e then (-1 : ℚ) else 0) +
              if u.row = e.row - 1 ∧ u.col = e.col then 1 else 0) * w u
            = (∑ u : Idx p q, (if u = e then (-1 : ℚ) else 0) * w u) +
              (∑ u : Idx p q, (if u.row = e.row - 1 ∧ u.col = e.col then (1 : ℚ) else 0) * w u) := by
                rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
          _ = -1 * w e + extIdxVal w (e.row - 1) e.col := by rw [hsum_pt, hsum_rc]
          _ = extIdxVal w (e.row - 1) e.col - w e := by ring
      have heval15 : ∀ (e : Idx p q) (z w : Idx p q → ℚ),
          (c15 e).coeff ⬝ᵥ packCompact p q (z, w) = extIdxVal w (e.row + 1) (e.col + 1) - w e := by
        intro e z w
        rw [dotProduct_packCompact]
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
        calc ∑ u : Idx p q, ((if u = e then (-1 : ℚ) else 0) +
              if u.row = e.row + 1 ∧ u.col = e.col + 1 then 1 else 0) * w u
            = (∑ u : Idx p q, (if u = e then (-1 : ℚ) else 0) * w u) +
              (∑ u : Idx p q,
                (if u.row = e.row + 1 ∧ u.col = e.col + 1 then (1 : ℚ) else 0) * w u) := by
                rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
          _ = -1 * w e + extIdxVal w (e.row + 1) (e.col + 1) := by rw [hsum_pt, hsum_rc]
          _ = extIdxVal w (e.row + 1) (e.col + 1) - w e := by ring
      have heval17 : ∀ (e : Idx p q) (z w : Idx p q → ℚ),
          (c17 e).coeff ⬝ᵥ packCompact p q (z, w) =
            w e - extIdxVal w (e.row - 1) e.col - z e + extIdxVal z e.row (e.col + 1) := by
        intro e z w
        rw [dotProduct_packCompact]
        have hz_part : ∑ u : Idx p q, ((if u = e then (-1 : ℚ) else 0) +
              if u.row = e.row ∧ u.col = e.col + 1 then 1 else 0) * z u =
            -z e + extIdxVal z e.row (e.col + 1) := by
          calc _ = (∑ u : Idx p q, (if u = e then (-1 : ℚ) else 0) * z u) +
                (∑ u : Idx p q, (if u.row = e.row ∧ u.col = e.col + 1 then (1 : ℚ) else 0) * z u) := by
                  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
            _ = -1 * z e + extIdxVal z e.row (e.col + 1) := by rw [hsum_pt, hsum_rc]
            _ = _ := by ring
        have hw_part : ∑ u : Idx p q, ((if u = e then (1 : ℚ) else 0) -
              if u.row = e.row - 1 ∧ u.col = e.col then 1 else 0) * w u =
            w e - extIdxVal w (e.row - 1) e.col := by
          calc _ = (∑ u : Idx p q, (if u = e then (1 : ℚ) else 0) * w u) -
                (∑ u : Idx p q, (if u.row = e.row - 1 ∧ u.col = e.col then (1 : ℚ) else 0) * w u) := by
                  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
            _ = 1 * w e - extIdxVal w (e.row - 1) e.col := by rw [hsum_pt, hsum_rc]
            _ = _ := by ring
        linarith
      constructor
      · rintro ⟨⟨z, w⟩, hzw, rfl⟩ ineq hineq
        simp only [Lcomp, List.mem_append, List.mem_map, List.mem_filterMap, Finset.mem_toList,
          Finset.mem_univ, Finset.mem_filter, Finset.mem_Icc, true_and, List.mem_cons,
          List.not_mem_nil, or_false] at hineq
        rcases hineq with ((((⟨e, rfl⟩ | ⟨e, hrl, rfl⟩) | rfl) | ⟨e, rfl⟩) | ⟨e, rfl⟩) | ⟨i, hi, hopt⟩
        · rw [heval14]; linarith [hzw.1 e]
        · rw [heval15]; linarith [hzw.2.1 e hrl]
        · rw [dotProduct_packCompact]; simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero,
            zero_add, hsum_pt, one_mul]; exact hzw.2.2.1
        · rw [heval17]; exact hzw.2.2.2.1 e
        · rw [dotProduct_packCompact, hsum_pt, hsum_pt]; linarith [hzw.2.2.2.2.1 e]
        · simp only [hi.1, hi.2, and_self, ↓reduceDIte, Option.some.injEq] at hopt
          subst hopt
          rw [dotProduct_packCompact]
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, hsum_pt]
          linarith [hzw.2.2.2.2.2 i hi.1 hi.2]
      · intro hv
        let zw := (packCompact p q).symm v
        have hzwv : packCompact p q zw = v := (packCompact p q).apply_symm_apply v
        refine ⟨zw, ?_, hzwv⟩
        rw [← hzwv] at hv
        rcases zw with ⟨z, w⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro e
          have h := hv (c14 e) (by simp [Lcomp])
          rw [heval14] at h; linarith
        · intro e hrl
          have hc15m : c15 e ∈ Lcomp := by
            simp only [Lcomp, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_filter,
              Finset.mem_univ, true_and]
            left; left; left; left; right; exact ⟨e, hrl, rfl⟩
          have h := hv (c15 e) hc15m
          rw [heval15] at h; linarith
        · have h := hv c16 (by simp [Lcomp])
          rw [dotProduct_packCompact] at h
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, hsum_pt, one_mul] at h
          exact h
        · intro e
          have h := hv (c17 e) (by simp [Lcomp])
          rw [heval17] at h; exact h
        · intro e
          have h := hv (c18 e) (by simp [Lcomp])
          rw [dotProduct_packCompact, hsum_pt, hsum_pt] at h; linarith
        · intro i hi1 hip
          have hmem : c19 i hi1 hip ∈ Lcomp := by
            simp only [Lcomp, List.mem_append, List.mem_filterMap, Finset.mem_toList, Finset.mem_Icc]
            right
            exact ⟨i, ⟨hi1, hip⟩, by simp [hi1, hip]⟩
          have h := hv (c19 i hi1 hip) hmem
          rw [dotProduct_packCompact] at h
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, hsum_pt] at h
          linarith
    rw [hset]
    exact isRationalPolyhedron_of_list Lcomp
  -- Rational polyhedron for `P^{comp,=}`: append `z_{i, 1} ≥ 1` and `z_{i, 1} ≤ 1`.
  let zGe1 (i : ℕ) (hi1 : 1 ≤ i) (hip : i ≤ p) : LinIneq d :=
    let e1 : Idx p q := ⟨i, 1, hi1, hip, le_rfl, hi1, hq⟩
    ⟨packCompact p q (fun u => if u = e1 then -1 else 0, 0), -1⟩
  let zLe1 (i : ℕ) (hi1 : 1 ≤ i) (hip : i ≤ p) : LinIneq d :=
    let e1 : Idx p q := ⟨i, 1, hi1, hip, le_rfl, hi1, hq⟩
    ⟨packCompact p q (fun u => if u = e1 then 1 else 0, 0), 1⟩
  let LcompEq : List (LinIneq d) :=
    Lcomp ++
    ((Finset.Icc 1 p).toList.filterMap fun i =>
      if h : 1 ≤ i ∧ i ≤ p then some (zGe1 i h.1 h.2) else none) ++
    ((Finset.Icc 1 p).toList.filterMap fun i =>
      if h : 1 ≤ i ∧ i ≤ p then some (zLe1 i h.1 h.2) else none)
  have hrat_compEq : IsRationalPolyhedron (packCompact p q '' PolytopePCompEq hpq hq) := by
    have hset : packCompact p q '' PolytopePCompEq hpq hq =
        {v : Fin d → ℚ | ∀ ineq ∈ LcompEq, ineq.coeff ⬝ᵥ v ≤ ineq.rhs} := by
      -- Reuse `hrat_comp`'s exact characterization of `Lcomp` via `zw ∈ PolytopePComp`.
      ext v
      have hLcomp_iff : (∀ ineq ∈ Lcomp, ineq.coeff ⬝ᵥ v ≤ ineq.rhs) ↔
          v ∈ packCompact p q '' PolytopePComp hpq hq := by
        -- Prove directly from `hrat_comp`? Easier: re-check both directions cleanly via `packCompact`.
        let zw := (packCompact p q).symm v
        have hzwv : packCompact p q zw = v := (packCompact p q).apply_symm_apply v
        rw [← hzwv]
        simp only [(packCompact p q).injective.mem_set_image, PolytopePComp, Set.mem_ofPred_eq]
        rcases zw with ⟨z, w⟩
        have he14 : ∀ e : Idx p q,
            (c14 e).coeff ⬝ᵥ packCompact p q (z, w) = extIdxVal w (e.row - 1) e.col - w e := by
          intro e; rw [dotProduct_packCompact]
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
          calc _ = (∑ u : Idx p q, (if u = e then (-1 : ℚ) else 0) * w u) +
                (∑ u : Idx p q, (if u.row = e.row - 1 ∧ u.col = e.col then (1 : ℚ) else 0) * w u) := by
                  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
            _ = _ := by rw [hsum_pt, hsum_rc]; ring
        have he15 : ∀ e : Idx p q,
            (c15 e).coeff ⬝ᵥ packCompact p q (z, w) = extIdxVal w (e.row + 1) (e.col + 1) - w e := by
          intro e; rw [dotProduct_packCompact]
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
          calc _ = (∑ u : Idx p q, (if u = e then (-1 : ℚ) else 0) * w u) +
                (∑ u : Idx p q,
                  (if u.row = e.row + 1 ∧ u.col = e.col + 1 then (1 : ℚ) else 0) * w u) := by
                  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
            _ = _ := by rw [hsum_pt, hsum_rc]; ring
        have he17 : ∀ e : Idx p q,
            (c17 e).coeff ⬝ᵥ packCompact p q (z, w) =
              w e - extIdxVal w (e.row - 1) e.col - z e + extIdxVal z e.row (e.col + 1) := by
          intro e; rw [dotProduct_packCompact]
          have hzp : ∑ u : Idx p q, ((if u = e then (-1 : ℚ) else 0) +
                if u.row = e.row ∧ u.col = e.col + 1 then 1 else 0) * z u =
              -z e + extIdxVal z e.row (e.col + 1) := by
            calc _ = (∑ u : Idx p q, (if u = e then (-1 : ℚ) else 0) * z u) +
                  (∑ u : Idx p q, (if u.row = e.row ∧ u.col = e.col + 1 then (1 : ℚ) else 0) * z u) := by
                    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
              _ = _ := by rw [hsum_pt, hsum_rc]; ring
          have hwp : ∑ u : Idx p q, ((if u = e then (1 : ℚ) else 0) -
                if u.row = e.row - 1 ∧ u.col = e.col then 1 else 0) * w u =
              w e - extIdxVal w (e.row - 1) e.col := by
            calc _ = (∑ u : Idx p q, (if u = e then (1 : ℚ) else 0) * w u) -
                  (∑ u : Idx p q, (if u.row = e.row - 1 ∧ u.col = e.col then (1 : ℚ) else 0) * w u) := by
                    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
              _ = _ := by rw [hsum_pt, hsum_rc]; ring
          linarith
        constructor
        · intro hv
          refine ⟨fun e => by linarith [hv (c14 e) (by simp [Lcomp]), he14 e],
            fun e hrl => by
              have hc15m : c15 e ∈ Lcomp := by
                simp only [Lcomp, List.mem_append, List.mem_map, Finset.mem_toList,
                  Finset.mem_filter, Finset.mem_univ, true_and]
                left; left; left; left; right; exact ⟨e, hrl, rfl⟩
              linarith [hv (c15 e) hc15m, he15 e], ?_,
            fun e => by linarith [hv (c17 e) (by simp [Lcomp]), he17 e],
            fun e => by
              have h := hv (c18 e) (by simp [Lcomp])
              rw [dotProduct_packCompact, hsum_pt, hsum_pt] at h; linarith,
            fun i hi1 hip => by
              have h := hv (c19 i hi1 hip) (by
                simp only [Lcomp, List.mem_append, List.mem_filterMap, Finset.mem_toList,
                  Finset.mem_Icc]; right; exact ⟨i, ⟨hi1, hip⟩, by simp [hi1, hip]⟩)
              rw [dotProduct_packCompact] at h
              simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, hsum_pt] at h
              linarith⟩
          · have h := hv c16 (by simp [Lcomp])
            rw [dotProduct_packCompact] at h
            simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, hsum_pt, one_mul] at h
            exact h
        · intro hzw ineq hineq
          simp only [Lcomp, List.mem_append, List.mem_map, List.mem_filterMap, Finset.mem_toList,
            Finset.mem_univ, Finset.mem_filter, Finset.mem_Icc, true_and, List.mem_cons,
            List.not_mem_nil, or_false] at hineq
          rcases hineq with ((((⟨e, rfl⟩ | ⟨e, hrl, rfl⟩) | rfl) | ⟨e, rfl⟩) | ⟨e, rfl⟩) | ⟨i, hi, hopt⟩
          · rw [he14]; linarith [hzw.1 e]
          · rw [he15]; linarith [hzw.2.1 e hrl]
          · rw [dotProduct_packCompact]; simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero,
              zero_add, hsum_pt, one_mul]; exact hzw.2.2.1
          · rw [he17]; exact hzw.2.2.2.1 e
          · rw [dotProduct_packCompact, hsum_pt, hsum_pt]; linarith [hzw.2.2.2.2.1 e]
          · simp only [hi.1, hi.2, and_self, ↓reduceDIte, Option.some.injEq] at hopt
            subst hopt
            rw [dotProduct_packCompact]
            simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, hsum_pt]
            linarith [hzw.2.2.2.2.2 i hi.1 hi.2]
      constructor
      · rintro ⟨⟨z, w⟩, ⟨hzw, hz1⟩, rfl⟩ ineq hineq
        simp only [LcompEq, List.mem_append, List.mem_filterMap, Finset.mem_toList,
          Finset.mem_Icc] at hineq
        rcases hineq with (hl | ⟨i, hi, hopt⟩) | ⟨i, hi, hopt⟩
        · exact hLcomp_iff.mpr ⟨(z, w), hzw, rfl⟩ ineq hl
        · simp only [hi.1, hi.2, and_self, ↓reduceDIte, Option.some.injEq] at hopt
          subst hopt
          rw [dotProduct_packCompact]
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, hsum_pt]
          linarith [hz1 i hi.1 hi.2]
        · simp only [hi.1, hi.2, and_self, ↓reduceDIte, Option.some.injEq] at hopt
          subst hopt
          rw [dotProduct_packCompact]
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, hsum_pt]
          linarith [hz1 i hi.1 hi.2]
      · intro hv
        have hcomp_mem : v ∈ packCompact p q '' PolytopePComp hpq hq :=
          hLcomp_iff.mp fun ineq hl => hv ineq (by simp [LcompEq, hl])
        rcases hcomp_mem with ⟨⟨z, w⟩, hzw, rfl⟩
        refine ⟨(z, w), ⟨hzw, fun i hi1 hip => ?_⟩, rfl⟩
        have hge := hv (zGe1 i hi1 hip) (by
          simp only [LcompEq, List.mem_append, List.mem_filterMap, Finset.mem_toList, Finset.mem_Icc]
          left; right; exact ⟨i, ⟨hi1, hip⟩, by simp [hi1, hip]⟩)
        have hle := hv (zLe1 i hi1 hip) (by
          simp only [LcompEq, List.mem_append, List.mem_filterMap, Finset.mem_toList, Finset.mem_Icc]
          right; exact ⟨i, ⟨hi1, hip⟩, by simp [hi1, hip]⟩)
        rw [dotProduct_packCompact] at hge hle
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, hsum_pt] at hge hle
        linarith
    rw [hset]
    exact isRationalPolyhedron_of_list LcompEq
  -- Linear map `toCompactLin` maps `integerPoints` of `P_{p,q}` into `integerPoints` of `P^{comp}`!
  let toCompactLin : ((Idx p q → ℚ) × (Arc p q → ℚ)) →ₗ[ℚ]
      ((Idx p q → ℚ) × (Idx p q → ℚ)) :=
    { toFun := toCompact
      map_add' := fun a b => by
        ext e <;> simp only [toCompact, Prod.fst_add, Prod.snd_add, Pi.add_apply,
          Finset.sum_add_distrib]
      map_smul' := fun c a => by
        ext e <;> simp only [toCompact, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, ← Finset.mul_sum] }
  let Lmap : (Fin (Fintype.card (Idx p q) + Fintype.card (Arc p q)) → ℚ) →ₗ[ℚ]
      (Fin (Fintype.card (Idx p q) + Fintype.card (Idx p q)) → ℚ) :=
    (packCompact p q).toLinearMap.comp (toCompactLin.comp (packPair p q).symm.toLinearMap)
  have hLmap_int : ∀ u ∈ integerPoints _, Lmap u ∈ integerPoints _ := by
    rintro _ ⟨zInt, rfl⟩
    let xy := (packPair p q).symm (fun j => (zInt j : ℚ))
    have hxy_int : (∀ e : Idx p q, ∃ k : ℤ, xy.1 e = (k : ℚ)) ∧
        (∀ a : Arc p q, ∃ k : ℤ, xy.2 a = (k : ℚ)) := by
      constructor
      · intro e
        let idx := ((Equiv.sumCongr (idxFinEquiv p q) (arcFinEquiv p q)).trans finSumFinEquiv)
          (Sum.inl e)
        refine ⟨zInt idx, ?_⟩
        have h := congrFun ((packPair p q).apply_symm_apply (fun j => (zInt j : ℚ))) idx
        rw [← packPair_apply_inl xy e]
        exact h
      · intro a
        let idx := ((Equiv.sumCongr (idxFinEquiv p q) (arcFinEquiv p q)).trans finSumFinEquiv)
          (Sum.inr a)
        refine ⟨zInt idx, ?_⟩
        have h := congrFun ((packPair p q).apply_symm_apply (fun j => (zInt j : ℚ))) idx
        rw [← packPair_apply_inr xy a]
        exact h
    have htc_int : ∀ j, ∃ k : ℤ, Lmap (fun i => (zInt i : ℚ)) j = (k : ℚ) := by
      intro j
      change ∃ k : ℤ, packCompact p q (toCompact xy) j = (k : ℚ)
      simp only [packCompact, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply]
      change ∃ k : ℤ, Sum.elim (toCompact xy).1 (toCompact xy).2
        (((Equiv.sumCongr (idxFinEquiv p q) (idxFinEquiv p q)).trans finSumFinEquiv).symm j) = (k : ℚ)
      generalize (((Equiv.sumCongr (idxFinEquiv p q) (idxFinEquiv p q)).trans finSumFinEquiv).symm j) = s
      cases s with
      | inl e =>
        simp only [Sum.elim_inl, toCompact]
        refine ⟨∑ e' ∈ barSet p q e.row e.col, Classical.choose (hxy_int.1 e'), ?_⟩
        push_cast
        exact Finset.sum_congr rfl fun e' _ => Classical.choose_spec (hxy_int.1 e')
      | inr e =>
        simp only [Sum.elim_inr, toCompact]
        refine ⟨∑ e' ∈ colSet p q e.row e.col, Classical.choose (hxy_int.2 (Arc.diag e')), ?_⟩
        push_cast
        exact Finset.sum_congr rfl fun e' _ => Classical.choose_spec (hxy_int.2 (Arc.diag e'))
    refine ⟨fun j => Classical.choose (htc_int j), ?_⟩
    ext j
    exact (Classical.choose_spec (htc_int j)).symm
  have hint_comp : IsIntegerPolyhedron (packCompact p q '' PolytopePComp hpq hq) := by
    refine ⟨hrat_comp, Set.Subset.antisymm
      (convexHull_min Set.inter_subset_left (isRationalPolyhedron_convex hrat_comp)) ?_⟩
    rintro _ ⟨zw, hzw, rfl⟩
    have hP_mem : packPair p q (fromCompact zw) ∈ integerHull (packPair p q '' PolytopeP hpq) := by
      rw [(theorem4_isIntegerPolyhedron hpq).2]
      exact ⟨fromCompact zw, fromCompact_inP hzw, rfl⟩
    have himg : Lmap (packPair p q (fromCompact zw)) ∈
        Lmap '' convexHull ℚ ((packPair p q '' PolytopeP hpq) ∩ integerPoints _) :=
      ⟨packPair p q (fromCompact zw), hP_mem, rfl⟩
    rw [LinearMap.image_convexHull] at himg
    have hval : Lmap (packPair p q (fromCompact zw)) = packCompact p q zw := by
      simp only [Lmap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply]
      change packCompact p q (toCompact (fromCompact zw)) = packCompact p q zw
      rw [toCompact_fromCompact]
    rw [hval] at himg
    refine convexHull_mono ?_ himg
    rintro _ ⟨u, ⟨⟨xy, hxy, rfl⟩, huInt⟩, rfl⟩
    refine ⟨?_, hLmap_int _ huInt⟩
    refine ⟨toCompact xy, toCompact_inPComp hq hxy, ?_⟩
    simp [Lmap, toCompactLin]
  have hint_compEq : IsIntegerPolyhedron (packCompact p q '' PolytopePCompEq hpq hq) := by
    refine ⟨hrat_compEq, Set.Subset.antisymm
      (convexHull_min Set.inter_subset_left (isRationalPolyhedron_convex hrat_compEq)) ?_⟩
    rintro _ ⟨zw, ⟨hzw, hz1⟩, rfl⟩
    have hPEq_mem : packPair p q (fromCompact zw) ∈
        integerHull (packPair p q '' PolytopePEq hpq) := by
      rw [(polytopePEq_isIntegerPolyhedron hpq).2]
      refine ⟨fromCompact zw, ⟨fromCompact_inP hzw, fun i hi1 hip => ?_⟩, rfl⟩
      let e1 : Idx p q := ⟨i, 1, hi1, hip, le_rfl, hi1, hq⟩
      have htel : ∑ e' ∈ rowSet p q i, compactProjX zw e' = zw.1 e1 := by
        rw [← barSet_one_eq_rowSet p q i]
        exact congrFun (congrArg Prod.fst (toCompact_fromCompact zw)) e1
      change ∑ e' ∈ rowSet p q i, compactProjX zw e' = 1
      rw [htel]; exact hz1 i hi1 hip
    have himg : Lmap (packPair p q (fromCompact zw)) ∈
        Lmap '' convexHull ℚ ((packPair p q '' PolytopePEq hpq) ∩ integerPoints _) :=
      ⟨packPair p q (fromCompact zw), hPEq_mem, rfl⟩
    rw [LinearMap.image_convexHull] at himg
    have hval : Lmap (packPair p q (fromCompact zw)) = packCompact p q zw := by
      simp only [Lmap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply]
      change packCompact p q (toCompact (fromCompact zw)) = packCompact p q zw
      rw [toCompact_fromCompact]
    rw [hval] at himg
    refine convexHull_mono ?_ himg
    rintro _ ⟨u, ⟨⟨xy, ⟨hxy, hrows⟩, rfl⟩, huInt⟩, rfl⟩
    refine ⟨?_, hLmap_int _ huInt⟩
    refine ⟨toCompact xy, ⟨toCompact_inPComp hq hxy, fun i hi1 hip => ?_⟩, ?_⟩
    · simp only [toCompact, barSet_one_eq_rowSet]; exact hrows i hi1 hip
    · simp [Lmap, toCompactLin]
  exact ⟨hproj_pack, hproj_part, hint_comp, hint_compEq⟩

end CompactFormulationTheorem10

end PNP.FaenzaK08ExtendedFormulationCore
