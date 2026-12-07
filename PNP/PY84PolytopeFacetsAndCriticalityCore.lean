/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PY84ExactCliqueJoinCore
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Field.Rat

/-!
# Polyhedral Facet Complexity, Chvátal–Padberg Clique Facets, and `INDSET_RANK_FACET`

This module formalizes the polyhedral combinatorics and facet-complexity theorems of Christos H.
Papadimitriou and Mihalis Yannakakis, *"The Complexity of Facets (and Some Facets of Complexity)"*,
*Journal of Computer and System Sciences* **28**(2):244–259 (1984),
`doi:10.1016/0022-0000(84)90068-0` (*STOC '82*, `doi:10.1145/800070.802199`).

## Contents

1. **Rational Polytopes, Valid Inequalities, Faces, and Facets (`Section 1`):**
   Definitions of rational inner products `dot`, valid linear inequalities `IsValidIneq`, faces
   `face`, full-dimensionality `IsFullDim`, and facets `IsFacet` over `Fin d → ℚ`, together with
   hyperplane affine/linear independence equivalences and determinant criteria.
2. **Independent-Set Polytope and Chvátal–Padberg Clique Facets (`Section 2`):**
   Vertex set `indSetVerts G ⊆ {0, 1}^n`, unconditional full-dimensionality
   `isFullDim_indSetVerts`, and the exact Chvátal–Padberg characterization: for a clique `C` of a
   nonempty graph `G`, `∑_{i ∈ C} x_i ≤ 1` is a facet of `IndSetPolytope G` if and only if `C` is
   a maximal clique of `G`.
3. **Rank Inequality Facets and `INDSET_RANK_FACET ∈ D^P` (`Section 3`):**
   Exact characterization `isFacet_rank_iff`, Hadamard/factorial determinant bit-length bounds for
   `{0, 1}`-matrices and their adjugates, soundness and completeness of the Cramer/adjugate
   certificate verifier `verifyIndSetRankFacetCert`, and unconditional membership
   `indSetRankFacetLang_inDP : InDP indSetRankFacetLang`.
4. **Odd-Cycle Attachment Gadget and `D^P`-Completeness of `INDSET_RANK_FACET` (`Section 4`):**
   Exactness of the odd-cycle attachment graph `py84FacetPadGraph G k`, concrete polynomial-time
   many-one reduction `exactIndSet_red_indSetRankFacet : PolyManyOneRed exactIndSetLang
   indSetRankFacetLang`, and `D^P`-completeness of `INDSET_RANK_FACET` under `NP`-hardness of
   `SAT`.
-/

namespace PNP.PY84DPFacets

open PNP.PY84DPClassAndReductionCore PNP.PY84ExactCliqueJoinCore

/-! ## Section 1: Rational Polytopes, Valid Inequalities, Faces, and Facets -/

/-- Standard rational inner product `∑ i, a i * x i` on `Fin d → ℚ`. -/
def dot {d : ℕ} (a x : Fin d → ℚ) : ℚ :=
  ∑ i : Fin d, a i * x i

/-- Linearity of `dot a` on finite `ℚ`-linear combinations. -/
theorem dot_sum_smul {d m : ℕ} (a : Fin d → ℚ) (w : Fin m → ℚ) (v : Fin m → Fin d → ℚ) :
    dot a (∑ j : Fin m, w j • v j) = ∑ j : Fin m, w j * dot a (v j) := by
  unfold dot
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))

/-- `a · x ≤ b` is a valid linear inequality for the vertex set `V ⊆ ℚ^d`. -/
def IsValidIneq {d : ℕ} (V : Set (Fin d → ℚ)) (a : Fin d → ℚ) (b : ℚ) : Prop :=
  ∀ x ∈ V, dot a x ≤ b

/-- Face of vertex set `V` induced by inequality `a · x ≤ b`: `{x ∈ V | a · x = b}`. -/
def face {d : ℕ} (V : Set (Fin d → ℚ)) (a : Fin d → ℚ) (b : ℚ) : Set (Fin d → ℚ) :=
  {x ∈ V | dot a x = b}

/-- A vertex set `V ⊆ ℚ^d` is full-dimensional iff it contains `d + 1` affinely independent
points. -/
def IsFullDim {d : ℕ} (V : Set (Fin d → ℚ)) : Prop :=
  ∃ v : Fin (d + 1) → (Fin d → ℚ), (∀ i, v i ∈ V) ∧ AffineIndependent ℚ v

/-- For a full-dimensional polytope `conv(V) ⊆ ℚ^d`, `a · x ≤ b` defines a facet iff it is valid,
defines a proper face (`∃ x ∈ V, a · x < b`), and its face contains `d` affinely independent
vertices. -/
def IsFacet {d : ℕ} (V : Set (Fin d → ℚ)) (a : Fin d → ℚ) (b : ℚ) : Prop :=
  IsValidIneq V a b ∧ (∃ x ∈ V, dot a x < b) ∧
    ∃ v : Fin d → (Fin d → ℚ), (∀ i, v i ∈ face V a b) ∧ AffineIndependent ℚ v

/-- On any affine hyperplane `a · x = b` with `b ≠ 0`, affine independence and linear independence
of a finite family coincide. -/
theorem affineIndependent_iff_linearIndependent_of_hyperplane {d m : ℕ}
    {a : Fin d → ℚ} {b : ℚ} (hb : b ≠ 0) {v : Fin m → Fin d → ℚ}
    (hv : ∀ i, dot a (v i) = b) :
    AffineIndependent ℚ v ↔ LinearIndependent ℚ v := by
  rw [affineIndependent_iff_of_fintype, Fintype.linearIndependent_iff]
  constructor
  · intro haff w hlin i
    have hdot := congrArg (dot a) hlin
    rw [dot_sum_smul] at hdot
    have hzero : dot a 0 = 0 := by simp [dot]
    rw [hzero] at hdot
    have hsum_b : (∑ j : Fin m, w j) * b = 0 := by
      rw [Finset.sum_mul]
      simpa only [hv] using hdot
    have hsum0 : ∑ j : Fin m, w j = 0 := (mul_eq_zero.mp hsum_b).resolve_right hb
    have hws : Finset.univ.weightedVSub v w = 0 := by
      rw [Finset.weightedVSub_eq_linear_combination Finset.univ hsum0]
      exact hlin
    exact haff w hsum0 hws i
  · intro hlin w hsum0 hws i
    rw [Finset.weightedVSub_eq_linear_combination Finset.univ hsum0] at hws
    exact hlin w hws i

/-- A `d`-tuple of vectors in `ℚ^d` is linearly independent iff the corresponding `d × d` row
matrix has nonzero determinant. -/
theorem linearIndependent_iff_det_ne_zero {d : ℕ} (v : Fin d → Fin d → ℚ) :
    LinearIndependent ℚ v ↔ (Matrix.of v).det ≠ 0 := by
  have h : LinearIndependent ℚ (Matrix.of v).row ↔ (Matrix.of v).det ≠ 0 := by
    rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact h

/-- On a nonzero hyperplane `a · x = b` (`b ≠ 0`), `d` vectors in `ℚ^d` are affinely independent
iff their `d × d` matrix has nonzero determinant. -/
theorem affineIndependent_iff_det_ne_zero_of_hyperplane {d : ℕ}
    {a : Fin d → ℚ} {b : ℚ} (hb : b ≠ 0) {v : Fin d → Fin d → ℚ}
    (hv : ∀ i, dot a (v i) = b) :
    AffineIndependent ℚ v ↔ (Matrix.of v).det ≠ 0 :=
  (affineIndependent_iff_linearIndependent_of_hyperplane hb hv).trans
    (linearIndependent_iff_det_ne_zero v)

/-- If every vertex on the face `a · x = b` (`b ≠ 0`) vanishes at some coordinate `u`, then
`a · x ≤ b` cannot be a facet of `conv(V)`. -/
theorem not_isFacet_of_coord_zero {d : ℕ} {V : Set (Fin d → ℚ)} {a : Fin d → ℚ} {b : ℚ}
    (hb : b ≠ 0) (u : Fin d) (hu : ∀ x ∈ face V a b, x u = 0) :
    ¬IsFacet V a b := by
  rintro ⟨_, _, v, hv, haff⟩
  have hdet_ne : (Matrix.of v).det ≠ 0 :=
    (affineIndependent_iff_det_ne_zero_of_hyperplane hb (fun i => (hv i).2)).mp haff
  have hdet_zero : (Matrix.of v).det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero u (fun i => hu (v i) (hv i))
  exact hdet_ne hdet_zero

/-! ## Section 2: Independent-Set Polytope and Chvátal–Padberg Clique Facets -/

/-- Characteristic `{0, 1}`-vector in `ℚ^n` of a finite subset `S ⊆ Fin n`. -/
def indVec {n : ℕ} (S : Finset (Fin n)) : Fin n → ℚ :=
  fun i => if i ∈ S then 1 else 0

/-- Vertex set `V_IS(G) ⊆ {0, 1}^n` of the independent-set polytope of `G`. -/
def indSetVerts (G : FinGraph) : Set (Fin G.n → ℚ) :=
  {x | ∃ S : Finset (Fin G.n), G.isIndSet S ∧ x = indVec S}

/-- Inner product of the all-ones vector with `indVec S` equals `|S|`. -/
theorem dot_ones_indVec {n : ℕ} (S : Finset (Fin n)) :
    dot (fun _ => 1) (indVec S) = (S.card : ℚ) := by
  unfold dot indVec
  simp only [one_mul, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Inner product of two indicator vectors equals `|C ∩ S|`. -/
theorem dot_indVec_indVec {n : ℕ} (C S : Finset (Fin n)) :
    dot (indVec C) (indVec S) = ((C ∩ S).card : ℚ) := by
  unfold dot indVec
  have hterm : ∀ i : Fin n, (if i ∈ C then (1 : ℚ) else 0) * (if i ∈ S then 1 else 0) =
      if i ∈ C ∩ S then 1 else 0 := fun i => by
    by_cases hC : i ∈ C <;> by_cases hS : i ∈ S <;> simp [hC, hS]
  simp_rw [hterm]
  simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- The independent-set polytope of every finite graph `G` is full-dimensional (`dim = G.n`),
witnessed by `0` and the `G.n` standard basis vectors `e_0, ..., e_{n-1}`. -/
theorem isFullDim_indSetVerts (G : FinGraph) : IsFullDim (indSetVerts G) := by
  let v : Fin (G.n + 1) → Fin G.n → ℚ :=
    Fin.cases (indVec ∅) (fun i => indVec {i})
  refine ⟨v, fun j => ?_, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) j
    · exact ⟨∅, by simp [FinGraph.isIndSet], rfl⟩
    · refine ⟨{i}, ?_, rfl⟩
      intro u hu w hw
      simp only [Finset.mem_singleton] at hu hw
      subst hu; subst hw; exact G.hasEdge_self _
  · rw [affineIndependent_iff_of_fintype]
    intro w hsum0 hws
    rw [Finset.weightedVSub_eq_linear_combination Finset.univ hsum0] at hws
    have hsucc : ∀ i : Fin G.n, w i.succ = 0 := fun i => by
      have hcoord := congrFun hws i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
      rw [Fin.sum_univ_succ] at hcoord
      have h0 : v 0 i = 0 := by simp [v, indVec]
      have hrest : ∑ j : Fin G.n, w j.succ * v j.succ i = w i.succ := by
        have hterm : ∀ j : Fin G.n, w j.succ * v j.succ i = if j = i then w j.succ else 0 :=
          fun j => by
            simp only [v, Fin.cases_succ, indVec, Finset.mem_singleton]
            by_cases h : i = j
            · subst h; simp
            · simp [h, Ne.symm h]
        simp_rw [hterm]
        simp
      rw [h0, mul_zero, zero_add, hrest] at hcoord
      exact hcoord
    intro j
    refine Fin.cases ?_ hsucc j
    rw [Fin.sum_univ_succ] at hsum0
    simp only [hsucc, Finset.sum_const_zero, add_zero] at hsum0
    exact hsum0

/-- Every clique inequality `∑_{i ∈ C} x_i ≤ 1` is valid for `IndSetPolytope G`. -/
theorem isValidIneq_clique {G : FinGraph} {C : Finset (Fin G.n)} (hC : G.isClique C) :
    IsValidIneq (indSetVerts G) (indVec C) 1 := by
  rintro x ⟨S, hS, rfl⟩
  rw [dot_indVec_indVec]
  have hcard : (C ∩ S).card ≤ 1 := by
    refine Finset.card_le_one.mpr (fun u hu v hv => ?_)
    by_contra huv
    have h1 := hC u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1 huv
    have h2 := hS u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2
    rw [h1] at h2; exact Bool.noConfusion h2
  exact_mod_cast hcard

/-- **Chvátal–Padberg–PY84 Clique Facet Theorem:**
For any graph `G` and clique `C` of `G`, the clique inequality `∑_{i ∈ C} x_i ≤ 1` defines a facet
of `IndSetPolytope G` if and only if `C` is a maximal clique of `G`. -/
theorem isFacet_cliqueIneq_iff_isMaximalClique {G : FinGraph}
    {C : Finset (Fin G.n)} (hC : G.isClique C) :
    IsFacet (indSetVerts G) (indVec C) 1 ↔ G.isMaximalClique C := by
  constructor
  · intro hfac
    refine ⟨hC, fun u hu => ?_⟩
    by_contra hno
    push Not at hno
    have hall_adj : ∀ c ∈ C, G.hasEdge u.val c.val = true := fun c hc => by
      cases he : G.hasEdge u.val c.val with
      | true => rfl
      | false => exact False.elim (hno c hc he)
    have hzero : ∀ x ∈ face (indSetVerts G) (indVec C) 1, x u = 0 := by
      rintro x ⟨⟨S, hS, rfl⟩, hdot⟩
      rw [dot_indVec_indVec] at hdot
      have hcard : (C ∩ S).card = 1 := by exact_mod_cast hdot
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (C ∩ S).card)
      have hcC : c ∈ C := (Finset.mem_inter.mp hc).1
      have hcS : c ∈ S := (Finset.mem_inter.mp hc).2
      have huS : u ∉ S := fun hu' => by
        have h1 := hS u hu' c hcS
        have h2 := hall_adj c hcC
        rw [h2] at h1; exact Bool.noConfusion h1
      simp [indVec, huS]
    exact not_isFacet_of_coord_zero one_ne_zero u hzero hfac
  · rintro ⟨_, hmax⟩
    refine ⟨isValidIneq_clique hC,
      ⟨indVec ∅, ⟨∅, by simp [FinGraph.isIndSet], rfl⟩, by simp [dot_indVec_indVec]⟩, ?_⟩
    have hpick : ∀ i : Fin G.n, ∃ S : Finset (Fin G.n),
        G.isIndSet S ∧ (C ∩ S).card = 1 ∧
        (i ∈ C → S = {i}) ∧ (i ∉ C → ∃ c ∈ C, S = {i, c}) := fun i => by
      by_cases hi : i ∈ C
      · refine ⟨{i}, ?_, ?_, fun _ => rfl, fun h => False.elim (h hi)⟩
        · intro u hu v hv
          simp only [Finset.mem_singleton] at hu hv; subst hu; subst hv; exact G.hasEdge_self _
        · have : C ∩ {i} = {i} := Finset.inter_singleton_of_mem hi
          rw [this]; simp
      · obtain ⟨c, hcC, hne⟩ := hmax i hi
        refine ⟨{i, c}, ?_, ?_, fun h => False.elim (hi h), fun _ => ⟨c, hcC, rfl⟩⟩
        · intro u hu v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact G.hasEdge_self _
          · exact hne
          · rw [G.hasEdge_symm]; exact hne
          · exact G.hasEdge_self _
        · have : C ∩ {i, c} = {c} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hxC, rfl | rfl⟩
              · exact False.elim (hi hxC)
              · rfl
            · rintro rfl; exact ⟨hcC, Or.inr rfl⟩
          rw [this]; simp
    choose S hSis hScard hSin hSout using hpick
    refine ⟨fun i => indVec (S i),
      fun i => ⟨⟨S i, hSis i, rfl⟩, by rw [dot_indVec_indVec, hScard i]; simp⟩, ?_⟩
    rw [affineIndependent_iff_linearIndependent_of_hyperplane one_ne_zero
      (fun i => by rw [dot_indVec_indVec, hScard i]; simp)]
    rw [Fintype.linearIndependent_iff]
    intro w hlin
    have hw_out : ∀ j : Fin G.n, j ∉ C → w j = 0 := fun j hj => by
      have hcoord := congrFun hlin j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
      have hterm : ∀ i : Fin G.n, w i * indVec (S i) j = if i = j then w i else 0 := fun i => by
        by_cases hij : i = j
        · subst hij
          obtain ⟨c, _, hEq⟩ := hSout i hj
          have : i ∈ S i := by rw [hEq]; simp
          simp [indVec, this]
        · have hjnot : j ∉ S i := by
            by_cases hiC : i ∈ C
            · rw [hSin i hiC, Finset.mem_singleton]; exact Ne.symm hij
            · obtain ⟨c, hcC, hEq⟩ := hSout i hiC
              rw [hEq, Finset.mem_insert, Finset.mem_singleton]
              rintro (rfl | rfl)
              · exact hij rfl
              · exact hj hcC
          simp [indVec, hjnot, hij]
      simp_rw [hterm] at hcoord
      simpa using hcoord
    intro j
    by_cases hj : j ∈ C
    · have hcoord := congrFun hlin j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
      have hterm : ∀ i : Fin G.n, w i * indVec (S i) j = if i = j then w i else 0 := fun i => by
        by_cases hiC : i ∈ C
        · rw [hSin i hiC]
          by_cases hij : i = j
          · subst hij; simp [indVec]
          · simp [indVec, hij, Ne.symm hij]
        · have hij : i ≠ j := fun h => hiC (h ▸ hj)
          rw [hw_out i hiC]; simp [hij]
      simp_rw [hterm] at hcoord
      simpa using hcoord
    · exact hw_out j hj

/-! ## Section 3: Rank Inequality Facet Characterization and `INDSET_RANK_FACET ∈ D^P` -/

/-- The rank inequality `∑_{i ∈ V} x_i ≤ k` is valid on `IndSetPolytope G` iff `α(G) ≤ k`, i.e.,
`G` has no `(k + 1)`-element independent set. -/
theorem isValidIneq_rank_iff (G : FinGraph) (k : ℕ) :
    IsValidIneq (indSetVerts G) (fun _ => 1) (k : ℚ) ↔ ¬G.hasIndSet (k + 1) := by
  constructor
  · rintro hval ⟨S, hS, hcard⟩
    have hle := hval (indVec S) ⟨S, hS, rfl⟩
    rw [dot_ones_indVec, hcard] at hle
    have hnat : k + 1 ≤ k := by exact_mod_cast hle
    omega
  · intro hno x hx
    rcases hx with ⟨S, hS, rfl⟩
    rw [dot_ones_indVec]
    have hle : S.card ≤ k := by
      by_contra hgt
      obtain ⟨S', hsub, hcard⟩ := Finset.exists_subset_card_eq (by omega : k + 1 ≤ S.card)
      exact hno ⟨S', fun u hu v hv => hS u (hsub hu) v (hsub hv), hcard⟩
    exact_mod_cast hle

/-- Exact characterization of when the rank inequality `∑_{i ∈ V} x_i ≤ k` is a facet of
`IndSetPolytope G` for a nonempty graph `G`: iff `1 ≤ k`, `α(G) = k`, and `G` admits `G.n`
affinely independent `k`-element independent sets. -/
theorem isFacet_rank_iff {G : FinGraph} (hG : 1 ≤ G.n) (k : ℕ) :
    IsFacet (indSetVerts G) (fun _ => 1) (k : ℚ) ↔
      1 ≤ k ∧ G.exactIndSet k ∧
      ∃ S : Fin G.n → Finset (Fin G.n),
        (∀ i, G.isIndSet (S i) ∧ (S i).card = k) ∧
        AffineIndependent ℚ (fun i => indVec (S i)) := by
  constructor
  · rintro ⟨hval, ⟨x₀, ⟨S₀, _, rfl⟩, hlt⟩, v, hv, haff⟩
    rw [dot_ones_indVec] at hlt
    have hk_pos : 1 ≤ k := by
      have h0 : S₀.card < k := by exact_mod_cast hlt
      omega
    have hno : ¬G.hasIndSet (k + 1) := (isValidIneq_rank_iff G k).mp hval
    have hexS : ∀ i : Fin G.n, ∃ S : Finset (Fin G.n),
        G.isIndSet S ∧ S.card = k ∧ v i = indVec S := fun i => by
      obtain ⟨⟨S, hSis, hvEq⟩, hdot⟩ := hv i
      rw [hvEq, dot_ones_indVec] at hdot
      exact ⟨S, hSis, by exact_mod_cast hdot, hvEq⟩
    choose S hSis hScard hvEq using hexS
    have hhas : G.hasIndSet k := ⟨S ⟨0, hG⟩, hSis _, hScard _⟩
    refine ⟨hk_pos, ⟨hhas, hno⟩, S, fun i => ⟨hSis i, hScard i⟩, ?_⟩
    have hfun : (fun i => indVec (S i)) = v := funext (fun i => (hvEq i).symm)
    rw [hfun]; exact haff
  · rintro ⟨hk_pos, ⟨_, hno⟩, S, hS, haff⟩
    refine ⟨(isValidIneq_rank_iff G k).mpr hno,
      ⟨indVec ∅, ⟨∅, by simp [FinGraph.isIndSet], rfl⟩, by
        rw [dot_ones_indVec]; simp; exact_mod_cast hk_pos⟩,
      fun i => indVec (S i),
      fun i => ⟨⟨S i, (hS i).1, rfl⟩, by rw [dot_ones_indVec, (hS i).2]⟩, haff⟩

/-- Canonical `INDSET_RANK_FACET` language `{(G, k) | 1 ≤ |V(G)| ∧ (∑ x_i ≤ k is a facet of
IndSetPolytope G)}`. -/
noncomputable def indSetRankFacetLang (w : Word) : Bool :=
  open Classical in
  match unpairWord w with
  | some (wG, wK) =>
      match decodeGraph wG, decodeNatUnary wK with
      | some G, some (k, []) =>
          decide (1 ≤ G.n ∧ IsFacet (indSetVerts G) (fun _ => 1) (k : ℚ))
      | _, _ => false
  | none => false

/-- Existential (`NP`) spanning half of `INDSET_RANK_FACET`: `G` has `1 ≤ G.n`, `1 ≤ k`, and
`G.n` affinely independent `k`-element independent sets. -/
noncomputable def indSetRankFacetSpanLang (w : Word) : Bool :=
  open Classical in
  match unpairWord w with
  | some (wG, wK) =>
      match decodeGraph wG, decodeNatUnary wK with
      | some G, some (k, []) =>
          decide (1 ≤ G.n ∧ 1 ≤ k ∧
            ∃ S : Fin G.n → Finset (Fin G.n),
              (∀ i, G.isIndSet (S i) ∧ (S i).card = k) ∧
              AffineIndependent ℚ (fun i => indVec (S i)))
      | _, _ => false
  | none => false

/-- Universal (`co-NP`) validity half of `INDSET_RANK_FACET`: valid well-formed pairs have no
`(k + 1)`-element independent set (`α(G) ≤ k`), and malformed words default to `true`. -/
def indSetRankValidLang (w : Word) : Bool :=
  match unpairWord w with
  | some (wG, wK) =>
      match decodeGraph wG, decodeNatUnary wK with
      | some G, some (k, []) => !G.hasIndSetBool (k + 1)
      | _, _ => true
  | none => true

/-- Every `n × n` integer matrix with entries of absolute value at most `1` has `|det A| ≤ n!`. -/
theorem det_natAbs_le_factorial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j : Fin n, (A i j).natAbs ≤ 1) :
    A.det.natAbs ≤ Nat.factorial n := by
  rw [Matrix.det_apply']
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (((Equiv.Perm.sign σ : ℤ) * ∏ i : Fin n, A (σ i) i).natAbs) ≤ 1 := fun σ => by
    rw [Int.natAbs_mul]
    have hsign : ((Equiv.Perm.sign σ : ℤ).natAbs) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have hprod : (∏ i : Fin n, A (σ i) i).natAbs ≤ 1 := by
      have haux : ∀ s : Finset (Fin n), (∏ i ∈ s, A (σ i) i).natAbs ≤ 1 := fun s => by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s' hns ih =>
            rw [Finset.prod_cons, Int.natAbs_mul]
            exact Nat.mul_le_mul (hA (σ a) a) ih
      exact haux Finset.univ
    rw [hsign, one_mul]; exact hprod
  have hsum : (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) * ∏ i, A (σ i) i).natAbs ≤
      ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) * ∏ i, A (σ i) i).natAbs := by
    have haux : ∀ (s : Finset (Equiv.Perm (Fin n))) (f : Equiv.Perm (Fin n) → ℤ),
        (∑ σ ∈ s, f σ).natAbs ≤ ∑ σ ∈ s, (f σ).natAbs := fun s f => by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s' hns ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
    exact haux Finset.univ _
  calc (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) * ∏ i, A (σ i) i).natAbs
      ≤ ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) * ∏ i, A (σ i) i).natAbs := hsum
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), 1 := Finset.sum_le_sum (fun σ _ => hterm σ)
    _ = Fintype.card (Equiv.Perm (Fin n)) := by simp
    _ = Nat.factorial n := by rw [Fintype.card_perm, Fintype.card_fin]

/-- Elementary quadratic-exponent upper bound `n! ≤ 2 ^ (n * n)` for all `n : ℕ`. -/
theorem factorial_le_two_pow_sq (n : ℕ) : Nat.factorial n ≤ 2 ^ (n * n) := by
  induction n with
  | zero => simp
  | succ k ih =>
      have h1 : k + 1 ≤ 2 ^ (k + 1) := le_of_lt Nat.lt_two_pow_self
      have h2 : (k + 1) + k * k ≤ (k + 1) * (k + 1) := by nlinarith
      calc Nat.factorial (k + 1) = (k + 1) * Nat.factorial k := Nat.factorial_succ k
        _ ≤ 2 ^ (k + 1) * 2 ^ (k * k) := Nat.mul_le_mul h1 ih
        _ = 2 ^ ((k + 1) + k * k) := (Nat.pow_add 2 (k + 1) (k * k)).symm
        _ ≤ 2 ^ ((k + 1) * (k + 1)) := Nat.pow_le_pow_right (by omega) h2

/-- Binary bit-length of `intToWord z` when `z.natAbs ≤ n!` is at most `n * n + 2`. -/
theorem intToWord_length_le_of_natAbs_le_factorial {n : ℕ} {z : ℤ}
    (hz : z.natAbs ≤ Nat.factorial n) :
    (intToWord z).length ≤ n * n + 2 := by
  have h1 := intToWord_length_le z
  have h2 : Nat.log 2 z.natAbs ≤ n * n := by
    calc Nat.log 2 z.natAbs
        ≤ Nat.log 2 (2 ^ (n * n)) := Nat.log_mono_right (le_trans hz (factorial_le_two_pow_sq n))
      _ = n * n := Nat.log_pow (by omega : 1 < 2) (n * n)
  omega

/-- Every entry of the adjugate of a `{0, 1}`-matrix has absolute value at most `n!`. -/
theorem adjugate_natAbs_le_factorial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j : Fin n, (A i j).natAbs ≤ 1) (i j : Fin n) :
    (A.adjugate i j).natAbs ≤ Nat.factorial n := by
  rw [Matrix.adjugate_apply]
  refine det_natAbs_le_factorial _ (fun r c => ?_)
  by_cases hr : r = j
  · subst hr
    simp only [Matrix.updateRow_self]
    by_cases hc : c = i
    · subst hc; simp [Pi.single_eq_same]
    · simp [Pi.single_eq_of_ne hc]
  · simp [Matrix.updateRow_ne hr, hA r c]

/-- Helper converting a valid `isIndSetRow G k row` into its corresponding `Finset (Fin G.n)`
with exact cardinality and dot-product compatibility. -/
private theorem isIndSetRow_spec {G : FinGraph} {k : ℕ} {row : List ℕ}
    (hrow : isIndSetRow G k row = true) :
    ∃ S : Finset (Fin G.n), G.isIndSet S ∧ S.card = k ∧
      (∀ u : Fin G.n, u ∈ S ↔ u.val ∈ row) ∧
      (∀ f : ℕ → ℤ, (row.map f).sum = ∑ u ∈ S, f u.val) := by
  unfold isIndSetRow at hrow
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true'] at hrow
  obtain ⟨⟨⟨hlen, hnodup⟩, hlt⟩, hind⟩ := hrow
  let S : Finset (Fin G.n) := Finset.univ.filter (fun u : Fin G.n => u.val ∈ row)
  have hmem : ∀ u : Fin G.n, u ∈ S ↔ u.val ∈ row := fun u => by simp [S]
  have hmap_eq : S.map ⟨Fin.val, Fin.val_injective⟩ = row.toFinset := by
    ext x
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, hmem, List.mem_toFinset]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hx; exact ⟨⟨x, hlt x hx⟩, hx, rfl⟩
  have hcard : S.card = k := by
    have h1 := congrArg Finset.card hmap_eq
    rw [Finset.card_map, List.toFinset_card_of_nodup hnodup, hlen] at h1
    exact h1
  refine ⟨S, fun u hu v hv => hind u.val ((hmem u).mp hu) v.val ((hmem v).mp hv), hcard, hmem,
    fun f => ?_⟩
  have hsum1 : (row.map f).sum = ∑ x ∈ row.toFinset, f x :=
    (List.sum_toFinset f hnodup).symm
  rw [hsum1, ← hmap_eq, Finset.sum_map]
  rfl

/-- Completeness helper: `S.toList.map Fin.val` satisfies `isIndSetRow G k` and preserves sums. -/
private theorem isIndSetRow_of_finset {G : FinGraph} {k : ℕ} {S : Finset (Fin G.n)}
    (hS : G.isIndSet S) (hcard : S.card = k) :
    let row := S.toList.map Fin.val
    isIndSetRow G k row = true ∧ row.length = k ∧ (∀ u ∈ row, u < G.n) ∧
      (∀ f : ℕ → ℤ, (row.map f).sum = ∑ u ∈ S, f u.val) := by
  intro row
  have hnodup : row.Nodup := (Finset.nodup_toList S).map Fin.val_injective
  have hlen : row.length = k := by simp [row, hcard]
  have hlt : ∀ u ∈ row, u < G.n := fun u hu => by
    rcases List.mem_map.mp hu with ⟨v, _, rfl⟩; exact v.isLt
  have hind : ∀ u ∈ row, ∀ v ∈ row, G.hasEdge u v = false := fun u hu v hv => by
    rcases List.mem_map.mp hu with ⟨a, ha, rfl⟩
    rcases List.mem_map.mp hv with ⟨b, hb, rfl⟩
    exact hS a (Finset.mem_toList.mp ha) b (Finset.mem_toList.mp hb)
  have hcheck : isIndSetRow G k row = true := by
    unfold isIndSetRow
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
      Bool.not_eq_true']
    exact ⟨⟨⟨hlen, hnodup⟩, hlt⟩, hind⟩
  refine ⟨hcheck, hlen, hlt, fun f => ?_⟩
  have hcomp : (row.map f).sum = (S.toList.map (fun u : Fin G.n => f u.val)).sum := by
    simp [row, List.map_map, Function.comp_def]
  have htf : S.toList.toFinset = S := by ext u; simp
  rw [hcomp, ← List.sum_toFinset _ (Finset.nodup_toList S), htf]

/-- Soundness and completeness of `verifyIndSetRankFacetCert`: the spanning half
`indSetRankFacetSpanLang` belongs to `NP` via polynomial-size Cramer/adjugate certificates. -/
theorem indSetRankFacetSpanLang_inNP : InNP indSetRankFacetSpanLang := by
  classical
  refine ⟨verifyIndSetRankFacetCert,
    inP_of_wordProg (.prim .checkIndSetRankFacetWitness) (fun _ => rfl), 80, 2, fun x => ?_⟩
  unfold indSetRankFacetSpanLang verifyIndSetRankFacetCert
  simp only [unpairWord_pairWord]
  cases hu : unpairWord x with
  | none => simp
  | some p =>
      rcases p with ⟨wG, wK⟩; dsimp only
      have hpx := decodePrefixed_length_eq x hu
      cases hG : decodeGraph wG with
      | none =>
          simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
          intro w _; cases decodeRankFacetCert w with | none => simp | some _ => simp [hG]
      | some G =>
          have hlG := decodeGraph_length_eq hG
          cases hK : decodeNatUnary wK with
          | none =>
              simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
              intro w _; cases decodeRankFacetCert w with | none => simp | some _ => simp [hG, hK]
          | some q =>
              rcases q with ⟨k, qrest⟩
              cases qrest with
              | cons _ _ =>
                  simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
                  intro w _; cases decodeRankFacetCert w with
                  | none => simp | some _ => simp [hG, hK]
              | nil =>
                  dsimp only
                  rw [decide_eq_true_eq]
                  constructor
                  · rintro ⟨hGn, hk_pos, S, hS, haff⟩
                    let M : Matrix (Fin G.n) (Fin G.n) ℤ :=
                      Matrix.of (fun i l => if l ∈ S i then 1 else 0)
                    let B : Matrix (Fin G.n) (Fin G.n) ℤ := M.adjugate
                    let d : ℤ := M.det
                    have hM_cast : M.map (Int.cast : ℤ → ℚ) =
                        Matrix.of (fun i => indVec (S i)) := by
                      ext i l; simp [M, indVec]
                    have hd_ne : d ≠ 0 := by
                      intro hd0
                      have hdetQ : (Matrix.of (fun i => indVec (S i))).det ≠ 0 :=
                        (affineIndependent_iff_det_ne_zero_of_hyperplane
                          (a := fun _ => 1) (b := (k : ℚ)) (by exact_mod_cast (by omega : k ≠ 0))
                          (fun i => by rw [dot_ones_indVec, (hS i).2])).mp haff
                      have hcast : ((d : ℤ) : ℚ) = (Matrix.of (fun i => indVec (S i))).det := by
                        rw [← hM_cast]; exact Int.cast_det M
                      rw [hd0, Int.cast_zero] at hcast
                      exact hdetQ hcast.symm
                    have hM_bd : ∀ i j : Fin G.n, (M i j).natAbs ≤ 1 := fun i j => by
                      dsimp [M]; split <;> simp
                    let rows : List (List ℕ) :=
                      (List.finRange G.n).map (fun i => (S i).toList.map Fin.val)
                    let Bflat : List ℤ :=
                      (List.finRange (G.n * G.n)).map (fun idx =>
                        B ⟨idx.val / G.n, Nat.div_lt_of_lt_mul idx.isLt⟩
                          ⟨idx.val % G.n, Nat.mod_lt _ hGn⟩)
                    refine ⟨encodeRankFacetCert rows Bflat d, ?_, ?_⟩
                    · -- Polynomial certificate length bound `≤ 80 * (x.length + 1) ^ 2`.
                      have hn_le : G.n ≤ x.length := by omega
                      have hn2_le : G.n * G.n ≤ x.length := by omega
                      have hk_le : k ≤ G.n := by
                        have h := (S ⟨0, hGn⟩).card_le_univ
                        rw [Fintype.card_fin, (hS ⟨0, hGn⟩).2] at h; exact h
                      have hrow_len : ∀ r ∈ rows.map encodeNatList,
                          r.length ≤ G.n * (2 * (G.n + 1) + 2) + 1 := fun r hr => by
                        rcases List.mem_map.mp hr with ⟨row, hrow, rfl⟩
                        rcases List.mem_map.mp hrow with ⟨i, _, rfl⟩
                        unfold encodeNatList
                        have h1 := encodeWordList_length_le
                          (((S i).toList.map Fin.val).map natToBits) (G.n + 1) (fun u hu => by
                            rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
                            rcases List.mem_map.mp hv with ⟨a, _, rfl⟩
                            have hnb := natToBits_length_le a.val
                            have hlg : Nat.log 2 a.val ≤ a.val := Nat.log_le_self 2 a.val
                            have := a.isLt; omega)
                        simp only [List.length_map, Finset.length_toList, (hS i).2] at h1
                        have h2 := Nat.mul_le_mul_right (2 * (G.n + 1) + 2) hk_le
                        omega
                      have hwRows_len :
                          (encodeWordList (rows.map encodeNatList)).length ≤
                            G.n * (2 * (G.n * (2 * (G.n + 1) + 2) + 1) + 2) + 1 := by
                        have h1 := encodeWordList_length_le (rows.map encodeNatList)
                          (G.n * (2 * (G.n + 1) + 2) + 1) hrow_len
                        simp only [rows, List.length_map, List.length_finRange] at h1
                        exact h1
                      have hwB_len : (encodeIntList Bflat).length ≤
                          (G.n * G.n) * (2 * (G.n * G.n + 2) + 2) + 1 := by
                        unfold encodeIntList
                        have h1 := encodeWordList_length_le (Bflat.map intToWord)
                          (G.n * G.n + 2) (fun u hu => by
                            rcases List.mem_map.mp hu with ⟨z, hz, rfl⟩
                            rcases List.mem_map.mp hz with ⟨idx, _, rfl⟩
                            exact intToWord_length_le_of_natAbs_le_factorial
                              (adjugate_natAbs_le_factorial M hM_bd _ _))
                        simp only [Bflat, List.length_map, List.length_finRange] at h1
                        exact h1
                      have hwd_len : (intToWord d).length ≤ G.n * G.n + 2 :=
                        intToWord_length_le_of_natAbs_le_factorial
                          (det_natAbs_le_factorial M hM_bd)
                      unfold encodeRankFacetCert
                      simp only [pairWord_length]
                      have hsq : (x.length + 1) ^ 2 = (x.length + 1) * (x.length + 1) := by ring
                      have hgn3 : G.n * (G.n * G.n) ≤ x.length * x.length :=
                        Nat.mul_le_mul hn_le hn2_le
                      nlinarith
                    · -- Verifier accepts `(rows, Bflat, d)`.
                      rw [decodeRankFacetCert_encodeRankFacetCert]
                      simp only [hG, hK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
                        List.all_eq_true, List.mem_range]
                      refine ⟨⟨⟨⟨⟨⟨hGn, hk_pos⟩, by simp [rows]⟩, by simp [Bflat]⟩, hd_ne⟩, ?_⟩,
                        fun i hi j hj => ?_⟩
                      · intro r hr
                        rcases List.mem_map.mp hr with ⟨idx, _, rfl⟩
                        exact (isIndSetRow_of_finset (hS idx).1 (hS idx).2).1
                      · have hrow_i : rows.getD i [] = (S ⟨i, hi⟩).toList.map Fin.val := by
                          unfold rows
                          rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                            List.getElem?_eq_getElem (by simp [hi])]
                          simp
                        rw [hrow_i]
                        rw [(isIndSetRow_of_finset (hS ⟨i, hi⟩).1 (hS ⟨i, hi⟩).2).2.2.2]
                        have hB_get : ∀ u : Fin G.n,
                            Bflat.getD (u.val * G.n + j) 0 = B u ⟨j, hj⟩ := fun u => by
                          have hidx : u.val * G.n + j < G.n * G.n := by nlinarith [u.isLt]
                          have hd1 : (u.val * G.n + j) / G.n = u.val := by
                            rw [Nat.mul_comm u.val G.n, Nat.mul_add_div hGn,
                              Nat.div_eq_of_lt hj, Nat.add_zero]
                          have hm1 : (u.val * G.n + j) % G.n = j := by
                            rw [Nat.mul_comm u.val G.n, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
                          unfold Bflat
                          rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                            List.getElem?_eq_getElem (by simp [hidx])]
                          simp only [List.getElem_finRange, Fin.val_cast, Option.map_some,
                            Option.getD_some, hd1, hm1, Fin.eta]
                        simp_rw [hB_get]
                        have hmul := congrFun (congrFun (Matrix.mul_adjugate M) ⟨i, hi⟩) ⟨j, hj⟩
                        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
                          smul_eq_mul, mul_ite, mul_one, mul_zero] at hmul
                        have hsum_eq : (∑ l : Fin G.n, M ⟨i, hi⟩ l * B l ⟨j, hj⟩) =
                            ∑ u ∈ S ⟨i, hi⟩, B u ⟨j, hj⟩ := by
                          rw [← Finset.sum_subset (Finset.subset_univ (S ⟨i, hi⟩))]
                          · refine Finset.sum_congr rfl (fun u hu => by simp [M, hu])
                          · intro u _ hnu; simp [M, hnu]
                        rw [← hsum_eq]
                        have hij_iff : (⟨i, hi⟩ : Fin G.n) = ⟨j, hj⟩ ↔ i = j := by
                          simp [Fin.ext_iff]
                        simpa only [B, d, hij_iff] using hmul
                  · -- Soundness: accepted certificate implies `AffineIndependent ℚ`.
                    rintro ⟨w, _, hw⟩
                    cases hdc : decodeRankFacetCert w with
                    | none => simp [hdc] at hw
                    | some triple =>
                        rcases triple with ⟨rows, Bflat, d⟩
                        simp only [hdc, hG, hK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
                          List.all_eq_true, List.mem_range] at hw
                        obtain ⟨⟨⟨⟨⟨⟨hGn, hk_pos⟩, hrows_len⟩, _⟩, hd_ne⟩, hall_rows⟩, hmul_ok⟩ := hw
                        have hex : ∀ i : Fin G.n, ∃ S : Finset (Fin G.n),
                            G.isIndSet S ∧ S.card = k ∧
                            (∀ f : ℕ → ℤ, ((rows.getD i.val []).map f).sum =
                              ∑ u ∈ S, f u.val) := fun i => by
                          have hmem : rows.getD i.val [] ∈ rows := by
                            have hi_lt : i.val < rows.length := by rw [hrows_len]; exact i.isLt
                            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
                            simp [List.getElem_mem]
                          obtain ⟨S, hSis, hScard, _, hsum⟩ := isIndSetRow_spec (hall_rows _ hmem)
                          exact ⟨S, hSis, hScard, hsum⟩
                        choose S hSis hScard hSsum using hex
                        refine ⟨hGn, hk_pos, S, fun i => ⟨hSis i, hScard i⟩, ?_⟩
                        let M : Matrix (Fin G.n) (Fin G.n) ℤ :=
                          Matrix.of (fun i l => if l ∈ S i then 1 else 0)
                        let B : Matrix (Fin G.n) (Fin G.n) ℤ :=
                          Matrix.of (fun l j => Bflat.getD (l.val * G.n + j.val) 0)
                        have hMB : M * B = d • (1 : Matrix (Fin G.n) (Fin G.n) ℤ) := by
                          ext i j
                          simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
                            smul_eq_mul, mul_ite, mul_one, mul_zero]
                          have hsum_eq : (∑ l : Fin G.n, M i l * B l j) =
                              ∑ l ∈ S i, Bflat.getD (l.val * G.n + j.val) 0 := by
                            rw [← Finset.sum_subset (Finset.subset_univ (S i))]
                            · refine Finset.sum_congr rfl (fun u hu => by simp [M, B, hu])
                            · intro u _ hnu; simp [M, hnu]
                          rw [hsum_eq, ← hSsum i (fun l => Bflat.getD (l * G.n + j.val) 0)]
                          have hok := hmul_ok i.val i.isLt j.val j.isLt
                          have hij_iff : i = j ↔ i.val = j.val := Fin.ext_iff
                          simpa only [hij_iff] using hok
                        have hdet_eq : M.det * B.det = d ^ G.n := by
                          have h1 := congrArg Matrix.det hMB
                          rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one,
                            Fintype.card_fin] at h1
                          exact h1
                        have hMdet_ne : M.det ≠ 0 := by
                          intro h0
                          rw [h0, zero_mul] at hdet_eq
                          exact pow_ne_zero G.n hd_ne hdet_eq.symm
                        have hM_cast : M.map (Int.cast : ℤ → ℚ) =
                            Matrix.of (fun i => indVec (S i)) := by
                          ext i l; simp [M, indVec]
                        have hdetQ : (Matrix.of (fun i => indVec (S i))).det ≠ 0 := by
                          rw [← hM_cast, ← Int.cast_det]
                          exact Int.cast_ne_zero.mpr hMdet_ne
                        exact (affineIndependent_iff_det_ne_zero_of_hyperplane
                          (a := fun _ => 1) (b := (k : ℚ)) (by exact_mod_cast (by omega : k ≠ 0))
                          (fun i => by rw [dot_ones_indVec, hScard i])).mpr hdetQ

/-- Unconditional membership `indSetRankValidLang ∈ co-NP`. -/
theorem indSetRankValidLang_inCoNP : InCoNP indSetRankValidLang := by
  refine ⟨verifyGraphMaskCert (fun G k m => G.isIndSetMask m && (m.count true == k + 1)),
    inP_of_wordProg (.prim .checkIndSetSuccWitness) (fun _ => rfl), 1, 1, fun x => ?_⟩
  unfold indSetRankValidLang verifyGraphMaskCert
  simp only [unpairWord_pairWord]
  cases hu : unpairWord x with
  | none => simp
  | some p =>
      rcases p with ⟨wG, wK⟩; dsimp only
      have hpx := decodePrefixed_length_eq x hu
      cases hG : decodeGraph wG with
      | none => simp
      | some G =>
          have hlG := decodeGraph_length_eq hG
          cases hK : decodeNatUnary wK with
          | none => simp
          | some q =>
              rcases q with ⟨k, qrest⟩
              cases qrest with
              | cons _ _ => simp
              | nil =>
                  dsimp only; rw [Bool.not_not]
                  simp only [FinGraph.hasIndSetBool, List.any_eq_true, mem_allBitvecs_iff,
                    Bool.and_eq_true, FinGraph.isIndSetMask_eq_true_iff, beq_iff_eq]
                  constructor
                  · rintro ⟨m, _, ⟨hml, hmis⟩, hmc⟩
                    exact ⟨m, by simp only [pow_one, one_mul]; omega, ⟨⟨hml, hmis⟩, hmc⟩⟩
                  · rintro ⟨m, _, ⟨hml, hmis⟩, hmc⟩
                    exact ⟨m, hml, ⟨hml, hmis⟩, hmc⟩

/-- **Flagship Facet-Membership Theorem:**
`INDSET_RANK_FACET` belongs unconditionally to `D^P` (`NP ∧ co-NP`). -/
theorem indSetRankFacetLang_inDP : InDP indSetRankFacetLang := by
  refine ⟨indSetRankFacetSpanLang, indSetRankValidLang,
    indSetRankFacetSpanLang_inNP, indSetRankValidLang_inCoNP, fun x => ?_⟩
  unfold indSetRankFacetLang indSetRankFacetSpanLang indSetRankValidLang
  cases hu : unpairWord x with
  | none => simp
  | some p =>
      rcases p with ⟨wG, wK⟩; dsimp only
      cases hG : decodeGraph wG with
      | none => simp
      | some G =>
          cases hK : decodeNatUnary wK with
          | none => simp
          | some q =>
              rcases q with ⟨k, qrest⟩
              cases qrest with
              | cons _ _ => simp
              | nil =>
                  dsimp only; apply Bool.eq_iff_iff.mpr
                  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
                    Bool.eq_false_iff, ne_eq, FinGraph.hasIndSetBool_eq_true_iff]
                  constructor
                  · rintro ⟨hGn, hfac⟩
                    obtain ⟨hk_pos, ⟨_, hno⟩, S, hS, haff⟩ := (isFacet_rank_iff hGn k).mp hfac
                    exact ⟨⟨hGn, hk_pos, S, hS, haff⟩, hno⟩
                  · rintro ⟨⟨hGn, hk_pos, S, hS, haff⟩, hno⟩
                    refine ⟨hGn, (isFacet_rank_iff hGn k).mpr
                      ⟨hk_pos, ⟨⟨S ⟨0, hGn⟩, (hS _).1, (hS _).2⟩, hno⟩, S, hS, haff⟩⟩

/-! ## Section 4: Odd-Cycle Attachment Gadget and `D^P`-Completeness of `INDSET_RANK_FACET` -/

/-- Modular shift cancellation: if `a < m`, `b < m`, and `(j + a) % m = (j + b) % m`, then
`a = b`. -/
private theorem add_mod_eq_imp_eq {m j a b : ℕ} (ha : a < m) (hb : b < m)
    (h : (j + a) % m = (j + b) % m) : a = b := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  have h1 : (j % m + a) % m = (j % m + b) % m := by
    simpa [Nat.add_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using h
  have hj : j % m < m := Nat.mod_lt j hm
  by_cases ha' : j % m + a < m <;> by_cases hb' : j % m + b < m
  · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h1; omega
  · have hmodb : (j % m + b) % m = j % m + b - m := by
      have hlt : j % m + b - m < m := by omega
      have hsub := Nat.mod_eq_sub_mod (show m ≤ j % m + b by omega)
      rw [hsub, Nat.mod_eq_of_lt hlt]
    rw [Nat.mod_eq_of_lt ha', hmodb] at h1; omega
  · have hmoda : (j % m + a) % m = j % m + a - m := by
      have hlt : j % m + a - m < m := by omega
      have hsub := Nat.mod_eq_sub_mod (show m ≤ j % m + a by omega)
      rw [hsub, Nat.mod_eq_of_lt hlt]
    rw [hmoda, Nat.mod_eq_of_lt hb'] at h1; omega
  · have hmoda : (j % m + a) % m = j % m + a - m := by
      have hlt : j % m + a - m < m := by omega
      have hsub := Nat.mod_eq_sub_mod (show m ≤ j % m + a by omega)
      rw [hsub, Nat.mod_eq_of_lt hlt]
    have hmodb : (j % m + b) % m = j % m + b - m := by
      have hlt : j % m + b - m < m := by omega
      have hsub := Nat.mod_eq_sub_mod (show m ≤ j % m + b by omega)
      rw [hsub, Nat.mod_eq_of_lt hlt]
    rw [hmoda, hmodb] at h1; omega

/-- Every independent set in an odd cycle `C_{2k+3}` has cardinality at most `k + 1`. -/
private theorem oddCycle_indSet_card_le {k : ℕ} (T : Finset (Fin (2 * k + 3)))
    (hT : ∀ a ∈ T, ∀ b ∈ T, (a.val + 1) % (2 * k + 3) ≠ b.val) :
    T.card ≤ k + 1 := by
  let m := 2 * k + 3
  let succMod : Fin m → Fin m := fun x => ⟨(x.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hinj : Function.Injective succMod := fun a b hab => by
    have hval : (a.val + 1) % m = (b.val + 1) % m := congrArg Fin.val hab
    have hval' : (1 + a.val) % m = (1 + b.val) % m := by
      simpa [Nat.add_comm] using hval
    exact Fin.ext (add_mod_eq_imp_eq a.isLt b.isLt hval')
  have hdisj : Disjoint T (T.image succMod) := by
    rw [Finset.disjoint_left]
    intro b hbT hbImg
    rcases Finset.mem_image.mp hbImg with ⟨a, haT, rfl⟩
    exact hT a haT ⟨(a.val + 1) % m, _⟩ hbT rfl
  have h2 : 2 * T.card ≤ m := by
    have hsum : T.card + (T.image succMod).card = (T ∪ T.image succMod).card :=
      (Finset.card_union_of_disjoint hdisj).symm
    rw [Finset.card_image_of_injective _ hinj] at hsum
    have hle := (T ∪ T.image succMod).card_le_univ
    rw [Fintype.card_fin] at hle
    omega
  omega

/-- Exactness of the PY84 odd-cycle attachment gadget `py84FacetPadGraph G k`:
for every graph `G` and target `k`, the output `(H, r) := py84FacetPadGraph G k` satisfies
`1 ≤ H.n` and `(∑ x_i ≤ r is a facet of IndSetPolytope H) ↔ G.exactIndSet k`. -/
theorem py84FacetPadGraph_isFacet_iff (G : FinGraph) (k : ℕ) :
    1 ≤ (py84FacetPadGraph G k).1.n ∧
    (IsFacet (indSetVerts (py84FacetPadGraph G k).1) (fun _ => 1)
      ((py84FacetPadGraph G k).2 : ℚ) ↔ G.exactIndSet k) := by
  by_cases hrange : 1 ≤ k ∧ k ≤ G.n
  · rcases hrange with ⟨hk_pos, hk_le⟩
    have hGn : 1 ≤ G.n := by omega
    set m : ℕ := 2 * k + 3
    set N : ℕ := 1 + G.n * m
    have hm_pos : 0 < m := by omega
    have hN_pos : 1 ≤ N := by omega
    let adjFn : ℕ → ℕ → Bool := fun x y =>
      if x = y then false
      else if x = 0 then decide (0 < y ∧ (y - 1) % m ≠ 0)
      else if y = 0 then decide (0 < x ∧ (x - 1) % m ≠ 0)
      else
        let ix := (x - 1) / m; let tx := (x - 1) % m
        let iy := (y - 1) / m; let ty := (y - 1) % m
        if ix = iy then decide ((tx + 1) % m = ty ∨ (ty + 1) % m = tx)
        else if tx = 0 ∧ ty = 0 then G.hasEdge ix iy
        else true
    have hadj_symm : ∀ x y, adjFn x y = adjFn y x := fun x y => by
      dsimp only [adjFn]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hyx : y ≠ x := Ne.symm hxy
        by_cases hx0 : x = 0
        · subst hx0; simp [hxy, hyx]
        · by_cases hy0 : y = 0
          · subst hy0; simp [hxy, hyx]
          · simp only [hxy, hyx, hx0, hy0, ↓reduceIte]
            by_cases hi : (x - 1) / m = (y - 1) / m
            · simp only [hi, ↓reduceIte, decide_eq_decide]; exact Or.comm
            · have hi' : (y - 1) / m ≠ (x - 1) / m := Ne.symm hi
              simp only [hi, hi', ↓reduceIte]
              by_cases ht : (x - 1) % m = 0 ∧ (y - 1) % m = 0
              · simp [ht.1, ht.2, G.hasEdge_symm]
              · have ht' : ¬((y - 1) % m = 0 ∧ (x - 1) % m = 0) := fun h => ht ⟨h.2, h.1⟩
                simp only [ht, ht', ↓reduceIte]
    set H : FinGraph := FinGraph.ofEdge N adjFn
    have hpy_eq : py84FacetPadGraph G k = (H, k + 1) := by
      unfold py84FacetPadGraph; simp [hk_pos, hk_le, H, adjFn, N, m]
    rw [hpy_eq]; dsimp only
    have hH_n : H.n = N := FinGraph.ofEdge_n N adjFn
    refine ⟨by omega, ?_⟩
    have hH_edge : ∀ x y : Fin N, H.hasEdge x.val y.val = adjFn x.val y.val := fun x y => by
      unfold H; rw [FinGraph.hasEdge_ofEdge, hadj_symm y.val x.val, Bool.or_self]
      by_cases hxy : x.val = y.val
      · simp [hxy, adjFn]
      · simp [bne_iff_ne.mpr hxy, x.isLt, y.isLt]
    -- Vertex constructor `vIdx i t = 1 + i * m + t`.
    let vIdx : Fin G.n → Fin m → Fin H.n := fun i t =>
      ⟨1 + i.val * m + t.val, by
        rw [hH_n]; dsimp [N]
        have h1 : i.val * m + t.val < G.n * m := by nlinarith [i.isLt, t.isLt]
        omega⟩
    have hvIdx_pos : ∀ i t, 0 < (vIdx i t).val := fun i t => by simp [vIdx]
    have hvIdx_div : ∀ i t, ((vIdx i t).val - 1) / m = i.val := fun i t => by
      have heq : (vIdx i t).val - 1 = m * i.val + t.val := by dsimp [vIdx]; ring_nf; omega
      rw [heq, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt t.isLt, Nat.add_zero]
    have hvIdx_mod : ∀ i t, ((vIdx i t).val - 1) % m = t.val := fun i t => by
      have heq : (vIdx i t).val - 1 = m * i.val + t.val := by dsimp [vIdx]; ring_nf; omega
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
    have hvIdx_inj : ∀ i₁ t₁ i₂ t₂, vIdx i₁ t₁ = vIdx i₂ t₂ → i₁ = i₂ ∧ t₁ = t₂ := by
      intro i₁ t₁ i₂ t₂ heq
      have h1 : ((vIdx i₁ t₁).val - 1) / m = ((vIdx i₂ t₂).val - 1) / m :=
        congrArg (fun x : Fin H.n => (x.val - 1) / m) heq
      have h2 : ((vIdx i₁ t₁).val - 1) % m = ((vIdx i₂ t₂).val - 1) % m :=
        congrArg (fun x : Fin H.n => (x.val - 1) % m) heq
      rw [hvIdx_div, hvIdx_div] at h1
      rw [hvIdx_mod, hvIdx_mod] at h2
      exact ⟨Fin.ext h1, Fin.ext h2⟩
    let z0 : Fin H.n := ⟨0, by omega⟩
    have hEdge_z0 : ∀ i t, H.hasEdge z0.val (vIdx i t).val = decide (t.val ≠ 0) := fun i t => by
      have hz := hH_edge ⟨0, hN_pos⟩ ⟨(vIdx i t).val, hH_n ▸ (vIdx i t).isLt⟩
      dsimp only [z0]; rw [hz]
      have hne : (0 : ℕ) ≠ (vIdx i t).val := by have := hvIdx_pos i t; omega
      simp [adjFn, hne, hvIdx_pos i t, hvIdx_mod i t]
    have hEdge_same : ∀ i t₁ t₂, H.hasEdge (vIdx i t₁).val (vIdx i t₂).val =
        decide ((t₁.val + 1) % m = t₂.val ∨ (t₂.val + 1) % m = t₁.val) := fun i t₁ t₂ => by
      have he := hH_edge ⟨(vIdx i t₁).val, hH_n ▸ (vIdx i t₁).isLt⟩
        ⟨(vIdx i t₂).val, hH_n ▸ (vIdx i t₂).isLt⟩
      rw [he]
      by_cases ht : t₁ = t₂
      · subst ht
        have hnot : (t₁.val + 1) % m ≠ t₁.val := by
          intro heq
          have h1 : (t₁.val + 1) % m = (t₁.val + 0) % m := by
            simpa [Nat.mod_eq_of_lt t₁.isLt] using heq
          have := add_mod_eq_imp_eq (by omega : 1 < m) hm_pos h1; omega
        simp [adjFn, hnot]
      · have hne : (vIdx i t₁).val ≠ (vIdx i t₂).val := fun h =>
          ht (hvIdx_inj i t₁ i t₂ (Fin.ext h)).2
        have hp1 : (vIdx i t₁).val ≠ 0 := by have := hvIdx_pos i t₁; omega
        have hp2 : (vIdx i t₂).val ≠ 0 := by have := hvIdx_pos i t₂; omega
        dsimp only [adjFn]
        simp only [hne, hp1, hp2, ↓reduceIte, hvIdx_div, hvIdx_mod]
    have hEdge_diff : ∀ i j t₁ t₂, i ≠ j → H.hasEdge (vIdx i t₁).val (vIdx j t₂).val =
        (if t₁.val = 0 ∧ t₂.val = 0 then G.hasEdge i.val j.val else true) := fun i j t₁ t₂ hij => by
      have he := hH_edge ⟨(vIdx i t₁).val, hH_n ▸ (vIdx i t₁).isLt⟩
        ⟨(vIdx j t₂).val, hH_n ▸ (vIdx j t₂).isLt⟩
      rw [he]
      have hne : (vIdx i t₁).val ≠ (vIdx j t₂).val := fun h =>
        hij (hvIdx_inj i t₁ j t₂ (Fin.ext h)).1
      have hp1 : (vIdx i t₁).val ≠ 0 := by have := hvIdx_pos i t₁; omega
      have hp2 : (vIdx j t₂).val ≠ 0 := by have := hvIdx_pos j t₂; omega
      have hdi : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [adjFn, hne, hp1, hp2, hvIdx_div, hvIdx_mod, hdi]
    -- Decomposition of any vertex `x ≠ z0` as `vIdx i t`.
    have hv_decomp : ∀ x : Fin H.n, x ≠ z0 →
        ∃ (i : Fin G.n) (t : Fin m), x = vIdx i t := fun x hx => by
      have hxpos : 0 < x.val := by
        by_contra h0; exact hx (Fin.ext (by dsimp [z0]; omega))
      have hxN : x.val < N := hH_n ▸ x.isLt
      have hlt : x.val - 1 < m * G.n := by
        have hcomm : G.n * m = m * G.n := Nat.mul_comm G.n m
        omega
      let i : Fin G.n := ⟨(x.val - 1) / m, Nat.div_lt_of_lt_mul hlt⟩
      let t : Fin m := ⟨(x.val - 1) % m, Nat.mod_lt _ hm_pos⟩
      refine ⟨i, t, Fin.ext ?_⟩
      dsimp [vIdx, i, t]
      have hdm := Nat.div_add_mod (x.val - 1) m
      rw [Nat.mul_comm] at hdm; omega
    -- Structural dichotomy for independent sets `I` of `H`.
    have hIS_struct : ∀ I : Finset (Fin H.n), H.isIndSet I →
        (I.card ≤ k + 1 ∧ z0 ∉ I) ∨
        (∃ S : Finset (Fin G.n), G.isIndSet S ∧
          ((z0 ∈ I ∧ I.card = 1 + S.card) ∨ (z0 ∉ I ∧ I.card = S.card))) := fun I hI => by
      by_cases htail : ∃ x ∈ I, x ≠ z0 ∧ (x.val - 1) % m ≠ 0
      · left
        rcases htail with ⟨x₀, hx₀I, hx₀ne, hx₀t⟩
        obtain ⟨i₀, t₀, rfl⟩ := hv_decomp x₀ hx₀ne
        have ht₀_ne : t₀.val ≠ 0 := by rwa [hvIdx_mod] at hx₀t
        have hz0_not : z0 ∉ I := fun hz => by
          have he := hI z0 hz (vIdx i₀ t₀) hx₀I
          rw [hEdge_z0] at he; simp [ht₀_ne] at he
        have hall_same : ∀ y ∈ I, ∃ t : Fin m, y = vIdx i₀ t := fun y hy => by
          have hyne : y ≠ z0 := fun h => hz0_not (h ▸ hy)
          obtain ⟨iy, ty, rfl⟩ := hv_decomp y hyne
          by_cases heq : iy = i₀
          · subst heq; exact ⟨ty, rfl⟩
          · have he := hI (vIdx i₀ t₀) hx₀I (vIdx iy ty) hy
            rw [hEdge_diff i₀ iy t₀ ty (Ne.symm heq)] at he
            simp [ht₀_ne] at he
        let proj : Fin H.n → Fin m := fun y => ⟨(y.val - 1) % m, Nat.mod_lt _ hm_pos⟩
        have hinj_I : Set.InjOn proj (I : Set (Fin H.n)) := fun a ha b hb hab => by
          obtain ⟨ta, rfl⟩ := hall_same a ha
          obtain ⟨tb, rfl⟩ := hall_same b hb
          have hval : ((vIdx i₀ ta).val - 1) % m = ((vIdx i₀ tb).val - 1) % m :=
            congrArg Fin.val hab
          rw [hvIdx_mod, hvIdx_mod] at hval
          rw [Fin.ext hval]
        let T : Finset (Fin m) := I.image proj
        have hT_card : T.card = I.card := Finset.card_image_of_injOn hinj_I
        have hT_ind : ∀ a ∈ T, ∀ b ∈ T, (a.val + 1) % m ≠ b.val := fun a ha b hb hstep => by
          rcases Finset.mem_image.mp ha with ⟨xa, hxa, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨xb, hxb, rfl⟩
          obtain ⟨ta, rfl⟩ := hall_same xa hxa
          obtain ⟨tb, rfl⟩ := hall_same xb hxb
          have he := hI (vIdx i₀ ta) hxa (vIdx i₀ tb) hxb
          rw [hEdge_same] at he
          simp only [proj, hvIdx_mod] at hstep
          simp [hstep] at he
        exact ⟨hT_card ▸ oddCycle_indSet_card_le T hT_ind, hz0_not⟩
      · right
        push Not at htail
        let I₀ := I.erase z0
        have hall_head : ∀ y ∈ I₀, ∃ i : Fin G.n, y = vIdx i ⟨0, hm_pos⟩ := fun y hy => by
          have hyI : y ∈ I := Finset.mem_of_mem_erase hy
          have hyne : y ≠ z0 := (Finset.mem_erase.mp hy).1
          obtain ⟨iy, ty, rfl⟩ := hv_decomp y hyne
          have ht0 : ty.val = 0 := by simpa [hvIdx_mod] using htail (vIdx iy ty) hyI hyne
          exact ⟨iy, by rw [show ty = ⟨0, hm_pos⟩ from Fin.ext ht0]⟩
        let blk : Fin H.n → Fin G.n := fun y =>
          ⟨(y.val - 1) / m, by
            by_cases hy : y.val = 0
            · simp [hy]; omega
            · have hyN : y.val < N := hH_n ▸ y.isLt
              have hcomm : G.n * m = m * G.n := Nat.mul_comm G.n m
              exact Nat.div_lt_of_lt_mul (by omega)⟩
        have hinj_I₀ : Set.InjOn blk (I₀ : Set (Fin H.n)) := fun a ha b hb hab => by
          obtain ⟨ia, rfl⟩ := hall_head a ha
          obtain ⟨ib, rfl⟩ := hall_head b hb
          have hval : ((vIdx ia ⟨0, hm_pos⟩).val - 1) / m = ((vIdx ib ⟨0, hm_pos⟩).val - 1) / m :=
            congrArg Fin.val hab
          rw [hvIdx_div, hvIdx_div] at hval
          rw [Fin.ext hval]
        let S : Finset (Fin G.n) := I₀.image blk
        have hS_card : S.card = I₀.card := Finset.card_image_of_injOn hinj_I₀
        have hS_ind : G.isIndSet S := fun u hu v hv => by
          rcases Finset.mem_image.mp hu with ⟨xa, hxa, rfl⟩
          rcases Finset.mem_image.mp hv with ⟨xb, hxb, rfl⟩
          obtain ⟨ia, rfl⟩ := hall_head xa hxa
          obtain ⟨ib, rfl⟩ := hall_head xb hxb
          have hba : blk (vIdx ia ⟨0, hm_pos⟩) = ia := Fin.ext (hvIdx_div ia ⟨0, hm_pos⟩)
          have hbb : blk (vIdx ib ⟨0, hm_pos⟩) = ib := Fin.ext (hvIdx_div ib ⟨0, hm_pos⟩)
          rw [hba, hbb]
          by_cases hab : ia = ib
          · subst hab; exact G.hasEdge_self _
          · have he := hI _ (Finset.mem_of_mem_erase hxa) _ (Finset.mem_of_mem_erase hxb)
            rw [hEdge_diff ia ib ⟨0, hm_pos⟩ ⟨0, hm_pos⟩ hab] at he
            simpa using he
        refine ⟨S, hS_ind, ?_⟩
        by_cases hz : z0 ∈ I
        · left; refine ⟨hz, ?_⟩
          have hc : I₀.card + 1 = I.card := Finset.card_erase_add_one hz
          omega
        · right; refine ⟨hz, ?_⟩
          rw [hS_card, show I₀ = I from Finset.erase_eq_of_notMem hz]
    -- Now prove the `IsFacet ↔ G.exactIndSet k` equivalence.
    rw [isFacet_rank_iff (by omega : 1 ≤ H.n) (k + 1)]
    constructor
    · rintro ⟨_, ⟨_, hH_no⟩, W, hW, haff⟩
      have hG_no : ¬G.hasIndSet (k + 1) := by
        rintro ⟨S, hSis, hScard⟩
        let f : Fin G.n → Fin H.n := fun i => vIdx i ⟨0, hm_pos⟩
        have hfinj : Function.Injective f := fun a b h => (hvIdx_inj a _ b _ h).1
        have hz0_not : z0 ∉ S.image f := by
          intro hm; rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
          have hval : (vIdx i ⟨0, hm_pos⟩).val = z0.val := congrArg Fin.val hi
          have hpos := hvIdx_pos i ⟨0, hm_pos⟩
          have hzval : z0.val = 0 := rfl
          omega
        let I : Finset (Fin H.n) := insert z0 (S.image f)
        have hI_card : I.card = k + 2 := by
          rw [Finset.card_insert_of_notMem hz0_not, Finset.card_image_of_injective _ hfinj, hScard]
        have hI_ind : H.isIndSet I := fun a ha b hb => by
          rcases Finset.mem_insert.mp ha with rfl | ha' <;>
            rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact H.hasEdge_self _
          · rcases Finset.mem_image.mp hb' with ⟨j, _, rfl⟩; simp [f, hEdge_z0]
          · rcases Finset.mem_image.mp ha' with ⟨i, _, rfl⟩
            rw [H.hasEdge_symm]; simp [f, hEdge_z0]
          · rcases Finset.mem_image.mp ha' with ⟨i, hi, rfl⟩
            rcases Finset.mem_image.mp hb' with ⟨j, hj, rfl⟩
            by_cases hij : i = j
            · subst hij; exact H.hasEdge_self _
            · dsimp [f]; rw [hEdge_diff i j _ _ hij]; simp [hSis i hi j hj]
        exact hH_no ⟨I, hI_ind, hI_card⟩
      have hG_has : G.hasIndSet k := by
        by_contra hno_k
        have hcol0 : ∀ x ∈ face (indSetVerts H) (fun _ => 1) ((k + 1 : ℕ) : ℚ), x z0 = 0 := by
          rintro x ⟨⟨I, hIis, rfl⟩, hdot⟩
          rw [dot_ones_indVec] at hdot
          have hIc : I.card = k + 1 := by exact_mod_cast hdot
          have hz_not : z0 ∉ I := by
            rcases hIS_struct I hIis with ⟨_, hz⟩ | ⟨S, hSis, ⟨_, hc⟩ | ⟨hz, _⟩⟩
            · exact hz
            · exact False.elim (hno_k ⟨S, hSis, by omega⟩)
            · exact hz
          simp [indVec, hz_not]
        have hfac : IsFacet (indSetVerts H) (fun _ => 1) ((k + 1 : ℕ) : ℚ) :=
          (isFacet_rank_iff (by omega : 1 ≤ H.n) (k + 1)).mpr
            ⟨by omega, ⟨⟨W z0, (hW z0).1, (hW z0).2⟩, hH_no⟩, W, hW, haff⟩
        exact not_isFacet_of_coord_zero (by exact_mod_cast (by omega : k + 1 ≠ 0)) z0 hcol0 hfac
      exact ⟨hG_has, hG_no⟩
    · rintro ⟨⟨S₀, hS₀is, hS₀card⟩, hG_no⟩
      have hH_no : ¬H.hasIndSet (k + 2) := by
        rintro ⟨I, hIis, hIc⟩
        rcases hIS_struct I hIis with ⟨hle, _⟩ | ⟨S, hSis, ⟨_, hc⟩ | ⟨_, hc⟩⟩
        · omega
        · exact hG_no ⟨S, hSis, by omega⟩
        · obtain ⟨S', hsub, hSc⟩ := Finset.exists_subset_card_eq (by omega : k + 1 ≤ S.card)
          exact hG_no ⟨S', fun u hu v hv => hSis u (hsub hu) v (hsub hv), hSc⟩
      -- Construct `N` linearly independent `(k + 1)`-independent-sets `W : Fin H.n → Finset (Fin H.n)`.
      let shift : Fin m → ℕ → Fin m := fun t s => ⟨(t.val + s) % m, Nat.mod_lt _ hm_pos⟩
      let cycleIS : Fin G.n → Fin m → Finset (Fin H.n) := fun i j =>
        (Finset.univ : Finset (Fin (k + 1))).image (fun r => vIdx i (shift j (2 * r.val)))
      have hcycleIS_card : ∀ i j, (cycleIS i j).card = k + 1 := fun i j => by
        have hinj : Function.Injective (fun r : Fin (k + 1) => vIdx i (shift j (2 * r.val))) := by
          intro r₁ r₂ hr
          have h2 := congrArg Fin.val (hvIdx_inj i _ i _ hr).2
          dsimp [shift] at h2
          have h2eq := add_mod_eq_imp_eq (by omega : 2 * r₁.val < m) (by omega : 2 * r₂.val < m) h2
          exact Fin.ext (by omega)
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hcycleIS_ind : ∀ i j, H.isIndSet (cycleIS i j) := fun i j a ha b hb => by
        rcases Finset.mem_image.mp ha with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨r₂, _, rfl⟩
        rw [hEdge_same]; simp only [decide_eq_false_iff_not, not_or]
        have hstep : ∀ u v : Fin (k + 1),
            ((shift j (2 * u.val)).val + 1) % m ≠ (shift j (2 * v.val)).val := fun u v heq => by
          dsimp [shift] at heq
          have h1 : (j.val + (2 * u.val + 1)) % m = (j.val + 2 * v.val) % m := by
            have hl : ((j.val + 2 * u.val) % m + 1) % m = (j.val + (2 * u.val + 1)) % m := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
            rw [← hl]; exact heq
          have h2 := add_mod_eq_imp_eq (by omega : 2 * u.val + 1 < m) (by omega : 2 * v.val < m) h1
          omega
        exact ⟨hstep r₁ r₂, hstep r₂ r₁⟩
      let W0 : Finset (Fin H.n) := insert z0 (S₀.image (fun i => vIdx i ⟨0, hm_pos⟩))
      have hW0_card : W0.card = k + 1 := by
        have hfinj : Function.Injective (fun i : Fin G.n => vIdx i ⟨0, hm_pos⟩) :=
          fun a b h => (hvIdx_inj a _ b _ h).1
        have hz0_not : z0 ∉ S₀.image (fun i => vIdx i ⟨0, hm_pos⟩) := by
          intro hm; rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
          have hval : (vIdx i ⟨0, hm_pos⟩).val = z0.val := congrArg Fin.val hi
          have hpos := hvIdx_pos i ⟨0, hm_pos⟩
          have hzval : z0.val = 0 := rfl
          omega
        rw [Finset.card_insert_of_notMem hz0_not, Finset.card_image_of_injective _ hfinj, hS₀card]
      have hW0_ind : H.isIndSet W0 := fun a ha b hb => by
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
          rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact H.hasEdge_self _
        · rcases Finset.mem_image.mp hb' with ⟨j, _, rfl⟩; simp [hEdge_z0]
        · rcases Finset.mem_image.mp ha' with ⟨i, _, rfl⟩
          rw [H.hasEdge_symm]; simp [hEdge_z0]
        · rcases Finset.mem_image.mp ha' with ⟨i, hi, rfl⟩
          rcases Finset.mem_image.mp hb' with ⟨j, hj, rfl⟩
          by_cases hij : i = j
          · subst hij; exact H.hasEdge_self _
          · rw [hEdge_diff i j _ _ hij]; simp [hS₀is i hi j hj]
      let W : Fin H.n → Finset (Fin H.n) := fun x =>
        if hx0 : x.val = 0 then W0
        else cycleIS ⟨(x.val - 1) / m, Nat.div_lt_of_lt_mul (by
          have hxN : x.val < N := hH_n ▸ x.isLt
          have hcomm : G.n * m = m * G.n := Nat.mul_comm G.n m
          omega)⟩
          ⟨(x.val - 1) % m, Nat.mod_lt _ hm_pos⟩
      have hW_z0 : W z0 = W0 := by simp [W, z0]
      have hW_vIdx : ∀ i j, W (vIdx i j) = cycleIS i j := fun i j => by
        have hp : (vIdx i j).val ≠ 0 := by have := hvIdx_pos i j; omega
        simp only [W, hp, ↓reduceDIte]
        congr 1 <;> exact Fin.ext (by simp [hvIdx_div, hvIdx_mod])
      have hW_ok : ∀ x : Fin H.n, H.isIndSet (W x) ∧ (W x).card = k + 1 := fun x => by
        by_cases hx : x = z0
        · subst hx; rw [hW_z0]; exact ⟨hW0_ind, hW0_card⟩
        · obtain ⟨i, j, rfl⟩ := hv_decomp x hx
          rw [hW_vIdx]; exact ⟨hcycleIS_ind i j, hcycleIS_card i j⟩
      refine ⟨by omega, ⟨⟨W z0, (hW_ok z0).1, (hW_ok z0).2⟩, hH_no⟩, W, hW_ok, ?_⟩
      rw [affineIndependent_iff_linearIndependent_of_hyperplane
        (a := fun _ => 1) (b := ((k + 1 : ℕ) : ℚ)) (by exact_mod_cast (by omega : k + 1 ≠ 0))
        (fun x => by rw [dot_ones_indVec, (hW_ok x).2])]
      rw [Fintype.linearIndependent_iff]
      intro c hlin
      -- Step 1: Coordinate `z0` forces `c z0 = 0`.
      have hc0 : c z0 = 0 := by
        have hcoord := congrFun hlin z0
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
        have hterm : ∀ x : Fin H.n, c x * indVec (W x) z0 = if x = z0 then c z0 else 0 := fun x => by
          by_cases hx : x = z0
          · subst hx
            have hz : z0 ∈ W z0 := by rw [hW_z0]; simp [W0]
            simp [indVec, hz]
          · obtain ⟨i, j, rfl⟩ := hv_decomp x hx
            have hnz : z0 ∉ W (vIdx i j) := by
              rw [hW_vIdx]; intro hm
              rcases Finset.mem_image.mp hm with ⟨r, _, hr⟩
              have hval : (vIdx i (shift j (2 * r.val))).val = z0.val := congrArg Fin.val hr
              have hpos := hvIdx_pos i (shift j (2 * r.val))
              have hzval : z0.val = 0 := rfl
              omega
            simp [indVec, hnz, hx]
        simp_rw [hterm] at hcoord
        simpa using hcoord
      -- Step 2: Each block `i` has cyclic-shift equation `∑_{j ∈ R t} d j = 0`, forcing `d = 0`.
      have hblock : ∀ (i : Fin G.n) (j : Fin m), c (vIdx i j) = 0 := fun i => by
        let d : Fin m → ℚ := fun j => c (vIdx i j)
        let R : Fin m → Finset (Fin m) := fun t =>
          (Finset.univ : Finset (Fin (k + 1))).image
            (fun r => ⟨(t.val + (m - 2 * r.val)) % m, Nat.mod_lt _ hm_pos⟩)
        have hmem_R : ∀ (t j : Fin m), vIdx i t ∈ cycleIS i j ↔ j ∈ R t := fun t j => by
          simp only [cycleIS, R, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨r, hr⟩
            have hv := congrArg Fin.val (hvIdx_inj i _ i _ hr).2
            dsimp [shift] at hv
            refine ⟨r, Fin.ext ?_⟩
            change (t.val + (m - 2 * r.val)) % m = j.val
            have h1 : (t.val + (m - 2 * r.val)) % m = (j.val + m) % m := by
              calc (t.val + (m - 2 * r.val)) % m
                  = ((j.val + 2 * r.val) % m + (m - 2 * r.val)) % m := by rw [← hv]
                _ = (j.val + 2 * r.val + (m - 2 * r.val)) % m := by
                    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                _ = (j.val + m) % m := by congr 1; omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          · rintro ⟨r, hr⟩
            have hv : (t.val + (m - 2 * r.val)) % m = j.val := congrArg Fin.val hr
            refine ⟨r, ?_⟩
            congr 1; apply Fin.ext; dsimp [shift]
            calc (j.val + 2 * r.val) % m
                = ((t.val + (m - 2 * r.val)) % m + 2 * r.val) % m := by rw [← hv]
              _ = (t.val + (m - 2 * r.val) + 2 * r.val) % m := by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              _ = (t.val + m) % m := by congr 1; omega
              _ = t.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
        have hEq : ∀ t : Fin m, ∑ j ∈ R t, d j = 0 := fun t => by
          have hcoord := congrFun hlin (vIdx i t)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
          let emb : Fin m ↪ Fin H.n :=
            ⟨fun j => vIdx i j, fun a b h => (hvIdx_inj i a i b h).2⟩
          have hsum_sub : ∑ x : Fin H.n, c x * indVec (W x) (vIdx i t) =
              ∑ j : Fin m, c (vIdx i j) * indVec (cycleIS i j) (vIdx i t) := by
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
            · rw [Finset.sum_map]
              refine Finset.sum_congr rfl (fun j _ => by
                have hemb : emb j = vIdx i j := rfl
                rw [hemb, hW_vIdx])
            · intro x _ hnx
              by_cases hx0 : x = z0
              · subst hx0; rw [hc0, zero_mul]
              · obtain ⟨ix, jx, rfl⟩ := hv_decomp x hx0
                have hix : ix ≠ i := fun heq => by
                  subst heq
                  exact hnx (Finset.mem_map.mpr ⟨jx, Finset.mem_univ _, rfl⟩)
                have hnot : vIdx i t ∉ W (vIdx ix jx) := by
                  rw [hW_vIdx]; intro hm
                  rcases Finset.mem_image.mp hm with ⟨r, _, hr⟩
                  exact hix (hvIdx_inj ix _ i _ hr).1
                simp [indVec, hnot]
          rw [hsum_sub] at hcoord
          have hfilter : ∑ j : Fin m, c (vIdx i j) * indVec (cycleIS i j) (vIdx i t) =
              ∑ j ∈ R t, d j := by
            rw [← Finset.sum_subset (Finset.subset_univ (R t))]
            · refine Finset.sum_congr rfl (fun j hj => by
                simp [d, indVec, (hmem_R t j).mpr hj])
            · intro j _ hnj
              have hnot : vIdx i t ∉ cycleIS i j := fun hm => hnj ((hmem_R t j).mp hm)
              simp [indVec, hnot]
          rw [← hfilter]; exact hcoord
        -- Difference `Eq(shift t 2) - Eq(t)` gives `d (shift t 2) = d (shift t 3)`.
        have hstep23 : ∀ t : Fin m, d (shift t 2) = d (shift t 3) := fun t => by
          let A : Finset (Fin m) :=
            (Finset.univ : Finset (Fin k)).image
              (fun r => ⟨(t.val + (m - 2 * r.val)) % m, Nat.mod_lt _ hm_pos⟩)
          have hR_t : R t = insert (shift t 3) A := by
            ext u
            simp only [R, A, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨r, rfl⟩
              by_cases hr : r.val = k
              · left; apply Fin.ext; dsimp [shift]
                have : m - 2 * r.val = 3 := by omega
                rw [this]
              · right; exact ⟨⟨r.val, by omega⟩, rfl⟩
            · rintro (rfl | ⟨r, rfl⟩)
              · refine ⟨⟨k, by omega⟩, Fin.ext ?_⟩
                dsimp [shift]; have : m - 2 * k = 3 := by omega
                rw [this]
              · exact ⟨⟨r.val, by omega⟩, rfl⟩
          have hnot3 : shift t 3 ∉ A := by
            intro hm
            rcases Finset.mem_image.mp hm with ⟨r, _, hr⟩
            have hv : (t.val + (m - 2 * r.val)) % m = (t.val + 3) % m := congrArg Fin.val hr
            by_cases hr0 : r.val = 0
            · rw [hr0, Nat.mul_zero, Nat.sub_zero, Nat.add_mod_right,
                Nat.mod_eq_of_lt t.isLt] at hv
              have h1 : (t.val + 0) % m = (t.val + 3) % m := by
                rw [Nat.add_zero, Nat.mod_eq_of_lt t.isLt]; exact hv
              have := add_mod_eq_imp_eq hm_pos (by omega : 3 < m) h1; omega
            · have := add_mod_eq_imp_eq (by omega : m - 2 * r.val < m) (by omega : 3 < m) hv
              omega
          have hR_t2 : R (shift t 2) = insert (shift t 2) A := by
            ext u
            simp only [R, A, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨r, rfl⟩
              by_cases hr : r.val = 0
              · left; apply Fin.ext; dsimp [shift]
                rw [hr, Nat.mul_zero, Nat.sub_zero, Nat.add_mod_right, Nat.mod_mod]
              · right
                refine ⟨⟨r.val - 1, by omega⟩, Fin.ext ?_⟩
                dsimp [shift]
                have hl : ((t.val + 2) % m + (m - 2 * r.val)) % m =
                    (t.val + (m - 2 * (r.val - 1))) % m := by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                  congr 1; omega
                exact hl.symm
            · rintro (rfl | ⟨r, rfl⟩)
              · refine ⟨⟨0, by omega⟩, Fin.ext ?_⟩
                dsimp [shift]
                rw [Nat.add_mod_right, Nat.mod_mod]
              · refine ⟨⟨r.val + 1, by omega⟩, Fin.ext ?_⟩
                dsimp [shift]
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                congr 1; omega
          have hnot2 : shift t 2 ∉ A := by
            intro hm
            rcases Finset.mem_image.mp hm with ⟨r, _, hr⟩
            have hv : (t.val + (m - 2 * r.val)) % m = (t.val + 2) % m := congrArg Fin.val hr
            by_cases hr0 : r.val = 0
            · rw [hr0, Nat.mul_zero, Nat.sub_zero, Nat.add_mod_right,
                Nat.mod_eq_of_lt t.isLt] at hv
              have h1 : (t.val + 0) % m = (t.val + 2) % m := by
                rw [Nat.add_zero, Nat.mod_eq_of_lt t.isLt]; exact hv
              have := add_mod_eq_imp_eq hm_pos (by omega : 2 < m) h1; omega
            · have := add_mod_eq_imp_eq (by omega : m - 2 * r.val < m) (by omega : 2 < m) hv
              omega
          have h1 := hEq t
          have h2 := hEq (shift t 2)
          rw [hR_t, Finset.sum_insert hnot3] at h1
          rw [hR_t2, Finset.sum_insert hnot2] at h2
          linarith
        have hstep1 : ∀ u : Fin m, d u = d (shift u 1) := fun u => by
          let t : Fin m := shift u (m - 2)
          have h2 : shift t 2 = u := by
            apply Fin.ext; dsimp [t, shift]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : u.val + (m - 2) + 2 = u.val + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
          have h3 : shift t 3 = shift u 1 := by
            apply Fin.ext; dsimp [t, shift]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : u.val + (m - 2) + 3 = (u.val + 1) + m := by omega
            rw [this, Nat.add_mod_right]
          have := hstep23 t
          rwa [h2, h3] at this
        have hconst : ∀ u : Fin m, d u = d ⟨0, hm_pos⟩ := fun u => by
          have haux : ∀ n (hn : n < m), d ⟨n, hn⟩ = d ⟨0, hm_pos⟩ := fun n => by
            induction n with
            | zero => intro _; rfl
            | succ r ih =>
                intro hr
                have hprev := hstep1 ⟨r, by omega⟩
                have hs : shift ⟨r, by omega⟩ 1 = ⟨r + 1, hr⟩ := by
                  apply Fin.ext; dsimp [shift]; exact Nat.mod_eq_of_lt hr
                rw [hs] at hprev
                exact hprev.symm.trans (ih (by omega))
          exact haux u.val u.isLt
        have hR0_card : (R ⟨0, hm_pos⟩).card = k + 1 := by
          have hbij : ∀ j : Fin m, j ∈ R ⟨0, hm_pos⟩ ↔ vIdx i ⟨0, hm_pos⟩ ∈ cycleIS i j :=
            fun j => (hmem_R ⟨0, hm_pos⟩ j).symm
          have hinj : Function.Injective
              (fun r : Fin (k + 1) =>
                (⟨(0 + (m - 2 * r.val)) % m, Nat.mod_lt _ hm_pos⟩ : Fin m)) := by
            intro r₁ r₂ hr
            have hv : (m - 2 * r₁.val) % m = (m - 2 * r₂.val) % m := by
              simpa using congrArg Fin.val hr
            by_cases h1 : r₁.val = 0 <;> by_cases h2 : r₂.val = 0
            · exact Fin.ext (by omega)
            · rw [h1, Nat.mul_zero, Nat.sub_zero, Nat.mod_self,
                Nat.mod_eq_of_lt (by omega : m - 2 * r₂.val < m)] at hv; omega
            · rw [h2, Nat.mul_zero, Nat.sub_zero, Nat.mod_self,
                Nat.mod_eq_of_lt (by omega : m - 2 * r₁.val < m)] at hv; omega
            · rw [Nat.mod_eq_of_lt (by omega : m - 2 * r₁.val < m),
                Nat.mod_eq_of_lt (by omega : m - 2 * r₂.val < m)] at hv
              exact Fin.ext (by omega)
          simpa [R] using Finset.card_image_of_injective Finset.univ hinj
        have hsum0 := hEq ⟨0, hm_pos⟩
        have hconst_sum : ∑ j ∈ R ⟨0, hm_pos⟩, d j = ((k + 1 : ℕ) : ℚ) * d ⟨0, hm_pos⟩ := by
          calc ∑ j ∈ R ⟨0, hm_pos⟩, d j
              = ∑ _j ∈ R ⟨0, hm_pos⟩, d ⟨0, hm_pos⟩ :=
                Finset.sum_congr rfl (fun j _ => hconst j)
            _ = (R ⟨0, hm_pos⟩).card • d ⟨0, hm_pos⟩ := Finset.sum_const _
            _ = ((k + 1 : ℕ) : ℚ) * d ⟨0, hm_pos⟩ := by rw [hR0_card, nsmul_eq_mul]
        rw [hconst_sum] at hsum0
        have hd0 : d ⟨0, hm_pos⟩ = 0 :=
          (mul_eq_zero.mp hsum0).resolve_left (by exact_mod_cast (by omega : k + 1 ≠ 0))
        intro j; exact (hconst j).trans hd0
      intro x
      by_cases hx : x = z0
      · subst hx; exact hc0
      · obtain ⟨i, j, rfl⟩ := hv_decomp x hx
        exact hblock i j
  · -- Edge cases outside `1 ≤ k ∧ k ≤ G.n`.
    by_cases h00 : G.n = 0 ∧ k = 0
    · rcases h00 with ⟨hGn0, hk0⟩
      have hpy : py84FacetPadGraph G k = (FinGraph.completeGraph 1, 1) := by
        unfold py84FacetPadGraph; simp [hGn0, hk0]
      rw [hpy]; dsimp only
      refine ⟨by simp [FinGraph.completeGraph], ?_⟩
      have hex0 : G.exactIndSet k := by
        subst hk0
        refine ⟨⟨∅, by simp [FinGraph.isIndSet], rfl⟩, fun ⟨S, _, hc⟩ => ?_⟩
        have hle : S.card ≤ G.n := by simpa [Fintype.card_fin] using S.card_le_univ
        omega
      have hfac1 : IsFacet (indSetVerts (FinGraph.completeGraph 1)) (fun _ => 1) (1 : ℚ) := by
        have h1n : (FinGraph.completeGraph 1).n = 1 := rfl
        have hcl : (FinGraph.completeGraph 1).isClique Finset.univ := fun u _ v _ huv => by
          have hu0 : u.val = 0 := by have := u.isLt; omega
          have hv0 : v.val = 0 := by have := v.isLt; omega
          exact False.elim (huv (Fin.ext (hu0.trans hv0.symm)))
        have hmax : (FinGraph.completeGraph 1).isMaximalClique Finset.univ :=
          ⟨hcl, fun u hu => False.elim (hu (Finset.mem_univ u))⟩
        have hvec : indVec (Finset.univ : Finset (Fin (FinGraph.completeGraph 1).n)) = fun _ => 1 := by
          ext i; simp [indVec]
        rw [← hvec]
        exact (isFacet_cliqueIneq_iff_isMaximalClique hcl).mpr hmax
      exact ⟨fun _ => hex0, fun _ => hfac1⟩
    · have hpy : py84FacetPadGraph G k = (FinGraph.completeGraph 2, 2) := by
        unfold py84FacetPadGraph; simp [hrange, h00]
      rw [hpy]; dsimp only
      refine ⟨by simp [FinGraph.completeGraph], ?_⟩
      have hnot_ex : ¬G.exactIndSet k := by
        rintro ⟨⟨S, _, hSc⟩, hno⟩
        have hle : k ≤ G.n := by
          have := S.card_le_univ; rw [Fintype.card_fin, hSc] at this; exact this
        have hk0 : k = 0 := by omega
        have hGn_pos : 0 < G.n := by omega
        apply hno
        refine ⟨{⟨0, hGn_pos⟩}, ?_, by simp [hk0]⟩
        intro u hu v hv
        simp only [Finset.mem_singleton] at hu hv; subst hu; subst hv; exact G.hasEdge_self _
      have hnot_fac : ¬IsFacet (indSetVerts (FinGraph.completeGraph 2)) (fun _ => 1) (2 : ℚ) := by
        rintro ⟨_, _, v, hv, _⟩
        obtain ⟨⟨S, hSis, hvEq⟩, hdot⟩ := hv ⟨0, by decide⟩
        rw [hvEq, dot_ones_indVec] at hdot
        have hSc : S.card = 2 := by exact_mod_cast hdot
        have h0 : (⟨0, by decide⟩ : Fin (FinGraph.completeGraph 2).n) ∈ S := by
          have hsub : S = Finset.univ := Finset.eq_univ_of_card S (by simp [hSc]; rfl)
          rw [hsub]; exact Finset.mem_univ _
        have h1 : (⟨1, by decide⟩ : Fin (FinGraph.completeGraph 2).n) ∈ S := by
          have hsub : S = Finset.univ := Finset.eq_univ_of_card S (by simp [hSc]; rfl)
          rw [hsub]; exact Finset.mem_univ _
        have he := hSis ⟨0, by decide⟩ h0 ⟨1, by decide⟩ h1
        have htrue : (FinGraph.completeGraph 2).hasEdge 0 1 = true := by decide
        rw [htrue] at he; exact Bool.noConfusion he
      exact ⟨fun h => False.elim (hnot_fac h), fun h => False.elim (hnot_ex h)⟩

/-- Concrete polynomial-time many-one reduction `EXACT_INDSET ≤_m^p INDSET_RANK_FACET`. -/
theorem exactIndSet_red_indSetRankFacet :
    PolyManyOneRed exactIndSetLang indSetRankFacetLang := by
  classical
  refine ⟨exactIndSetToRankFacetFn,
    polyTimeFn_of_wordProg (.prim .redExactIndSetToRankFacet) (fun _ => rfl), fun x => ?_⟩
  unfold exactIndSetLang exactIndSetToRankFacetFn indSetRankFacetLang
  cases hu : unpairWord x with
  | none => simp [unpairWord, decodePrefixed]
  | some p =>
      rcases p with ⟨wG, wK⟩; dsimp only
      cases hG : decodeGraph wG with
      | none => simp [unpairWord, decodePrefixed]
      | some G =>
          cases hK : decodeNatUnary wK with
          | none => simp [unpairWord, decodePrefixed]
          | some q =>
              rcases q with ⟨k, qrest⟩
              cases qrest with
              | cons _ _ => simp [unpairWord, decodePrefixed]
              | nil =>
                  dsimp only
                  simp only [unpairWord_pairWord, decodeGraph_encodeGraph]
                  have hdu : decodeNatUnary (encodeNatUnary (py84FacetPadGraph G k).2) =
                      some ((py84FacetPadGraph G k).2, []) := by
                    simpa using decodeNatUnary_encodeNatUnary (py84FacetPadGraph G k).2 []
                  rw [hdu]; dsimp only; apply Bool.eq_iff_iff.mpr
                  rw [FinGraph.exactIndSetBool_eq_true_iff, decide_eq_true_eq]
                  obtain ⟨hHn, hiff⟩ := py84FacetPadGraph_isFacet_iff G k
                  have hverts : indSetVerts (FinGraph.ofEdge (py84FacetPadGraph G k).1.n
                      (py84FacetPadGraph G k).1.hasEdge) =
                      indSetVerts (py84FacetPadGraph G k).1 := by
                    ext v
                    simp only [indSetVerts, FinGraph.isIndSet, FinGraph.ofEdge_n,
                      FinGraph.hasEdge_normalize]; rfl
                  have hfac_eq : IsFacet (indSetVerts (FinGraph.ofEdge (py84FacetPadGraph G k).1.n
                      (py84FacetPadGraph G k).1.hasEdge)) (fun _ => 1)
                      ((py84FacetPadGraph G k).2 : ℚ) ↔
                      IsFacet (indSetVerts (py84FacetPadGraph G k).1) (fun _ => 1)
                      ((py84FacetPadGraph G k).2 : ℚ) := by
                    rw [hverts]
                    exact Iff.rfl
                  have hn_eq : (FinGraph.ofEdge (py84FacetPadGraph G k).1.n
                      (py84FacetPadGraph G k).1.hasEdge).n = (py84FacetPadGraph G k).1.n := rfl
                  rw [hfac_eq, hn_eq]
                  exact ⟨fun hex => ⟨hHn, hiff.mpr hex⟩, fun ⟨_, hfac⟩ => hiff.mp hfac⟩

/-- Concrete polynomial-time many-one reduction `SAT_UNSAT ≤_m^p INDSET_RANK_FACET`. -/
theorem satUnsat_red_indSetRankFacet :
    PolyManyOneRed satUnsatLang indSetRankFacetLang :=
  polyManyOneRed_trans
    (polyManyOneRed_trans satUnsat_red_exactClique exactClique_red_exactIndSet)
    exactIndSet_red_indSetRankFacet

/-- **Flagship PY84 `D^P`-Completeness of Facets Theorem:**
Under `NP`-hardness of `SAT`, recognizing whether the rank inequality `∑ x_i ≤ k` defines a facet
of the independent-set polytope (`INDSET_RANK_FACET`) is `D^P`-complete. -/
theorem indSetRankFacetLang_dpComplete_of_sat_npHard (hSatHard : IsNPHard satLang) :
    IsDPComplete indSetRankFacetLang :=
  ⟨indSetRankFacetLang_inDP,
    isDPHard_of_polyManyOneRed (exactIndSetLang_dpComplete_of_sat_npHard hSatHard).2
      exactIndSet_red_indSetRankFacet⟩

end PNP.PY84DPFacets
