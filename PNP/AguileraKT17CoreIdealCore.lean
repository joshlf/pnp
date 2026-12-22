/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AguileraKT17RowCircularAdjacencyCore

/-!
# Minimally Nonideal Clutters, Half-Space Cuts, Odd-Cycle Polyhedra, and Core Criteria

This module formalizes Section 6 of Nestor E. Aguilera, Ricardo D. Katz, and Paola B. Tolomei,
*"Vertex adjacencies in the Set-Covering polyhedron"* (*Discrete Applied Mathematics* 218:40-56,
2017; `doi:10.1016/j.dam.2016.10.024`, `arXiv:1406.6015v3`), with zero black-box external
citations and zero direct Mathlib imports (transitively importing Sections 2-5 from
`PNP.AguileraKT17RowCircularAdjacencyCore`).

## Main Results

1. **Minimally Nonideal Clutters, Cores, and Half-Space Cut Vertices (`Section 1`):**
   - Defines integral polyhedra `IsIntegralPoly`, ideal binary matrices `IsIdeal`, coordinate
     slices `sliceZero` and `sliceOne`, minimally nonideal matrices `IsMNI`, and matrix cores
     `HasCore` (Definition 6.1).
   - Proves `prop65_halfspace_cut` (Proposition 6.5) inline from `isVertex_iff_feasible_basicSol`
     and 1-dimensional tight-subsystem line intersections: every vertex of `S.poly cap {a . x >= c0}`
     is an old vertex, a convex combination of two adjacent vertices straddling `a . x = c0`, or
     a coordinate-ray intersection `w + beta * e_h`.
2. **Odd-Cycle Polyhedron `Q(C_n^2)`, Inline Lemma 6.9, Lemma 6.7, and Corollary 6.8
   (`Section 2`):**
   - Proves inline half-integrality and unique fractional vertex `fStar n = (1/2) * 1` of
     `Q(C_n^2)` for odd `n >= 3` (`lemma69_cn2`), binary vertex characterization (no two
     consecutive `0`s, no three consecutive `1`s), core blockers `coreBlocker n k`, the exact
     midpoint identity `f* + (1/2) * e_k = (1/2) * (u_k + u_{k-1})`, exact adjacency of `f*`,
     and `Q(C_n^2) cap {1 . x >= (n + 1) / 2} = Q*(C_n^2)`.
   - Proves Lemma 6.7(a)-(b) (`lemma67_a`, `lemma67_cn2_b`) and Corollary 6.8
     (`cor68_cn2_adjacency`, derived directly from `thm514_rowCircular_adjacency_iff` and
     `lemma56_isolated_row_inter`).
3. **Direct MNI Criterion and Lemma 6.6 (`Section 3`):**
   - Proves `mni_of_unique_frac_and_core_feasible` directly via `prop65_halfspace_cut` and the
     midpoint identity (eliminating Lehman and Lutolf-Margot black boxes), yielding `cn2_isMNI`,
     `hasCore_appendRows_cn2`, and `lemma66_cn2`.
4. **Downstream Interface for Infinite Families (`M3b`):**
   - Exports `isVertex_QPoly_iff_tight_ker`, `halfInt_mem_QPoly_of_nat`, and
     `halfInt_row_sum_eq_one` for direct reuse in `PNP.AguileraKT17MinimallyNonidealTheorem`.
-/

set_option autoImplicit false

open scoped Matrix Pointwise BigOperators

namespace PNP.AguileraKT17CoreIdealCore

open PNP.RationalPolyhedronBitSizeCore
open PNP.BB23PolyhedralCircuitsCore
open PNP.AguileraKT17SetCoverPolyhedronCore
open PNP.AguileraKT17JointSatSufficiencyCore
open PNP.AguileraKT17RowCircularAdjacencyCore

private theorem ite_eq_left {P : Prop} [Decidable P] {alpha : Sort*} {a b : alpha} (h : P) :
    (if P then a else b) = a := by simp [h]

private theorem ite_eq_right {P : Prop} [Decidable P] {alpha : Sort*} {a b : alpha} (h : Not P) :
    (if P then a else b) = b := by simp [h]

private theorem dite_eq_left {P : Prop} [Decidable P] {alpha : Sort*}
    {a : P -> alpha} {b : Not P -> alpha} (h : P) :
    (if hp : P then a hp else b hp) = a h := by simp [h]

private theorem dite_eq_right {P : Prop} [Decidable P] {alpha : Sort*}
    {a : P -> alpha} {b : Not P -> alpha} (h : Not P) :
    (if hp : P then a hp else b hp) = b h := by simp [h]

private theorem rat_div_mul_cancel {a b : Rat} (hb : Ne b 0) : a / b * b = a := by
  field_simp [hb]

private theorem dotProduct_sum_smul {iota : Type*} {n : Nat} (s : Finset iota)
    (c : Fin n -> Rat) (w : iota -> Rat) (u : iota -> Fin n -> Rat) :
    dotProduct c (Finset.sum s (fun i => HSMul.hSMul (w i) (u i))) =
      Finset.sum s (fun i => w i * dotProduct c (u i)) := by
  unfold dotProduct
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem isVertex_exists_supporting {n : Nat} {P : Set (Fin n -> Rat)} {v : Fin n -> Rat}
    (hv : IsVertex P v) :
    exists (c : Fin n -> Rat) (delta : Rat),
      (forall x, Membership.mem P x -> dotProduct c x <= delta) /\
      dotProduct c v = delta /\
      {x | Membership.mem P x /\ dotProduct c x = delta} = {v} := by
  rcases hv.2.2 with hemp | hface
  . have hmem : Membership.mem ({v} : Set (Fin n -> Rat)) v := rfl
    rw [hemp] at hmem; exact absurd hmem (Set.notMem_empty _)
  . cases hface with | intro c hc => cases hc with | intro delta hd => cases hd with | intro hval hEq =>
    have hcv : dotProduct c v = delta := by
      have hv_in : Membership.mem {x | Membership.mem P x /\ dotProduct c x = delta} v := by
        rw [<- hEq]; rfl
      exact hv_in.2
    exact Exists.intro c (Exists.intro delta (And.intro hval (And.intro hcv hEq.symm)))

private theorem isAdjacent_exists_supporting {n : Nat} {P : Set (Fin n -> Rat)} {u v : Fin n -> Rat}
    (hadj : IsAdjacent P u v) :
    exists (c : Fin n -> Rat) (delta : Rat),
      (forall x, Membership.mem P x -> dotProduct c x <= delta) /\
      {x | Membership.mem P x /\ dotProduct c x = delta} =
        convexHull Rat ({u, v} : Set (Fin n -> Rat)) := by
  rcases hadj.2.2.2.2 with hemp | hface
  . have hmem : Membership.mem (convexHull Rat ({u, v} : Set (Fin n -> Rat))) u :=
      subset_convexHull Rat _ (Or.inl rfl)
    rw [hemp] at hmem; exact absurd hmem (Set.notMem_empty _)
  . cases hface with | intro c hc => cases hc with | intro delta hd => cases hd with | intro hval hEq =>
    exact Exists.intro c (Exists.intro delta (And.intro hval hEq.symm))

private theorem not_isVertex_of_midpoint {n : Nat} {P : Set (Fin n -> Rat)} {v u1 u2 : Fin n -> Rat}
    (hu1 : Membership.mem P u1) (hu2 : Membership.mem P u2) (hne : Ne u1 u2)
    (hmid : v = HSMul.hSMul (1 / 2 : Rat) u1 + HSMul.hSMul (1 / 2 : Rat) u2) :
    Not (IsVertex P v) := by
  intro hv
  cases isVertex_exists_supporting hv with | intro c hc => cases hc with | intro delta hd =>
  cases hd with | intro hval hd' => cases hd' with | intro hcv hEq =>
  have h1 := hval u1 hu1
  have h2 := hval u2 hu2
  rw [hmid, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hcv
  have heq1 : dotProduct c u1 = delta := by linarith
  have heq2 : dotProduct c u2 = delta := by linarith
  have hu1v : u1 = v := by
    have : Membership.mem ({v} : Set (Fin n -> Rat)) u1 := by rw [<- hEq]; exact And.intro hu1 heq1
    exact this
  have hu2v : u2 = v := by
    have : Membership.mem ({v} : Set (Fin n -> Rat)) u2 := by rw [<- hEq]; exact And.intro hu2 heq2
    exact this
  exact hne (hu1v.trans hu2v.symm)

private theorem isBinary_of_isIntegral_of_unitCube {n : Nat} {v : Fin n -> Rat}
    (hint : IsIntegral v) (hcube : Membership.mem (unitCube n) v) : IsBinary v := by
  intro j
  cases hint j with | intro k hk =>
  have h0 : (0 : Rat) <= (k : Rat) := by rw [<- hk]; exact (hcube j).1
  have h1 : (k : Rat) <= (1 : Rat) := by rw [<- hk]; exact (hcube j).2
  have hk0 : (0 : Int) <= k := by exact_mod_cast h0
  have hk1 : k <= (1 : Int) := by exact_mod_cast h1
  have hcases : k = 0 \/ k = 1 := by omega
  rcases hcases with rfl | rfl
  . exact Or.inl (by simpa using hk)
  . exact Or.inr (by simpa using hk)

/-! ## Section 1: Minimally Nonideal Matrices, Cores, and Proposition 6.5 -/

section MNIDefsAndProp65

/-- A polyhedron `P` in `Rat^n` is integral when every vertex of `P` has integer coordinates. -/
def IsIntegralPoly {n : Nat} (P : Set (Fin n -> Rat)) : Prop :=
  forall v : Fin n -> Rat, IsVertex P v -> IsIntegral v

/-- A binary matrix `A` is ideal when its linear relaxation `Q(A)` equals `Q*(A)`. -/
def IsIdeal {m n : Nat} (A : BinMat m n) : Prop :=
  QPoly A = QStarPoly A

/-- Coordinate-zero slice `P cap {x | x k = 0}` of a polyhedron `P`. -/
def sliceZero {n : Nat} (P : Set (Fin n -> Rat)) (k : Fin n) : Set (Fin n -> Rat) :=
  Inter.inter P {x | x k = 0}

/-- Coordinate-one slice `P cap {x | x k = 1}` of a polyhedron `P`. -/
def sliceOne {n : Nat} (P : Set (Fin n -> Rat)) (k : Fin n) : Set (Fin n -> Rat) :=
  Inter.inter P {x | x k = 1}

/-- A binary matrix `A` is minimally nonideal (MNI) if it is not ideal yet every coordinate
slice `Q(A) cap {x_k = 0}` and `Q(A) cap {x_k = 1}` is an integral polyhedron. -/
def IsMNI {m n : Nat} (A : BinMat m n) : Prop :=
  Not (IsIdeal A) /\
  (forall k : Fin n, IsIntegralPoly (sliceZero (QPoly A) k)) /\
  (forall k : Fin n, IsIntegralPoly (sliceOne (QPoly A) k))

/-- Definition 6.1: a binary clutter `A` has an `r`-core (`r >= 2`) if it has no dominating rows
and contains a nonsingular `n x n` row submatrix with `r` ones per row and per column while every
remaining row has strictly more than `r` ones. -/
def HasCore {m n : Nat} (A : BinMat m n) (r : Nat) : Prop :=
  HasNoDomRows A /\ 2 <= r /\
  exists rows : Fin n -> Fin m,
    Function.Injective rows /\
    (forall i : Fin n, (rowSupp A (rows i)).card = r) /\
    (forall j : Fin n, (Finset.univ.filter fun i : Fin n => A (rows i) j = true).card = r) /\
    (forall y : Fin n -> Rat, (forall i : Fin n, dotProduct (binMatToRat A (rows i)) y = 0) -> y = 0) /\
    (forall t : Fin m, (forall i : Fin n, Ne t (rows i)) -> r < (rowSupp A t).card)

/-- Any binary matrix whose relaxation `Q(A)` is nonempty and integral is ideal. -/
theorem isIdeal_of_isIntegralPoly {m n : Nat} {A : BinMat m n}
    (hne : (QPoly A).Nonempty) (hint : IsIntegralPoly (QPoly A)) : IsIdeal A := by
  unfold IsIdeal
  refine Set.Subset.antisymm ?_ (QStarPoly_subset_QPoly A)
  rw [QPoly_eq_conv_vertices_add_nonnegOrthant A hne]
  intro x hx
  cases hx with | intro y hy' => cases hy' with | intro hy hmu' =>
  cases hmu' with | intro mu hmu'' => cases hmu'' with | intro hmu heq =>
  subst heq
  refine Exists.intro y (And.intro ?_ (Exists.intro mu (And.intro hmu rfl)))
  refine convexHull_mono ?_ hy
  intro v hv
  have hbin := isBinary_of_isIntegral_of_unitCube (hint v hv) (isVertex_QPoly_mem_unitCube hv)
  have hmin : IsMinimalTransversal A (supp v) := by
    rw [<- isVertex_QPoly_charVec_iff, charVec_supp_of_isBinary hbin]; exact hv
  exact Exists.intro (supp v) (And.intro hmin (charVec_supp_of_isBinary hbin).symm)

/-- Any binary matrix with a non-integral vertex in `Q(A)` is not ideal. -/
theorem not_isIdeal_of_nonIntegral_vertex {m n : Nat} {A : BinMat m n} {v : Fin n -> Rat}
    (hv : IsVertex (QPoly A) v) (hni : Not (IsIntegral v)) : Not (IsIdeal A) := by
  intro hid
  unfold IsIdeal at hid
  rw [hid] at hv
  cases (isVertex_QStarPoly_iff A v).mp hv with | intro T hT =>
  rw [hT.2] at hni
  exact hni (isIntegral_of_isBinary (isBinary_charVec T))

/-- Append one half-space inequality `a . x >= c0` (written `(-a) . x <= -c0`) to a pure-inequality
linear system `S : LinSys 0 q n`. -/
def cutLinSys {q n : Nat} (S : LinSys 0 q n) (a : Fin n -> Rat) (c0 : Rat) : LinSys 0 (q + 1) n where
  A := 0
  b := 0
  B := Matrix.of fun r => if hr : r.val < q then S.B (Fin.mk r.val hr) else -a
  d := fun r => if hr : r.val < q then S.d (Fin.mk r.val hr) else -c0

/-- Feasible polyhedron of `cutLinSys S a c0` is `S.poly cap {x | c0 <= a . x}`. -/
theorem cutLinSys_poly {q n : Nat} (S : LinSys 0 q n) (a : Fin n -> Rat) (c0 : Rat) :
    (cutLinSys S a c0).poly = Inter.inter S.poly {x | c0 <= dotProduct a x} := by
  ext x
  simp only [cutLinSys, LinSys.poly, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  . intro h
    cases h with | intro _ hB =>
    refine And.intro (And.intro (by ext i; exact Fin.elim0 i) fun i => ?_) ?_
    . have hi := hB (Fin.mk i.val (by omega))
      change dotProduct ((cutLinSys S a c0).B (Fin.mk i.val (by omega))) x <=
        (cutLinSys S a c0).d (Fin.mk i.val (by omega)) at hi
      have h1 : (cutLinSys S a c0).B (Fin.mk i.val (by omega)) = S.B i := by ext j; simp [cutLinSys, i.isLt]
      have h2 : (cutLinSys S a c0).d (Fin.mk i.val (by omega)) = S.d i := by simp [cutLinSys, i.isLt]
      rw [h1, h2] at hi; exact hi
    . have hq := hB (Fin.mk q (by omega))
      change dotProduct ((cutLinSys S a c0).B (Fin.mk q (by omega))) x <=
        (cutLinSys S a c0).d (Fin.mk q (by omega)) at hq
      have h1 : (cutLinSys S a c0).B (Fin.mk q (by omega)) = -a := by ext j; simp [cutLinSys]
      have h2 : (cutLinSys S a c0).d (Fin.mk q (by omega)) = -c0 := by simp [cutLinSys]
      rw [h1, h2, neg_dotProduct] at hq; linarith
  . intro h
    cases h with | intro hS hax => cases hS with | intro _ hB =>
    refine And.intro (by ext i; exact Fin.elim0 i) fun r => ?_
    change dotProduct ((cutLinSys S a c0).B r) x <= (cutLinSys S a c0).d r
    by_cases hr : r.val < q
    . have h1 : (cutLinSys S a c0).B r = S.B (Fin.mk r.val hr) := by ext j; simp [cutLinSys, hr]
      have h2 : (cutLinSys S a c0).d r = S.d (Fin.mk r.val hr) := by simp [cutLinSys, hr]
      rw [h1, h2]; exact hB (Fin.mk r.val hr)
    . have h1 : (cutLinSys S a c0).B r = -a := by ext j; simp [cutLinSys, hr]
      have h2 : (cutLinSys S a c0).d r = -c0 := by simp [cutLinSys, hr]
      rw [h1, h2, neg_dotProduct]; linarith

/-- Cutting by a nonnegative half-space `a >= 0` preserves recession cone `nonnegOrthant n`. -/
theorem cutLinSys_recCone_eq_nonnegOrthant {q n : Nat} (S : LinSys 0 q n)
    (hrec : S.recCone = nonnegOrthant n) (a : Fin n -> Rat) (ha : forall j : Fin n, 0 <= a j) (c0 : Rat) :
    (cutLinSys S a c0).recCone = nonnegOrthant n := by
  ext y
  simp only [LinSys.recCone, Set.mem_ofPred_eq]
  constructor
  . intro hy
    have hyS : Membership.mem S.recCone y := by
      refine And.intro (by ext i; exact Fin.elim0 i) fun i => ?_
      have hi := hy.2 (Fin.mk i.val (by omega))
      change dotProduct ((cutLinSys S a c0).B (Fin.mk i.val (by omega))) y <= 0 at hi
      have h1 : (cutLinSys S a c0).B (Fin.mk i.val (by omega)) = S.B i := by ext j; simp [cutLinSys, i.isLt]
      rw [h1] at hi; exact hi
    rw [hrec] at hyS; exact hyS
  . intro hy
    have hyS : Membership.mem S.recCone y := by rw [hrec]; exact hy
    refine And.intro (by ext i; exact Fin.elim0 i) fun r => ?_
    change dotProduct ((cutLinSys S a c0).B r) y <= 0
    by_cases hr : r.val < q
    . have h1 : (cutLinSys S a c0).B r = S.B (Fin.mk r.val hr) := by ext j; simp [cutLinSys, hr]
      rw [h1]; exact hyS.2 (Fin.mk r.val hr)
    . have h1 : (cutLinSys S a c0).B r = -a := by ext j; simp [cutLinSys, hr]
      rw [h1, neg_dotProduct]
      have hnn : 0 <= dotProduct a y := Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (hy j)
      linarith

/-- The recession cone of `setCoverLinSys A` is always `nonnegOrthant n`. -/
theorem setCoverLinSys_recCone_eq_nonnegOrthant {m n : Nat} (A : BinMat m n) :
    (setCoverLinSys A).recCone = nonnegOrthant n := by
  ext y
  simp only [LinSys.recCone, Set.mem_ofPred_eq, nonnegOrthant]
  constructor
  . intro hy j
    have hj := hy.2 (Fin.mk (m + j.val) (by omega))
    have hnot : Not (m + j.val < m) := by omega
    change dotProduct ((setCoverLinSys A).B (Fin.mk (m + j.val) (by omega))) y <= 0 at hj
    have hdot : dotProduct ((setCoverLinSys A).B (Fin.mk (m + j.val) (by omega))) y = -y j := by
      unfold dotProduct
      rw [Finset.sum_eq_single j]
      . simp [setCoverLinSys, hnot]
      . intro k _ hkj
        have hkne : Ne k.val j.val := fun heq => hkj (Fin.ext heq)
        simp [setCoverLinSys, hnot, hkne]
      . intro hm; exact absurd (Finset.mem_univ j) hm
    rw [hdot] at hj; linarith
  . intro hy
    refine And.intro (by ext i; exact Fin.elim0 i) fun r => ?_
    change dotProduct ((setCoverLinSys A).B r) y <= 0
    by_cases hr : r.val < m
    . have hrow : (setCoverLinSys A).B r = -(binMatToRat A (Fin.mk r.val hr)) := by
        ext j; simp [setCoverLinSys, hr]
      rw [hrow, neg_dotProduct]
      have hmul : dotProduct (binMatToRat A (Fin.mk r.val hr)) y =
          Finset.sum (rowSupp A (Fin.mk r.val hr)) (fun j => y j) := by
        simpa [Matrix.mulVec] using binMatToRat_mulVec_apply A y (Fin.mk r.val hr)
      have hnn : 0 <= Finset.sum (rowSupp A (Fin.mk r.val hr)) (fun j => y j) :=
        Finset.sum_nonneg fun j _ => hy j
      linarith
    . let j : Fin n := Fin.mk (r.val - m) (by omega)
      have hdot : dotProduct ((setCoverLinSys A).B r) y = -y j := by
        unfold dotProduct
        rw [Finset.sum_eq_single j]
        . simp [setCoverLinSys, hr, j]
        . intro k _ hkj
          have hkne : Ne k.val (r.val - m) := fun heq => hkj (Fin.ext (by simp [j, heq]))
          simp [setCoverLinSys, hr, hkne]
        . intro hm; exact absurd (Finset.mem_univ j) hm
      rw [hdot]; linarith [hy j]

/-- Append one binary row `r` to a binary matrix `A : BinMat m n`. -/
def appendRow {m n : Nat} (A : BinMat m n) (r : Fin n -> Bool) : BinMat (m + 1) n :=
  fun t => if ht : t.val < m then A (Fin.mk t.val ht) else r

/-- Adding a single binary row `r` cuts `QPoly A` by the half-space `charVec R . x >= 1`. -/
theorem QPoly_appendRow {m n : Nat} (A : BinMat m n) (r : Fin n -> Bool) :
    QPoly (appendRow A r) =
      Inter.inter (QPoly A) {x | 1 <= dotProduct (charVec (Finset.univ.filter fun j => r j = true)) x} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_QPoly_iff, dotProduct_charVec_left]
  constructor
  . intro h
    refine And.intro (And.intro h.1 fun t => ?_) ?_
    . have ht := h.2 (Fin.mk t.val (by omega))
      have hr : rowSupp (appendRow A r) (Fin.mk t.val (by omega)) = rowSupp A t := by
        ext j; simp [rowSupp, appendRow, t.isLt]
      rw [hr] at ht; exact ht
    . have hm := h.2 (Fin.mk m (by omega))
      have hr : rowSupp (appendRow A r) (Fin.mk m (by omega)) = Finset.univ.filter fun j => r j = true := by
        ext j; simp [rowSupp, appendRow]
      rw [hr] at hm; exact hm
  . intro h
    refine And.intro h.1.1 fun t => ?_
    by_cases ht : t.val < m
    . have hr : rowSupp (appendRow A r) t = rowSupp A (Fin.mk t.val ht) := by
        ext j; simp [rowSupp, appendRow, ht]
      rw [hr]; exact h.1.2 (Fin.mk t.val ht)
    . have hr : rowSupp (appendRow A r) t = Finset.univ.filter fun j => r j = true := by
        ext j; simp [rowSupp, appendRow, ht]
      rw [hr]; exact h.2

/-- Append `k` binary rows `M : BinMat k n` below `A : BinMat m n`. -/
def appendRows {m k n : Nat} (A : BinMat m n) (M : BinMat k n) : BinMat (m + k) n :=
  fun t => if ht : t.val < m then A (Fin.mk t.val ht) else M (Fin.mk (t.val - m) (by omega))

/-- Appending rows shrinks the linear relaxation: `QPoly (appendRows A M) <= QPoly A`. -/
theorem QPoly_appendRows_subset {m k n : Nat} (A : BinMat m n) (M : BinMat k n) :
    Set.Subset (QPoly (appendRows A M)) (QPoly A) := by
  intro x hx
  rw [mem_QPoly_iff] at hx; rw [mem_QPoly_iff]
  refine And.intro hx.1 fun t => ?_
  have ht := hx.2 (Fin.mk t.val (by omega))
  have hr : rowSupp (appendRows A M) (Fin.mk t.val (by omega)) = rowSupp A t := by
    ext j; simp [rowSupp, appendRows, t.isLt]
  rw [hr] at ht; exact ht

/-- Proposition 6.5 (inline, zero external citations): every vertex `v` of the half-space cut
`S.poly cap {x | c0 <= a . x}` of a nonnegative-recession polyhedron (`S.recCone = nonnegOrthant n`,
`a >= 0`) is either (i) a vertex of `S.poly` satisfying `a . v >= c0`, (ii) a strict convex
combination of two adjacent vertices `w, w'` of `S.poly` straddling `a . x = c0`, or (iii) a
coordinate-ray intersection `w + beta * basisVec h` from a vertex `w` with `a . w < c0`. -/
theorem prop65_halfspace_cut {q n : Nat} (S : LinSys 0 q n)
    (hrec : S.recCone = nonnegOrthant n)
    (a : Fin n -> Rat) (ha : forall j : Fin n, 0 <= a j) (c0 : Rat)
    {v : Fin n -> Rat} (hv : IsVertex (Inter.inter S.poly {x | c0 <= dotProduct a x}) v) :
    (IsVertex S.poly v /\ c0 <= dotProduct a v) \/
    (exists (w w' : Fin n -> Rat) (alpha : Rat),
      IsAdjacent S.poly w w' /\ c0 < dotProduct a w /\ dotProduct a w' < c0 /\
      dotProduct a v = c0 /\ 0 < alpha /\ alpha < 1 /\
      v = HSMul.hSMul alpha w + HSMul.hSMul (1 - alpha) w') \/
    (exists (w : Fin n -> Rat) (beta : Rat) (h : Fin n),
      IsVertex S.poly w /\ 0 < beta /\ 0 < a h /\ dotProduct a w < c0 /\
      dotProduct a v = c0 /\ v = w + HSMul.hSMul beta (basisVec h)) := by
  let S' := cutLinSys S a c0
  have hS'_poly : S'.poly = Inter.inter S.poly {x | c0 <= dotProduct a x} := cutLinSys_poly S a c0
  have hvS' : IsVertex S'.poly v := by rw [hS'_poly]; exact hv
  have hv_fb := (isVertex_iff_feasible_basicSol S' v).mp hvS'
  have hvP : Membership.mem S.poly v := hv.1.1
  have hav_ge : c0 <= dotProduct a v := hv.1.2
  by_cases hv_old : IsVertex S.poly v
  . exact Or.inl (And.intro hv_old hav_ge)
  . have hnot_bas : Not (IsBasicSol S v) := fun hb =>
      hv_old ((isVertex_iff_feasible_basicSol S v).mpr (And.intro hvP hb))
    have hex_y0 : exists y0 : Fin n -> Rat,
        (forall i : Fin q, Matrix.mulVec S.B v i = S.d i -> Matrix.mulVec S.B y0 i = 0) /\ Ne y0 0 := by
      by_contra hno
      apply hnot_bas
      refine And.intro hvP.1 fun y _ hyB => ?_
      by_contra hyne
      exact hno (Exists.intro y (And.intro hyB hyne))
    cases hex_y0 with | intro y0 hy0 =>
    have hS'_row_lt : forall (i : Fin q) (z : Fin n -> Rat),
        Matrix.mulVec S'.B z (Fin.mk i.val (by omega)) = Matrix.mulVec S.B z i := fun i z => by
      change dotProduct (S'.B (Fin.mk i.val (by omega))) z = dotProduct (S.B i) z
      have h1 : S'.B (Fin.mk i.val (by omega)) = S.B i := by ext j; simp [S', cutLinSys, i.isLt]
      rw [h1]
    have hS'_d_lt : forall i : Fin q, S'.d (Fin.mk i.val (by omega)) = S.d i := fun i => by
      simp [S', cutLinSys, i.isLt]
    have hS'_row_q : forall z : Fin n -> Rat,
        Matrix.mulVec S'.B z (Fin.mk q (by omega)) = -dotProduct a z := fun z => by
      change dotProduct (S'.B (Fin.mk q (by omega))) z = -dotProduct a z
      have h1 : S'.B (Fin.mk q (by omega)) = -a := by ext j; simp [S', cutLinSys]
      rw [h1, neg_dotProduct]
    have hS'_d_q : S'.d (Fin.mk q (by omega)) = -c0 := by simp [S', cutLinSys]
    have hav_eq : dotProduct a v = c0 := by
      by_contra hne
      apply hy0.2
      refine hv_fb.2.2 y0 (by ext i; exact Fin.elim0 i) fun r hr => ?_
      by_cases hlt : r.val < q
      . have heq_r : r = Fin.mk r.val (by omega) := Fin.ext rfl
        have hlt_eq : Fin.mk r.val (by omega) = r := heq_r.symm
        rw [<- hlt_eq] at hr; rw [hS'_row_lt (Fin.mk r.val hlt), hS'_d_lt (Fin.mk r.val hlt)] at hr
        rw [<- hlt_eq, hS'_row_lt (Fin.mk r.val hlt)]; exact hy0.1 (Fin.mk r.val hlt) hr
      . have hr_lt := r.isLt
        have hrq : r = Fin.mk q (by omega) := Fin.ext (show r.val = q by omega)
        rw [hrq, hS'_row_q, hS'_d_q] at hr
        exact absurd (by linarith) hne
    have hay0_ne : Ne (dotProduct a y0) 0 := by
      intro hay0
      apply hy0.2
      refine hv_fb.2.2 y0 (by ext i; exact Fin.elim0 i) fun r hr => ?_
      by_cases hlt : r.val < q
      . have hlt_eq : Fin.mk r.val (by omega) = r := Fin.ext rfl
        rw [<- hlt_eq] at hr; rw [hS'_row_lt (Fin.mk r.val hlt), hS'_d_lt (Fin.mk r.val hlt)] at hr
        rw [<- hlt_eq, hS'_row_lt (Fin.mk r.val hlt)]; exact hy0.1 (Fin.mk r.val hlt) hr
      . have hr_lt := r.isLt
        have hrq : r = Fin.mk q (by omega) := Fin.ext (show r.val = q by omega)
        rw [hrq, hS'_row_q, hay0, neg_zero]
    let y : Fin n -> Rat := HSMul.hSMul (Inv.inv (dotProduct a y0)) y0
    have hyB : forall i : Fin q, Matrix.mulVec S.B v i = S.d i -> Matrix.mulVec S.B y i = 0 := fun i hi => by
      simp only [y, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hy0.1 i hi, mul_zero]
    have hay : dotProduct a y = 1 := by
      simp only [y, dotProduct_smul, smul_eq_mul]; field_simp [hay0_ne]
    have hK_1d : forall u : Fin n -> Rat,
        (forall i : Fin q, Matrix.mulVec S.B v i = S.d i -> Matrix.mulVec S.B u i = 0) ->
        u = HSMul.hSMul (dotProduct a u) y := fun u hu => by
      let z : Fin n -> Rat := u - HSMul.hSMul (dotProduct a u) y
      have hz0 : z = 0 := by
        refine hv_fb.2.2 z (by ext i; exact Fin.elim0 i) fun r hr => ?_
        by_cases hlt : r.val < q
        . have hlt_eq : Fin.mk r.val (by omega) = r := Fin.ext rfl
          rw [<- hlt_eq] at hr; rw [hS'_row_lt (Fin.mk r.val hlt), hS'_d_lt (Fin.mk r.val hlt)] at hr
          rw [<- hlt_eq, hS'_row_lt (Fin.mk r.val hlt)]
          simp only [z, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            hu (Fin.mk r.val hlt) hr, hyB (Fin.mk r.val hlt) hr, mul_zero, sub_self]
        . have hr_lt := r.isLt
          have hrq : r = Fin.mk q (by omega) := Fin.ext (show r.val = q by omega)
          rw [hrq, hS'_row_q]
          simp only [z, dotProduct_sub, dotProduct_smul, smul_eq_mul, hay, mul_one, sub_self, neg_zero]
      exact sub_eq_zero.mp hz0
    -- Moving in direction `-y` must hit a constraint of `S` (since `-y` is not in `nonnegOrthant n`).
    have hneg_hit : exists i : Fin q, Matrix.mulVec S.B y i < 0 := by
      by_contra hno
      have hrec_neg : Membership.mem S.recCone (-y) := by
        refine And.intro (by ext i; exact Fin.elim0 i) fun i => ?_
        rw [Matrix.mulVec_neg, Pi.neg_apply]
        have hge : 0 <= Matrix.mulVec S.B y i := le_of_not_gt fun hlt => hno (Exists.intro i hlt)
        linarith
      rw [hrec] at hrec_neg
      have hnn : 0 <= dotProduct a (-y) := Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (hrec_neg j)
      rw [dotProduct_neg, hay] at hnn; linarith
    let negRows : Finset (Fin q) := Finset.univ.filter fun i => Matrix.mulVec S.B y i < 0
    have hneg_ne : negRows.Nonempty := by
      cases hneg_hit with | intro i hi =>
      exact Exists.intro i (Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) hi))
    let ratioM (i : Fin q) : Rat := (S.d i - Matrix.mulVec S.B v i) / (-Matrix.mulVec S.B y i)
    cases Finset.exists_min_image negRows ratioM hneg_ne with | intro im him =>
    cases him with | intro him_mem him_min =>
    have him_neg : Matrix.mulVec S.B y im < 0 := (Finset.mem_filter.mp him_mem).2
    have him_strict : Matrix.mulVec S.B v im < S.d im :=
      lt_of_le_of_ne (hvP.2 im) fun heq => by have := hyB im heq; linarith
    let tM : Rat := ratioM im
    have htM_pos : 0 < tM := div_pos (sub_pos.mpr him_strict) (neg_pos.mpr him_neg)
    let w' : Fin n -> Rat := v - HSMul.hSMul tM y
    have hw'_P : Membership.mem S.poly w' := by
      refine And.intro (by ext i; exact Fin.elim0 i) fun i => ?_
      simp only [w', Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : Matrix.mulVec S.B y i < 0
      . have hle : tM <= ratioM i := him_min i (Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) hi))
        have hpos : 0 < -Matrix.mulVec S.B y i := neg_pos.mpr hi
        have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hpos)
        have hcan : ratioM i * (-Matrix.mulVec S.B y i) = S.d i - Matrix.mulVec S.B v i :=
          rat_div_mul_cancel (ne_of_gt hpos)
        linarith
      . have hge : 0 <= Matrix.mulVec S.B y i := le_of_not_gt hi
        linarith [hvP.2 i, mul_nonneg (le_of_lt htM_pos) hge]
    have hw'_im : Matrix.mulVec S.B w' im = S.d im := by
      simp only [w', Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hpos : 0 < -Matrix.mulVec S.B y im := neg_pos.mpr him_neg
      have hmul : tM * (-Matrix.mulVec S.B y im) = S.d im - Matrix.mulVec S.B v im :=
        rat_div_mul_cancel (ne_of_gt hpos)
      linarith
    have hw'_vert : IsVertex S.poly w' := by
      refine (isVertex_iff_feasible_basicSol S w').mpr (And.intro hw'_P (And.intro hw'_P.1 fun u _ hu => ?_))
      have hu_v : forall i : Fin q, Matrix.mulVec S.B v i = S.d i -> Matrix.mulVec S.B u i = 0 := fun i hi => by
        apply hu i
        simp only [w', Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          hyB i hi, mul_zero, sub_zero, hi]
      have hu_eq := hK_1d u hu_v
      have hu_im := hu im hw'_im
      rw [hu_eq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hu_im
      have hdot0 : dotProduct a u = 0 := (mul_eq_zero.mp hu_im).resolve_right (ne_of_lt him_neg)
      rw [hu_eq, hdot0, zero_smul]
    have haw' : dotProduct a w' < c0 := by
      simp only [w', dotProduct_sub, dotProduct_smul, smul_eq_mul, hav_eq, hay]; linarith
    -- Now check whether moving in `+y` hits a constraint of `S` or stays in `S.recCone`.
    by_cases hpos_hit : exists i : Fin q, 0 < Matrix.mulVec S.B y i
    . let posRows : Finset (Fin q) := Finset.univ.filter fun i => 0 < Matrix.mulVec S.B y i
      have hpos_ne : posRows.Nonempty := by
        cases hpos_hit with | intro i hi =>
        exact Exists.intro i (Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) hi))
      let ratioP (i : Fin q) : Rat := (S.d i - Matrix.mulVec S.B v i) / Matrix.mulVec S.B y i
      cases Finset.exists_min_image posRows ratioP hpos_ne with | intro ip hip =>
      cases hip with | intro hip_mem hip_min =>
      have hip_pos : 0 < Matrix.mulVec S.B y ip := (Finset.mem_filter.mp hip_mem).2
      have hip_strict : Matrix.mulVec S.B v ip < S.d ip :=
        lt_of_le_of_ne (hvP.2 ip) fun heq => by have := hyB ip heq; linarith
      let tP : Rat := ratioP ip
      have htP_pos : 0 < tP := div_pos (sub_pos.mpr hip_strict) hip_pos
      let w : Fin n -> Rat := v + HSMul.hSMul tP y
      have hw_P : Membership.mem S.poly w := by
        refine And.intro (by ext i; exact Fin.elim0 i) fun i => ?_
        simp only [w, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hi : 0 < Matrix.mulVec S.B y i
        . have hle : tP <= ratioP i := hip_min i (Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) hi))
          have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hi)
          have hcan : ratioP i * Matrix.mulVec S.B y i = S.d i - Matrix.mulVec S.B v i := by
            simp only [ratioP]; field_simp [ne_of_gt hi]
          linarith
        . have hle0 : Matrix.mulVec S.B y i <= 0 := le_of_not_gt hi
          linarith [hvP.2 i, mul_nonpos_of_nonneg_of_nonpos (le_of_lt htP_pos) hle0]
      have hw_ip : Matrix.mulVec S.B w ip = S.d ip := by
        simp only [w, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hmul : tP * Matrix.mulVec S.B y ip = S.d ip - Matrix.mulVec S.B v ip := by
          simp only [tP, ratioP]; field_simp [ne_of_gt hip_pos]
        linarith
      have hw_vert : IsVertex S.poly w := by
        refine (isVertex_iff_feasible_basicSol S w).mpr (And.intro hw_P (And.intro hw_P.1 fun u _ hu => ?_))
        have hu_v : forall i : Fin q, Matrix.mulVec S.B v i = S.d i -> Matrix.mulVec S.B u i = 0 := fun i hi => by
          apply hu i
          simp only [w, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            hyB i hi, mul_zero, add_zero, hi]
        have hu_eq := hK_1d u hu_v
        have hu_ip := hu ip hw_ip
        rw [hu_eq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hu_ip
        have hdot0 : dotProduct a u = 0 := (mul_eq_zero.mp hu_ip).resolve_right (ne_of_gt hip_pos)
        rw [hu_eq, hdot0, zero_smul]
      have haw : c0 < dotProduct a w := by
        simp only [w, dotProduct_add, dotProduct_smul, smul_eq_mul, hav_eq, hay]; linarith
      have hne_ww' : Ne w w' := fun heq => by rw [heq] at haw; linarith
      have hadj : IsAdjacent S.poly w w' := by
        let eqSet : Finset (Fin q) := Finset.univ.filter fun i => Matrix.mulVec S.B v i = S.d i
        let cf : Fin n -> Rat := fun j => Finset.sum eqSet (fun i => S.B i j)
        let df : Rat := Finset.sum eqSet (fun i => S.d i)
        have hcf_dot : forall x : Fin n -> Rat, dotProduct cf x = Finset.sum eqSet (fun i => Matrix.mulVec S.B x i) :=
          fun x => by
            simp only [cf, dotProduct]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; rfl
        have hval : forall x, Membership.mem S.poly x -> dotProduct cf x <= df := fun x hx => by
          rw [hcf_dot]; exact Finset.sum_le_sum fun i _ => hx.2 i
        have hseg_sub : Set.Subset (convexHull Rat ({w, w'} : Set (Fin n -> Rat))) S.poly :=
          convexHull_min (by rintro z (rfl | rfl); exact hw_P; exact hw'_P) S.poly_convex
        refine And.intro hne_ww' (And.intro hw_vert (And.intro hw'_vert (And.intro hseg_sub
          (Or.inr (Exists.intro cf (Exists.intro df (And.intro hval ?_)))))))
        ext x; simp only [Set.mem_ofPred_eq, mem_segment_iff]
        constructor
        . intro hseg
          cases hseg with | intro s hs => cases hs with | intro hs0 hs' => cases hs' with | intro hs1 hx_eq =>
          subst hx_eq
          refine And.intro (S.poly_convex hw_P hw'_P hs0 (by linarith) (by ring)) ?_
          rw [hcf_dot]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hvi : Matrix.mulVec S.B v i = S.d i := (Finset.mem_filter.mp hi).2
          have hyi : Matrix.mulVec S.B y i = 0 := hyB i hvi
          simp only [w, w', Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
            Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hvi, hyi]; ring
        . intro hpair
          cases hpair with | intro hxP hcfx =>
          have htight : forall i : Fin q, Matrix.mulVec S.B v i = S.d i -> Matrix.mulVec S.B x i = S.d i := by
            intro i hi
            by_contra hne_i
            have hi_mem : Membership.mem eqSet i := Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) hi)
            have hlt := Finset.sum_lt_sum (fun j _ => hxP.2 j)
              (Exists.intro i (And.intro hi_mem (lt_of_le_of_ne (hxP.2 i) hne_i)))
            rw [hcf_dot] at hcfx; exact ne_of_lt hlt hcfx
          have hxv_K : forall i : Fin q, Matrix.mulVec S.B v i = S.d i ->
              Matrix.mulVec S.B (x - v) i = 0 := fun i hi => by
            rw [Matrix.mulVec_sub, Pi.sub_apply, htight i hi, hi, sub_self]
          have hxv_eq := hK_1d (x - v) hxv_K
          let tau : Rat := dotProduct a (x - v)
          have hx_line : x = v + HSMul.hSMul tau y := by
            ext j; have := congrFun hxv_eq j
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
          have htau_le : tau <= tP := by
            have hipx := hxP.2 ip
            rw [hx_line, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hipx
            have hmul : tP * Matrix.mulVec S.B y ip = S.d ip - Matrix.mulVec S.B v ip :=
              rat_div_mul_cancel (ne_of_gt hip_pos)
            nlinarith
          have htau_ge : -tM <= tau := by
            have himx := hxP.2 im
            rw [hx_line, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at himx
            have hpos_m : 0 < -Matrix.mulVec S.B y im := neg_pos.mpr him_neg
            have hmul : tM * (-Matrix.mulVec S.B y im) = S.d im - Matrix.mulVec S.B v im :=
              rat_div_mul_cancel (ne_of_gt hpos_m)
            nlinarith
          have hden : 0 < tP + tM := by linarith
          let s : Rat := (tau + tM) / (tP + tM)
          refine Exists.intro s (And.intro (div_nonneg (by linarith) (le_of_lt hden))
            (And.intro ((div_le_one hden).mpr (by linarith)) ?_))
          ext j; rw [hx_line]
          simp only [w, w', s, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [ne_of_gt hden]; ring
      have hden : 0 < tP + tM := by linarith
      let alpha : Rat := tM / (tP + tM)
      refine Or.inr (Or.inl (Exists.intro w (Exists.intro w' (Exists.intro alpha
        (And.intro hadj (And.intro haw (And.intro haw' (And.intro hav_eq
          (And.intro (div_pos htM_pos hden) (And.intro ((div_lt_one hden).mpr (by linarith)) ?_))))))))))
      ext j; simp only [w, w', alpha, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [ne_of_gt hden]; ring
    . have hy_rec : Membership.mem S.recCone y := by
        refine And.intro (by ext i; exact Fin.elim0 i) fun i => le_of_not_gt fun hgt => hpos_hit (Exists.intro i hgt)
      rw [hrec] at hy_rec
      have hex_h : exists h : Fin n, 0 < y h := by
        by_contra hno
        have hy0' : y = 0 := by
          ext j; exact le_antisymm (le_of_not_gt fun hpos => hno (Exists.intro j hpos)) (hy_rec j)
        rw [hy0', dotProduct_zero] at hay; norm_num at hay
      cases hex_h with | intro h hh =>
      have heh_rec : Membership.mem S.recCone (basisVec h) := by
        rw [hrec]; intro j; simp only [basisVec]
        by_cases hj : j = h
        . rw [ite_eq_left hj]; norm_num
        . rw [ite_eq_right hj]
      let rem : Fin n -> Rat := y - HSMul.hSMul (y h) (basisVec h)
      have hrem_rec : Membership.mem S.recCone rem := by
        rw [hrec]; intro j; simp only [rem, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, basisVec]
        by_cases hj : j = h
        . rw [ite_eq_left hj, hj]; linarith
        . rw [ite_eq_right hj]; linarith [hy_rec j]
      have heh_K : forall i : Fin q, Matrix.mulVec S.B v i = S.d i ->
          Matrix.mulVec S.B (basisVec h) i = 0 := fun i hi => by
        have h1 : Matrix.mulVec S.B (basisVec h) i <= 0 := heh_rec.2 i
        have h2 : Matrix.mulVec S.B rem i <= 0 := hrem_rec.2 i
        have hsum : Matrix.mulVec S.B rem i + y h * Matrix.mulVec S.B (basisVec h) i = Matrix.mulVec S.B y i := by
          simp only [rem, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hyB i hi] at hsum
        nlinarith
      have heh_eq := hK_1d (basisVec h) heh_K
      rw [dotProduct_comm, dotProduct_basisVec_left] at heh_eq
      have hah_mul : a h * y h = 1 := by
        have := congrFun heh_eq h
        simp only [basisVec, ite_true, Pi.smul_apply, smul_eq_mul] at this
        exact this.symm
      have hah_pos : 0 < a h := by nlinarith
      have hy_eq : y = HSMul.hSMul (y h) (basisVec h) := by
        ext j; have := congrFun heh_eq j
        simp only [Pi.smul_apply, smul_eq_mul] at this
        simp only [Pi.smul_apply, smul_eq_mul]
        have hm := congrArg (fun z => y h * z) this
        have : a h * y h * y j = y h * basisVec h j := by linarith
        rw [hah_mul, one_mul] at this; exact this
      refine Or.inr (Or.inr (Exists.intro w' (Exists.intro (tM * y h) (Exists.intro h
        (And.intro hw'_vert (And.intro (mul_pos htM_pos hh)
          (And.intro hah_pos (And.intro haw' (And.intro hav_eq ?_)))))))))
      ext j; simp only [w', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hyj := congrFun hy_eq j
      simp only [Pi.smul_apply, smul_eq_mul] at hyj
      rw [hyj]; ring

end MNIDefsAndProp65

/-! ## Section 2: Odd-Cycle Polyhedron Q(C_n^2), Lemma 6.9, Lemma 6.7, and Corollary 6.8 -/

section OddCyclePolyhedron

/-- Cyclic successor `(j + 1) mod n` on `Fin n`. -/
def finNext {n : Nat} (j : Fin n) : Fin n :=
  Fin.mk ((j.val + 1) % n) (Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt))

/-- Cyclic predecessor `(j + n - 1) mod n` on `Fin n`. -/
def finPrev {n : Nat} (j : Fin n) : Fin n :=
  Fin.mk ((j.val + n - 1) % n) (Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt))

/-- Cyclic shift `(j + k) mod n` on `Fin n`. -/
def finShift {n : Nat} (j : Fin n) (k : Nat) : Fin n :=
  Fin.mk ((j.val + k) % n) (Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt))

/-- `finNext (finPrev j) = j`. -/
theorem finNext_finPrev {n : Nat} (j : Fin n) : finNext (finPrev j) = j := by
  have hj := j.isLt
  apply Fin.ext; unfold finNext finPrev; dsimp only
  by_cases h0 : j.val = 0
  . rw [h0]; simp only [zero_add]
    rw [Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    have : n - 1 + 1 = n := by omega
    rw [this, Nat.mod_self]
  . have : (j.val + n - 1) % n = j.val - 1 := by
      rw [show j.val + n - 1 = (j.val - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [this, show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt hj]

/-- `finPrev (finNext j) = j`. -/
theorem finPrev_finNext {n : Nat} (j : Fin n) : finPrev (finNext j) = j := by
  have hj := j.isLt
  apply Fin.ext; unfold finNext finPrev; dsimp only
  by_cases hlast : j.val + 1 = n
  . rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  . rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < n)]
    rw [show j.val + 1 + n - 1 = j.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- `finNext` is injective on `Fin n`. -/
theorem finNext_injective {n : Nat} {a b : Fin n} (h : finNext a = finNext b) : a = b := by
  have := congrArg finPrev h; rw [finPrev_finNext, finPrev_finNext] at this; exact this

/-- `finPrev` is injective on `Fin n`. -/
theorem finPrev_injective {n : Nat} {a b : Fin n} (h : finPrev a = finPrev b) : a = b := by
  have := congrArg finNext h; rw [finNext_finPrev, finNext_finPrev] at this; exact this

/-- For `2 <= n`, `finNext j != j`. -/
theorem finNext_ne_self {n : Nat} (hn : 2 <= n) (j : Fin n) : Ne (finNext j) j := by
  have hj := j.isLt
  intro h; have hv := congrArg Fin.val h; unfold finNext at hv; dsimp only at hv
  by_cases hlast : j.val + 1 = n
  . rw [hlast, Nat.mod_self] at hv; omega
  . rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < n)] at hv; omega

/-- Cyclic distance from `r` to `finNext j` increments by `1` unless `finNext j = r`. -/
theorem cycDist_finNext {n : Nat} (r j : Fin n) :
    cycDist r (finNext j) = if cycDist r j + 1 = n then 0 else cycDist r j + 1 := by
  have hr := r.isLt; have hj := j.isLt
  have hfn : (finNext j).val = (j.val + 1) % n := rfl
  unfold cycDist; rw [hfn]
  by_cases hlast : j.val + 1 = n
  . rw [hlast, Nat.mod_self]
    by_cases hr0 : r.val = 0
    . rw [ite_eq_left (by omega : r.val <= j.val), ite_eq_left (by omega : r.val <= 0),
          ite_eq_left (by omega)]
      omega
    . rw [ite_eq_left (by omega : r.val <= j.val), ite_eq_right (by omega : Not (r.val <= 0)),
          ite_eq_right (by omega)]
      omega
  . rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < n)]
    by_cases hle : r.val <= j.val
    . rw [ite_eq_left hle, ite_eq_left (by omega : r.val <= j.val + 1), ite_eq_right (by omega)]
      omega
    . by_cases heq : j.val + 1 = r.val
      . rw [ite_eq_right hle, ite_eq_left (by omega : r.val <= j.val + 1), ite_eq_left (by omega)]
        omega
      . rw [ite_eq_right hle, ite_eq_right (by omega : Not (r.val <= j.val + 1)), ite_eq_right (by omega)]
        omega

/-- Cyclic distance from `finPrev k` to `j`. -/
theorem cycDist_finPrev_left {n : Nat} (k j : Fin n) :
    cycDist (finPrev k) j = if cycDist k j + 1 = n then 0 else cycDist k j + 1 := by
  have hk := k.isLt; have hj := j.isLt
  have hfp : (finPrev k).val = (k.val + n - 1) % n := rfl
  unfold cycDist; rw [hfp]
  by_cases hk0 : k.val = 0
  . rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    by_cases hjlast : j.val = n - 1
    . rw [ite_eq_left (by omega : 0 <= j.val), ite_eq_left (by omega : n - 1 <= j.val),
          ite_eq_left (by omega)]
      omega
    . rw [ite_eq_left (by omega : 0 <= j.val), ite_eq_right (by omega : Not (n - 1 <= j.val)),
          ite_eq_right (by omega)]
      omega
  . have hp : (k.val + n - 1) % n = k.val - 1 := by
      rw [show k.val + n - 1 = (k.val - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hp]
    by_cases hle : k.val <= j.val
    . rw [ite_eq_left hle, ite_eq_left (by omega : k.val - 1 <= j.val), ite_eq_right (by omega)]
      omega
    . by_cases heq : j.val = k.val - 1
      . rw [ite_eq_right hle, ite_eq_left (by omega : k.val - 1 <= j.val), ite_eq_left (by omega)]
        omega
      . rw [ite_eq_right hle, ite_eq_right (by omega : Not (k.val - 1 <= j.val)), ite_eq_right (by omega)]
        omega

/-- Row `t` of `circulantConsec n 2` has support `{t, finNext t}` for `3 <= n`. -/
theorem rowSupp_cn2_eq_pair {n : Nat} (hn : 3 <= n) (t : Fin n) :
    rowSupp (circulantConsec n 2) t = {t, finNext t} := by
  ext j
  simp only [mem_rowSupp_iff, circulantConsec, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
  have ht := t.isLt; have hj := j.isLt
  constructor
  . intro hlt
    by_cases hge : t.val <= j.val
    . have hm : (j.val + n - t.val) % n = j.val - t.val := by
        rw [show j.val + n - t.val = (j.val - t.val) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm] at hlt
      by_cases heq : j.val = t.val
      . exact Or.inl (Fin.ext heq)
      . refine Or.inr (Fin.ext ?_); unfold finNext; dsimp only
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    . have hm : (j.val + n - t.val) % n = j.val + n - t.val := Nat.mod_eq_of_lt (by omega)
      rw [hm] at hlt
      refine Or.inr (Fin.ext ?_); unfold finNext; dsimp only
      have ht1 : t.val + 1 = n := by omega
      rw [ht1, Nat.mod_self]; omega
  . intro h
    rcases h with rfl | rfl
    . rw [show j.val + n - j.val = n by omega, Nat.mod_self]; omega
    . unfold finNext; dsimp only
      by_cases hlast : t.val + 1 = n
      . rw [hlast, Nat.mod_self, zero_add, show n - t.val = 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega
      . rw [Nat.mod_eq_of_lt (by omega : t.val + 1 < n),
            show t.val + 1 + n - t.val = 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

/-- Explicit membership characterization of `Q(C_n^2)` for `3 <= n`. -/
theorem mem_QPoly_cn2_iff {n : Nat} (hn : 3 <= n) (x : Fin n -> Rat) :
    Membership.mem (QPoly (circulantConsec n 2)) x <->
      (forall j : Fin n, 0 <= x j) /\ (forall j : Fin n, 1 <= x j + x (finNext j)) := by
  rw [mem_QPoly_iff]
  refine Iff.intro (fun h => And.intro h.1 fun j => ?_) (fun h => And.intro h.1 fun j => ?_)
  . have hj := h.2 j
    rw [rowSupp_cn2_eq_pair hn j, Finset.sum_pair (finNext_ne_self (by omega) j).symm] at hj
    exact hj
  . rw [rowSupp_cn2_eq_pair hn j, Finset.sum_pair (finNext_ne_self (by omega) j).symm]
    exact h.2 j

/-- `C_n^2` satisfies Assumptions 2.3 and is row circular for every `3 <= n`. -/
theorem cn2_assumptions23_and_rowCircular {n : Nat} (hn : 3 <= n) :
    Assumptions23 (circulantConsec n 2) /\ IsRowCircular (circulantConsec n 2) := by
  refine And.intro (Assumptions23.mk (by omega) ?_ ?_ ?_) (circulantConsec_isRowCircular (by omega) (by omega))
  . intro s t hsub
    rw [rowSupp_cn2_eq_pair hn s, rowSupp_cn2_eq_pair hn t] at hsub
    have hs : Membership.mem ({t, finNext t} : Finset (Fin n)) s := hsub (Finset.mem_insert_self s _)
    have hsn : Membership.mem ({t, finNext t} : Finset (Fin n)) (finNext s) :=
      hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs hsn
    rcases hs with rfl | rfl
    . rfl
    . rcases hsn with h2 | h2
      . exfalso
        have ht := t.isLt
        have h1 : (finNext (finNext t)).val = t.val := congrArg Fin.val h2
        unfold finNext at h1; dsimp only at h1
        have hmod : ((t.val + 1) % n + 1) % n = (t.val + 2) % n := by
          rw [Nat.add_mod, Nat.mod_mod, <- Nat.add_mod]
        rw [hmod] at h1
        by_cases hlt2 : t.val + 2 < n
        . rw [Nat.mod_eq_of_lt hlt2] at h1; omega
        . rw [show t.val + 2 = (t.val + 2 - n) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at h1; omega
      . exact absurd h2 (finNext_ne_self (by omega) (finNext t))
  . intro t
    rw [rowSupp_cn2_eq_pair hn t, Finset.card_pair (finNext_ne_self (by omega) t).symm]
    omega
  . intro j
    refine And.intro (Exists.intro j (by rw [<- mem_rowSupp_iff, rowSupp_cn2_eq_pair hn j]; simp)) ?_
    refine Exists.intro (finNext j) ?_
    have hnot : Not (Membership.mem (rowSupp (circulantConsec n 2) (finNext j)) j) := by
      rw [rowSupp_cn2_eq_pair hn (finNext j), Finset.mem_insert, Finset.mem_singleton]
      intro h; rcases h with h1 | h2
      . exact finNext_ne_self (by omega) j h1.symm
      . have hj := j.isLt
        have hv : (finNext (finNext j)).val = j.val := congrArg Fin.val h2.symm
        unfold finNext at hv; dsimp only at hv
        have hmod : ((j.val + 1) % n + 1) % n = (j.val + 2) % n := by
          rw [Nat.add_mod, Nat.mod_mod, <- Nat.add_mod]
        rw [hmod] at hv
        by_cases hlt2 : j.val + 2 < n
        . rw [Nat.mod_eq_of_lt hlt2] at hv; omega
        . rw [show j.val + 2 = (j.val + 2 - n) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hv; omega
    cases hb : circulantConsec n 2 (finNext j) j
    . rfl
    . exact absurd (mem_rowSupp_iff.mpr hb) hnot

/-- The half-all-ones point `f* = (1/2) * 1_n`. -/
def fStar (n : Nat) : Fin n -> Rat := fun _ => 1 / 2

/-- Every vertex of `Q(C_n^2)` (for any `3 <= n`, odd or even) is half-integral: each coordinate
lies in `{0, 1/2, 1}`. -/
theorem cn2_vertex_half_integral {n : Nat} (hn : 3 <= n) {v : Fin n -> Rat}
    (hv : IsVertex (QPoly (circulantConsec n 2)) v) :
    forall j : Fin n, v j = 0 \/ v j = 1 / 2 \/ v j = 1 := by
  have hcube := isVertex_QPoly_mem_unitCube hv
  have hbas := ((isVertex_iff_feasible_basicSol (setCoverLinSys (circulantConsec n 2)) v).mp hv).2
  let d : Fin n -> Rat := fun j =>
    if 0 < v j /\ v j < 1 / 2 then 1 else if 1 / 2 < v j /\ v j < 1 then -1 else 0
  have hd0 : d = 0 := by
    refine hbas.2 d (by ext i; exact Fin.elim0 i) fun r hr => ?_
    by_cases hlt : r.val < n
    . let t : Fin n := Fin.mk r.val hlt
      have hB_eq : forall z : Fin n -> Rat, Matrix.mulVec (setCoverLinSys (circulantConsec n 2)).B z r =
          -(z t + z (finNext t)) := fun z => by
        change dotProduct ((setCoverLinSys (circulantConsec n 2)).B r) z = _
        have hrow : (setCoverLinSys (circulantConsec n 2)).B r = -(binMatToRat (circulantConsec n 2) t) := by
          ext j; simp [setCoverLinSys, hlt, t]
        rw [hrow, neg_dotProduct]
        have hmul : dotProduct (binMatToRat (circulantConsec n 2) t) z =
            Finset.sum (rowSupp (circulantConsec n 2) t) (fun j => z j) := by
          simpa [Matrix.mulVec] using binMatToRat_mulVec_apply (circulantConsec n 2) z t
        rw [hmul, rowSupp_cn2_eq_pair hn t, Finset.sum_pair (finNext_ne_self (by omega) t).symm]
      have hd_r : (setCoverLinSys (circulantConsec n 2)).d r = -1 := by simp [setCoverLinSys, hlt]
      rw [hB_eq v, hd_r] at hr
      rw [hB_eq d]
      have hsum : v t + v (finNext t) = 1 := by linarith
      have ht0 := (hcube t).1; have ht1 := (hcube t).2
      have hn0 := (hcube (finNext t)).1; have hn1 := (hcube (finNext t)).2
      simp only [d]
      by_cases c1 : 0 < v t /\ v t < 1 / 2
      . have c2 : Not (0 < v (finNext t) /\ v (finNext t) < 1 / 2) := by intro hc; linarith [c1.2, hc.2]
        have c3 : 1 / 2 < v (finNext t) /\ v (finNext t) < 1 := And.intro (by linarith [c1.2]) (by linarith [c1.1])
        rw [ite_eq_left c1, ite_eq_right c2, ite_eq_left c3]; norm_num
      . by_cases c2 : 1 / 2 < v t /\ v t < 1
        . have c3 : 0 < v (finNext t) /\ v (finNext t) < 1 / 2 := And.intro (by linarith [c2.2]) (by linarith [c2.1])
          rw [ite_eq_right c1, ite_eq_left c2, ite_eq_left c3]; norm_num
        . have hvt : v t = 0 \/ v t = 1 / 2 \/ v t = 1 := by
            rcases lt_or_eq_of_le ht0 with hpos | h0
            . rcases lt_or_eq_of_le ht1 with hlt1 | h1
              . rcases lt_trichotomy (v t) (1 / 2 : Rat) with hl | he | hg
                . exact absurd (And.intro hpos hl) c1
                . exact Or.inr (Or.inl he)
                . exact absurd (And.intro hg hlt1) c2
              . exact Or.inr (Or.inr h1)
            . exact Or.inl h0.symm
          have hvn : v (finNext t) = 0 \/ v (finNext t) = 1 / 2 \/ v (finNext t) = 1 := by
            rcases hvt with h | h | h <;> [exact Or.inr (Or.inr (by linarith));
              exact Or.inr (Or.inl (by linarith)); exact Or.inl (by linarith)]
          have cn1 : Not (0 < v (finNext t) /\ v (finNext t) < 1 / 2) := by
            intro hc; rcases hvn with h | h | h <;> linarith [hc.1, hc.2]
          have cn2 : Not (1 / 2 < v (finNext t) /\ v (finNext t) < 1) := by
            intro hc; rcases hvn with h | h | h <;> linarith [hc.1, hc.2]
          rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right cn1, ite_eq_right cn2]; norm_num
    . let j : Fin n := Fin.mk (r.val - n) (by omega)
      have hB_eq : forall z : Fin n -> Rat, Matrix.mulVec (setCoverLinSys (circulantConsec n 2)).B z r = -z j :=
        fun z => by
          change dotProduct ((setCoverLinSys (circulantConsec n 2)).B r) z = -z j
          unfold dotProduct; rw [Finset.sum_eq_single j]
          . simp [setCoverLinSys, hlt, j]
          . intro k _ hkj
            have hkne : Ne k.val (r.val - n) := fun heq => hkj (Fin.ext (by simp [j, heq]))
            simp [setCoverLinSys, hlt, hkne]
          . intro hm; exact absurd (Finset.mem_univ j) hm
      have hd_r : (setCoverLinSys (circulantConsec n 2)).d r = 0 := by simp [setCoverLinSys, hlt]
      rw [hB_eq v, hd_r] at hr
      rw [hB_eq d]
      have hvj : v j = 0 := by linarith
      simp only [d, hvj]
      rw [ite_eq_right (by intro hc; linarith [hc.1]), ite_eq_right (by intro hc; linarith [hc.1]), neg_zero]
  intro j
  have hdj : d j = 0 := congrFun hd0 j
  have hj0 := (hcube j).1; have hj1 := (hcube j).2
  rcases lt_or_eq_of_le hj0 with hpos | h0
  . rcases lt_or_eq_of_le hj1 with hlt1 | h1
    . rcases lt_trichotomy (v j) (1 / 2 : Rat) with hl | he | hg
      . exfalso; simp only [d, ite_eq_left (And.intro hpos hl)] at hdj; norm_num at hdj
      . exact Or.inr (Or.inl he)
      . exfalso
        have c1 : Not (0 < v j /\ v j < 1 / 2) := by intro hc; linarith [hc.2]
        simp only [d, ite_eq_right c1, ite_eq_left (And.intro hg hlt1)] at hdj; norm_num at hdj
    . exact Or.inr (Or.inr h1)
  . exact Or.inl h0.symm

/-- Every vertex of `Q(C_n^2)` (for any `3 <= n`) is either `fStar n` or binary. -/
theorem cn2_vertex_eq_fStar_or_isBinary {n : Nat} (hn : 3 <= n) {v : Fin n -> Rat}
    (hv : IsVertex (QPoly (circulantConsec n 2)) v) : v = fStar n \/ IsBinary v := by
  have hhalf := cn2_vertex_half_integral hn hv
  by_cases hbin : IsBinary v
  . exact Or.inr hbin
  . left
    have hex_half : exists j0 : Fin n, v j0 = 1 / 2 := by
      by_contra hno
      apply hbin; intro j
      rcases hhalf j with h | h | h
      . exact Or.inl h
      . exact absurd (Exists.intro j h) hno
      . exact Or.inr h
    cases hex_half with | intro j0 hj0 =>
    by_contra hne
    have hex_ne : exists j1 : Fin n, Ne (v j1) (1 / 2) := by
      by_contra hall; apply hne; ext j; by_contra hne_j; exact hall (Exists.intro j hne_j)
    cases hex_ne with | intro j1 hj1 =>
    have hbas := ((isVertex_iff_feasible_basicSol (setCoverLinSys (circulantConsec n 2)) v).mp hv).2
    let d : Fin n -> Rat := fun j => if v j = 1 / 2 then (if cycDist j1 j % 2 = 0 then 1 else -1) else 0
    have hd0 : d = 0 := by
      refine hbas.2 d (by ext i; exact Fin.elim0 i) fun r hr => ?_
      by_cases hlt : r.val < n
      . let t : Fin n := Fin.mk r.val hlt
        have hB_eq : forall z : Fin n -> Rat, Matrix.mulVec (setCoverLinSys (circulantConsec n 2)).B z r =
            -(z t + z (finNext t)) := fun z => by
          change dotProduct ((setCoverLinSys (circulantConsec n 2)).B r) z = _
          have hrow : (setCoverLinSys (circulantConsec n 2)).B r = -(binMatToRat (circulantConsec n 2) t) := by
            ext j; simp [setCoverLinSys, hlt, t]
          rw [hrow, neg_dotProduct]
          have hmul : dotProduct (binMatToRat (circulantConsec n 2) t) z =
              Finset.sum (rowSupp (circulantConsec n 2) t) (fun j => z j) := by
            simpa [Matrix.mulVec] using binMatToRat_mulVec_apply (circulantConsec n 2) z t
          rw [hmul, rowSupp_cn2_eq_pair hn t, Finset.sum_pair (finNext_ne_self (by omega) t).symm]
        have hd_r : (setCoverLinSys (circulantConsec n 2)).d r = -1 := by simp [setCoverLinSys, hlt]
        rw [hB_eq v, hd_r] at hr
        rw [hB_eq d]
        have hsum : v t + v (finNext t) = 1 := by linarith
        by_cases ht : v t = 1 / 2
        . have htn : v (finNext t) = 1 / 2 := by linarith
          have hne_wrap : Ne (cycDist j1 t + 1) n := by
            intro hwrap
            have h0 : cycDist j1 (finNext t) = 0 := by rw [cycDist_finNext, ite_eq_left hwrap]
            have hfeq : finNext t = j1 := (cycDist_eq_zero_iff j1 (finNext t)).mp h0
            rw [hfeq] at htn; exact hj1 htn
          have hstep : cycDist j1 (finNext t) = cycDist j1 t + 1 := by
            rw [cycDist_finNext, ite_eq_right hne_wrap]
          simp only [d, ite_eq_left ht, ite_eq_left htn, hstep]
          by_cases hpar : cycDist j1 t % 2 = 0
          . have hpar' : Not ((cycDist j1 t + 1) % 2 = 0) := by omega
            rw [ite_eq_left hpar, ite_eq_right hpar']; norm_num
          . have hpar' : (cycDist j1 t + 1) % 2 = 0 := by omega
            rw [ite_eq_right hpar, ite_eq_left hpar']; norm_num
        . have htn : Ne (v (finNext t)) (1 / 2) := fun h => ht (by linarith)
          simp only [d, ite_eq_right ht, ite_eq_right htn]; norm_num
      . let j : Fin n := Fin.mk (r.val - n) (by omega)
        have hB_eq : forall z : Fin n -> Rat, Matrix.mulVec (setCoverLinSys (circulantConsec n 2)).B z r = -z j :=
          fun z => by
            change dotProduct ((setCoverLinSys (circulantConsec n 2)).B r) z = -z j
            unfold dotProduct; rw [Finset.sum_eq_single j]
            . simp [setCoverLinSys, hlt, j]
            . intro k _ hkj
              have hkne : Ne k.val (r.val - n) := fun heq => hkj (Fin.ext (by simp [j, heq]))
              simp [setCoverLinSys, hlt, hkne]
            . intro hm; exact absurd (Finset.mem_univ j) hm
        have hd_r : (setCoverLinSys (circulantConsec n 2)).d r = 0 := by simp [setCoverLinSys, hlt]
        rw [hB_eq v, hd_r] at hr
        rw [hB_eq d]
        have hvj : Ne (v j) (1 / 2) := by linarith
        simp only [d, ite_eq_right hvj, neg_zero]
    have hdj0 : d j0 = 0 := congrFun hd0 j0
    simp only [d, ite_eq_left hj0] at hdj0
    by_cases hp : cycDist j1 j0 % 2 = 0
    . rw [ite_eq_left hp] at hdj0; norm_num at hdj0
    . rw [ite_eq_right hp] at hdj0; norm_num at hdj0

/-- For odd `n >= 3`, the cycle matrix `C_n^2` is nonsingular over `Rat`. -/
theorem cn2_nonsingular {n : Nat} (hodd : Odd n) (_hn : 3 <= n) (y : Fin n -> Rat)
    (hy : forall t : Fin n, y t + y (finNext t) = 0) : y = 0 := by
  have hshift : forall (j : Fin n) (k : Nat), y (finShift j k) = (-1 : Rat) ^ k * y j := by
    intro j k; induction k with
    | zero =>
      have : finShift j 0 = j := Fin.ext (by simp [finShift, Nat.mod_eq_of_lt j.isLt])
      rw [this]; simp
    | succ k ih =>
      have hstep : finShift j (k + 1) = finNext (finShift j k) := by
        apply Fin.ext; unfold finShift finNext; dsimp only
        have h1 : ((j.val + k) % n + 1) % n = (j.val + k + 1) % n := by
          rw [Nat.add_mod, Nat.mod_mod, <- Nat.add_mod]
        rw [h1, add_assoc]
      rw [hstep]
      have hne := hy (finShift j k)
      rw [ih] at hne
      rw [pow_succ]; linarith
  ext j
  have hn_eq : finShift j n = j := Fin.ext (by
    unfold finShift; dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])
  have hyn := hshift j n
  rw [hn_eq, Odd.neg_one_pow hodd] at hyn
  simp only [Pi.zero_apply]; linarith

/-- For odd `n >= 3`, `fStar n = (1/2) * 1_n` is a vertex of `Q(C_n^2)`. -/
theorem cn2_fStar_isVertex {n : Nat} (hodd : Odd n) (hn : 3 <= n) :
    IsVertex (QPoly (circulantConsec n 2)) (fStar n) := by
  have hmem : Membership.mem (QPoly (circulantConsec n 2)) (fStar n) := by
    rw [mem_QPoly_cn2_iff hn]; refine And.intro (fun _ => by norm_num [fStar]) (fun _ => by norm_num [fStar])
  refine (isVertex_iff_feasible_basicSol (setCoverLinSys (circulantConsec n 2)) (fStar n)).mpr
    (And.intro hmem (And.intro hmem.1 fun y _ hy => ?_))
  refine cn2_nonsingular hodd hn y fun t => ?_
  have hr : Matrix.mulVec (setCoverLinSys (circulantConsec n 2)).B (fStar n) (Fin.mk t.val (by omega)) =
      (setCoverLinSys (circulantConsec n 2)).d (Fin.mk t.val (by omega)) := by
    have hd : (setCoverLinSys (circulantConsec n 2)).d (Fin.mk t.val (by omega)) = -1 := by
      simp [setCoverLinSys, t.isLt]
    rw [hd]
    change dotProduct ((setCoverLinSys (circulantConsec n 2)).B (Fin.mk t.val (by omega))) (fStar n) = -1
    have hrow : (setCoverLinSys (circulantConsec n 2)).B (Fin.mk t.val (by omega)) =
        -(binMatToRat (circulantConsec n 2) t) := by ext j; simp [setCoverLinSys, t.isLt]
    rw [hrow, neg_dotProduct]
    have hmul : dotProduct (binMatToRat (circulantConsec n 2) t) (fStar n) =
        Finset.sum (rowSupp (circulantConsec n 2) t) (fun j => fStar n j) := by
      simpa [Matrix.mulVec] using binMatToRat_mulVec_apply (circulantConsec n 2) (fStar n) t
    rw [hmul, rowSupp_cn2_eq_pair hn t, Finset.sum_pair (finNext_ne_self (by omega) t).symm]
    norm_num [fStar]
  have hyr := hy (Fin.mk t.val (by omega)) hr
  change dotProduct ((setCoverLinSys (circulantConsec n 2)).B (Fin.mk t.val (by omega))) y = 0 at hyr
  have hrow : (setCoverLinSys (circulantConsec n 2)).B (Fin.mk t.val (by omega)) =
      -(binMatToRat (circulantConsec n 2) t) := by ext j; simp [setCoverLinSys, t.isLt]
  rw [hrow, neg_dotProduct] at hyr
  have hmul : dotProduct (binMatToRat (circulantConsec n 2) t) y =
      Finset.sum (rowSupp (circulantConsec n 2) t) (fun j => y j) := by
    simpa [Matrix.mulVec] using binMatToRat_mulVec_apply (circulantConsec n 2) y t
  rw [hmul, rowSupp_cn2_eq_pair hn t, Finset.sum_pair (finNext_ne_self (by omega) t).symm] at hyr
  linarith

/-- Binary vertex characterization of `Q(C_n^2)` (Lemma 6.9): `charVec T` is a vertex of `Q(C_n^2)`
iff `T` has no two consecutive zeros and no three consecutive ones around `C_n`. -/
theorem cn2_binary_vertex_iff {n : Nat} (hn : 3 <= n) (T : Finset (Fin n)) :
    IsVertex (QPoly (circulantConsec n 2)) (charVec T) <->
      (forall j : Fin n, Membership.mem T j \/ Membership.mem T (finNext j)) /\
      (forall j : Fin n, Not (Membership.mem T j /\ Membership.mem T (finNext j) /\
        Membership.mem T (finNext (finNext j)))) := by
  rw [isVertex_QPoly_charVec_iff, isMinimalTransversal_iff_erase]
  have htr_iff : forall S : Finset (Fin n),
      IsTransversal (circulantConsec n 2) S <->
        forall j : Fin n, Membership.mem S j \/ Membership.mem S (finNext j) := fun S => by
    constructor
    . intro htr j
      cases htr j with | intro x hx =>
      rw [rowSupp_cn2_eq_pair hn j] at hx
      cases Finset.mem_inter.mp hx with | intro hpair hxS =>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
      rcases hpair with rfl | rfl
      . exact Or.inl hxS
      . exact Or.inr hxS
    . intro hcov j
      rw [rowSupp_cn2_eq_pair hn j]
      rcases hcov j with h1 | h2
      . exact Exists.intro j (Finset.mem_inter.mpr (And.intro (by simp) h1))
      . exact Exists.intro (finNext j) (Finset.mem_inter.mpr (And.intro (by simp) h2))
  rw [htr_iff T]
  constructor
  . intro h
    refine And.intro h.1 fun j h3 => ?_
    apply h.2 (finNext j) h3.2.1
    rw [htr_iff]
    intro t
    by_cases ht1 : t = finNext j
    . rw [ht1]; refine Or.inr (Finset.mem_erase.mpr (And.intro (finNext_ne_self (by omega) (finNext j)) h3.2.2))
    . by_cases ht2 : finNext t = finNext j
      . have htj : t = j := finNext_injective ht2
        rw [htj]; exact Or.inl (Finset.mem_erase.mpr (And.intro (finNext_ne_self (by omega) j).symm h3.1))
      . rcases h.1 t with h1 | h2
        . exact Or.inl (Finset.mem_erase.mpr (And.intro ht1 h1))
        . exact Or.inr (Finset.mem_erase.mpr (And.intro ht2 h2))
  . intro h
    refine And.intro h.1 fun p hp htr_er => ?_
    rw [htr_iff] at htr_er
    have hprev : Membership.mem T (finPrev p) := by
      rcases htr_er (finPrev p) with h1 | h2
      . exact (Finset.mem_erase.mp h1).2
      . rw [finNext_finPrev] at h2; exact absurd rfl (Finset.mem_erase.mp h2).1
    have hnext : Membership.mem T (finNext p) := by
      rcases htr_er p with h1 | h2
      . exact absurd rfl (Finset.mem_erase.mp h1).1
      . exact (Finset.mem_erase.mp h2).2
    have h3 := h.2 (finPrev p)
    rw [finNext_finPrev] at h3
    exact h3 (And.intro hprev (And.intro hp hnext))

/-- Sum of `charVec T j + charVec T (finNext j)` over all `j : Fin n` satisfies
`2 * T.card + |{00-edges}| = n + |{11-edges}|`. -/
private theorem cn2_edge_card_identity {n : Nat} (T : Finset (Fin n)) :
    2 * T.card +
      (Finset.univ.filter fun t : Fin n => Not (Membership.mem T t) /\ Not (Membership.mem T (finNext t))).card =
    n + (Finset.univ.filter fun t : Fin n => Membership.mem T t /\ Membership.mem T (finNext t)).card := by
  have h1 : Finset.sum (Finset.univ : Finset (Fin n)) (fun t => if Membership.mem T t then 1 else 0) = T.card := by
    rw [Finset.sum_boole]; simp
  have h2 : Finset.sum (Finset.univ : Finset (Fin n))
      (fun t => if Membership.mem T (finNext t) then 1 else 0) = T.card := by
    let e : Equiv (Fin n) (Fin n) := Equiv.mk finNext finPrev finPrev_finNext finNext_finPrev
    have hcomp := Equiv.sum_comp e (fun x : Fin n => if Membership.mem T x then (1 : Nat) else 0)
    change Finset.sum Finset.univ (fun t => if Membership.mem T (finNext t) then 1 else 0) = _ at hcomp
    rw [hcomp, h1]
  have hadd : Finset.sum (Finset.univ : Finset (Fin n))
      (fun t => (if Membership.mem T t then 1 else 0) + (if Membership.mem T (finNext t) then 1 else 0)) =
      2 * T.card := by
    rw [Finset.sum_add_distrib, h1, h2]; omega
  let S2 := Finset.univ.filter fun t : Fin n => Membership.mem T t /\ Membership.mem T (finNext t)
  let S0 := Finset.univ.filter fun t : Fin n => Not (Membership.mem T t) /\ Not (Membership.mem T (finNext t))
  have hsum_split : Finset.sum (Finset.univ : Finset (Fin n))
      (fun t => (if Membership.mem T t then 1 else 0) + (if Membership.mem T (finNext t) then 1 else 0) +
        (if Not (Membership.mem T t) /\ Not (Membership.mem T (finNext t)) then 1 else 0)) =
      n + S2.card := by
    calc Finset.sum Finset.univ _
        = Finset.sum Finset.univ
            (fun t => 1 + (if Membership.mem T t /\ Membership.mem T (finNext t) then 1 else 0)) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases h1 : Membership.mem T t <;> by_cases h2 : Membership.mem T (finNext t)
          . rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right (by intro hc; exact hc.1 h1),
                ite_eq_left (And.intro h1 h2)]
          . rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (by intro hc; exact hc.1 h1),
                ite_eq_right (by intro hc; exact h2 hc.2)]
          . rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (by intro hc; exact hc.2 h2),
                ite_eq_right (by intro hc; exact h1 hc.1)]
          . rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left (And.intro h1 h2),
                ite_eq_right (by intro hc; exact h1 hc.1)]
      _ = n + S2.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
              Finset.sum_boole]; simp [S2]
  rw [Finset.sum_add_distrib, hadd] at hsum_split
  have hS0 : Finset.sum (Finset.univ : Finset (Fin n))
      (fun t => if Not (Membership.mem T t) /\ Not (Membership.mem T (finNext t)) then 1 else 0) = S0.card := by
    rw [Finset.sum_boole]; simp [S0]
  rw [hS0] at hsum_split
  exact hsum_split

/-- For any transversal `T` of `C_n^2` (`3 <= n`), `2 * T.card = n + |{t | t in T /\ finNext t in T}|`. -/
theorem cn2_transversal_double_card {n : Nat} (hn : 3 <= n) {T : Finset (Fin n)}
    (htr : IsTransversal (circulantConsec n 2) T) :
    2 * T.card = n + (Finset.univ.filter fun t : Fin n => Membership.mem T t /\ Membership.mem T (finNext t)).card := by
  have h0 : (Finset.univ.filter fun t : Fin n =>
      Not (Membership.mem T t) /\ Not (Membership.mem T (finNext t))).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _ hc
    cases htr t with | intro x hx =>
    rw [rowSupp_cn2_eq_pair hn t] at hx
    cases Finset.mem_inter.mp hx with | intro hpair hxT =>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
    rcases hpair with rfl | rfl
    . exact hc.1 hxT
    . exact hc.2 hxT
  have hid := cn2_edge_card_identity T
  omega

/-- Lemma 6.9 (inline, zero external citations): for odd `n >= 3`, `f* = (1/2) * 1` is the unique
fractional vertex of `Q(C_n^2)`, every binary vertex `charVec T` satisfies `(n + 1) / 2 <= |T|`,
and `charVec T` is a vertex of `Q(C_n^2)` iff `T` has no two consecutive zeros and no three
consecutive ones. -/
theorem lemma69_cn2 {n : Nat} (hodd : Odd n) (hn : 3 <= n) :
    IsVertex (QPoly (circulantConsec n 2)) (fStar n) /\
    (forall v : Fin n -> Rat, IsVertex (QPoly (circulantConsec n 2)) v -> v = fStar n \/ IsBinary v) /\
    (forall T : Finset (Fin n), IsVertex (QPoly (circulantConsec n 2)) (charVec T) -> (n + 1) / 2 <= T.card) /\
    (forall T : Finset (Fin n), IsVertex (QPoly (circulantConsec n 2)) (charVec T) <->
      (forall j : Fin n, Membership.mem T j \/ Membership.mem T (finNext j)) /\
      (forall j : Fin n, Not (Membership.mem T j /\ Membership.mem T (finNext j) /\
        Membership.mem T (finNext (finNext j))))) := by
  refine And.intro (cn2_fStar_isVertex hodd hn)
    (And.intro (fun _ hv => cn2_vertex_eq_fStar_or_isBinary hn hv)
      (And.intro (fun T hT => ?_) (cn2_binary_vertex_iff hn)))
  have htr : IsTransversal (circulantConsec n 2) T := ((isVertex_QPoly_charVec_iff _ T).mp hT).1
  have h2 := cn2_transversal_double_card hn htr
  cases hodd with | intro m hm => omega

/-- The `k`-th core blocker `u_k` of `b(C_n^2)` (for odd `n >= 3`), whose unique consecutive pair
of ones is `{k, finNext k}`. -/
def coreBlocker (n : Nat) (k : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => cycDist k j = 0 \/ cycDist k j % 2 = 1

/-- Membership in `coreBlocker n k`. -/
theorem mem_coreBlocker_iff {n : Nat} (k j : Fin n) :
    Membership.mem (coreBlocker n k) j <-> cycDist k j = 0 \/ cycDist k j % 2 = 1 := by
  simp [coreBlocker]

/-- For odd `n >= 3`, `coreBlocker n k` hits every edge `t != k` with sum `1` and edge `k` with
sum `2`. -/
theorem coreBlocker_edge_sum {n : Nat} (hodd : Odd n) (hn : 3 <= n) (k t : Fin n) :
    charVec (coreBlocker n k) t + charVec (coreBlocker n k) (finNext t) =
      if t = k then 2 else 1 := by
  cases hodd with | intro m hm =>
  have hlt := cycDist_lt k t
  by_cases htk : t = k
  . rw [ite_eq_left htk, htk]
    have h1 : Membership.mem (coreBlocker n k) k := (mem_coreBlocker_iff k k).mpr (Or.inl (cycDist_self k))
    have h2 : Membership.mem (coreBlocker n k) (finNext k) := by
      rw [mem_coreBlocker_iff, cycDist_finNext, cycDist_self, ite_eq_right (by omega)]; right; omega
    rw [charVec_of_mem h1, charVec_of_mem h2]; norm_num
  . rw [ite_eq_right htk]
    have hpos : 0 < cycDist k t := Nat.pos_of_ne_zero fun h => htk ((cycDist_eq_zero_iff k t).mp h)
    by_cases hwrap : cycDist k t + 1 = n
    . have hnt_zero : cycDist k (finNext t) = 0 := by rw [cycDist_finNext, ite_eq_left hwrap]
      have ht_out : Not (Membership.mem (coreBlocker n k) t) := by
        rw [mem_coreBlocker_iff]; intro h; rcases h with h0 | h1 <;> omega
      have hnt_in : Membership.mem (coreBlocker n k) (finNext t) := (mem_coreBlocker_iff k _).mpr (Or.inl hnt_zero)
      rw [charVec_of_notMem ht_out, charVec_of_mem hnt_in]; norm_num
    . have hstep : cycDist k (finNext t) = cycDist k t + 1 := by rw [cycDist_finNext, ite_eq_right hwrap]
      by_cases hpar : cycDist k t % 2 = 1
      . have ht_in : Membership.mem (coreBlocker n k) t := (mem_coreBlocker_iff k t).mpr (Or.inr hpar)
        have hnt_out : Not (Membership.mem (coreBlocker n k) (finNext t)) := by
          rw [mem_coreBlocker_iff, hstep]; intro h; rcases h with h0 | h1 <;> omega
        rw [charVec_of_mem ht_in, charVec_of_notMem hnt_out]; norm_num
      . have ht_out : Not (Membership.mem (coreBlocker n k) t) := by
          rw [mem_coreBlocker_iff]; intro h; rcases h with h0 | h1 <;> omega
        have hnt_in : Membership.mem (coreBlocker n k) (finNext t) := by
          rw [mem_coreBlocker_iff, hstep]; right; omega
        rw [charVec_of_notMem ht_out, charVec_of_mem hnt_in]; norm_num

/-- Every `coreBlocker n k` is a minimal transversal of `C_n^2` of cardinality `(n + 1) / 2`. -/
theorem coreBlocker_isMinimalTransversal_and_card {n : Nat} (hodd : Odd n) (hn : 3 <= n) (k : Fin n) :
    IsMinimalTransversal (circulantConsec n 2) (coreBlocker n k) /\
    (coreBlocker n k).card = (n + 1) / 2 := by
  have hcov : forall j : Fin n, Membership.mem (coreBlocker n k) j \/ Membership.mem (coreBlocker n k) (finNext j) := by
    intro j
    have he := coreBlocker_edge_sum hodd hn k j
    by_cases h1 : Membership.mem (coreBlocker n k) j
    . exact Or.inl h1
    . by_cases h2 : Membership.mem (coreBlocker n k) (finNext j)
      . exact Or.inr h2
      . rw [charVec_of_notMem h1, charVec_of_notMem h2] at he
        by_cases hjk : j = k
        . rw [ite_eq_left hjk] at he; norm_num at he
        . rw [ite_eq_right hjk] at he; norm_num at he
  have hno3 : forall j : Fin n, Not (Membership.mem (coreBlocker n k) j /\
      Membership.mem (coreBlocker n k) (finNext j) /\
      Membership.mem (coreBlocker n k) (finNext (finNext j))) := by
    intro j h3
    have he1 := coreBlocker_edge_sum hodd hn k j
    have he2 := coreBlocker_edge_sum hodd hn k (finNext j)
    rw [charVec_of_mem h3.1, charVec_of_mem h3.2.1] at he1
    rw [charVec_of_mem h3.2.1, charVec_of_mem h3.2.2] at he2
    have hjk : j = k := by
      by_contra hne; rw [ite_eq_right hne] at he1; norm_num at he1
    have hnjk : finNext j = k := by
      by_contra hne; rw [ite_eq_right hne] at he2; norm_num at he2
    exact finNext_ne_self (by omega) j (hnjk.trans hjk.symm)
  have hmin : IsMinimalTransversal (circulantConsec n 2) (coreBlocker n k) :=
    (isVertex_QPoly_charVec_iff _ _).mp ((cn2_binary_vertex_iff hn _).mpr (And.intro hcov hno3))
  have hfilter : (Finset.univ.filter fun t : Fin n =>
      Membership.mem (coreBlocker n k) t /\ Membership.mem (coreBlocker n k) (finNext t)) = {k} := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have he := coreBlocker_edge_sum hodd hn k t
    constructor
    . intro h
      rw [charVec_of_mem h.1, charVec_of_mem h.2] at he
      by_contra hne; rw [ite_eq_right hne] at he; norm_num at he
    . intro h; subst h; rw [ite_eq_left rfl] at he
      by_cases h1 : Membership.mem (coreBlocker n t) t
      . by_cases h2 : Membership.mem (coreBlocker n t) (finNext t)
        . exact And.intro h1 h2
        . rw [charVec_of_mem h1, charVec_of_notMem h2] at he; norm_num at he
      . by_cases h2 : Membership.mem (coreBlocker n t) (finNext t)
        . rw [charVec_of_notMem h1, charVec_of_mem h2] at he; norm_num at he
        . rw [charVec_of_notMem h1, charVec_of_notMem h2] at he; norm_num at he
  have h2 := cn2_transversal_double_card hn hmin.1
  rw [hfilter, Finset.card_singleton] at h2
  cases hodd with | intro m hm => exact And.intro hmin (by omega)

/-- Exact midpoint identity for `Q(C_n^2)`: for odd `n >= 3` and every `k : Fin n`,
`f* + (1/2) * e_k = (1/2) * (u_k + u_{k - 1})`, with `u_k != u_{k - 1}`. -/
theorem coreBlocker_midpoint_identity {n : Nat} (hodd : Odd n) (hn : 3 <= n) (k : Fin n) :
    fStar n + HSMul.hSMul (1 / 2 : Rat) (basisVec k) =
      HSMul.hSMul (1 / 2 : Rat) (charVec (coreBlocker n k)) +
        HSMul.hSMul (1 / 2 : Rat) (charVec (coreBlocker n (finPrev k))) /\
    Ne (charVec (coreBlocker n k)) (charVec (coreBlocker n (finPrev k))) := by
  cases hodd with | intro m hm =>
  constructor
  . ext j
    simp only [fStar, basisVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hlt := cycDist_lt k j
    by_cases hjk : j = k
    . subst hjk
      rw [ite_eq_left rfl]
      have h1 : Membership.mem (coreBlocker n j) j := (mem_coreBlocker_iff j j).mpr (Or.inl (cycDist_self j))
      have h2 : Membership.mem (coreBlocker n (finPrev j)) j := by
        rw [mem_coreBlocker_iff, cycDist_finPrev_left, cycDist_self, ite_eq_right (by omega)]; right; omega
      rw [charVec_of_mem h1, charVec_of_mem h2]; norm_num
    . rw [ite_eq_right hjk]
      have hpos : 0 < cycDist k j := Nat.pos_of_ne_zero fun h => hjk ((cycDist_eq_zero_iff k j).mp h)
      by_cases hwrap : cycDist k j + 1 = n
      . have h1 : Not (Membership.mem (coreBlocker n k) j) := by
          rw [mem_coreBlocker_iff]; intro h; rcases h with h0 | h1 <;> omega
        have h2 : Membership.mem (coreBlocker n (finPrev k)) j := by
          rw [mem_coreBlocker_iff, cycDist_finPrev_left, ite_eq_left hwrap]; left; rfl
        rw [charVec_of_notMem h1, charVec_of_mem h2]; norm_num
      . have hstep : cycDist (finPrev k) j = cycDist k j + 1 := by
          rw [cycDist_finPrev_left, ite_eq_right hwrap]
        by_cases hpar : cycDist k j % 2 = 1
        . have h1 : Membership.mem (coreBlocker n k) j := (mem_coreBlocker_iff k j).mpr (Or.inr hpar)
          have h2 : Not (Membership.mem (coreBlocker n (finPrev k)) j) := by
            rw [mem_coreBlocker_iff, hstep]; intro h; rcases h with h0 | h1 <;> omega
          rw [charVec_of_mem h1, charVec_of_notMem h2]; norm_num
        . have h1 : Not (Membership.mem (coreBlocker n k) j) := by
            rw [mem_coreBlocker_iff]; intro h; rcases h with h0 | h1 <;> omega
          have h2 : Membership.mem (coreBlocker n (finPrev k)) j := by
            rw [mem_coreBlocker_iff, hstep]; right; omega
          rw [charVec_of_notMem h1, charVec_of_mem h2]; norm_num
  . intro heq
    have hpk := congrFun heq (finPrev k)
    have h1 : Not (Membership.mem (coreBlocker n k) (finPrev k)) := by
      rw [mem_coreBlocker_iff]
      have hd : cycDist k (finPrev k) = n - 1 := by
        have hstep := cycDist_finNext k (finPrev k)
        rw [finNext_finPrev, cycDist_self] at hstep
        by_cases hwr : cycDist k (finPrev k) + 1 = n
        . omega
        . rw [ite_eq_right hwr] at hstep; omega
      rw [hd]; intro h; rcases h with h0 | h1 <;> omega
    have h2 : Membership.mem (coreBlocker n (finPrev k)) (finPrev k) :=
      (mem_coreBlocker_iff _ _).mpr (Or.inl (cycDist_self _))
    rw [charVec_of_notMem h1, charVec_of_mem h2] at hpk; norm_num at hpk

/-- A minimal transversal `T` of `C_n^2` (`n >= 3` odd) has minimum cardinality `(n + 1) / 2` iff
`T = coreBlocker n k` for some `k : Fin n`. -/
theorem cn2_min_card_eq_coreBlocker {n : Nat} (hodd : Odd n) (hn : 3 <= n) (T : Finset (Fin n)) :
    (IsMinimalTransversal (circulantConsec n 2) T /\ T.card = (n + 1) / 2) <->
      exists k : Fin n, T = coreBlocker n k := by
  constructor
  . intro h
    have h2 := cn2_transversal_double_card hn h.1.1
    cases hodd with | intro m hm =>
    have hcard1 : (Finset.univ.filter fun t : Fin n =>
        Membership.mem T t /\ Membership.mem T (finNext t)).card = 1 := by
      omega
    cases Finset.card_eq_one.mp hcard1 with | intro k hk =>
    refine Exists.intro k ?_
    have hk_in : Membership.mem T k /\ Membership.mem T (finNext k) := by
      have hm_k : Membership.mem (Finset.univ.filter fun t : Fin n =>
          Membership.mem T t /\ Membership.mem T (finNext t)) k := by rw [hk]; simp
      exact (Finset.mem_filter.mp hm_k).2
    have hnot_double : forall t : Fin n, Ne t k -> Not (Membership.mem T t /\ Membership.mem T (finNext t)) := by
      intro t hne hboth
      have hm_t : Membership.mem (Finset.univ.filter fun x : Fin n =>
          Membership.mem T x /\ Membership.mem T (finNext x)) t :=
        Finset.mem_filter.mpr (And.intro (Finset.mem_univ t) hboth)
      rw [hk, Finset.mem_singleton] at hm_t; exact hne hm_t
    have hcov : forall j : Fin n, Membership.mem T j \/ Membership.mem T (finNext j) :=
      ((cn2_binary_vertex_iff hn T).mp ((isVertex_QPoly_charVec_iff _ T).mpr h.1)).1
    have hind : forall (d : Nat) (j : Fin n), d < n -> cycDist k j = d ->
        (Membership.mem T j <-> d = 0 \/ d % 2 = 1) := by
      intro d; induction d with
      | zero =>
        intro j _ hd
        have hjk : j = k := (cycDist_eq_zero_iff k j).mp hd
        subst hjk; exact Iff.intro (fun _ => Or.inl rfl) (fun _ => hk_in.1)
      | succ d ih =>
        intro j hlt hd
        cases d with
        | zero =>
          have hj_eq : j = finNext k := by
            apply cycDist_inj (a := k)
            rw [hd, cycDist_finNext, cycDist_self, ite_eq_right (by omega)]
          subst hj_eq; exact Iff.intro (fun _ => Or.inr (by omega)) (fun _ => hk_in.2)
        | succ d' =>
          let p : Fin n := finPrev j
          have hp_dist : cycDist k p = d' + 1 := by
            have hstep := cycDist_finNext k p
            rw [finNext_finPrev, hd] at hstep
            by_cases hwr : cycDist k p + 1 = n
            . rw [ite_eq_left hwr] at hstep; omega
            . rw [ite_eq_right hwr] at hstep; omega
          have hp_ne_k : Ne p k := fun hpk => by rw [hpk, cycDist_self] at hp_dist; omega
          have hih := ih p (by omega) hp_dist
          have hpair_cov := hcov p
          rw [finNext_finPrev] at hpair_cov
          have hpair_not := hnot_double p hp_ne_k
          rw [finNext_finPrev] at hpair_not
          constructor
          . intro hjT
            have hp_not : Not (Membership.mem T p) := fun hpT => hpair_not (And.intro hpT hjT)
            have hpar : Not (d' + 1 = 0 \/ (d' + 1) % 2 = 1) := fun hc => hp_not (hih.mpr hc)
            right; omega
          . intro hpar
            have hp_not : Not (Membership.mem T p) := fun hpT => by
              rcases hih.mp hpT with h0 | h1 <;> rcases hpar with h2 | h3 <;> omega
            exact hpair_cov.resolve_left hp_not
    ext j
    rw [mem_coreBlocker_iff]
    exact hind (cycDist k j) j (cycDist_lt k j) rfl
  . intro h; cases h with | intro k hk => subst hk; exact coreBlocker_isMinimalTransversal_and_card hodd hn k

/-- Exact adjacency of `fStar n` in `Q(C_n^2)` (odd `n >= 3`): `fStar n` is adjacent to `u` iff
`u = charVec (coreBlocker n k)` for some `k : Fin n`. -/
theorem cn2_fStar_adjacent_iff {n : Nat} (hodd : Odd n) (hn : 3 <= n) (u : Fin n -> Rat) :
    IsAdjacent (QPoly (circulantConsec n 2)) (fStar n) u <->
      exists k : Fin n, u = charVec (coreBlocker n k) := by
  have hf_vert := cn2_fStar_isVertex hodd hn
  constructor
  . intro hadj
    have hu_bin : IsBinary u := by
      rcases cn2_vertex_eq_fStar_or_isBinary hn hadj.2.2.1 with h | h
      . exact absurd h.symm hadj.1
      . exact h
    let T : Finset (Fin n) := supp u
    have hu_eq : u = charVec T := (charVec_supp_of_isBinary hu_bin).symm
    have hTmin : IsMinimalTransversal (circulantConsec n 2) T := by
      rw [<- isVertex_QPoly_charVec_iff, <- hu_eq]; exact hadj.2.2.1
    let Slack : Finset (Fin n) := Finset.univ.filter fun t : Fin n => Membership.mem T t /\ Membership.mem T (finNext t)
    have hSlack_le1 : Slack.card <= 1 := by
      by_contra hgt1
      have h2 : 1 < Slack.card := by omega
      cases Finset.one_lt_card.mp h2 with | intro t1 ht1 => cases ht1 with | intro ht1_mem ht2 =>
      cases ht2 with | intro t2 ht2' => cases ht2' with | intro ht2_mem hne12 =>
      let m : Fin n -> Rat := HSMul.hSMul (1 / 2 : Rat) (fStar n) + HSMul.hSMul (1 / 2 : Rat) u
      let d1 : Fin n -> Rat := fun j =>
        if 1 <= cycDist t1 j /\ cycDist t1 j <= cycDist t1 t2 then
          if cycDist t1 j % 2 = 0 then 1 else -1
        else 0
      have hd1_abs : forall j : Fin n, -1 <= d1 j /\ d1 j <= 1 := fun j => by
        simp only [d1]
        by_cases h1 : 1 <= cycDist t1 j /\ cycDist t1 j <= cycDist t1 t2
        . rw [ite_eq_left h1]
          by_cases h2 : cycDist t1 j % 2 = 0
          . rw [ite_eq_left h2]; norm_num
          . rw [ite_eq_right h2]; norm_num
        . rw [ite_eq_right h1]; norm_num
      have hd1_edge0 : forall t : Fin n, Ne t t1 -> Ne t t2 -> d1 t + d1 (finNext t) = 0 := fun t h1 h2 => by
        have hpos_t : 0 < cycDist t1 t := Nat.pos_of_ne_zero fun h => h1 ((cycDist_eq_zero_iff t1 t).mp h)
        have hne_dist : Ne (cycDist t1 t) (cycDist t1 t2) := fun h => h2 (cycDist_inj h)
        have hlt_t := cycDist_lt t1 t
        by_cases hlt_k : cycDist t1 t < cycDist t1 t2
        . have hstep : cycDist t1 (finNext t) = cycDist t1 t + 1 := by
            rw [cycDist_finNext, ite_eq_right (by have := cycDist_lt t1 t2; omega)]
          have hc1 : 1 <= cycDist t1 t /\ cycDist t1 t <= cycDist t1 t2 := And.intro (by omega) (by omega)
          have hc2 : 1 <= cycDist t1 (finNext t) /\ cycDist t1 (finNext t) <= cycDist t1 t2 := by rw [hstep]; omega
          simp only [d1, ite_eq_left hc1, ite_eq_left hc2, hstep]
          by_cases hp : cycDist t1 t % 2 = 0
          . rw [ite_eq_left hp, ite_eq_right (by omega : Not ((cycDist t1 t + 1) % 2 = 0))]; norm_num
          . rw [ite_eq_right hp, ite_eq_left (by omega : (cycDist t1 t + 1) % 2 = 0)]; norm_num
        . have hgt_k : cycDist t1 t2 < cycDist t1 t := by omega
          have hc1 : Not (1 <= cycDist t1 t /\ cycDist t1 t <= cycDist t1 t2) := by omega
          have hc2 : Not (1 <= cycDist t1 (finNext t) /\ cycDist t1 (finNext t) <= cycDist t1 t2) := by
            rw [cycDist_finNext]
            by_cases hwr : cycDist t1 t + 1 = n
            . rw [ite_eq_left hwr]; omega
            . rw [ite_eq_right hwr]; omega
          simp only [d1, ite_eq_right hc1, ite_eq_right hc2]; norm_num
      have hpm_mem : forall s : Rat, (s = 1 / 4 \/ s = -(1 / 4)) ->
          Membership.mem (QPoly (circulantConsec n 2)) (m + HSMul.hSMul s d1) := fun s hs => by
        rw [mem_QPoly_cn2_iff hn]
        have habs_s : -1 / 4 <= s /\ s <= 1 / 4 := by rcases hs with rfl | rfl <;> norm_num
        refine And.intro (fun j => ?_) (fun t => ?_)
        . simp only [m, fStar, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have huj : 0 <= u j := (isVertex_QPoly_mem_unitCube hadj.2.2.1 j).1
          have hdj := hd1_abs j
          rcases hs with rfl | rfl <;> linarith
        . simp only [m, fStar, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases htS : Membership.mem Slack t
          . have ht_in := (Finset.mem_filter.mp htS).2
            have hut : u t = 1 := by rw [hu_eq, charVec_of_mem ht_in.1]
            have hun : u (finNext t) = 1 := by rw [hu_eq, charVec_of_mem ht_in.2]
            have hdt := hd1_abs t; have hdn := hd1_abs (finNext t)
            rw [hut, hun]
            rcases hs with rfl | rfl <;> linarith
          . have ht1 : Ne t t1 := fun h => htS (by rw [h]; exact ht1_mem)
            have ht2 : Ne t t2 := fun h => htS (by rw [h]; exact ht2_mem)
            have hd0 := hd1_edge0 t ht1 ht2
            have hu_sum : 1 <= u t + u (finNext t) := ((mem_QPoly_cn2_iff hn u).mp hadj.2.2.1.1).2 t
            have : s * d1 t + s * d1 (finNext t) = 0 := by
              calc s * d1 t + s * d1 (finNext t) = s * (d1 t + d1 (finNext t)) := by ring
                _ = s * 0 := by rw [hd0]
                _ = 0 := mul_zero s
            linarith
      cases isAdjacent_exists_supporting hadj with | intro cf hcf => cases hcf with | intro df hdf =>
      cases hdf with | intro hval hEq =>
      have hm_seg : Membership.mem (convexHull Rat ({fStar n, u} : Set (Fin n -> Rat))) m :=
        mem_segment_iff.mpr (Exists.intro (1 / 2) (And.intro (by norm_num) (And.intro (by norm_num)
          (by ext j; simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring))))
      have hcm : dotProduct cf m = df := by
        have hm_in : Membership.mem {x | Membership.mem (QPoly (circulantConsec n 2)) x /\ dotProduct cf x = df} m := by
          rw [hEq]; exact hm_seg
        exact hm_in.2
      have hp1 := hval _ (hpm_mem (1 / 4) (Or.inl rfl))
      have hm1 := hval _ (hpm_mem (-(1 / 4)) (Or.inr rfl))
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hcm] at hp1 hm1
      have hcd1 : dotProduct cf d1 = 0 := by linarith
      have hp_seg : Membership.mem (convexHull Rat ({fStar n, u} : Set (Fin n -> Rat)))
          (m + HSMul.hSMul (1 / 4 : Rat) d1) := by
        rw [<- hEq]
        refine And.intro (hpm_mem (1 / 4) (Or.inl rfl)) ?_
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hcm, hcd1]; ring
      cases mem_segment_iff.mp hp_seg with | intro alpha ha => cases ha with | intro _ ha' =>
      cases ha' with | intro _ hseg_eq =>
      have h_at_t1 := congrFun hseg_eq t1
      have h_at_t2 := congrFun hseg_eq t2
      have hdt1 : d1 t1 = 0 := by simp only [d1, cycDist_self]; rw [ite_eq_right (by omega)]
      have hdt2_ne : Ne (d1 t2) 0 := by
        have hpos : 0 < cycDist t1 t2 := Nat.pos_of_ne_zero fun h => hne12 ((cycDist_eq_zero_iff t1 t2).mp h).symm
        simp only [d1, ite_eq_left (And.intro (by omega : 1 <= cycDist t1 t2) (le_refl (cycDist t1 t2)))]
        by_cases hp : cycDist t1 t2 % 2 = 0
        . rw [ite_eq_left hp]; norm_num
        . rw [ite_eq_right hp]; norm_num
      have hut1 : u t1 = 1 := by rw [hu_eq, charVec_of_mem (Finset.mem_filter.mp ht1_mem).2.1]
      simp only [m, fStar, hdt1, hut1, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h_at_t1
      have halpha : alpha = 1 / 2 := by linarith
      simp only [m, fStar, halpha, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h_at_t2
      exact hdt2_ne (by linarith)
    have h2 := cn2_transversal_double_card hn hTmin.1
    cases hodd with | intro m hm =>
    have hcard_eq : T.card = (n + 1) / 2 := by change 2 * T.card = n + Slack.card at h2; omega
    cases (cn2_min_card_eq_coreBlocker (Exists.intro m hm) hn T).mp (And.intro hTmin hcard_eq) with | intro k hk =>
    exact Exists.intro k (by rw [hu_eq, hk])
  . intro h; cases h with | intro k hk =>
    subst hk
    have hk_mc := coreBlocker_isMinimalTransversal_and_card hodd hn k
    have hu_vert : IsVertex (QPoly (circulantConsec n 2)) (charVec (coreBlocker n k)) :=
      (isVertex_QPoly_charVec_iff _ _).mpr hk_mc.1
    have hne : Ne (fStar n) (charVec (coreBlocker n k)) := by
      intro heq
      have h0 := congrFun heq k
      have hk_in : Membership.mem (coreBlocker n k) k := (mem_coreBlocker_iff k k).mpr (Or.inl (cycDist_self k))
      rw [charVec_of_mem hk_in] at h0; norm_num [fStar] at h0
    let Sedge : Finset (Fin n) := Finset.univ.erase k
    let cf : Fin n -> Rat := fun j => -(Finset.sum Sedge (fun t => charVec (rowSupp (circulantConsec n 2) t) j))
    let df : Rat := -((n - 1 : Nat) : Rat)
    have hcf_dot : forall x : Fin n -> Rat, dotProduct cf x =
        -(Finset.sum Sedge (fun t => x t + x (finNext t))) := fun x => by
      unfold cf dotProduct
      simp only [neg_mul, Finset.sum_neg_distrib]
      congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      change dotProduct (charVec (rowSupp (circulantConsec n 2) t)) x = x t + x (finNext t)
      rw [dotProduct_charVec_left, rowSupp_cn2_eq_pair hn t, Finset.sum_pair (finNext_ne_self (by omega) t).symm]
    have hSedge_card : Sedge.card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    have hval : forall x, Membership.mem (QPoly (circulantConsec n 2)) x -> dotProduct cf x <= df := fun x hx => by
      rw [hcf_dot]; unfold df
      have hsum : ((n - 1 : Nat) : Rat) <= Finset.sum Sedge (fun t => x t + x (finNext t)) := by
        calc ((n - 1 : Nat) : Rat) = Finset.sum Sedge (fun _ => (1 : Rat)) := by
              rw [Finset.sum_const, hSedge_card, nsmul_eq_mul, mul_one]
          _ <= _ := Finset.sum_le_sum fun t _ => ((mem_QPoly_cn2_iff hn x).mp hx).2 t
      linarith
    have hseg_sub : Set.Subset (convexHull Rat ({fStar n, charVec (coreBlocker n k)} : Set (Fin n -> Rat)))
        (QPoly (circulantConsec n 2)) :=
      convexHull_min (by rintro z (rfl | rfl); exact hf_vert.1; exact hu_vert.1) (setCoverLinSys _).poly_convex
    refine And.intro hne (And.intro hf_vert (And.intro hu_vert (And.intro hseg_sub
      (Or.inr (Exists.intro cf (Exists.intro df (And.intro hval ?_)))))))
    ext x; simp only [Set.mem_ofPred_eq, mem_segment_iff]
    constructor
    . intro hseg
      cases hseg with | intro s hs => cases hs with | intro hs0 hs' => cases hs' with | intro hs1 hx_eq =>
      subst hx_eq
      refine And.intro ((setCoverLinSys _).poly_convex hf_vert.1 hu_vert.1 hs0 (by linarith) (by ring)) ?_
      rw [hcf_dot]; unfold df
      have hsum : Finset.sum Sedge (fun t =>
          (HSMul.hSMul s (fStar n) + HSMul.hSMul (1 - s) (charVec (coreBlocker n k))) t +
          (HSMul.hSMul s (fStar n) + HSMul.hSMul (1 - s) (charVec (coreBlocker n k))) (finNext t)) =
          ((n - 1 : Nat) : Rat) := by
        calc _ = Finset.sum Sedge (fun _ => (1 : Rat)) := by
              refine Finset.sum_congr rfl fun t ht => ?_
              have htk : Ne t k := (Finset.mem_erase.mp ht).1
              have he := coreBlocker_edge_sum hodd hn k t
              rw [ite_eq_right htk] at he
              simp only [fStar, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              calc s * (1 / 2) + (1 - s) * charVec (coreBlocker n k) t +
                    (s * (1 / 2) + (1 - s) * charVec (coreBlocker n k) (finNext t))
                  = s + (1 - s) * (charVec (coreBlocker n k) t + charVec (coreBlocker n k) (finNext t)) := by ring
                _ = 1 := by rw [he]; ring
          _ = ((n - 1 : Nat) : Rat) := by rw [Finset.sum_const, hSedge_card, nsmul_eq_mul, mul_one]
      rw [hsum]
    . intro hpair
      cases hpair with | intro hxQ hcfx =>
      have hx_iff := (mem_QPoly_cn2_iff hn x).mp hxQ
      have htight : forall t : Fin n, Ne t k -> x t + x (finNext t) = 1 := fun t htk => by
        by_contra hne1
        have ht_mem : Membership.mem Sedge t := Finset.mem_erase.mpr (And.intro htk (Finset.mem_univ t))
        have hgt := Finset.sum_lt_sum (fun i _ => hx_iff.2 i)
          (Exists.intro t (And.intro ht_mem (lt_of_le_of_ne (hx_iff.2 t) (Ne.symm hne1))))
        rw [Finset.sum_const, hSedge_card, nsmul_eq_mul, mul_one] at hgt
        rw [hcf_dot] at hcfx; unfold df at hcfx; linarith
      -- Propagate from `k` backward around the cycle: `x j = x k` on `coreBlocker n k`, `1 - x k` outside.
      have hprop : forall (d : Nat) (j : Fin n), d < n -> cycDist k j = d ->
          x j = if d = 0 \/ d % 2 = 1 then x k else 1 - x k := by
        -- Backward induction from `d = n - 1` down to `d = 1`!
        have hbwd : forall (r : Nat) (j : Fin n), r < n - 1 -> cycDist k j = n - 1 - r ->
            x j = if (n - 1 - r) % 2 = 1 then x k else 1 - x k := by
          intro r; induction r with
          | zero =>
            intro j _ hd
            have hne_jk : Ne j k := fun h => by rw [h, cycDist_self] at hd; omega
            have hnj : finNext j = k := by
              apply (cycDist_eq_zero_iff k (finNext j)).mp
              rw [cycDist_finNext, ite_eq_left (by omega)]
            have ht := htight j hne_jk; rw [hnj] at ht
            cases hodd with | intro m hm =>
            rw [ite_eq_right (by omega : Not ((n - 1 - 0) % 2 = 1))]; linarith
          | succ r ih =>
            intro j hr hd
            have hne_jk : Ne j k := fun h => by rw [h, cycDist_self] at hd; omega
            have hnj_dist : cycDist k (finNext j) = n - 1 - r := by
              rw [cycDist_finNext, ite_eq_right (by omega)]; omega
            have hih := ih (finNext j) (by omega) hnj_dist
            have ht := htight j hne_jk
            by_cases hp : (n - 1 - (r + 1)) % 2 = 1
            . rw [ite_eq_left hp]; rw [ite_eq_right (by omega : Not ((n - 1 - r) % 2 = 1))] at hih; linarith
            . rw [ite_eq_right hp]; rw [ite_eq_left (by omega : (n - 1 - r) % 2 = 1)] at hih; linarith
        intro d j hd_lt hd
        by_cases hd0 : d = 0
        . have hjk : j = k := (cycDist_eq_zero_iff k j).mp (by omega)
          rw [hjk, ite_eq_left (Or.inl hd0)]
        . have hres := hbwd (n - 1 - d) j (by omega) (by omega)
          have hsub : n - 1 - (n - 1 - d) = d := by omega
          rw [hsub] at hres
          by_cases hp : d % 2 = 1
          . rw [ite_eq_left (Or.inr hp)]; rw [ite_eq_left hp] at hres; exact hres
          . rw [ite_eq_right (by intro hc; rcases hc with h | h <;> omega)]; rw [ite_eq_right hp] at hres; exact hres
      have hxk_ge : (1 / 2 : Rat) <= x k := by
        have hnk := hprop 1 (finNext k) (by omega) (by rw [cycDist_finNext, cycDist_self, ite_eq_right (by omega)])
        rw [ite_eq_left (Or.inr (by omega))] at hnk
        have hk2 := hx_iff.2 k; rw [hnk] at hk2; linarith
      have hxk_le : x k <= 1 := by
        have hpk_dist : cycDist k (finPrev k) = n - 1 := by
          have hst := cycDist_finNext k (finPrev k); rw [finNext_finPrev, cycDist_self] at hst
          by_cases hwr : cycDist k (finPrev k) + 1 = n
          . omega
          . rw [ite_eq_right hwr] at hst; omega
        have hpk := hprop (n - 1) (finPrev k) (by omega) hpk_dist
        cases hodd with | intro m hm =>
        rw [ite_eq_right (by intro hc; rcases hc with h | h <;> omega)] at hpk
        linarith [hx_iff.1 (finPrev k)]
      refine Exists.intro (2 - 2 * x k) (And.intro (by linarith) (And.intro (by linarith) ?_))
      ext j
      have hxj := hprop (cycDist k j) j (cycDist_lt k j) rfl
      simp only [fStar, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hmem : Membership.mem (coreBlocker n k) j
      . rw [charVec_of_mem hmem]; rw [mem_coreBlocker_iff] at hmem
        rw [ite_eq_left hmem] at hxj; linarith
      . rw [charVec_of_notMem hmem]; rw [mem_coreBlocker_iff] at hmem
        rw [ite_eq_right hmem] at hxj; linarith

/-- Theorem 6.3(e) for `C_n^2` (odd `n >= 3`, proved inline with zero external citations):
`Q(C_n^2) cap {x | (n + 1)/2 <= 1 . x} = Q*(C_n^2)`. -/
theorem cn2_cut_eq_QStarPoly {n : Nat} (hodd : Odd n) (hn : 3 <= n) :
    Inter.inter (QPoly (circulantConsec n 2)) {x | (((n + 1) / 2 : Nat) : Rat) <= dotProduct (onesVec n) x} =
      QStarPoly (circulantConsec n 2) := by
  let s : Rat := (((n + 1) / 2 : Nat) : Rat)
  let Pcut := Inter.inter (QPoly (circulantConsec n 2)) {x | s <= dotProduct (onesVec n) x}
  let Scut := cutLinSys (setCoverLinSys (circulantConsec n 2)) (onesVec n) s
  have hScut_poly : Scut.poly = Pcut := cutLinSys_poly (setCoverLinSys (circulantConsec n 2)) (onesVec n) s
  have hScut_rec : Scut.recCone = nonnegOrthant n :=
    cutLinSys_recCone_eq_nonnegOrthant (setCoverLinSys (circulantConsec n 2))
      (setCoverLinSys_recCone_eq_nonnegOrthant (circulantConsec n 2)) (onesVec n) (fun _ => by norm_num [onesVec]) s
  have hQstar_sub : Set.Subset (QStarPoly (circulantConsec n 2)) Pcut := by
    intro x hx
    refine And.intro (QStarPoly_subset_QPoly (circulantConsec n 2) hx) ?_
    cases hx with | intro y hy' => cases hy' with | intro hy hmu' =>
    cases hmu' with | intro mu hmu'' => cases hmu'' with | intro hmu heq =>
    subst heq
    have hconv : Convex Rat {z : Fin n -> Rat | s <= dotProduct (onesVec n) z} := by
      intro u hu v hv a b ha hb hab
      show s <= dotProduct (onesVec n) (HSMul.hSMul a u + HSMul.hSMul b v)
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left hu ha
      have h2 := mul_le_mul_of_nonneg_left hv hb
      calc s = (a + b) * s := by rw [hab, one_mul]
        _ = a * s + b * s := by ring
        _ <= _ := add_le_add h1 h2
    have hy_ge : s <= dotProduct (onesVec n) y := by
      refine convexHull_min ?_ hconv hy
      intro u hu; cases hu with | intro T hT =>
      show s <= dotProduct (onesVec n) u
      rw [hT.2, dotProduct_onesVec_charVec]
      have hcard := (lemma69_cn2 hodd hn).2.2.1 T ((isVertex_QPoly_charVec_iff _ T).mpr hT.1)
      dsimp only [s]; exact_mod_cast hcard
    have hmu_ge : 0 <= dotProduct (onesVec n) mu :=
      Finset.sum_nonneg fun j _ => by simp only [onesVec, one_mul]; exact hmu j
    show s <= dotProduct (onesVec n) (y + mu)
    rw [dotProduct_add]; linarith
  refine Set.Subset.antisymm ?_ hQstar_sub
  have hne : Scut.poly.Nonempty := by
    rw [hScut_poly]
    let k0 : Fin n := Fin.mk 0 (by omega)
    have hm := (coreBlocker_isMinimalTransversal_and_card hodd hn k0).1
    exact Exists.intro (charVec (coreBlocker n k0)) (hQstar_sub (charVec_mem_QStarPoly_of_isTransversal hm.1))
  have hpt : IsPointed Scut := by
    intro y _ hB
    have h1 : Membership.mem Scut.recCone y := And.intro (by ext i; exact Fin.elim0 i) fun i => le_of_eq (congrFun hB i)
    have h2 : Membership.mem Scut.recCone (-y) := And.intro (by ext i; exact Fin.elim0 i) fun i => by
      have hBi : Matrix.mulVec Scut.B y i = 0 := congrFun hB i
      rw [Matrix.mulVec_neg, Pi.neg_apply, hBi, neg_zero]
    rw [hScut_rec] at h1 h2
    ext j; have := h1 j; have := h2 j; simp only [Pi.neg_apply, Pi.zero_apply] at *; linarith
  have hmw := pointed_polyhedron_eq_conv_vertices_add_rec Scut hpt hne
  rw [Scut.recSet_eq_recCone hne, hScut_rec, hScut_poly] at hmw
  change Set.Subset Pcut (QStarPoly (circulantConsec n 2))
  rw [hmw]
  intro x hx
  cases hx with | intro y hy' => cases hy' with | intro hy hmu' =>
  cases hmu' with | intro mu hmu'' => cases hmu'' with | intro hmu heq =>
  subst heq
  have hy_star : Membership.mem (QStarPoly (circulantConsec n 2)) y := by
    refine convexHull_min ?_ (QStarPoly_convex (circulantConsec n 2)) hy
    intro v hv
    have hf_dot : dotProduct (onesVec n) (fStar n) = (n : Rat) / 2 := by
      rw [dotProduct_onesVec]; simp only [fStar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hs_val : 2 * s = (n : Rat) + 1 := by
      cases hodd with | intro m hm =>
      have hdiv : (n + 1) / 2 = m + 1 := by omega
      unfold s; rw [hdiv]; push_cast; rw [hm]; push_cast; ring
    have hf_lt : dotProduct (onesVec n) (fStar n) < s := by linarith
    rcases prop65_halfspace_cut (setCoverLinSys (circulantConsec n 2))
        (setCoverLinSys_recCone_eq_nonnegOrthant (circulantConsec n 2))
        (onesVec n) (fun _ => by norm_num [onesVec]) s hv with
        h1 | h2 | h3
    . rcases cn2_vertex_eq_fStar_or_isBinary hn h1.1 with rfl | hbin
      . linarith
      . have htr : IsTransversal (circulantConsec n 2) (supp v) := by
          rw [<- charVec_mem_QPoly_iff, charVec_supp_of_isBinary hbin]; exact h1.1.1
        rw [<- charVec_supp_of_isBinary hbin]
        exact charVec_mem_QStarPoly_of_isTransversal htr
    . exfalso
      cases h2 with | intro w hw => cases hw with | intro w' hw' => cases hw' with | intro alpha ha =>
      have hw'_f : w' = fStar n := by
        rcases cn2_vertex_eq_fStar_or_isBinary hn ha.1.2.2.1 with h | hbin
        . exact h
        . exfalso
          have hcard := (lemma69_cn2 hodd hn).2.2.1 (supp w')
            (by rw [charVec_supp_of_isBinary hbin]; exact ha.1.2.2.1)
          have hdot : dotProduct (onesVec n) w' = ((supp w').card : Rat) := by
            conv_lhs => rw [<- charVec_supp_of_isBinary hbin]
            exact dotProduct_onesVec_charVec (supp w')
          have hge : s <= dotProduct (onesVec n) w' := by rw [hdot]; dsimp only [s]; exact_mod_cast hcard
          linarith [ha.2.2.1]
      rw [hw'_f] at ha
      have hadj_symm : IsAdjacent (QPoly (circulantConsec n 2)) (fStar n) w := by
        have hpair : ({w, fStar n} : Set (Fin n -> Rat)) = {fStar n, w} := Set.pair_comm w (fStar n)
        exact And.intro ha.1.1.symm (And.intro ha.1.2.2.1 (And.intro ha.1.2.1 (by rw [<- hpair]; exact ha.1.2.2.2)))
      cases (cn2_fStar_adjacent_iff hodd hn w).mp hadj_symm with | intro k hk =>
      rw [hk, dotProduct_onesVec_charVec, (coreBlocker_isMinimalTransversal_and_card hodd hn k).2] at ha
      linarith [ha.2.1]
    . exfalso
      cases h3 with | intro w hw => cases hw with | intro beta hb => cases hb with | intro h hh =>
      have hw_f : w = fStar n := by
        rcases cn2_vertex_eq_fStar_or_isBinary hn hh.1 with heq | hbin
        . exact heq
        . exfalso
          have hcard := (lemma69_cn2 hodd hn).2.2.1 (supp w)
            (by rw [charVec_supp_of_isBinary hbin]; exact hh.1)
          have hdot : dotProduct (onesVec n) w = ((supp w).card : Rat) := by
            conv_lhs => rw [<- charVec_supp_of_isBinary hbin]
            exact dotProduct_onesVec_charVec (supp w)
          have hge : s <= dotProduct (onesVec n) w := by rw [hdot]; dsimp only [s]; exact_mod_cast hcard
          linarith [hh.2.2.2.1]
      have hdot_v := hh.2.2.2.2.1
      rw [hh.2.2.2.2.2, hw_f, dotProduct_add, dotProduct_smul, smul_eq_mul, hf_dot] at hdot_v
      have hdot_eh : dotProduct (onesVec n) (basisVec h) = 1 := by
        rw [dotProduct_comm, dotProduct_basisVec_left]; rfl
      rw [hdot_eh, mul_one] at hdot_v
      have hbeta : beta = 1 / 2 := by linarith
      have hmid := coreBlocker_midpoint_identity hodd hn h
      have hv_mid : v = HSMul.hSMul (1 / 2 : Rat) (charVec (coreBlocker n h)) +
          HSMul.hSMul (1 / 2 : Rat) (charVec (coreBlocker n (finPrev h))) := by
        rw [hh.2.2.2.2.2, hw_f, hbeta]; exact hmid.1
      have hu1_in : Membership.mem Pcut (charVec (coreBlocker n h)) :=
        hQstar_sub (charVec_mem_QStarPoly_of_isTransversal (coreBlocker_isMinimalTransversal_and_card hodd hn h).1.1)
      have hu2_in : Membership.mem Pcut (charVec (coreBlocker n (finPrev h))) :=
        hQstar_sub (charVec_mem_QStarPoly_of_isTransversal
          (coreBlocker_isMinimalTransversal_and_card hodd hn (finPrev h)).1.1)
      exact not_isVertex_of_midpoint hu1_in hu2_in hmid.2 hv_mid hv
  exact QStarPoly_upMonotone hy_star fun j => by simp only [Pi.add_apply]; linarith [hmu j]

/-- Lemma 6.7(a): whenever `Q(A) cap {1 . x >= s} = Q*(A)`, two binary vertices `v, v'` of
`Q(A)` with `max(v . 1, v' . 1) > s` are adjacent in `Q(A)` iff they are adjacent in `Q*(A)`. -/
theorem lemma67_a {m n : Nat} {A : BinMat m n} {s : Rat}
    (hcut : Inter.inter (QPoly A) {x | s <= dotProduct (onesVec n) x} = QStarPoly A)
    {v v' : Fin n -> Rat} (hv : IsVertex (QPoly A) v) (hv' : IsVertex (QPoly A) v')
    (hvs : s <= dotProduct (onesVec n) v) (hv's : s <= dotProduct (onesVec n) v')
    (hmax : s < dotProduct (onesVec n) v \/ s < dotProduct (onesVec n) v') :
    IsAdjacent (QPoly A) v v' <-> IsAdjacent (QStarPoly A) v v' := by
  rw [<- hcut]
  rcases hmax with h1 | h2
  . exact (isAdjacent_cut_iff_of_strict (setCoverLinSys A) (onesVec n) s hv hv' h1 hv's).symm
  . have hsymm : forall (P : Set (Fin n -> Rat)), IsAdjacent P v v' <-> IsAdjacent P v' v := fun P => by
      have hp : ({v, v'} : Set (Fin n -> Rat)) = {v', v} := Set.pair_comm v v'
      exact Iff.intro
        (fun h => And.intro h.1.symm (And.intro h.2.2.1 (And.intro h.2.1 (by rw [<- hp]; exact h.2.2.2))))
        (fun h => And.intro h.1.symm (And.intro h.2.2.1 (And.intro h.2.1 (by rw [hp]; exact h.2.2.2))))
    rw [hsymm (QPoly A), hsymm (Inter.inter (QPoly A) {x | s <= dotProduct (onesVec n) x})]
    exact (isAdjacent_cut_iff_of_strict (setCoverLinSys A) (onesVec n) s hv' hv h2 hvs).symm

/-- Lemma 6.7(b) for `C_n^2` (odd `n >= 3`): any two distinct core-blocker vertices `u_{k1}, u_{k2}`
are always adjacent in `Q*(C_n^2)`, and are adjacent in `Q(C_n^2)` iff their supports do not cover
all of `Fin n`. -/
theorem lemma67_cn2_b {n : Nat} (hodd : Odd n) (hn : 3 <= n) {k1 k2 : Fin n} (hne : Ne k1 k2) :
    IsAdjacent (QStarPoly (circulantConsec n 2))
      (charVec (coreBlocker n k1)) (charVec (coreBlocker n k2)) /\
    (IsAdjacent (QPoly (circulantConsec n 2))
      (charVec (coreBlocker n k1)) (charVec (coreBlocker n k2)) <->
      Ne (Union.union (coreBlocker n k1) (coreBlocker n k2)) Finset.univ) := by
  let B1 := coreBlocker n k1
  let B2 := coreBlocker n k2
  let v1 := charVec B1
  let v2 := charVec B2
  have hm1 := coreBlocker_isMinimalTransversal_and_card hodd hn k1
  have hm2 := coreBlocker_isMinimalTransversal_and_card hodd hn k2
  have hv1Q : IsVertex (QPoly (circulantConsec n 2)) v1 := (isVertex_QPoly_charVec_iff _ B1).mpr hm1.1
  have hv2Q : IsVertex (QPoly (circulantConsec n 2)) v2 := (isVertex_QPoly_charVec_iff _ B2).mpr hm2.1
  have hv1S : IsVertex (QStarPoly (circulantConsec n 2)) v1 :=
    (isVertex_QStarPoly_iff _ v1).mpr (Exists.intro B1 (And.intro hm1.1 rfl))
  have hv2S : IsVertex (QStarPoly (circulantConsec n 2)) v2 :=
    (isVertex_QStarPoly_iff _ v2).mpr (Exists.intro B2 (And.intro hm2.1 rfl))
  have hne_v : Ne v1 v2 := by
    intro heq
    have hB : B1 = B2 := charVec_injective heq
    have h1 := coreBlocker_edge_sum hodd hn k1 k1
    have h2 := coreBlocker_edge_sum hodd hn k2 k1
    rw [ite_eq_left rfl] at h1; rw [ite_eq_right hne] at h2
    change v1 k1 + v1 (finNext k1) = 2 at h1
    change v2 k1 + v2 (finNext k1) = 1 at h2
    rw [heq] at h1; linarith
  have hadj_star : IsAdjacent (QStarPoly (circulantConsec n 2)) v1 v2 := by
    rw [prop25_QStarPoly (circulantConsec n 2) hne_v hv1S hv2S]
    intro l lam us hlam hsum hus hle i
    have hu_card : forall r : Fin l, (((n + 1) / 2 : Nat) : Rat) <= dotProduct (onesVec n) (us r) := fun r => by
      cases (isVertex_QStarPoly_iff _ (us r)).mp (hus r) with | intro Tr hTr =>
      rw [hTr.2, dotProduct_onesVec_charVec]
      exact_mod_cast (lemma69_cn2 hodd hn).2.2.1 Tr ((isVertex_QPoly_charVec_iff _ Tr).mpr hTr.1)
    let y : Fin n -> Rat := Finset.sum Finset.univ (fun r => HSMul.hSMul (lam r) (us r))
    have hy_dot_le : dotProduct (onesVec n) y <= (((n + 1) / 2 : Nat) : Rat) := by
      rw [dotProduct_onesVec]
      calc Finset.sum Finset.univ (fun j => y j)
          <= Finset.sum Finset.univ (fun j => (1 / 2 : Rat) * (v1 j + v2 j)) := Finset.sum_le_sum fun j _ => hle j
        _ = (1 / 2 : Rat) * (dotProduct (onesVec n) v1 + dotProduct (onesVec n) v2) := by
            rw [dotProduct_onesVec, dotProduct_onesVec, <- Finset.mul_sum, Finset.sum_add_distrib]
        _ = (((n + 1) / 2 : Nat) : Rat) := by
            rw [dotProduct_onesVec_charVec, dotProduct_onesVec_charVec, hm1.2, hm2.2]; ring
    have hy_dot_ge : (((n + 1) / 2 : Nat) : Rat) <= dotProduct (onesVec n) y := by
      simp only [y, dotProduct_sum_smul]
      calc (((n + 1) / 2 : Nat) : Rat) = Finset.sum Finset.univ (fun r => lam r * (((n + 1) / 2 : Nat) : Rat)) := by
            rw [<- Finset.sum_mul, hsum, one_mul]
        _ <= _ := Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hu_card r) (le_of_lt (hlam r))
    have hu_eq_s : forall r : Fin l, dotProduct (onesVec n) (us r) = (((n + 1) / 2 : Nat) : Rat) := fun r => by
      by_contra hne_s
      have hgt := Finset.sum_lt_sum
        (fun j _ => mul_le_mul_of_nonneg_left (hu_card j) (le_of_lt (hlam j)))
        (Exists.intro r (And.intro (Finset.mem_univ r)
          (mul_lt_mul_of_pos_left (lt_of_le_of_ne (hu_card r) (Ne.symm hne_s)) (hlam r))))
      rw [<- Finset.sum_mul, hsum, one_mul] at hgt
      have : dotProduct (onesVec n) y = Finset.sum Finset.univ (fun j => lam j * dotProduct (onesVec n) (us j)) := by
        simp only [y, dotProduct_sum_smul]
      linarith
    have hy_eq : forall j : Fin n, y j = (1 / 2 : Rat) * (v1 j + v2 j) := fun j => by
      by_contra hne_j
      have hlt := Finset.sum_lt_sum (fun c _ => hle c)
        (Exists.intro j (And.intro (Finset.mem_univ j) (lt_of_le_of_ne (hle j) hne_j)))
      have hrhs : Finset.sum Finset.univ (fun c => (1 / 2 : Rat) * (v1 c + v2 c)) = (((n + 1) / 2 : Nat) : Rat) := by
        rw [<- Finset.mul_sum, Finset.sum_add_distrib, <- dotProduct_onesVec, <- dotProduct_onesVec,
            dotProduct_onesVec_charVec, dotProduct_onesVec_charVec, hm1.2, hm2.2]; ring
      rw [<- dotProduct_onesVec] at hlt; linarith
    cases (isVertex_QStarPoly_iff _ (us i)).mp (hus i) with | intro Ti hTi =>
    have hTi_card : Ti.card = (n + 1) / 2 := by
      have hdi := hu_eq_s i; rw [hTi.2, dotProduct_onesVec_charVec] at hdi; exact_mod_cast hdi
    cases (cn2_min_card_eq_coreBlocker hodd hn Ti).mp (And.intro hTi.1 hTi_card) with | intro ki hki =>
    have hki_in : ki = k1 \/ ki = k2 := by
      by_contra hnot
      have h1 : Ne ki k1 := fun h => hnot (Or.inl h)
      have h2 : Ne ki k2 := fun h => hnot (Or.inr h)
      have hsum_ki : y ki + y (finNext ki) = 1 := by
        rw [hy_eq ki, hy_eq (finNext ki)]
        have he1 := coreBlocker_edge_sum hodd hn k1 ki; rw [ite_eq_right h1] at he1
        have he2 := coreBlocker_edge_sum hodd hn k2 ki; rw [ite_eq_right h2] at he2
        change v1 ki + v1 (finNext ki) = 1 at he1
        change v2 ki + v2 (finNext ki) = 1 at he2
        linarith
      have hge_r : forall r : Fin l, 1 <= us r ki + us r (finNext ki) := fun r =>
        ((mem_QPoly_cn2_iff hn (us r)).mp (QStarPoly_subset_QPoly _ (hus r).1)).2 ki
      have hgt_i : 1 < us i ki + us i (finNext ki) := by
        rw [hTi.2, hki]
        have he := coreBlocker_edge_sum hodd hn ki ki; rw [ite_eq_left rfl] at he; linarith
      have hlt := Finset.sum_lt_sum
        (fun r _ => mul_le_mul_of_nonneg_left (hge_r r) (le_of_lt (hlam r)))
        (Exists.intro i (And.intro (Finset.mem_univ i) (mul_lt_mul_of_pos_left hgt_i (hlam i))))
      rw [<- Finset.sum_mul, hsum, one_mul] at hlt
      have hylhs : y ki + y (finNext ki) = Finset.sum Finset.univ (fun r => lam r * (us r ki + us r (finNext ki))) := by
        simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, <- Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
      linarith
    rcases hki_in with rfl | rfl
    . exact Or.inl (by rw [hTi.2, hki])
    . exact Or.inr (by rw [hTi.2, hki])
  refine And.intro hadj_star ?_
  constructor
  . intro hadjQ huniv
    have hc := (prop25_QPoly (circulantConsec n 2) hne_v hv1Q hv2Q).mp hadjQ
    have hle : forall j : Fin n, (Finset.sum Finset.univ (fun _ : Fin 1 => HSMul.hSMul (1 : Rat) (fStar n))) j <=
        (1 / 2 : Rat) * (v1 j + v2 j) := fun j => by
      simp only [Finset.univ_unique, Finset.sum_singleton, one_smul, fStar, v1, v2]
      have hj : Membership.mem (Union.union B1 B2) j := by rw [huniv]; exact Finset.mem_univ j
      rcases Finset.mem_union.mp hj with h1 | h2
      . rw [charVec_of_mem h1]; linarith [charVec_nonneg B2 j]
      . rw [charVec_of_mem h2]; linarith [charVec_nonneg B1 j]
    have hres := hc 1 (fun _ => 1) (fun _ => fStar n) (fun _ => by norm_num) (by simp)
      (fun _ => cn2_fStar_isVertex hodd hn) hle 0
    rcases hres with h | h
    . have := congrFun h k1
      dsimp only [v1, B1] at this
      rw [charVec_of_mem ((mem_coreBlocker_iff k1 k1).mpr (Or.inl (cycDist_self k1)))] at this
      norm_num [fStar] at this
    . have := congrFun h k2
      dsimp only [v2, B2] at this
      rw [charVec_of_mem ((mem_coreBlocker_iff k2 k2).mpr (Or.inl (cycDist_self k2)))] at this
      norm_num [fStar] at this
  . intro hne_univ
    have hex_out : exists h : Fin n, Not (Membership.mem (Union.union B1 B2) h) := by
      by_contra hall; apply hne_univ; ext j
      exact Iff.intro (fun _ => Finset.mem_univ j) (fun _ => by by_contra h; exact hall (Exists.intro j h))
    cases hex_out with | intro h hh =>
    have h1_out : Not (Membership.mem B1 h) := fun hm => hh (Finset.mem_union_left B2 hm)
    have h2_out : Not (Membership.mem B2 h) := fun hm => hh (Finset.mem_union_right B1 hm)
    rw [prop25_QPoly (circulantConsec n 2) hne_v hv1Q hv2Q]
    intro l lam us hlam hsum hus hle
    have hus_star : forall r : Fin l, IsVertex (QStarPoly (circulantConsec n 2)) (us r) := fun r => by
      rcases cn2_vertex_eq_fStar_or_isBinary hn (hus r) with hf | hbin
      . exfalso
        have hle_h := hle h
        dsimp only [v1, v2] at hle_h
        rw [charVec_of_notMem h1_out, charVec_of_notMem h2_out] at hle_h
        have hnn : forall q : Fin l, 0 <= lam q * us q h := fun q =>
          mul_nonneg (le_of_lt (hlam q)) (((mem_QPoly_cn2_iff hn (us q)).mp (hus q).1).1 h)
        have hpos_r : 0 < lam r * us r h := by
          rw [hf]; exact mul_pos (hlam r) (by norm_num [fStar])
        have hsum_pos : 0 < Finset.sum Finset.univ (fun q => lam q * us q h) :=
          Finset.sum_pos' (fun q _ => hnn q) (Exists.intro r (And.intro (Finset.mem_univ r) hpos_r))
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hle_h
        linarith
      . have hmin : IsMinimalTransversal (circulantConsec n 2) (supp (us r)) := by
          rw [<- isVertex_QPoly_charVec_iff, charVec_supp_of_isBinary hbin]; exact hus r
        exact (isVertex_QStarPoly_iff _ _).mpr
          (Exists.intro (supp (us r)) (And.intro hmin (charVec_supp_of_isBinary hbin).symm))
    exact (prop25_QStarPoly (circulantConsec n 2) hne_v hv1S hv2S).mp hadj_star l lam us hlam hsum hus_star hle

/-- Joint saturation edges in `C_n^2` coincide with cycle edges between `T \ T'` and `T' \ T`. -/
theorem jointSatAdj_cn2_iff {n : Nat} (hn : 3 <= n) (T T' : Finset (Fin n)) (p q : Fin n) :
    JointSatAdj (circulantConsec n 2) T T' p q <->
      ((Membership.mem (T \ T') p /\ Membership.mem (T' \ T) q) \/
       (Membership.mem (T \ T') q /\ Membership.mem (T' \ T) p)) /\
      (q = finNext p \/ p = finNext q) := by
  have hdir_iff : forall a b : Fin n,
      JointSatDir (circulantConsec n 2) T T' a b <->
        Membership.mem (T \ T') a /\ Membership.mem (T' \ T) b /\ (b = finNext a \/ a = finNext b) := fun a b => by
    constructor
    . intro h
      refine And.intro h.1 (And.intro h.2.1 ?_)
      cases h.2.2 with | intro t ht =>
      have ha : Membership.mem (rowSupp (circulantConsec n 2) t) a :=
        (Finset.mem_inter.mp (by rw [ht.1]; exact Finset.mem_singleton_self a)).1
      have hb : Membership.mem (rowSupp (circulantConsec n 2) t) b :=
        (Finset.mem_inter.mp (by rw [ht.2]; exact Finset.mem_singleton_self b)).1
      have hne_ab : Ne a b := fun heq => (Finset.mem_sdiff.mp h.1).2 (by rw [heq]; exact (Finset.mem_sdiff.mp h.2.1).1)
      rw [rowSupp_cn2_eq_pair hn t, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with h1 | h2
      . exact absurd h1.symm hne_ab
      . exact Or.inl h2
      . exact Or.inr (congrArg finNext h1.symm)
      . exact absurd (h2.symm.trans rfl) hne_ab
    . intro h
      refine And.intro h.1 (And.intro h.2.1 ?_)
      have ha_T : Membership.mem T a := (Finset.mem_sdiff.mp h.1).1
      have ha_nT' : Not (Membership.mem T' a) := (Finset.mem_sdiff.mp h.1).2
      have hb_T' : Membership.mem T' b := (Finset.mem_sdiff.mp h.2.1).1
      have hb_nT : Not (Membership.mem T b) := (Finset.mem_sdiff.mp h.2.1).2
      rcases h.2.2 with rfl | rfl
      . refine Exists.intro a (And.intro ?_ ?_)
        . ext x; rw [rowSupp_cn2_eq_pair hn a]; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact Iff.intro (fun hx => hx.1.resolve_right fun h => hb_nT (by rw [<- h]; exact hx.2))
            (fun hx => And.intro (Or.inl hx) (by rw [hx]; exact ha_T))
        . ext x; rw [rowSupp_cn2_eq_pair hn a]; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact Iff.intro (fun hx => hx.1.resolve_left fun h => ha_nT' (by rw [<- h]; exact hx.2))
            (fun hx => And.intro (Or.inr hx) (by rw [hx]; exact hb_T'))
      . refine Exists.intro b (And.intro ?_ ?_)
        . ext x; rw [rowSupp_cn2_eq_pair hn b]; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact Iff.intro (fun hx => hx.1.resolve_left fun h => hb_nT (by rw [<- h]; exact hx.2))
            (fun hx => And.intro (Or.inr hx) (by rw [hx]; exact ha_T))
        . ext x; rw [rowSupp_cn2_eq_pair hn b]; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact Iff.intro (fun hx => hx.1.resolve_right fun h => ha_nT' (by rw [<- h]; exact hx.2))
            (fun hx => And.intro (Or.inl hx) (by rw [hx]; exact hb_T'))
  unfold JointSatAdj
  rw [hdir_iff p q, hdir_iff q p]
  constructor
  . intro h; rcases h with h1 | h2
    . exact And.intro (Or.inl (And.intro h1.1 h1.2.1)) h1.2.2
    . exact And.intro (Or.inr (And.intro h2.1 h2.2.1)) h2.2.2.symm
  . intro h; rcases h.1 with h1 | h2
    . exact Or.inl (And.intro h1.1 (And.intro h1.2 h.2))
    . exact Or.inr (And.intro h2.1 (And.intro h2.2 h.2.symm))

/-- Corollary 6.8 (zero Chvatal black box, derived from `thm514_rowCircular_adjacency_iff` and
`lemma56_isolated_row_inter`): for odd `n >= 3` and distinct binary vertices `charVec T, charVec T'`
of `Q(C_n^2)`, adjacency in `Q(C_n^2)` implies `IsConnectedG (C_n^2) T T'`; and when
`max(|T|, |T'|) > (n + 1) / 2`, the converse holds as well. -/
theorem cor68_cn2_adjacency {n : Nat} (hodd : Odd n) (hn : 3 <= n) {T T' : Finset (Fin n)}
    (hT : IsMinimalTransversal (circulantConsec n 2) T)
    (hT' : IsMinimalTransversal (circulantConsec n 2) T') (hne : Ne T T') :
    (IsAdjacent (QPoly (circulantConsec n 2)) (charVec T) (charVec T') ->
      IsConnectedG (circulantConsec n 2) T T') /\
    (((n + 1) / 2 < T.card \/ (n + 1) / 2 < T'.card) ->
      (IsAdjacent (QPoly (circulantConsec n 2)) (charVec T) (charVec T') <->
        IsConnectedG (circulantConsec n 2) T T')) := by
  have h23 := cn2_assumptions23_and_rowCircular hn
  have hno_alm : Not (IsAlmostConnected (circulantConsec n 2) T T') := by
    intro halm
    cases halm with | intro z hz =>
    rcases Finset.mem_union.mp hz.1.1 with hz1 | hz2
    . cases minimalTransversal_unique_hit hT (Finset.mem_sdiff.mp hz1).1 with | intro t ht =>
      have h56 := lemma56_isolated_row_inter h23.1 h23.2 hT' hz1 hz.1 ht
      have hcard_ge : 3 <= (rowSupp (circulantConsec n 2) t).card := by
        have hdisj : Disjoint (Inter.inter (rowSupp (circulantConsec n 2) t) T)
            (Inter.inter (rowSupp (circulantConsec n 2) t) (T' \ T)) :=
          Finset.disjoint_left.mpr fun x hx1 hx2 =>
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2
        have hsub : LE.le (Union.union (Inter.inter (rowSupp (circulantConsec n 2) t) T)
            (Inter.inter (rowSupp (circulantConsec n 2) t) (T' \ T))) (rowSupp (circulantConsec n 2) t) :=
          Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, ht, Finset.card_singleton, h56.1] at hc; exact hc
      rw [rowSupp_cn2_eq_pair hn t, Finset.card_pair (finNext_ne_self (by omega) t).symm] at hcard_ge
      omega
    . cases minimalTransversal_unique_hit hT' (Finset.mem_sdiff.mp hz2).1 with | intro t ht =>
      have hiso_swap : IsIsolatedNode (circulantConsec n 2) T' T z :=
        And.intro (by rw [symmDiffFin_comm]; exact hz.1.1) fun v hadj => hz.1.2 v (jointSatAdj_swap hadj)
      have h56 := lemma56_isolated_row_inter h23.1 h23.2 hT hz2 hiso_swap ht
      have hcard_ge : 3 <= (rowSupp (circulantConsec n 2) t).card := by
        have hdisj : Disjoint (Inter.inter (rowSupp (circulantConsec n 2) t) T')
            (Inter.inter (rowSupp (circulantConsec n 2) t) (T \ T')) :=
          Finset.disjoint_left.mpr fun x hx1 hx2 =>
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2
        have hsub : LE.le (Union.union (Inter.inter (rowSupp (circulantConsec n 2) t) T')
            (Inter.inter (rowSupp (circulantConsec n 2) t) (T \ T'))) (rowSupp (circulantConsec n 2) t) :=
          Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, ht, Finset.card_singleton, h56.1] at hc; exact hc
      rw [rowSupp_cn2_eq_pair hn t, Finset.card_pair (finNext_ne_self (by omega) t).symm] at hcard_ge
      omega
  have hfwd : IsAdjacent (QPoly (circulantConsec n 2)) (charVec T) (charVec T') ->
      IsConnectedG (circulantConsec n 2) T T' := fun hadjQ => by
    have hadjS : IsAdjacent (QStarPoly (circulantConsec n 2)) (charVec T) (charVec T') :=
      addendum_lemma31_b (QStarPoly_subset_QPoly _) (QStarPoly_convex _)
        (charVec_mem_QStarPoly_of_isTransversal hT.1) (charVec_mem_QStarPoly_of_isTransversal hT'.1) hadjQ
    rcases (thm514_rowCircular_adjacency_iff h23.1 h23.2 hT hT' hne).mp hadjS with hc | ha
    . exact hc
    . exact absurd ha.1 hno_alm
  refine And.intro hfwd fun hmax => Iff.intro hfwd fun hconn => ?_
  have hadjS : IsAdjacent (QStarPoly (circulantConsec n 2)) (charVec T) (charVec T') :=
    thm43_sufficient hT hT' hne (isConnectedG_implies_isPartiteConnected hconn)
  have hvT := (isVertex_QPoly_charVec_iff (circulantConsec n 2) T).mpr hT
  have hvT' := (isVertex_QPoly_charVec_iff (circulantConsec n 2) T').mpr hT'
  have hTs : (((n + 1) / 2 : Nat) : Rat) <= dotProduct (onesVec n) (charVec T) := by
    rw [dotProduct_onesVec_charVec]; exact_mod_cast (lemma69_cn2 hodd hn).2.2.1 T hvT
  have hT's : (((n + 1) / 2 : Nat) : Rat) <= dotProduct (onesVec n) (charVec T') := by
    rw [dotProduct_onesVec_charVec]; exact_mod_cast (lemma69_cn2 hodd hn).2.2.1 T' hvT'
  have hmaxQ : (((n + 1) / 2 : Nat) : Rat) < dotProduct (onesVec n) (charVec T) \/
      (((n + 1) / 2 : Nat) : Rat) < dotProduct (onesVec n) (charVec T') := by
    rcases hmax with h1 | h2
    . left; rw [dotProduct_onesVec_charVec]; exact_mod_cast h1
    . right; rw [dotProduct_onesVec_charVec]; exact_mod_cast h2
  exact (lemma67_a (cn2_cut_eq_QStarPoly hodd hn) hvT hvT' hTs hT's hmaxQ).mpr hadjS

end OddCyclePolyhedron

/-! ## Section 3: Direct MNI Criterion and Lemma 6.6 -/

section DirectMNICriterion

/-- Direct zero-black-box MNI criterion for extensions of `C_n^2` (`n >= 3` odd): if `Q(E) <= Q(C_n^2)`,
`f*` and all `n` core blockers `coreBlocker n k` remain feasible in `Q(E)`, and `f*` is the unique
non-binary vertex of `Q(E)`, then `E` is minimally nonideal (`IsMNI E`). Proved directly from
`prop65_halfspace_cut`, `isFace_trans`, and the exact midpoint identity `coreBlocker_midpoint_identity`. -/
theorem mni_of_unique_frac_and_core_feasible {m n : Nat} (hodd : Odd n) (hn : 3 <= n) {E : BinMat m n}
    (hsub : Set.Subset (QPoly E) (QPoly (circulantConsec n 2)))
    (hf_in : Membership.mem (QPoly E) (fStar n))
    (hcore_in : forall k : Fin n, Membership.mem (QPoly E) (charVec (coreBlocker n k)))
    (huniq : forall v : Fin n -> Rat, IsVertex (QPoly E) v -> v = fStar n \/ IsBinary v) :
    IsMNI E := by
  have hf_vert : IsVertex (QPoly E) (fStar n) :=
    addendum_lemma31_a hsub (cn2_fStar_isVertex hodd hn) hf_in
  have hnot_ideal : Not (IsIdeal E) := by
    refine not_isIdeal_of_nonIntegral_vertex hf_vert fun hint => ?_
    cases hint (Fin.mk 0 (by omega)) with | intro z hz =>
    simp only [fStar] at hz
    have h2 : (2 : Rat) * (z : Rat) = 1 := by linarith
    have h2i : (2 : Int) * z = 1 := by exact_mod_cast h2
    omega
  have hslice0 : forall k : Fin n, IsIntegralPoly (sliceZero (QPoly E) k) := by
    intro k v hv
    have hface : IsFace (QPoly E) (sliceZero (QPoly E) k) := by
      refine And.intro Set.inter_subset_left (Or.inr (Exists.intro (-basisVec k) (Exists.intro 0 (And.intro ?_ ?_))))
      . intro x hx
        rw [neg_dotProduct, dotProduct_basisVec_left]
        linarith [((mem_QPoly_iff E x).mp hx).1 k]
      . ext x; simp only [sliceZero, Set.mem_inter_iff, Set.mem_ofPred_eq, neg_dotProduct, dotProduct_basisVec_left]
        exact Iff.intro (fun h => And.intro h.1 (by linarith [h.2])) (fun h => And.intro h.1 (by linarith [h.2]))
    have hvE : IsVertex (QPoly E) v := And.intro hv.1.1 (isFace_trans (setCoverLinSys E) hface hv.2)
    rcases huniq v hvE with hvf | hbin
    . exfalso; have hk0 : v k = 0 := hv.1.2; rw [hvf] at hk0; norm_num [fStar] at hk0
    . exact isIntegral_of_isBinary hbin
  have hslice1 : forall k : Fin n, IsIntegralPoly (sliceOne (QPoly E) k) := by
    intro k v hv
    let P1 : Set (Fin n -> Rat) := Inter.inter (QPoly E) {x | 1 <= dotProduct (basisVec k) x}
    let S1 := cutLinSys (setCoverLinSys E) (basisVec k) 1
    have hS1_poly : S1.poly = P1 := cutLinSys_poly (setCoverLinSys E) (basisVec k) 1
    have hface : IsFace P1 (sliceOne (QPoly E) k) := by
      refine And.intro (fun x hx => And.intro hx.1 (by
        show 1 <= dotProduct (basisVec k) x
        rw [dotProduct_basisVec_left]; exact le_of_eq hx.2.symm))
        (Or.inr (Exists.intro (-basisVec k) (Exists.intro (-1) (And.intro ?_ ?_))))
      . intro x hx
        have hge : 1 <= dotProduct (basisVec k) x := hx.2
        rw [neg_dotProduct]; linarith
      . ext x
        simp only [sliceOne, P1, Set.mem_inter_iff, Set.mem_ofPred_eq, neg_dotProduct, dotProduct_basisVec_left]
        exact Iff.intro
          (fun h => And.intro (And.intro h.1 (by linarith [h.2])) (by linarith [h.2]))
          (fun h => And.intro h.1.1 (by linarith [h.2]))
    have hvP1 : IsVertex P1 v := by
      have hfaceS1 : IsFace S1.poly (sliceOne (QPoly E) k) := by rw [hS1_poly]; exact hface
      have hv_in : Membership.mem P1 v := hface.1 hv.1
      have htr := isFace_trans S1 hfaceS1 hv.2
      rw [hS1_poly] at htr
      exact And.intro hv_in htr
    have hbk_nn : forall j : Fin n, 0 <= basisVec k j := fun j => by
      simp only [basisVec]
      by_cases hj : j = k
      . rw [ite_eq_left hj]; norm_num
      . rw [ite_eq_right hj]
    rcases prop65_halfspace_cut (setCoverLinSys E) (setCoverLinSys_recCone_eq_nonnegOrthant E)
        (basisVec k) hbk_nn 1 hvP1 with h1 | h2 | h3
    . rcases huniq v h1.1 with hvf | hbin
      . exfalso; rw [hvf, dotProduct_basisVec_left] at h1; norm_num [fStar] at h1
      . exact isIntegral_of_isBinary hbin
    . exfalso
      cases h2 with | intro w hw => cases hw with | intro w' hw' => cases hw' with | intro alpha ha =>
      have hw_cube := isVertex_QPoly_mem_unitCube ha.1.2.1 k
      rw [dotProduct_basisVec_left] at ha
      linarith [hw_cube.2, ha.2.1]
    . cases h3 with | intro w hw => cases hw with | intro beta hb => cases hb with | intro h hh =>
      have hhk : h = k := by
        by_contra hne; have hp := hh.2.2.1; simp only [basisVec, ite_eq_right hne] at hp; linarith
      subst hhk
      rcases huniq w hh.1 with hwf | hbin
      . exfalso
        have hdot_v := hh.2.2.2.2.1
        rw [hh.2.2.2.2.2, hwf, dotProduct_add, dotProduct_smul, smul_eq_mul,
            dotProduct_basisVec_left, dotProduct_basisVec_left] at hdot_v
        simp only [fStar, basisVec, ite_true] at hdot_v
        have hbeta : beta = 1 / 2 := by linarith
        have hmid := coreBlocker_midpoint_identity hodd hn h
        have hv_mid : v = HSMul.hSMul (1 / 2 : Rat) (charVec (coreBlocker n h)) +
            HSMul.hSMul (1 / 2 : Rat) (charVec (coreBlocker n (finPrev h))) := by
          rw [hh.2.2.2.2.2, hwf, hbeta]; exact hmid.1
        have hu1_in : Membership.mem P1 (charVec (coreBlocker n h)) := by
          refine And.intro (hcore_in h) ?_
          show 1 <= dotProduct (basisVec h) (charVec (coreBlocker n h))
          rw [dotProduct_basisVec_left, charVec_of_mem ((mem_coreBlocker_iff h h).mpr (Or.inl (cycDist_self h)))]
        have hu2_in : Membership.mem P1 (charVec (coreBlocker n (finPrev h))) := by
          refine And.intro (hcore_in (finPrev h)) ?_
          show 1 <= dotProduct (basisVec h) (charVec (coreBlocker n (finPrev h)))
          rw [dotProduct_basisVec_left]
          have hmem : Membership.mem (coreBlocker n (finPrev h)) h := by
            rw [mem_coreBlocker_iff, cycDist_finPrev_left, cycDist_self, ite_eq_right (by omega)]; right; omega
          rw [charVec_of_mem hmem]
        exact not_isVertex_of_midpoint hu1_in hu2_in hmid.2 hv_mid hvP1
      . have hwh0 : w h = 0 := by
          have hlt := hh.2.2.2.1; rw [dotProduct_basisVec_left] at hlt
          rcases hbin h with h0 | h1
          . exact h0
          . linarith
        have hdot_v := hh.2.2.2.2.1
        rw [hh.2.2.2.2.2, dotProduct_add, dotProduct_smul, smul_eq_mul,
            dotProduct_basisVec_left, dotProduct_basisVec_left, hwh0] at hdot_v
        simp only [basisVec, ite_true] at hdot_v
        have hbeta : beta = 1 := by linarith
        rw [hh.2.2.2.2.2, hbeta, one_smul]
        intro j
        cases isIntegral_of_isBinary hbin j with | intro z hz =>
        by_cases hj : j = h
        . refine Exists.intro (z + 1) ?_
          simp only [Pi.add_apply, basisVec, ite_eq_left hj, hz]; push_cast; ring
        . refine Exists.intro z ?_
          simp only [Pi.add_apply, basisVec, ite_eq_right hj, hz, add_zero]
  exact And.intro hnot_ideal (And.intro hslice0 hslice1)

/-- For every odd `n >= 3`, `C_n^2` is minimally nonideal (`IsMNI`). -/
theorem cn2_isMNI {n : Nat} (hodd : Odd n) (hn : 3 <= n) : IsMNI (circulantConsec n 2) :=
  mni_of_unique_frac_and_core_feasible hodd hn (fun _ h => h)
    (cn2_fStar_isVertex hodd hn).1
    (fun k => (charVec_mem_QPoly_iff _ _).mpr (coreBlocker_isMinimalTransversal_and_card hodd hn k).1.1)
    (fun _ hv => cn2_vertex_eq_fStar_or_isBinary hn hv)

/-- Appending extra rows of weight `>= 3` to `C_n^2` (`n >= 3` odd) without row domination
produces a binary matrix with a `2`-core (Definition 6.1). -/
theorem hasCore_appendRows_cn2 {k n : Nat} (hodd : Odd n) (hn : 3 <= n) (M : BinMat k n)
    (hdom : HasNoDomRows (appendRows (circulantConsec n 2) M))
    (hgt2 : forall r : Fin k, 2 < (rowSupp M r).card) :
    HasCore (appendRows (circulantConsec n 2) M) 2 := by
  let E := appendRows (circulantConsec n 2) M
  let rows : Fin n -> Fin (n + k) := fun i => Fin.mk i.val (by omega)
  have hrow_eq : forall i : Fin n, rowSupp E (rows i) = {i, finNext i} := fun i => by
    have hr : rowSupp E (rows i) = rowSupp (circulantConsec n 2) i := by
      ext j; simp [rowSupp, E, appendRows, rows, i.isLt]
    rw [hr, rowSupp_cn2_eq_pair hn i]
  refine And.intro hdom (And.intro (by omega) (Exists.intro rows (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ ?_))))))
  . intro a b hab; exact Fin.ext (show (rows a).val = (rows b).val from congrArg Fin.val hab)
  . intro i; rw [hrow_eq i, Finset.card_pair (finNext_ne_self (by omega) i).symm]
  . intro j
    have hflt : (Finset.univ.filter fun i : Fin n => E (rows i) j = true) = {j, finPrev j} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      rw [<- mem_rowSupp_iff, hrow_eq i, Finset.mem_insert, Finset.mem_singleton]
      constructor
      . intro h; rcases h with h1 | h2
        . exact Or.inl h1.symm
        . exact Or.inr (by rw [h2, finPrev_finNext])
      . intro h; rcases h with rfl | rfl
        . exact Or.inl rfl
        . exact Or.inr (finNext_finPrev j).symm
    rw [hflt, Finset.card_pair fun heq =>
      finNext_ne_self (by omega) (finPrev j) (by rw [finNext_finPrev]; exact heq)]
  . intro y hy
    refine cn2_nonsingular hodd hn y fun i => ?_
    have hi := hy i
    have hmul : dotProduct (binMatToRat E (rows i)) y = Finset.sum (rowSupp E (rows i)) (fun j => y j) := by
      simpa [Matrix.mulVec] using binMatToRat_mulVec_apply E y (rows i)
    rw [hmul, hrow_eq i, Finset.sum_pair (finNext_ne_self (by omega) i).symm] at hi
    exact hi
  . intro t ht
    have hge : n <= t.val := by
      by_contra hlt
      exact ht (Fin.mk t.val (by omega)) (Fin.ext rfl)
    have hsupp : rowSupp E t = rowSupp M (Fin.mk (t.val - n) (by have := t.isLt; omega)) := by
      ext j; simp [rowSupp, E, appendRows, show Not (t.val < n) by omega]
    rw [hsupp]; exact hgt2 (Fin.mk (t.val - n) (by have := t.isLt; omega))

/-- Lemma 6.6 specialized to `A = C_n^2` (`n >= 3` odd, zero external citations): appending extra
rows `M` of weight `>= 3` without domination such that `f*` and all `n` core blockers remain
feasible and every other vertex of `Q(E)` is binary yields both `HasCore E 2` and `IsMNI E`. -/
theorem lemma66_cn2 {k n : Nat} (hodd : Odd n) (hn : 3 <= n) (M : BinMat k n)
    (hdom : HasNoDomRows (appendRows (circulantConsec n 2) M))
    (hgt2 : forall r : Fin k, 2 < (rowSupp M r).card)
    (hf_in : Membership.mem (QPoly (appendRows (circulantConsec n 2) M)) (fStar n))
    (hcore_in : forall c : Fin n,
      Membership.mem (QPoly (appendRows (circulantConsec n 2) M)) (charVec (coreBlocker n c)))
    (huniq : forall v : Fin n -> Rat,
      IsVertex (QPoly (appendRows (circulantConsec n 2) M)) v -> v = fStar n \/ IsBinary v) :
    HasCore (appendRows (circulantConsec n 2) M) 2 /\ IsMNI (appendRows (circulantConsec n 2) M) :=
  And.intro (hasCore_appendRows_cn2 hodd hn M hdom hgt2)
    (mni_of_unique_frac_and_core_feasible hodd hn (QPoly_appendRows_subset _ _) hf_in hcore_in huniq)


/-- Equivalent basic-solution vertex criterion for `QPoly A` in terms of tight nonnegativity and
tight row-sum equations. -/
theorem isVertex_QPoly_iff_tight_ker {m n : Nat} (A : BinMat m n) (x : Fin n -> Rat) :
    IsVertex (QPoly A) x <->
      Membership.mem (QPoly A) x /\
      forall y : Fin n -> Rat,
        (forall j : Fin n, x j = 0 -> y j = 0) ->
        (forall t : Fin m, Finset.sum (rowSupp A t) x = 1 -> Finset.sum (rowSupp A t) y = 0) ->
        y = 0 := by
  rw [show QPoly A = (setCoverLinSys A).poly from rfl, isVertex_iff_feasible_basicSol]
  have hB_row : forall (t : Fin m) (z : Fin n -> Rat),
      Matrix.mulVec (setCoverLinSys A).B z (Fin.mk t.val (by omega)) = -Finset.sum (rowSupp A t) z := fun t z => by
    change dotProduct ((setCoverLinSys A).B (Fin.mk t.val (by omega))) z = _
    have hrow : (setCoverLinSys A).B (Fin.mk t.val (by omega)) = -(binMatToRat A t) := by
      ext j; simp [setCoverLinSys, t.isLt]
    rw [hrow, neg_dotProduct]
    simpa [Matrix.mulVec] using congrArg Neg.neg (binMatToRat_mulVec_apply A z t)
  have hB_nn : forall (j : Fin n) (z : Fin n -> Rat),
      Matrix.mulVec (setCoverLinSys A).B z (Fin.mk (m + j.val) (by omega)) = -z j := fun j z => by
    have hnot : Not (m + j.val < m) := by omega
    change dotProduct ((setCoverLinSys A).B (Fin.mk (m + j.val) (by omega))) z = -z j
    unfold dotProduct; rw [Finset.sum_eq_single j]
    . simp [setCoverLinSys, hnot]
    . intro k _ hkj
      have hkne : Ne k.val j.val := fun h => hkj (Fin.ext h)
      simp [setCoverLinSys, hnot, hkne]
    . intro hm; exact absurd (Finset.mem_univ j) hm
  constructor
  . intro h; refine And.intro h.1 fun y hy0 hyr => h.2.2 y (by ext i; exact Fin.elim0 i) fun r hr => ?_
    by_cases hlt : r.val < m
    . have heq : r = Fin.mk r.val (by omega) := Fin.ext rfl
      rw [heq, hB_row (Fin.mk r.val hlt)] at hr
      rw [heq, hB_row (Fin.mk r.val hlt)]
      have hd : (setCoverLinSys A).d (Fin.mk r.val (by omega)) = -1 := by simp [setCoverLinSys, hlt]
      rw [hd] at hr; rw [hyr (Fin.mk r.val hlt) (by linarith), neg_zero]
    . have hr_lt := r.isLt
      let j : Fin n := Fin.mk (r.val - m) (by omega)
      have heq : r = Fin.mk (m + j.val) (by omega) := Fin.ext (show r.val = m + (r.val - m) by omega)
      rw [heq, hB_nn j] at hr
      rw [heq, hB_nn j]
      have hd : (setCoverLinSys A).d (Fin.mk (m + j.val) (by omega)) = 0 := by
        simp [setCoverLinSys, show Not (m + j.val < m) by omega]
      rw [hd] at hr; rw [hy0 j (by linarith), neg_zero]
  . intro h; refine And.intro h.1 (And.intro h.1.1 fun y _ hy => h.2 y (fun j hj => ?_) (fun t ht => ?_))
    . have hd : (setCoverLinSys A).d (Fin.mk (m + j.val) (by omega)) = 0 := by
        simp [setCoverLinSys, show Not (m + j.val < m) by omega]
      have hyr := hy (Fin.mk (m + j.val) (by omega)) (by rw [hB_nn j, hd, hj, neg_zero])
      rw [hB_nn j] at hyr; linarith
    . have hd : (setCoverLinSys A).d (Fin.mk t.val (by omega)) = -1 := by simp [setCoverLinSys, t.isLt]
      have hyr := hy (Fin.mk t.val (by omega)) (by rw [hB_row t, hd, ht])
      rw [hB_row t] at hyr; linarith

/-- Half-integral feasibility helper: if a natural-number profile `w` sums to at least `2` on
every row support of `A`, then `(w / 2)` belongs to `QPoly A`. -/
theorem halfInt_mem_QPoly_of_nat {m n : Nat} (A : BinMat m n) (w : Fin n -> Nat)
    (h : forall t : Fin m, 2 <= Finset.sum (rowSupp A t) w) :
    Membership.mem (QPoly A) (fun j => (w j : Rat) / 2) := by
  rw [mem_QPoly_iff]
  refine And.intro (fun j => by positivity) fun t => ?_
  have hsum : Finset.sum (rowSupp A t) (fun j => (w j : Rat) / 2) =
      ((Finset.sum (rowSupp A t) w : Nat) : Rat) / 2 := by
    simp only [div_eq_mul_inv, <- Finset.sum_mul, Nat.cast_sum]
  rw [hsum]
  have h2 : (2 : Rat) <= ((Finset.sum (rowSupp A t) w : Nat) : Rat) := by exact_mod_cast h t
  linarith

/-- Half-integral tightness helper: if `w` sums to `2` on row `t`, then `(w / 2)` sums to `1`. -/
theorem halfInt_row_sum_eq_one {m n : Nat} (A : BinMat m n) (w : Fin n -> Nat) (t : Fin m)
    (h : Finset.sum (rowSupp A t) w = 2) :
    Finset.sum (rowSupp A t) (fun j => (w j : Rat) / 2) = 1 := by
  have hsum : Finset.sum (rowSupp A t) (fun j => (w j : Rat) / 2) =
      ((Finset.sum (rowSupp A t) w : Nat) : Rat) / 2 := by
    simp only [div_eq_mul_inv, <- Finset.sum_mul, Nat.cast_sum]
  rw [hsum, h]; norm_num

end DirectMNICriterion

end PNP.AguileraKT17CoreIdealCore
