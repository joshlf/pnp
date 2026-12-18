/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BB23PolyhedralCircuitsCore

/-!
# Simple and Simplicial Polytope Incidence, Ridge-Diamond Duality, and Zero Sets

This module builds the rational (`Rat`) polyhedral incidence and zero-set foundation for
Benjamin A. Burton, *"Complementary Vertices and Facet-Adjacency in Simple Polytopes"*
(*COCOON 2012*, LNCS 7434, pp. 507-518, `doi:10.1007/978-3-642-32241-9_43`; expanded
preprint `arXiv:1202.4045v2`, 2012) on top of `PNP.BB23PolyhedralCircuitsCore`:

1. **Standard-Form Polytopes and Zero-Set Lattice (`Section 1`):**
   - `StdSys`, `StdPolytope` (with `IsBounded`), `Polytope` (minimal-description bounded
     polytope), `faceJoin` (join `F vee G` of faces), and `zeroSet` (Definition 3.4).
   - Constructive Farkas proof of `face_eq_zeroSet_inter`, `lemma3_5_zeroSet` (Lemma 3.5),
     and the implicit-equality complementarity characterization `Z(u) cap Z(v) = Z(P)`.
2. **Simple Polytopes, Tangent Cones, and 1-Skeleton Connectivity (`Section 2`):**
   - Intrinsic `IsSimple`, `IsSimplicial`, and `Complementary` definitions.
   - Linear-equivalence characterization of simple vertices, simple face heredity (`IsSimple`
     for all faces of simple polytopes), and 1-skeleton connectivity via tangent extreme rays.
3. **Vertex Figures, Ridge-Diamond Duality, and `SimpleIncidence` (`Section 3`):**
   - Constructive vertex figures `Q_u` giving `|edges(u)| > d` for non-simple vertices
     and inductive facet-ridge connectivity (`d >= 2`).
   - 2D cross-section proof of the ridge-diamond property (every `(d-2)`-face lies in
     precisely two facets) and unified `SimpleIncidence` instantiations for both simple
     polytopes and simplicial polytopes (direct simplicial ridge-diamond without polar bloat).
-/

set_option autoImplicit false

namespace PNP.Burton12

open PNP.RationalPolyhedronBitSizeCore
open PNP.BB23PolyhedralCircuitsCore

/-! ## Section 1: Standard-Form Polytopes, General Polytopes, and Zero Sets -/

section StandardFormAndZeroSets

/-- Helper: row dot product of `Matrix.of f` equals `dotProduct (f r) x`. -/
theorem matrix_of_row_dot {m n : Nat} (f : Fin m -> Fin n -> Rat) (r : Fin m)
    (x : Fin n -> Rat) : dotProduct ((Matrix.of f) r) x = dotProduct (f r) x := by
  simp [dotProduct]

/-- Helper: transpose dot-product identity `dotProduct (M^T *v u) x = dotProduct u (M *v x)`. -/
theorem transpose_mulVec_dot {m n : Nat} (M : Matrix (Fin m) (Fin n) Rat)
    (u : Fin m -> Rat) (x : Fin n -> Rat) :
    dotProduct (Matrix.mulVec M.transpose u) x = dotProduct u (Matrix.mulVec M x) :=
  transpose_mulVec_dotProduct M u x

/-- A standard-form rational linear system `{x : Rat^n | A * x = b /\ x >= 0}`. -/
structure StdSys (p n : Nat) where
  -- Equality matrix `A` with `p` rows and `n` columns.
  A : Matrix (Fin p) (Fin n) Rat
  -- Equality right-hand side `b` of length `p`.
  b : Fin p -> Rat

/-- Convert `StdSys p n` into a `LinSys p n n` with inequality `(-1) * x <= 0`. -/
def StdSys.toLinSys {p n : Nat} (S : StdSys p n) : LinSys p n n where
  A := S.A
  b := S.b
  B := -1
  d := 0

/-- Feasible polyhedron `{x | A * x = b /\ x >= 0}` of a standard-form system. -/
def StdSys.poly {p n : Nat} (S : StdSys p n) : Set (Fin n -> Rat) :=
  S.toLinSys.poly

/-- Exact membership characterization for `StdSys.poly`. -/
theorem StdSys.mem_poly_iff {p n : Nat} (S : StdSys p n) (x : Fin n -> Rat) :
    Membership.mem S.poly x <-> S.A.mulVec x = S.b /\ forall i : Fin n, 0 <= x i := by
  change (S.toLinSys.A.mulVec x = S.toLinSys.b /\
    forall i : Fin n, (S.toLinSys.B.mulVec x) i <= S.toLinSys.d i) <-> _
  constructor
  . intro h
    refine And.intro h.1 (fun i => ?_)
    have hi := h.2 i
    change ((-1 : Matrix (Fin n) (Fin n) Rat).mulVec x) i <= (0 : Fin n -> Rat) i at hi
    rw [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.zero_apply] at hi
    linarith
  . intro h
    refine And.intro h.1 (fun i => ?_)
    change ((-1 : Matrix (Fin n) (Fin n) Rat).mulVec x) i <= (0 : Fin n -> Rat) i
    rw [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.zero_apply]
    linarith [h.2 i]

/-- Every `StdSys.poly` is a rational polyhedron. -/
theorem StdSys.isRationalPolyhedron {p n : Nat} (S : StdSys p n) :
    IsRationalPolyhedron S.poly :=
  S.toLinSys.isRationalPolyhedron

/-- A nonempty bounded rational standard-form polytope `{x | A * x = b /\ x >= 0}`. -/
structure StdPolytope (p n : Nat) where
  -- Underlying standard-form linear system.
  sys : StdSys p n
  -- Nonemptiness witness (`V >= 1`).
  nonempty : sys.poly.Nonempty
  -- Boundedness witness (`IsBounded`).
  bounded : IsBounded sys.poly

/-- A nonempty bounded rational polytope together with an irredundant minimal description. -/
structure Polytope (n : Nat) where
  -- Number of equality constraints in minimal description.
  p : Nat
  -- Number of inequality (facet) constraints in minimal description.
  q : Nat
  -- Minimal-description linear system.
  sys : LinSys p q n
  -- Proof that `sys` is an irredundant minimal description of `sys.poly`.
  minDesc : IsMinimalDesc sys.poly sys
  -- Nonemptiness of the polytope.
  nonempty : sys.poly.Nonempty
  -- Boundedness of the polytope.
  bounded : IsBounded sys.poly

/-- Wrap any nonempty bounded rational polyhedron into a `Polytope n` via `exists_minimalDesc`. -/
noncomputable def Polytope.ofRational {n : Nat} {P : Set (Fin n -> Rat)}
    (hP : IsRationalPolyhedron P) (hne : P.Nonempty) (hbnd : IsBounded P) :
    { Q : Polytope n // Q.sys.poly = P } := by
  let hmin := exists_minimalDesc hP hne
  let p := Classical.choose hmin
  let h1 := Classical.choose_spec hmin
  let q := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let S := Classical.choose h2
  let hm : IsMinimalDesc P S := Classical.choose_spec h2
  have hSmin : IsMinimalDesc S.poly S := by
    rw [hm.poly_eq]
    exact hm
  have hSne : S.poly.Nonempty := by
    rw [hm.poly_eq]
    exact hne
  have hSbnd : IsBounded S.poly := by
    rw [hm.poly_eq]
    exact hbnd
  exact Subtype.mk { p := p, q := q, sys := S, minDesc := hSmin, nonempty := hSne, bounded := hSbnd } hm.poly_eq

/-- Convert a `StdPolytope p n` into a `Polytope n` with identical underlying point set. -/
noncomputable def StdPolytope.toPolytope {p n : Nat} (P : StdPolytope p n) :
    { Q : Polytope n // Q.sys.poly = P.sys.poly } :=
  Polytope.ofRational P.sys.isRationalPolyhedron P.nonempty P.bounded

/-- Append one equality row `a` to a matrix `M`. -/
def snocRow {p m : Nat} (M : Matrix (Fin p) (Fin m) Rat) (a : Fin m -> Rat) :
    Matrix (Fin (p + 1)) (Fin m) Rat :=
  Matrix.of fun r => if h : r.val < p then M (Fin.mk r.val h) else a

/-- Append one scalar `beta` to a vector `b`. -/
def snocVec {p : Nat} (b : Fin p -> Rat) (beta : Rat) : Fin (p + 1) -> Rat :=
  fun r => if h : r.val < p then b (Fin.mk r.val h) else beta

/-- Cast entries of `snocRow M a * x`. -/
theorem snocRow_mulVec_cast {p m : Nat} (M : Matrix (Fin p) (Fin m) Rat) (a : Fin m -> Rat)
    (x : Fin m -> Rat) (i : Fin p) :
    (snocRow M a).mulVec x (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt)) = M.mulVec x i := by
  change dotProduct ((snocRow M a) (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt))) x =
    dotProduct (M i) x
  rw [snocRow, matrix_of_row_dot]
  simp only [i.isLt, dite_true]

/-- Last entry of `snocRow M a * x`. -/
theorem snocRow_mulVec_last {p m : Nat} (M : Matrix (Fin p) (Fin m) Rat) (a : Fin m -> Rat)
    (x : Fin m -> Rat) :
    (snocRow M a).mulVec x (Fin.mk p (Nat.lt_succ_self p)) = dotProduct a x := by
  change dotProduct ((snocRow M a) (Fin.mk p (Nat.lt_succ_self p))) x = dotProduct a x
  have hnot : Not (p < p) := Nat.lt_irrefl p
  rw [snocRow, matrix_of_row_dot]
  simp only [hnot, dite_false]

/-- Linear system obtained by intersecting `S` with the hyperplane `dotProduct a x = beta`. -/
def addEqSys {p q m : Nat} (S : LinSys p q m) (a : Fin m -> Rat) (beta : Rat) :
    LinSys (p + 1) q m where
  A := snocRow S.A a
  b := snocVec S.b beta
  B := S.B
  d := S.d

/-- The feasible set of `addEqSys S a beta` is `{x in S.poly | dotProduct a x = beta}`. -/
theorem addEqSys_poly {p q m : Nat} (S : LinSys p q m) (a : Fin m -> Rat) (beta : Rat) :
    (addEqSys S a beta).poly = {x | Membership.mem S.poly x /\ dotProduct a x = beta} := by
  ext x
  simp only [LinSys.poly, addEqSys, Set.mem_ofPred_eq]
  constructor
  . intro h
    have hA := h.1
    have hB := h.2
    refine And.intro (And.intro (funext fun i => ?_) hB) ?_
    . have hi := congrFun hA (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt))
      rw [snocRow_mulVec_cast] at hi
      simpa [snocVec, i.isLt] using hi
    . have hl := congrFun hA (Fin.mk p (Nat.lt_succ_self p))
      have hnot : Not (p < p) := Nat.lt_irrefl p
      rw [snocRow_mulVec_last] at hl
      simpa [snocVec, hnot] using hl
  . intro h
    have hA := h.1.1
    have hB := h.1.2
    have hax := h.2
    refine And.intro (funext fun r => ?_) hB
    by_cases hr : r.val < p
    . have hreq : r = Fin.mk (Fin.mk r.val hr).val (Nat.lt_succ_of_lt hr) := Fin.ext rfl
      rw [hreq, snocRow_mulVec_cast]
      simpa [snocVec, hr] using congrFun hA (Fin.mk r.val hr)
    . have hreq : r = Fin.mk p (Nat.lt_succ_self p) := Fin.ext (by dsimp; omega)
      rw [hreq, snocRow_mulVec_last]
      simpa [snocVec, hr] using hax

/-- Any nonempty face of a rational polyhedron `S.poly` is itself a rational polyhedron. -/
theorem face_isRationalPolyhedron {p q n : Nat} (S : LinSys p q n) {F : Set (Fin n -> Rat)}
    (hF : IsFace S.poly F) : IsRationalPolyhedron F := by
  rcases hF.2 with rfl | h_exp
  . refine Exists.intro 1 (Exists.intro 0 (Exists.intro (fun _ => -1) ?_))
    ext x
    simp [Pi.le_def]
  . cases h_exp with
    | intro c h1 =>
      cases h1 with
      | intro delta h2 =>
        rw [h2.2]
        rw [<- addEqSys_poly S c delta]
        exact (addEqSys S c delta).isRationalPolyhedron

/-- Any subset of a bounded set is bounded. -/
theorem isBounded_subset {n : Nat} {F P : Set (Fin n -> Rat)} (hsub : Set.Subset F P)
    (hbnd : IsBounded P) : IsBounded F := by
  cases hbnd with
  | intro M hM => exact Exists.intro M (fun x hx i => hM x (hsub hx) i)

/-- Every nonempty face `F` of a `Polytope n` can be wrapped as a `Polytope n`. -/
noncomputable def facePolytope {n : Nat} (P : Polytope n) {F : Set (Fin n -> Rat)}
    (hF : IsFace P.sys.poly F) (hFne : F.Nonempty) : { Q : Polytope n // Q.sys.poly = F } :=
  Polytope.ofRational (face_isRationalPolyhedron P.sys hF) hFne
    (isBounded_subset hF.1 P.bounded)

/-- Tight inequality rows of `S` at point `x`. -/
noncomputable def tightRows {p q n : Nat} (S : LinSys p q n) (x : Fin n -> Rat) :
    Finset (Fin q) := by
  classical
  exact Finset.univ.filter (fun i => (S.B.mulVec x) i = S.d i)

/-- Membership in `tightRows`. -/
@[simp]
theorem mem_tightRows_iff {p q n : Nat} {S : LinSys p q n} {x : Fin n -> Rat} {i : Fin q} :
    Membership.mem (tightRows S x) i <-> (S.B.mulVec x) i = S.d i := by
  classical
  simp [tightRows]

/-- Inequality rows of `S` that are tight on every point of a set `F`. -/
noncomputable def faceTightRows {p q n : Nat} (S : LinSys p q n) (F : Set (Fin n -> Rat)) :
    Finset (Fin q) := by
  classical
  exact Finset.univ.filter (fun i => forall x, Membership.mem F x -> (S.B.mulVec x) i = S.d i)

/-- Membership in `faceTightRows`. -/
@[simp]
theorem mem_faceTightRows_iff {p q n : Nat} {S : LinSys p q n} {F : Set (Fin n -> Rat)}
    {i : Fin q} :
    Membership.mem (faceTightRows S F) i <->
      forall x, Membership.mem F x -> (S.B.mulVec x) i = S.d i := by
  classical
  simp [faceTightRows]

/-- Every nonempty face `F` of `S.poly` equals `{x in S.poly | forall i in faceTightRows S F, B_i * x = d_i}`. -/
theorem face_eq_inter_faceTightRows {p q n : Nat} (S : LinSys p q n) {F : Set (Fin n -> Rat)}
    (hF : IsFace S.poly F) (hFne : F.Nonempty) :
    F = {x | Membership.mem S.poly x /\
      forall i, Membership.mem (faceTightRows S F) i -> (S.B.mulVec x) i = S.d i} := by
  have hFsub := hF.1
  rcases hF.2 with rfl | hExp
  . exact absurd hFne Set.not_nonempty_empty
  cases hExp with
  | intro c hc =>
  cases hc with
  | intro delta hvalEq =>
  have hval := hvalEq.1
  have hEq := hvalEq.2
  have hPne : S.poly.Nonempty := Exists.intro hFne.some (hFsub hFne.some_mem)
  have hfarkas := (linSys_farkas_affine_iff S hPne c delta).mp hval
  cases hfarkas with | intro u hf1 =>
  cases hf1 with | intro y hf2 =>
  have hy_nn := hf2.1
  have hABc := hf2.2.1
  have hud := hf2.2.2
  have hsub_y : forall i : Fin q, 0 < y i -> Membership.mem (faceTightRows S F) i := by
    intro i hi_pos
    rw [mem_faceTightRows_iff]
    intro x hxF
    have hxP : Membership.mem S.poly x := hFsub hxF
    have hcx : dotProduct c x = delta := by
      have hx' := hxF
      rw [hEq] at hx'
      exact hx'.2
    have hdot : delta = dotProduct u S.b + dotProduct y (S.B.mulVec x) := by
      calc delta = dotProduct c x := hcx.symm
        _ = dotProduct (Matrix.mulVec S.A.transpose u + Matrix.mulVec S.B.transpose y) x := by
            rw [hABc]
        _ = dotProduct u S.b + dotProduct y (S.B.mulVec x) := by
            rw [add_dotProduct, transpose_mulVec_dot, transpose_mulVec_dot, hxP.1]
    have hsum_eq : dotProduct y (S.B.mulVec x) = dotProduct y S.d := by
      have hle : dotProduct y (S.B.mulVec x) <= dotProduct y S.d :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hxP.2 j) (hy_nn j))
      linarith
    by_contra hne_i
    have hlt_sum : dotProduct y (S.B.mulVec x) < dotProduct y S.d :=
      Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hxP.2 j) (hy_nn j))
        (Exists.intro i (And.intro (Finset.mem_univ i)
          (mul_lt_mul_of_pos_left (lt_of_le_of_ne (hxP.2 i) hne_i) hi_pos)))
    exact ne_of_lt hlt_sum hsum_eq
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  . intro hxF
    exact And.intro (hFsub hxF) (fun i hi => (mem_faceTightRows_iff.mp hi) x hxF)
  . intro h
    have hxP := h.1
    have htight := h.2
    rw [hEq]
    refine And.intro hxP ?_
    have hdot_x : dotProduct c x = dotProduct u S.b + dotProduct y (S.B.mulVec x) := by
      calc dotProduct c x = dotProduct (Matrix.mulVec S.A.transpose u +
            Matrix.mulVec S.B.transpose y) x := by rw [hABc]
        _ = dotProduct u S.b + dotProduct y (S.B.mulVec x) := by
            rw [add_dotProduct, transpose_mulVec_dot, transpose_mulVec_dot, hxP.1]
    have hysum : dotProduct y (S.B.mulVec x) = dotProduct y S.d := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rcases lt_or_eq_of_le (hy_nn i) with hpos | h0
      . rw [htight i (hsub_y i hpos)]
      . rw [<- h0, zero_mul, zero_mul]
    cases hFne with | intro x0 hx0F =>
    have hx0P := hFsub hx0F
    have hcx0 : dotProduct c x0 = delta := by
      have hx0' := hx0F
      rw [hEq] at hx0'
      exact hx0'.2
    have hdot_x0 : delta = dotProduct u S.b + dotProduct y (S.B.mulVec x0) := by
      calc delta = dotProduct c x0 := hcx0.symm
        _ = dotProduct (Matrix.mulVec S.A.transpose u + Matrix.mulVec S.B.transpose y) x0 := by
            rw [hABc]
        _ = dotProduct u S.b + dotProduct y (S.B.mulVec x0) := by
            rw [add_dotProduct, transpose_mulVec_dot, transpose_mulVec_dot, hx0P.1]
    have hx0_sum : dotProduct y (S.B.mulVec x0) = dotProduct y S.d := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rcases lt_or_eq_of_le (hy_nn i) with hpos | h0
      . rw [mem_faceTightRows_iff.mp (hsub_y i hpos) x0 hx0F]
      . rw [<- h0, zero_mul, zero_mul]
    linarith

/-- Helper: any face `E` of `P` contained in a face `F` of `P` is also a face of `F`. -/
theorem isFace_of_subset {n : Nat} {P F E : Set (Fin n -> Rat)} (hE : IsFace P E)
    (hEF : Set.Subset E F) (hFP : Set.Subset F P) : IsFace F E := by
  refine And.intro hEF ?_
  rcases hE.2 with rfl | hExp
  . exact Or.inl rfl
  . cases hExp with | intro c hc =>
    cases hc with | intro delta hval =>
    refine Or.inr (Exists.intro c (Exists.intro delta (And.intro
      (fun x hx => hval.1 x (hFP hx)) ?_)))
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    . intro hxE
      have hx_eq := hxE
      rw [hval.2] at hx_eq
      exact And.intro (hEF hxE) hx_eq.2
    . intro hx
      rw [hval.2]
      exact And.intro (hFP hx.1) hx.2

/-- For a minimal-description `Polytope n`, every proper nonempty face `F` is contained in a facet. -/
theorem exists_facet_superset {n : Nat} (P : Polytope n) {F : Set (Fin n -> Rat)}
    (hF : IsFace P.sys.poly F) (hFne : F.Nonempty) (hFprop : Not (F = P.sys.poly)) :
    Exists fun i : Fin P.q =>
      Set.Subset F {x | Membership.mem P.sys.poly x /\ (P.sys.B.mulVec x) i = P.sys.d i} := by
  have hFeq := face_eq_inter_faceTightRows P.sys hF hFne
  by_contra hno
  have hall : faceTightRows P.sys F = EmptyCollection.emptyCollection := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    apply hno
    exact Exists.intro i (fun x hxF => And.intro (hF.1 hxF) ((mem_faceTightRows_iff.mp hi) x hxF))
  apply hFprop
  ext x
  rw [hFeq]
  simp only [Set.mem_ofPred_eq, hall, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
    and_true]

/-- Two vertices `u, v` of `P` share no common facet (complementary vertices). -/
def Complementary {n : Nat} (P : Set (Fin n -> Rat)) (u v : Fin n -> Rat) : Prop :=
  IsVertex P u /\ IsVertex P v /\
    Not (Exists fun F : Set (Fin n -> Rat) => IsFacet P F /\ Membership.mem F u /\ Membership.mem F v)

/-- Join `F vee G` of two sets in `P`: intersection of all faces of `P` containing both `F` and `G`. -/
def faceJoin {n : Nat} (P F G : Set (Fin n -> Rat)) : Set (Fin n -> Rat) :=
  {x | Membership.mem P x /\
    forall H : Set (Fin n -> Rat), IsFace P H -> Set.Subset F H -> Set.Subset G H ->
      Membership.mem H x}

/-- `F` is contained in `faceJoin P F G` when `F` is contained in `P`. -/
theorem subset_faceJoin_left {n : Nat} {P F G : Set (Fin n -> Rat)} (hF : Set.Subset F P) :
    Set.Subset F (faceJoin P F G) :=
  fun _ hx => And.intro (hF hx) (fun _ _ hFH _ => hFH hx)

/-- `G` is contained in `faceJoin P F G` when `G` is contained in `P`. -/
theorem subset_faceJoin_right {n : Nat} {P F G : Set (Fin n -> Rat)} (hG : Set.Subset G P) :
    Set.Subset G (faceJoin P F G) :=
  fun _ hx => And.intro (hG hx) (fun _ _ _ hGH => hGH hx)

/-- `faceJoin P F G` is symmetric in `F` and `G`. -/
theorem faceJoin_comm {n : Nat} (P F G : Set (Fin n -> Rat)) :
    faceJoin P F G = faceJoin P G F := by
  ext x
  simp only [faceJoin, Set.mem_ofPred_eq]
  constructor
  . intro h; exact And.intro h.1 (fun H hH hG hF => h.2 H hH hF hG)
  . intro h; exact And.intro h.1 (fun H hH hF hG => h.2 H hH hG hF)

/-- `faceJoin P F G` is contained in every face `H` of `P` containing both `F` and `G`. -/
theorem faceJoin_minimal {n : Nat} {P F G H : Set (Fin n -> Rat)}
    (hH : IsFace P H) (hFH : Set.Subset F H) (hGH : Set.Subset G H) :
    Set.Subset (faceJoin P F G) H :=
  fun _ hx => hx.2 H hH hFH hGH

/-- Helper: intersection of a finite collection of faces of `S.poly` is a face of `S.poly`. -/
theorem isFace_finset_inter {p q n : Nat} (S : LinSys p q n) (J : Finset (Fin q)) :
    IsFace S.poly
      {x | Membership.mem S.poly x /\ forall i, Membership.mem J i -> (S.B.mulVec x) i = S.d i} := by
  let c : Fin n -> Rat := fun k => J.sum (fun i => S.B i k)
  let delta : Rat := J.sum (fun i => S.d i)
  have hc_dot : forall x : Fin n -> Rat, dotProduct c x = J.sum (fun i => (S.B.mulVec x) i) := by
    intro x
    simp only [c, dotProduct]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    rfl
  refine And.intro (fun _ hx => hx.1) (Or.inr (Exists.intro c (Exists.intro delta (And.intro ?_ ?_))))
  . intro x hxP
    rw [hc_dot x]
    exact Finset.sum_le_sum (fun i _ => hxP.2 i)
  . ext x
    simp only [Set.mem_ofPred_eq, hc_dot x, delta]
    constructor
    . intro hx
      refine And.intro hx.1 (Finset.sum_congr rfl (fun i hi => hx.2 i hi))
    . intro hx
      refine And.intro hx.1 (fun i hi => ?_)
      by_contra hne_i
      have hlt := Finset.sum_lt_sum (fun j _ => hx.1.2 j)
        (Exists.intro i (And.intro hi (lt_of_le_of_ne (hx.1.2 i) hne_i)))
      exact ne_of_lt hlt hx.2

/-- When `F, G` are nonempty subsets of `S.poly`, `faceJoin S.poly F G` equals the face cut out
by `faceTightRows S F cap faceTightRows S G`. -/
theorem faceJoin_eq_inter_tight {p q n : Nat} (S : LinSys p q n) {F G : Set (Fin n -> Rat)}
    (hF : Set.Subset F S.poly) (hG : Set.Subset G S.poly)
    (hFne : F.Nonempty) (_hGne : G.Nonempty) :
    faceJoin S.poly F G =
      {x | Membership.mem S.poly x /\
        forall i, Membership.mem (Inter.inter (faceTightRows S F) (faceTightRows S G)) i ->
          (S.B.mulVec x) i = S.d i} := by
  let J := Inter.inter (faceTightRows S F) (faceTightRows S G)
  let H0 := {x | Membership.mem S.poly x /\ forall i, Membership.mem J i -> (S.B.mulVec x) i = S.d i}
  have hH0_face : IsFace S.poly H0 := isFace_finset_inter S J
  have hF_H0 : Set.Subset F H0 := fun x hxF =>
    And.intro (hF hxF) (fun i hi => (mem_faceTightRows_iff.mp (Finset.mem_inter.mp hi).1) x hxF)
  have hG_H0 : Set.Subset G H0 := fun x hxG =>
    And.intro (hG hxG) (fun i hi => (mem_faceTightRows_iff.mp (Finset.mem_inter.mp hi).2) x hxG)
  have hsub1 : Set.Subset (faceJoin S.poly F G) H0 := faceJoin_minimal hH0_face hF_H0 hG_H0
  have hsub2 : Set.Subset H0 (faceJoin S.poly F G) := by
    intro x hxH0
    refine And.intro hxH0.1 (fun H hH hFH hGH => ?_)
    have hHne : H.Nonempty := Exists.intro hFne.some (hFH hFne.some_mem)
    have hHeq := face_eq_inter_faceTightRows S hH hHne
    rw [hHeq]
    refine And.intro hxH0.1 (fun i hi => hxH0.2 i ?_)
    have hi_mem := mem_faceTightRows_iff.mp hi
    exact Finset.mem_inter.mpr (And.intro
      (mem_faceTightRows_iff.mpr (fun y hyF => hi_mem y (hFH hyF)))
      (mem_faceTightRows_iff.mpr (fun y hyG => hi_mem y (hGH hyG))))
  exact Set.Subset.antisymm hsub1 hsub2

/-- For any subsets `F, G` of `S.poly`, `faceJoin S.poly F G` is a face of `S.poly`. -/
theorem faceJoin_isFace {p q n : Nat} (S : LinSys p q n) {F G : Set (Fin n -> Rat)}
    (hF : Set.Subset F S.poly) (hG : Set.Subset G S.poly) :
    IsFace S.poly (faceJoin S.poly F G) := by
  by_cases hFne : F.Nonempty
  . by_cases hGne : G.Nonempty
    . rw [faceJoin_eq_inter_tight S hF hG hFne hGne]
      exact isFace_finset_inter S _
    . have hGemp : G = EmptyCollection.emptyCollection := Set.not_nonempty_iff_eq_empty.mp hGne
      rw [hGemp]
      have hsub : faceJoin S.poly F EmptyCollection.emptyCollection = faceJoin S.poly F F := by
        ext x
        simp only [faceJoin, Set.mem_ofPred_eq]
        constructor
        . intro h; exact And.intro h.1 (fun H hH hFH _ => h.2 H hH hFH (Set.empty_subset H))
        . intro h; exact And.intro h.1 (fun H hH hFH _ => h.2 H hH hFH hFH)
      rw [hsub, faceJoin_eq_inter_tight S hF hF hFne hFne]
      exact isFace_finset_inter S _
  . have hFemp : F = EmptyCollection.emptyCollection := Set.not_nonempty_iff_eq_empty.mp hFne
    by_cases hGne : G.Nonempty
    . rw [faceJoin_comm, hFemp]
      have hsub : faceJoin S.poly G EmptyCollection.emptyCollection = faceJoin S.poly G G := by
        ext x
        simp only [faceJoin, Set.mem_ofPred_eq]
        constructor
        . intro h; exact And.intro h.1 (fun H hH hGH _ => h.2 H hH hGH (Set.empty_subset H))
        . intro h; exact And.intro h.1 (fun H hH hGH _ => h.2 H hH hGH hGH)
      rw [hsub, faceJoin_eq_inter_tight S hG hG hGne hGne]
      exact isFace_finset_inter S _
    . have hGemp : G = EmptyCollection.emptyCollection := Set.not_nonempty_iff_eq_empty.mp hGne
      have hemp_j : faceJoin S.poly F G = EmptyCollection.emptyCollection := by
        ext x
        simp only [faceJoin, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        exact h.2 EmptyCollection.emptyCollection (And.intro (Set.empty_subset _) (Or.inl rfl))
          (by rw [hFemp]; exact Set.Subset.refl _) (by rw [hGemp]; exact Set.Subset.refl _)
      rw [hemp_j]
      exact And.intro (Set.empty_subset _) (Or.inl rfl)

/-- If `F` is a face of `S.poly`, then `IsVertex F v <-> IsVertex S.poly v /\ v in F`. -/
theorem isVertex_face_iff {p q n : Nat} (S : LinSys p q n) {F : Set (Fin n -> Rat)}
    (hF : IsFace S.poly F) (v : Fin n -> Rat) :
    IsVertex F v <-> IsVertex S.poly v /\ Membership.mem F v := by
  constructor
  . intro hvF
    refine And.intro (And.intro (hF.1 hvF.1) (isFace_trans S hF hvF.2)) hvF.1
  . intro h
    have hvP := h.1
    have hvF := h.2
    exact And.intro hvF (isFace_of_subset hvP.2 (Set.singleton_subset_iff.mpr hvF) hF.1)

/-- Every nonempty face `F` of a bounded rational polyhedron `S.poly` equals the convex hull of
the vertices of `S.poly` contained in `F`. -/
theorem face_eq_convexHull_vertices {p q n : Nat} (S : LinSys p q n) (hbnd : IsBounded S.poly)
    {F : Set (Fin n -> Rat)} (hF : IsFace S.poly F) (hFne : F.Nonempty) :
    F = convexHull Rat {v | IsVertex S.poly v /\ Membership.mem F v} := by
  have hFrat_ex := face_isRationalPolyhedron S hF
  cases hFrat_ex with | intro m h1 =>
  cases h1 with | intro M h2 =>
  cases h2 with | intro r hFrat =>
  let SF : LinSys 0 m n := { A := 0, b := 0, B := M, d := r }
  have hSF_poly : SF.poly = F := by
    rw [hFrat]
    ext x
    simp [LinSys.poly, SF, Pi.le_def]
  have hSF_ne : SF.poly.Nonempty := by rw [hSF_poly]; exact hFne
  have hSF_bnd : IsBounded SF.poly := by
    rw [hSF_poly]
    exact isBounded_subset hF.1 hbnd
  have hconv := bounded_polyhedron_eq_conv_vertices SF hSF_ne hSF_bnd
  rw [hSF_poly] at hconv
  have hset : {v | IsVertex F v} = {v | IsVertex S.poly v /\ Membership.mem F v} := by
    ext v
    exact isVertex_face_iff S hF v
  rw [hset] at hconv
  exact hconv

/-- Two faces of a bounded polyhedron `S.poly` with identical vertex subsets are equal. -/
theorem faces_eq_of_same_vertices {p q n : Nat} (S : LinSys p q n) (hbnd : IsBounded S.poly)
    {F G : Set (Fin n -> Rat)} (hF : IsFace S.poly F) (hG : IsFace S.poly G)
    (hsame : forall v, IsVertex S.poly v -> (Membership.mem F v <-> Membership.mem G v)) :
    F = G := by
  by_cases hFne : F.Nonempty
  . have hVne : {v | IsVertex S.poly v /\ Membership.mem F v}.Nonempty := by
      have hFeq := face_eq_convexHull_vertices S hbnd hF hFne
      by_contra hno
      have hemp : {v | IsVertex S.poly v /\ Membership.mem F v} = EmptyCollection.emptyCollection :=
        Set.not_nonempty_iff_eq_empty.mp hno
      rw [hemp, convexHull_empty] at hFeq
      rw [hFeq] at hFne
      exact Set.not_nonempty_empty hFne
    cases hVne with | intro hv0 hv0_mem =>
    have hGne : G.Nonempty := Exists.intro hv0 ((hsame hv0 hv0_mem.1).mp hv0_mem.2)
    rw [face_eq_convexHull_vertices S hbnd hF hFne, face_eq_convexHull_vertices S hbnd hG hGne]
    congr 1
    ext v
    exact and_congr_right (fun hv => hsame v hv)
  . have hFemp : F = EmptyCollection.emptyCollection := Set.not_nonempty_iff_eq_empty.mp hFne
    by_cases hGne : G.Nonempty
    . have hVne : {v | IsVertex S.poly v /\ Membership.mem G v}.Nonempty := by
        have hGeq := face_eq_convexHull_vertices S hbnd hG hGne
        by_contra hno
        have hemp : {v | IsVertex S.poly v /\ Membership.mem G v} = EmptyCollection.emptyCollection :=
          Set.not_nonempty_iff_eq_empty.mp hno
        rw [hemp, convexHull_empty] at hGeq
        rw [hGeq] at hGne
        exact Set.not_nonempty_empty hGne
      cases hVne with | intro hv0 hv0_mem =>
      have hv0F := (hsame hv0 hv0_mem.1).mpr hv0_mem.2
      rw [hFemp] at hv0F
      exact False.elim (Set.notMem_empty hv0 hv0F)
    . exact hFemp.trans (Set.not_nonempty_iff_eq_empty.mp hGne).symm

/-- Definition 3.4: Zero set `Z(F) = {i in Fin n | forall x in F, x_i = 0}` of a face `F`. -/
noncomputable def zeroSet {n : Nat} (F : Set (Fin n -> Rat)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => forall x, Membership.mem F x -> x i = 0)

/-- Membership in `zeroSet F`. -/
@[simp]
theorem mem_zeroSet_iff {n : Nat} {F : Set (Fin n -> Rat)} {i : Fin n} :
    Membership.mem (zeroSet F) i <-> forall x, Membership.mem F x -> x i = 0 := by
  classical
  simp [zeroSet]

/-- On a standard-form system `S : StdSys p n`, `faceTightRows S.toLinSys F` equals `zeroSet F`. -/
theorem faceTightRows_stdSys_eq_zeroSet {p n : Nat} (S : StdSys p n) (F : Set (Fin n -> Rat)) :
    faceTightRows S.toLinSys F = zeroSet F := by
  ext i
  rw [mem_faceTightRows_iff, mem_zeroSet_iff]
  constructor
  . intro h x hx
    have hi := h x hx
    change ((-1 : Matrix (Fin n) (Fin n) Rat).mulVec x) i = (0 : Fin n -> Rat) i at hi
    rw [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.zero_apply] at hi
    linarith
  . intro h x hx
    change ((-1 : Matrix (Fin n) (Fin n) Rat).mulVec x) i = (0 : Fin n -> Rat) i
    rw [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.zero_apply, h x hx, neg_zero]

/-- Key claim in Lemma 3.5: every nonempty face `F` of `S.poly` equals `{x in S.poly | forall i in Z(F), x_i = 0}`. -/
theorem face_eq_zeroSet_inter {p n : Nat} (S : StdSys p n) {F : Set (Fin n -> Rat)}
    (hF : IsFace S.poly F) (hFne : F.Nonempty) :
    F = {x | Membership.mem S.poly x /\ forall i, Membership.mem (zeroSet F) i -> x i = 0} := by
  have h1 := face_eq_inter_faceTightRows S.toLinSys hF hFne
  rw [faceTightRows_stdSys_eq_zeroSet S F] at h1
  ext x
  nth_rw 1 [h1]
  simp only [Set.mem_ofPred_eq]
  constructor
  . intro hx
    refine And.intro hx.1 (fun i hi => ?_)
    have hi2 := hx.2 i hi
    change ((-1 : Matrix (Fin n) (Fin n) Rat).mulVec x) i = (0 : Fin n -> Rat) i at hi2
    rw [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.zero_apply] at hi2
    linarith
  . intro hx
    refine And.intro hx.1 (fun i hi => ?_)
    change ((-1 : Matrix (Fin n) (Fin n) Rat).mulVec x) i = (0 : Fin n -> Rat) i
    rw [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.zero_apply, hx.2 i hi, neg_zero]

/-- Anti-monotonicity of `zeroSet` on arbitrary sets. -/
theorem zeroSet_anti {n : Nat} {F G : Set (Fin n -> Rat)} (hFG : Set.Subset F G) :
    zeroSet G <= zeroSet F := by
  intro i hi
  rw [mem_zeroSet_iff] at hi
  rw [mem_zeroSet_iff]
  intro x hxF
  exact hi x (hFG hxF)

/-- Lemma 3.5 (complete statement): anti-isomorphism `F <= G <-> Z(G) <= Z(F)`, `F = G <-> Z(F) = Z(G)`,
and `Z(F vee G) = Z(F) cap Z(G)` for nonempty faces `F, G` of `S.poly`. -/
theorem lemma3_5_zeroSet {p n : Nat} (S : StdSys p n) {F G : Set (Fin n -> Rat)}
    (hF : IsFace S.poly F) (hG : IsFace S.poly G) (hFne : F.Nonempty) (hGne : G.Nonempty) :
    (Set.Subset F G <-> zeroSet G <= zeroSet F) /\
    (F = G <-> zeroSet F = zeroSet G) /\
    (zeroSet (faceJoin S.poly F G) = Inter.inter (zeroSet F) (zeroSet G)) := by
  have hsub_of_Z : forall {A B : Set (Fin n -> Rat)},
      IsFace S.poly A -> IsFace S.poly B -> B.Nonempty ->
      zeroSet B <= zeroSet A -> Set.Subset A B := by
    intro A B hA hB hBne hZ x hxA
    rw [face_eq_zeroSet_inter S hB hBne]
    exact And.intro (hA.1 hxA) (fun i hiB => (mem_zeroSet_iff.mp (hZ hiB)) x hxA)
  have hsub_iff : Set.Subset F G <-> zeroSet G <= zeroSet F :=
    Iff.intro zeroSet_anti (hsub_of_Z hF hG hGne)
  have heq_iff : F = G <-> zeroSet F = zeroSet G := by
    constructor
    . intro h; rw [h]
    . intro hZ
      exact Set.Subset.antisymm (hsub_of_Z hF hG hGne (by rw [hZ]))
        (hsub_of_Z hG hF hFne (by rw [hZ]))
  have hjoin_Z : zeroSet (faceJoin S.poly F G) = Inter.inter (zeroSet F) (zeroSet G) := by
    have hsub1 : zeroSet (faceJoin S.poly F G) <= Inter.inter (zeroSet F) (zeroSet G) := by
      intro i hi
      exact Finset.mem_inter.mpr (And.intro
        (Finset.mem_of_subset (zeroSet_anti (subset_faceJoin_left hF.1)) hi)
        (Finset.mem_of_subset (zeroSet_anti (subset_faceJoin_right hG.1)) hi))
    have hsub2 : Inter.inter (zeroSet F) (zeroSet G) <= zeroSet (faceJoin S.poly F G) := by
      intro i hi
      rw [mem_zeroSet_iff]
      intro x hxJ
      have hx_eq : Membership.mem (faceJoin S.toLinSys.poly F G) x := hxJ
      rw [faceJoin_eq_inter_tight S.toLinSys hF.1 hG.1 hFne hGne] at hx_eq
      rw [faceTightRows_stdSys_eq_zeroSet, faceTightRows_stdSys_eq_zeroSet] at hx_eq
      have hxi := hx_eq.2 i hi
      change ((-1 : Matrix (Fin n) (Fin n) Rat).mulVec x) i = (0 : Fin n -> Rat) i at hxi
      rw [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.zero_apply] at hxi
      linarith
    exact Finset.Subset.antisymm hsub1 hsub2
  exact And.intro hsub_iff (And.intro heq_iff hjoin_Z)

/-- `[Burton12-P2-3]` Implicit-equality complementarity characterization in standard form:
two vertices `u, v` of `S.poly` have `faceJoin S.poly {u} {v} = S.poly` if and only if
`zeroSet {u} cap zeroSet {v} = zeroSet S.poly` (note `= empty` fails when `Z(P) != empty`). -/
theorem zeroSet_join_eq_poly_iff {p n : Nat} (S : StdPolytope p n) {u v : Fin n -> Rat}
    (hu : IsVertex S.sys.poly u) (hv : IsVertex S.sys.poly v) :
    faceJoin S.sys.poly {u} {v} = S.sys.poly <->
      Inter.inter (zeroSet {u}) (zeroSet {v}) = zeroSet S.sys.poly := by
  have h1 := (lemma3_5_zeroSet S.sys hu.2 hv.2 (Exists.intro u rfl) (Exists.intro v rfl)).2.2
  have h2 := (lemma3_5_zeroSet S.sys (faceJoin_isFace S.sys.toLinSys
    (Set.singleton_subset_iff.mpr hu.1) (Set.singleton_subset_iff.mpr hv.1))
    (isFace_self S.sys.poly)
    (Exists.intro u (subset_faceJoin_left (Set.singleton_subset_iff.mpr hu.1) rfl))
    S.nonempty).2.1
  change faceJoin S.sys.poly {u} {v} = S.sys.poly <->
    zeroSet (faceJoin S.sys.poly {u} {v}) = zeroSet S.sys.poly at h2
  rw [h1] at h2
  exact h2

end StandardFormAndZeroSets

/-! ## Section 2: Simple Polytopes, Tangent Cones, and 1-Skeleton Connectivity -/

section SimplePolytopesAndConnectivity

/-- A rational polyhedron `P` is simple when every vertex lies in exactly `affDim P` facets. -/
def IsSimple {n : Nat} (P : Set (Fin n -> Rat)) : Prop :=
  forall v : Fin n -> Rat, IsVertex P v ->
    Exists fun fs : Finset (Set (Fin n -> Rat)) =>
      fs.card = affDim P /\
        forall F : Set (Fin n -> Rat), Membership.mem fs F <-> (IsFacet P F /\ Membership.mem F v)

/-- A rational polyhedron `P` is simplicial when every facet contains exactly `affDim P` vertices. -/
def IsSimplicial {n : Nat} (P : Set (Fin n -> Rat)) : Prop :=
  forall F : Set (Fin n -> Rat), IsFacet P F ->
    Exists fun vs : Finset (Fin n -> Rat) =>
      vs.card = affDim P /\
        forall v : Fin n -> Rat, Membership.mem vs v <-> (IsVertex P v /\ Membership.mem F v)

/-- The `i`-th facet of a minimal-description `Polytope n`. -/
def Polytope.facet {n : Nat} (P : Polytope n) (i : Fin P.q) : Set (Fin n -> Rat) :=
  {x | Membership.mem P.sys.poly x /\ (P.sys.B.mulVec x) i = P.sys.d i}

/-- Every `P.facet i` is a facet of `P.sys.poly`. -/
theorem Polytope.facet_isFacet {n : Nat} (P : Polytope n) (i : Fin P.q) :
    IsFacet P.sys.poly (P.facet i) :=
  P.minDesc.row_facet i

/-- Distinct indices yield distinct facets of `P.sys.poly`. -/
theorem Polytope.facet_inj {n : Nat} (P : Polytope n) : Function.Injective P.facet := by
  intro i j hij
  by_contra hne
  exact P.minDesc.rows_distinct i j hne hij

/-- Every facet of `P.sys.poly` equals `P.facet i` for a unique `i : Fin P.q`. -/
theorem Polytope.existsUnique_facet_idx {n : Nat} (P : Polytope n) {F : Set (Fin n -> Rat)}
    (hF : IsFacet P.sys.poly F) :
    Exists fun i : Fin P.q => F = P.facet i /\ forall j : Fin P.q, F = P.facet j -> j = i :=
  every_facet_of_minimalDesc P.minDesc hF

/-- For a minimal-description `Polytope n`, `IsSimple` holds iff `(tightRows P.sys v).card = affDim P.sys.poly`
at every vertex `v`. -/
theorem Polytope.isSimple_iff {n : Nat} (P : Polytope n) :
    IsSimple P.sys.poly <->
      forall v : Fin n -> Rat, IsVertex P.sys.poly v ->
        (tightRows P.sys v).card = affDim P.sys.poly := by
  classical
  constructor
  . intro hsimp v hv
    have hfs := hsimp v hv
    cases hfs with | intro fs hfs_spec =>
    have hbij : (tightRows P.sys v).image P.facet = fs := by
      ext F
      simp only [Finset.mem_image, mem_tightRows_iff]
      constructor
      . intro hi
        cases hi with | intro i hi1 =>
        rw [<- hi1.2]
        exact (hfs_spec.2 (P.facet i)).mpr (And.intro (P.facet_isFacet i) (And.intro hv.1 hi1.1))
      . intro hF
        have hF_fac := (hfs_spec.2 F).mp hF
        cases P.existsUnique_facet_idx hF_fac.1 with | intro i hi =>
        refine Exists.intro i (And.intro ?_ hi.1.symm)
        have hvF : Membership.mem (P.facet i) v := by rw [<- hi.1]; exact hF_fac.2
        exact hvF.2
    rw [<- hfs_spec.1, <- hbij, Finset.card_image_of_injective _ P.facet_inj]
  . intro hcard v hv
    refine Exists.intro ((tightRows P.sys v).image P.facet) (And.intro ?_ (fun F => ?_))
    . rw [Finset.card_image_of_injective _ P.facet_inj, hcard v hv]
    . simp only [Finset.mem_image, mem_tightRows_iff]
      constructor
      . intro hi
        cases hi with | intro i hi1 =>
        rw [<- hi1.2]
        exact And.intro (P.facet_isFacet i) (And.intro hv.1 hi1.1)
      . intro hF
        cases P.existsUnique_facet_idx hF.1 with | intro i hi =>
        refine Exists.intro i (And.intro ?_ hi.1.symm)
        have hvF : Membership.mem (P.facet i) v := by rw [<- hi.1]; exact hF.2
        exact hvF.2

/-- Pure-ASCII alias for `Rat`-linear maps using `AddCommGroup.toAddCommMonoid`. -/
abbrev RatLM (V W : Type*) [AddCommGroup V] [Module Rat V] [AddCommGroup W] [Module Rat W] :=
  @LinearMap Rat Rat DivisionRing.toRing.toSemiring DivisionRing.toRing.toSemiring
    (RingHom.id Rat) V W AddCommGroup.toAddCommMonoid AddCommGroup.toAddCommMonoid
    inferInstance inferInstance

/-- Pure-ASCII alias for `Rat`-linear equivalences using `AddCommGroup.toAddCommMonoid`. -/
abbrev RatLE (V W : Type*) [AddCommGroup V] [Module Rat V] [AddCommGroup W] [Module Rat W] :=
  @LinearEquiv Rat Rat DivisionRing.toRing.toSemiring DivisionRing.toRing.toSemiring
    (RingHom.id Rat) (RingHom.id Rat) inferInstance inferInstance
    V W AddCommGroup.toAddCommMonoid AddCommGroup.toAddCommMonoid
    inferInstance inferInstance

/-- Subspace of `affDir P.sys.poly` orthogonal to the inequality rows in `s`. -/
def Polytope.kerRows {n : Nat} (P : Polytope n) (s : Finset (Fin P.q)) :
    Submodule Rat (affDir P.sys.poly) where
  carrier := {w | forall i, Membership.mem s i -> dotProduct (P.sys.B i) w.1 = 0}
  add_mem' {a b} ha hb i hi := by
    change dotProduct (P.sys.B i) (a.1 + b.1) = 0
    rw [dotProduct_add, ha i hi, hb i hi, add_zero]
  zero_mem' i _ := dotProduct_zero _
  smul_mem' c {x} ha i hi := by
    change dotProduct (P.sys.B i) (HSMul.hSMul c x.1) = 0
    rw [dotProduct_smul, smul_eq_mul, ha i hi, mul_zero]

/-- Adding one row drops the `finrank` of `P.kerRows` by at most `1`. -/
theorem Polytope.finrank_kerRows_insert {n : Nat} (P : Polytope n) (s : Finset (Fin P.q))
    (i : Fin P.q) :
    Module.finrank Rat (P.kerRows s) <= Module.finrank Rat (P.kerRows (insert i s)) + 1 := by
  let l : RatLM (P.kerRows s) Rat :=
    { toFun := fun w => dotProduct (P.sys.B i) w.1.1
      map_add' := fun a b => dotProduct_add _ a.1.1 b.1.1
      map_smul' := fun r a => by simp [dotProduct_smul] }
  have hrn := LinearMap.finrank_range_add_finrank_ker l
  have hrange : Module.finrank Rat (LinearMap.range l) <= 1 := by
    have h := Submodule.finrank_le (LinearMap.range l)
    rwa [Module.finrank_self] at h
  have hker_le : Module.finrank Rat (LinearMap.ker l) <=
      Module.finrank Rat (P.kerRows (insert i s)) := by
    have hmap : Submodule.map (P.kerRows s).subtype (LinearMap.ker l) <= P.kerRows (insert i s) := by
      intro w hw j hj
      cases hw with | intro wsub hwsub =>
      have hw' := wsub.2
      have hkerw := hwsub.1
      have hweq := hwsub.2
      rw [<- hweq]
      rcases Finset.mem_insert.mp hj with rfl | hjs
      . exact hkerw
      . exact hw' j hjs
    have h1 := Submodule.finrank_map_subtype_eq (P.kerRows s) (LinearMap.ker l)
    have h2 := Submodule.finrank_mono hmap
    rw [h1] at h2
    exact h2
  omega

/-- Lower bound: `affDim P <= (P.kerRows s).finrank + s.card` for every `s`. -/
theorem Polytope.affDim_le_finrank_kerRows_add_card {n : Nat} (P : Polytope n) :
    forall s : Finset (Fin P.q),
      affDim P.sys.poly <= Module.finrank Rat (P.kerRows s) + s.card := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have htop : P.kerRows EmptyCollection.emptyCollection = Top.top := by
      ext w
      simp [Polytope.kerRows]
    rw [htop, finrank_top, Finset.card_empty, add_zero]
    rfl
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    have hstep := P.finrank_kerRows_insert s i
    omega

/-- Every vertex of a `Polytope n` lies in at least `affDim P` facets. -/
theorem Polytope.affDim_le_card_tightRows {n : Nat} (P : Polytope n) {v : Fin n -> Rat}
    (hv : IsVertex P.sys.poly v) : affDim P.sys.poly <= (tightRows P.sys v).card := by
  have hbas := ((isVertex_iff_feasible_basicSol P.sys v).mp hv).2
  have hbot : P.kerRows (tightRows P.sys v) = Bot.bot := by
    rw [eq_bot_iff]
    intro w hw
    apply Subtype.ext
    have hwA : P.sys.A.mulVec w.1 = 0 := by
      have hwker : Membership.mem (affDir P.sys.poly) w.1 := w.2
      change Membership.mem (LinearMap.ker P.sys.A.mulVecLin) w.1
      rw [P.minDesc.ker_eq_affDir]
      exact hwker
    exact hbas.2 w.1 hwA (fun i hi => hw i (mem_tightRows_iff.mpr hi))
  have hle := P.affDim_le_finrank_kerRows_add_card (tightRows P.sys v)
  rw [hbot, finrank_bot, zero_add] at hle
  exact hle

/-- At a vertex `v` lying in exactly `d = affDim P` facets, the tight-row functional map
`affDir P -> (tightRows P.sys v -> Rat)` is a linear equivalence. -/
noncomputable def Polytope.simpleVertexIso {n : Nat} (P : Polytope n) {v : Fin n -> Rat}
    (hv : IsVertex P.sys.poly v) (hdeg : (tightRows P.sys v).card = affDim P.sys.poly) :
    RatLE (affDir P.sys.poly) (tightRows P.sys v -> Rat) := by
  let L : RatLM (affDir P.sys.poly) (tightRows P.sys v -> Rat) :=
    { toFun := fun w i => dotProduct (P.sys.B i.1) w.1
      map_add' := fun a b => by ext i; exact dotProduct_add _ a.1 b.1
      map_smul' := fun c a => by ext i; simp [dotProduct_smul] }
  have hbas := ((isVertex_iff_feasible_basicSol P.sys v).mp hv).2
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    apply Subtype.ext
    have hwA : P.sys.A.mulVec w.1 = 0 := by
      have hwker : Membership.mem (affDir P.sys.poly) w.1 := w.2
      change Membership.mem (LinearMap.ker P.sys.A.mulVecLin) w.1
      rw [P.minDesc.ker_eq_affDir]
      exact hwker
    exact hbas.2 w.1 hwA (fun i hi => congrFun hw (Subtype.mk i (mem_tightRows_iff.mpr hi)))
  have hrange : LinearMap.range L = Top.top := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hLinj]
    change affDim P.sys.poly = Module.finrank Rat (tightRows P.sys v -> Rat)
    rw [Module.finrank_pi, Fintype.card_coe, hdeg]
  exact (LinearEquiv.ofInjective L hLinj).trans (LinearEquiv.ofTop (LinearMap.range L) hrange)

/-- Helper: small perturbation inside `P.sys.poly` along a direction `e in affDir P` that is
nonpositive on all tight inequalities of `x in P.sys.poly`. -/
theorem Polytope.exists_pos_step_mem {n : Nat} (P : Polytope n) {x : Fin n -> Rat}
    (hx : Membership.mem P.sys.poly x) {e : Fin n -> Rat} (he : Membership.mem (affDir P.sys.poly) e)
    (heB : forall i : Fin P.q, (P.sys.B.mulVec x) i = P.sys.d i -> (P.sys.B.mulVec e) i <= 0) :
    Exists fun eps : Rat => 0 < eps /\ Membership.mem P.sys.poly (x + HSMul.hSMul eps e) := by
  classical
  let bad := Finset.univ.filter (fun i : Fin P.q =>
    (P.sys.B.mulVec x) i < P.sys.d i /\ 0 < (P.sys.B.mulVec e) i)
  let eps : Rat := if h : bad.Nonempty then
    bad.inf' h (fun i => (P.sys.d i - (P.sys.B.mulVec x) i) / (P.sys.B.mulVec e) i) else 1
  have heps_pos : 0 < eps := by
    dsimp only [eps]
    by_cases h : bad.Nonempty
    . simp only [h, dite_true, Finset.lt_inf'_iff]
      intro i hi
      have hbi := (Finset.mem_filter.mp hi).2
      exact div_pos (sub_pos.mpr hbi.1) hbi.2
    . simp only [h, dite_false]; norm_num
  have heA : P.sys.A.mulVec e = 0 := by
    change Membership.mem (LinearMap.ker P.sys.A.mulVecLin) e
    rw [P.minDesc.ker_eq_affDir]
    exact he
  refine Exists.intro eps (And.intro heps_pos (And.intro ?_ (fun i => ?_)))
  . rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx.1, heA, smul_zero, add_zero]
  . rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases lt_or_eq_of_le (hx.2 i) with hlt | heq
    . by_cases hei : 0 < (P.sys.B.mulVec e) i
      . have him : Membership.mem bad i := Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) (And.intro hlt hei))
        have hbad : bad.Nonempty := Exists.intro i him
        have heps_eq : eps = bad.inf' hbad
            (fun j => (P.sys.d j - (P.sys.B.mulVec x) j) / (P.sys.B.mulVec e) j) := by
          simp only [eps, hbad, dite_true]
        have hle : eps <= (P.sys.d i - (P.sys.B.mulVec x) i) / (P.sys.B.mulVec e) i := by
          rw [heps_eq]
          exact Finset.inf'_le (fun j => (P.sys.d j - (P.sys.B.mulVec x) j) / (P.sys.B.mulVec e) j) him
        have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hei)
        have hdiv : ((P.sys.d i - (P.sys.B.mulVec x) i) / (P.sys.B.mulVec e) i) *
            (P.sys.B.mulVec e) i = P.sys.d i - (P.sys.B.mulVec x) i := by
          field_simp [ne_of_gt hei]
        linarith
      . have hle0 : (P.sys.B.mulVec e) i <= 0 := not_lt.mp hei
        linarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt heps_pos) hle0]
    . have hle0 := heB i heq
      linarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt heps_pos) hle0]

/-- Affine dimension of `convexHull Rat {u, v}` is at most `1`. -/
theorem affDim_convexHull_pair_le_one {n : Nat} (u v : Fin n -> Rat) :
    affDim (convexHull Rat ({u, v} : Set (Fin n -> Rat))) <= 1 := by
  let S : Set (Fin n -> Rat) := {w | Exists fun t : Rat => w = u + HSMul.hSMul t (v - u)}
  have hSconv : Convex Rat S := by
    intro x hx y hy a b _ _ hab
    cases hx with | intro tx htx =>
    cases hy with | intro ty hty =>
    refine Exists.intro (a * tx + b * ty) ?_
    rw [htx, hty]
    calc HSMul.hSMul a (u + HSMul.hSMul tx (v - u)) + HSMul.hSMul b (u + HSMul.hSMul ty (v - u)) =
          HSMul.hSMul (a + b) u + HSMul.hSMul (a * tx + b * ty) (v - u) := by module
      _ = u + HSMul.hSMul (a * tx + b * ty) (v - u) := by rw [hab, one_smul]
  have hsub : Set.Subset (convexHull Rat ({u, v} : Set (Fin n -> Rat))) S :=
    convexHull_min (fun z hz => by
      rcases hz with rfl | rfl
      . exact Exists.intro 0 (by module)
      . exact Exists.intro 1 (by module)) hSconv
  have hdir : affDir (convexHull Rat ({u, v} : Set (Fin n -> Rat))) <=
      Submodule.span Rat ({v - u} : Set (Fin n -> Rat)) := by
    refine Submodule.span_le.mpr ?_
    intro d hd
    cases hd with | intro x hx1 =>
    cases hx1.2 with | intro y hy1 =>
    cases hsub hx1.1 with | intro tx hx_eq =>
    cases hsub hy1.1 with | intro ty hy_eq =>
    have hxy : d = HSMul.hSMul (tx - ty) (v - u) := by rw [hy1.2, hx_eq, hy_eq]; module
    rw [hxy]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hrank : Module.finrank Rat (Submodule.span Rat ({v - u} : Set (Fin n -> Rat))) <= 1 := by
    by_cases hvu : v - u = 0
    . have hbot : Submodule.span Rat ({v - u} : Set (Fin n -> Rat)) = Bot.bot := by simp [hvu]
      rw [hbot, finrank_bot]; exact Nat.zero_le 1
    . rw [finrank_span_singleton hvu]
  exact le_trans (Submodule.finrank_mono hdir) hrank

/-- Helper: two linearly separated directions inside `affDir F` force `2 <= affDim F`. -/
theorem affDim_ge_two_of_dirs {n : Nat} {F : Set (Fin n -> Rat)} {e1 e2 : Fin n -> Rat}
    (h1 : Membership.mem (affDir F) e1) (h2 : Membership.mem (affDir F) e2)
    (l : RatLM (Fin n -> Rat) Rat) (hl1 : Not (l e1 = 0)) (hl2 : l e2 = 0)
    (he2_ne : Not (e2 = 0)) : 2 <= affDim F := by
  let S1 := Submodule.span Rat ({e2} : Set (Fin n -> Rat))
  let S2 := Submodule.span Rat ({e1, e2} : Set (Fin n -> Rat))
  have hS1_dim : Module.finrank Rat S1 = 1 := finrank_span_singleton he2_ne
  have hS1_le : S1 <= S2 := Submodule.span_mono (fun z hz => by simp [hz])
  have he1_not : Not (Membership.mem S1 e1) := by
    intro hm
    cases Submodule.mem_span_singleton.mp hm with | intro c hc =>
    apply hl1
    rw [<- hc, map_smul, hl2, smul_zero]
  have hS1_lt : S1 < S2 := lt_of_le_of_ne hS1_le fun heq => by
    apply he1_not
    rw [heq]
    exact Submodule.subset_span (by simp)
  have hS2_le : S2 <= affDir F := Submodule.span_le.mpr fun z hz => by
    rcases hz with rfl | rfl; exact h1; exact h2
  have hlt := Submodule.finrank_lt_finrank_of_lt hS1_lt
  have hle := Submodule.finrank_mono hS2_le
  change Module.finrank Rat S2 <= affDim F at hle
  omega

/-- Helper: `dotProduct e e > 0` for any nonzero rational vector `e`. -/
theorem dotProduct_self_pos {n : Nat} {e : Fin n -> Rat} (he : Not (e = 0)) :
    0 < dotProduct e e := by
  have hex : Exists fun k : Fin n => Not (e k = 0) := by
    by_contra hno
    apply he
    ext k
    by_contra hne
    exact hno (Exists.intro k hne)
  cases hex with | intro k hk =>
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (e j))
    (Exists.intro k (And.intro (Finset.mem_univ k) (mul_self_pos.mpr hk)))

/-- Shooting from a vertex `v` along a 1-dimensional tangent ray `e` reaches an adjacent vertex `w`
which is the unique vertex != `v` satisfying all `J`-constraints. -/
theorem Polytope.shoot_extreme_ray {n : Nat} (P : Polytope n) {v e : Fin n -> Rat}
    (hv : IsVertex P.sys.poly v) (he_aff : Membership.mem (affDir P.sys.poly) e) (he_ne : Not (e = 0))
    (he_cone : forall i, Membership.mem (tightRows P.sys v) i -> (P.sys.B.mulVec e) i <= 0)
    (J : Finset (Fin P.q)) (hJ_sub : J <= tightRows P.sys v)
    (hJ_zero : forall j, Membership.mem J j -> (P.sys.B.mulVec e) j = 0)
    (hJ_rank1 : forall x, Membership.mem P.sys.poly x ->
      (forall j, Membership.mem J j -> (P.sys.B.mulVec x) j = P.sys.d j) ->
      Exists fun s : Rat => 0 <= s /\ x = v + HSMul.hSMul s e) :
    Exists fun tStar : Rat => 0 < tStar /\
      let w := v + HSMul.hSMul tStar e
      IsAdjacent P.sys.poly v w /\
      (forall j, Membership.mem J j -> (P.sys.B.mulVec w) j = P.sys.d j) /\
      (forall z, IsVertex P.sys.poly z -> Not (z = v) ->
        (forall j, Membership.mem J j -> (P.sys.B.mulVec z) j = P.sys.d j) -> z = w) := by
  classical
  have heA : P.sys.A.mulVec e = 0 := by
    change Membership.mem (LinearMap.ker P.sys.A.mulVecLin) e
    rw [P.minDesc.ker_eq_affDir]
    exact he_aff
  let posRows := Finset.univ.filter (fun k : Fin P.q => 0 < (P.sys.B.mulVec e) k)
  have hpos_ne : posRows.Nonempty := by
    by_contra hno
    have hrec : Membership.mem P.sys.recCone e := And.intro heA (fun k => by
      by_contra hgt
      exact hno (Exists.intro k (Finset.mem_filter.mpr (And.intro (Finset.mem_univ k) (not_le.mp hgt)))))
    have hrec0 := (P.sys.isBounded_iff_recCone_eq_zero P.nonempty).mp P.bounded
    rw [hrec0, Set.mem_singleton_iff] at hrec
    exact he_ne hrec
  let ratio (k : Fin P.q) : Rat := (P.sys.d k - (P.sys.B.mulVec v) k) / (P.sys.B.mulVec e) k
  cases Finset.exists_min_image posRows ratio hpos_ne with | intro k0 hk0_spec =>
  have hk0_pos : 0 < (P.sys.B.mulVec e) k0 := (Finset.mem_filter.mp hk0_spec.1).2
  have hk0_lt : (P.sys.B.mulVec v) k0 < P.sys.d k0 := by
    rcases lt_or_eq_of_le (hv.1.2 k0) with hlt | heq
    . exact hlt
    . exfalso; linarith [he_cone k0 (mem_tightRows_iff.mpr heq)]
  let tStar : Rat := ratio k0
  have htStar_pos : 0 < tStar := div_pos (sub_pos.mpr hk0_lt) hk0_pos
  let w : Fin n -> Rat := v + HSMul.hSMul tStar e
  have hw_poly : Membership.mem P.sys.poly w := by
    refine And.intro (by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hv.1.1, heA, smul_zero, add_zero])
      (fun k => ?_)
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hdk : 0 < (P.sys.B.mulVec e) k
    . have hle := hk0_spec.2 k (Finset.mem_filter.mpr (And.intro (Finset.mem_univ k) hdk))
      have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hdk)
      have hdiv : ratio k * (P.sys.B.mulVec e) k = P.sys.d k - (P.sys.B.mulVec v) k := by
        dsimp only [ratio]; field_simp [ne_of_gt hdk]
      linarith
    . linarith [hv.1.2 k, mul_nonpos_of_nonneg_of_nonpos (le_of_lt htStar_pos) (not_lt.mp hdk)]
  have hw_ne : Not (v = w) := by
    intro heq
    have hsm : HSMul.hSMul tStar e = 0 := by
      have := congrArg (fun z => z - v) heq
      simpa [w] using this.symm
    rcases smul_eq_zero.mp hsm with ht0 | he0
    . linarith
    . exact he_ne he0
  let E : Set (Fin n -> Rat) :=
    {x | Membership.mem P.sys.poly x /\ forall j, Membership.mem J j -> (P.sys.B.mulVec x) j = P.sys.d j}
  have hE_face : IsFace P.sys.poly E := isFace_finset_inter P.sys J
  have hE_line : forall x, Membership.mem E x ->
      Exists fun s : Rat => 0 <= s /\ s <= tStar /\ x = v + HSMul.hSMul s e := by
    intro x hxE
    cases hJ_rank1 x hxE.1 hxE.2 with | intro s hs =>
    have hk0_le := hxE.1.2 k0
    rw [hs.2, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk0_le
    have hmul : s * (P.sys.B.mulVec e) k0 <= P.sys.d k0 - (P.sys.B.mulVec v) k0 := by linarith
    have hs_le : s <= tStar := by
      calc s = (s * (P.sys.B.mulVec e) k0) / (P.sys.B.mulVec e) k0 := by field_simp [ne_of_gt hk0_pos]
        _ <= (P.sys.d k0 - (P.sys.B.mulVec v) k0) / (P.sys.B.mulVec e) k0 :=
            div_le_div_of_nonneg_right hmul (le_of_lt hk0_pos)
    exact Exists.intro s (And.intro hs.1 (And.intro hs_le hs.2))
  have hE_eq_conv : E = convexHull Rat {v, w} := by
    ext x
    constructor
    . intro hxE
      cases hE_line x hxE with | intro s hs =>
      let b : Rat := s / tStar
      let a : Rat := 1 - b
      have ha_nn : 0 <= a := sub_nonneg.mpr ((div_le_one htStar_pos).mpr hs.2.1)
      have hb_nn : 0 <= b := div_nonneg hs.1 (le_of_lt htStar_pos)
      have hab : a + b = 1 := by ring
      have hcomb : x = HSMul.hSMul a v + HSMul.hSMul b w := by
        rw [hs.2.2]
        have hbt : b * tStar = s := by dsimp only [b]; field_simp [ne_of_gt htStar_pos]
        calc v + HSMul.hSMul s e =
              HSMul.hSMul (a + b) v + HSMul.hSMul (b * tStar) e := by rw [hab, one_smul, hbt]
          _ = HSMul.hSMul a v + HSMul.hSMul b (v + HSMul.hSMul tStar e) := by module
      rw [hcomb]
      exact (convex_convexHull Rat _) (subset_convexHull Rat _ (by simp))
        (subset_convexHull Rat _ (by simp)) ha_nn hb_nn hab
    . intro hxC
      have hvE : Membership.mem E v := And.intro hv.1 (fun j hj => mem_tightRows_iff.mp (hJ_sub hj))
      have hwE : Membership.mem E w := And.intro hw_poly (fun j hj => by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mem_tightRows_iff.mp (hJ_sub hj), hJ_zero j hj, mul_zero, add_zero])
      have hEconv : Convex Rat E := fun x1 hx1 x2 hx2 a b ha hb hab =>
        And.intro (P.sys.poly_convex hx1.1 hx2.1 ha hb hab) (fun j hj => by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hx1.2 j hj, hx2.2 j hj]
          calc a * P.sys.d j + b * P.sys.d j = (a + b) * P.sys.d j := by ring
            _ = P.sys.d j := by rw [hab, one_mul])
      exact convexHull_min (fun z hz => by rcases hz with rfl | rfl; exact hvE; exact hwE) hEconv hxC
  have hw_vert : IsVertex P.sys.poly w := by
    have hwE : Membership.mem E w := by rw [hE_eq_conv]; exact subset_convexHull Rat _ (by simp)
    have hee : 0 < dotProduct e e := dotProduct_self_pos he_ne
    have hface_w : IsFace E {w} := by
      refine And.intro (Set.singleton_subset_iff.mpr hwE)
        (Or.inr (Exists.intro e (Exists.intro (dotProduct e w) (And.intro ?_ ?_))))
      . intro x hxE
        cases hE_line x hxE with | intro s hs =>
        rw [hs.2.2]
        simp only [w, dotProduct_add, dotProduct_smul, smul_eq_mul]
        nlinarith [hs.2.1]
      . ext x
        simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor
        . rintro rfl; exact And.intro hwE rfl
        . intro hxpair
          cases hE_line x hxpair.1 with | intro s hs =>
          have hdot := hxpair.2
          rw [hs.2.2] at hdot
          simp only [w, dotProduct_add, dotProduct_smul, smul_eq_mul] at hdot
          have hs_eq : s = tStar := by
            have h1 : (s - tStar) * dotProduct e e = 0 := by linarith
            exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (ne_of_gt hee))
          rw [hs.2.2, hs_eq]
    exact And.intro hw_poly (isFace_trans P.sys hE_face hface_w)
  have hconv_face : IsFace P.sys.poly (convexHull Rat {v, w}) := by rw [<- hE_eq_conv]; exact hE_face
  have hw_J : forall j, Membership.mem J j -> (P.sys.B.mulVec w) j = P.sys.d j := fun j hj => by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mem_tightRows_iff.mp (hJ_sub hj), hJ_zero j hj, mul_zero, add_zero]
  have hw_uniq : forall z, IsVertex P.sys.poly z -> Not (z = v) ->
      (forall j, Membership.mem J j -> (P.sys.B.mulVec z) j = P.sys.d j) -> z = w := by
    intro z hz hzne hzJ
    cases hE_line z (And.intro hz.1 hzJ) with | intro s hs =>
    by_cases hs0 : s = 0
    . exfalso; apply hzne; rw [hs.2.2, hs0, zero_smul, add_zero]
    . by_cases hst : s = tStar
      . rw [hs.2.2, hst]
      . exfalso
        have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
        have hs_lt : s < tStar := lt_of_le_of_ne hs.2.1 hst
        have hz_bas := ((isVertex_iff_feasible_basicSol P.sys z).mp hz).2
        have he0 := hz_bas.2 e heA (fun k hk => by
          rw [hs.2.2, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
          by_cases hek : (P.sys.B.mulVec e) k = 0
          . exact hek
          . have hvk := hv.1.2 k
            have hwk := hw_poly.2 k
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hwk
            rcases lt_or_gt_of_ne hek with hlt | hgt
            . linarith [mul_neg_of_pos_of_neg hs_pos hlt]
            . nlinarith)
        exact he_ne he0
  exact Exists.intro tStar (And.intro htStar_pos
    (And.intro (And.intro hw_ne (And.intro hv (And.intro hw_vert hconv_face)))
      (And.intro hw_J hw_uniq)))

/-- Characterization of the `i`-neighbor of a simple vertex `v`: `tightRows v \ {i} <= tightRows w`,
and any vertex `z != v` satisfying `(tightRows v).erase i` equals `w` (and misses `i`). -/
theorem Polytope.simple_vertex_swap_char {n : Nat} (P : Polytope n) {v : Fin n -> Rat}
    (hv : IsVertex P.sys.poly v) (hdeg : (tightRows P.sys v).card = affDim P.sys.poly)
    {i : Fin P.q} (hi : Membership.mem (tightRows P.sys v) i) :
    Exists fun w : Fin n -> Rat =>
      IsAdjacent P.sys.poly v w /\ Not (Membership.mem (P.facet i) w) /\
      (tightRows P.sys v).erase i <= tightRows P.sys w /\
      (forall w' : Fin n -> Rat, IsAdjacent P.sys.poly v w' -> Not (Membership.mem (P.facet i) w') -> w' = w) /\
      (forall z : Fin n -> Rat, IsVertex P.sys.poly z -> Not (z = v) ->
        (tightRows P.sys v).erase i <= tightRows P.sys z -> z = w) := by
  classical
  let iso := P.simpleVertexIso hv hdeg
  let target : tightRows P.sys v -> Rat := fun j => if j.1 = i then -1 else 0
  let eSub := iso.symm target
  let e := eSub.1
  have he_aff : Membership.mem (affDir P.sys.poly) e := eSub.2
  have he_app : forall j : tightRows P.sys v, dotProduct (P.sys.B j.1) e = target j := fun j =>
    congrFun (LinearEquiv.apply_symm_apply iso target) j
  have he_i : (P.sys.B.mulVec e) i = -1 := by
    have h := he_app (Subtype.mk i hi)
    change (P.sys.B.mulVec e) i = target (Subtype.mk i hi) at h
    simpa [target] using h
  have he_ne : Not (e = 0) := by
    intro he0; rw [he0, Matrix.mulVec_zero, Pi.zero_apply] at he_i; norm_num at he_i
  have he_other : forall j, Membership.mem (tightRows P.sys v) j -> Not (j = i) ->
      (P.sys.B.mulVec e) j = 0 := by
    intro j hj hji
    have h := he_app (Subtype.mk j hj)
    change (P.sys.B.mulVec e) j = target (Subtype.mk j hj) at h
    simpa [target, hji] using h
  let J := (tightRows P.sys v).erase i
  have hrank1 : forall x, Membership.mem P.sys.poly x ->
      (forall j, Membership.mem J j -> (P.sys.B.mulVec x) j = P.sys.d j) ->
      Exists fun s : Rat => 0 <= s /\ x = v + HSMul.hSMul s e := by
    intro x hxP hxJ
    have hxdiff : Membership.mem (affDir P.sys.poly) (x - v) := Submodule.subset_span
      (Exists.intro x (And.intro hxP (Exists.intro v (And.intro hv.1 rfl))))
    let s : Rat := P.sys.d i - (P.sys.B.mulVec x) i
    have hs_nn : 0 <= s := sub_nonneg.mpr (hxP.2 i)
    have hx_iso : iso (Subtype.mk (x - v) hxdiff) = HSMul.hSMul s target := by
      ext j
      change dotProduct (P.sys.B j.1) (x - v) = s * target j
      rw [dotProduct_sub]
      change (P.sys.B.mulVec x) j.1 - (P.sys.B.mulVec v) j.1 = s * target j
      by_cases hji : j.1 = i
      . have hj_eq : j = Subtype.mk i hi := Subtype.ext hji
        rw [hj_eq]; simp [target, s, mem_tightRows_iff.mp hi]
      . simp [target, hji, hxJ j.1 (Finset.mem_erase.mpr (And.intro hji j.2)), mem_tightRows_iff.mp j.2]
    have hsub_eq : Subtype.mk (x - v) hxdiff = HSMul.hSMul s eSub := by
      apply iso.injective; rw [hx_iso, map_smul]
      change HSMul.hSMul s target = HSMul.hSMul s (iso (iso.symm target))
      rw [LinearEquiv.apply_symm_apply]
    have hval := congrArg Subtype.val hsub_eq
    change x - v = HSMul.hSMul s e at hval
    refine Exists.intro s (And.intro hs_nn ?_)
    calc x = v + (x - v) := by module
      _ = v + HSMul.hSMul s e := by rw [hval]
  have hcone : forall k, Membership.mem (tightRows P.sys v) k -> (P.sys.B.mulVec e) k <= 0 := fun k hk => by
    by_cases hki : k = i
    . rw [hki, he_i]; norm_num
    . rw [he_other k hk hki]
  cases P.shoot_extreme_ray hv he_aff he_ne hcone J (Finset.erase_subset i _)
      (fun j hj => he_other j (Finset.erase_subset i _ hj) (Finset.mem_erase.mp hj).1) hrank1 with
    | intro tStar ht =>
  let w := v + HSMul.hSMul tStar e
  have hnot_Fi : Not (Membership.mem (P.facet i) w) := by
    intro hmem; have h1 := hmem.2
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mem_tightRows_iff.mp hi, he_i] at h1
    linarith [ht.1]
  have hw_sub : J <= tightRows P.sys w := fun j hj => mem_tightRows_iff.mpr (ht.2.2.1 j hj)
  have huniq_adj : forall w', IsAdjacent P.sys.poly v w' -> Not (Membership.mem (P.facet i) w') -> w' = w := by
    intro w' hadj' hnot_Fi'
    have hF_face := hadj'.2.2.2
    have hvF : Membership.mem (convexHull Rat {v, w'}) v := subset_convexHull Rat _ (by simp)
    have hw'F : Membership.mem (convexHull Rat {v, w'}) w' := subset_convexHull Rat _ (by simp)
    let JF := faceTightRows P.sys (convexHull Rat {v, w'})
    have hJF_sub_v : JF <= tightRows P.sys v := fun k hk =>
      mem_tightRows_iff.mpr ((mem_faceTightRows_iff.mp hk) v hvF)
    have hi_not_JF : Not (Membership.mem JF i) := fun hii =>
      hnot_Fi' (And.intro hadj'.2.2.1.1 ((mem_faceTightRows_iff.mp hii) w' hw'F))
    have hJ_sub_JF : J <= JF := by
      intro j hj
      by_contra hj_not_JF
      have hj_tv : Membership.mem (tightRows P.sys v) j := Finset.erase_subset i _ hj
      have hji : Not (j = i) := (Finset.mem_erase.mp hj).1
      let tj : tightRows P.sys v -> Rat := fun m => if m.1 = j then -1 else 0
      let ejSub := iso.symm tj
      let ej := ejSub.1
      have hej_app : forall m : tightRows P.sys v, dotProduct (P.sys.B m.1) ej = tj m := fun m =>
        congrFun (LinearEquiv.apply_symm_apply iso tj) m
      cases P.exists_pos_step_mem hv.1 he_aff (fun k hk => hcone k (mem_tightRows_iff.mpr hk)) with
        | intro eps1 he1 =>
      cases P.exists_pos_step_mem hv.1 ejSub.2 (fun k hk => by
        have hk_app := hej_app (Subtype.mk k (mem_tightRows_iff.mpr hk))
        change (P.sys.B.mulVec ej) k = tj (Subtype.mk k (mem_tightRows_iff.mpr hk)) at hk_app
        rw [hk_app]; dsimp only [tj]; split <;> norm_num) with | intro eps2 he2 =>
      have hFeq := face_eq_inter_faceTightRows P.sys hF_face (Exists.intro v hvF)
      have hp1_F : Membership.mem (convexHull Rat {v, w'}) (v + HSMul.hSMul eps1 e) := by
        rw [hFeq]; refine And.intro he1.2 (fun m hm => ?_)
        have hm_tv := hJF_sub_v hm
        have hmi : Not (m = i) := fun hmeq => hi_not_JF (by rw [<- hmeq]; exact hm)
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mem_tightRows_iff.mp hm_tv, he_other m hm_tv hmi, mul_zero, add_zero]
      have hp2_F : Membership.mem (convexHull Rat {v, w'}) (v + HSMul.hSMul eps2 ej) := by
        rw [hFeq]; refine And.intro he2.2 (fun m hm => ?_)
        have hm_tv := hJF_sub_v hm
        have hmj : Not (m = j) := fun hmeq => hj_not_JF (by rw [<- hmeq]; exact hm)
        have hm_app := hej_app (Subtype.mk m hm_tv)
        change (P.sys.B.mulVec ej) m = tj (Subtype.mk m hm_tv) at hm_app
        have hejm0 : (P.sys.B.mulVec ej) m = 0 := by rw [hm_app]; simp [tj, hmj]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mem_tightRows_iff.mp hm_tv, hejm0, mul_zero, add_zero]
      have he1_dir : Membership.mem (affDir (convexHull Rat {v, w'})) e := by
        have hsm : e = HSMul.hSMul (1 / eps1) ((v + HSMul.hSMul eps1 e) - v) := by
          rw [add_sub_cancel_left, smul_smul, (by field_simp [ne_of_gt he1.1] : (1 / eps1) * eps1 = 1), one_smul]
        rw [hsm]; exact Submodule.smul_mem _ _ (Submodule.subset_span
          (Exists.intro _ (And.intro hp1_F (Exists.intro v (And.intro hvF rfl)))))
      have he2_dir : Membership.mem (affDir (convexHull Rat {v, w'})) ej := by
        have hsm : ej = HSMul.hSMul (1 / eps2) ((v + HSMul.hSMul eps2 ej) - v) := by
          rw [add_sub_cancel_left, smul_smul, (by field_simp [ne_of_gt he2.1] : (1 / eps2) * eps2 = 1), one_smul]
        rw [hsm]; exact Submodule.smul_mem _ _ (Submodule.subset_span
          (Exists.intro _ (And.intro hp2_F (Exists.intro v (And.intro hvF rfl)))))
      have hej_ne : Not (ej = 0) := by
        intro hej0; have h := hej_app (Subtype.mk j hj_tv); rw [hej0, dotProduct_zero] at h; simp [tj] at h
      let li : RatLM (Fin n -> Rat) Rat :=
        { toFun := fun x => dotProduct (P.sys.B i) x, map_add' := fun a b => dotProduct_add _ a b,
          map_smul' := fun c a => by simp [dotProduct_smul] }
      have hdim2 := affDim_ge_two_of_dirs he1_dir he2_dir li
        (by change Not ((P.sys.B.mulVec e) i = 0); rw [he_i]; norm_num)
        (by have h := hej_app (Subtype.mk i hi); change dotProduct (P.sys.B i) ej = tj (Subtype.mk i hi) at h
            change dotProduct (P.sys.B i) ej = 0; rw [h]; simp [tj, Ne.symm hji]) hej_ne
      linarith [affDim_convexHull_pair_le_one v w']
    exact ht.2.2.2 w' hadj'.2.2.1 (Ne.symm hadj'.1) (fun j hj => (mem_faceTightRows_iff.mp (hJ_sub_JF hj)) w' hw'F)
  exact Exists.intro w (And.intro ht.2.1 (And.intro hnot_Fi (And.intro hw_sub (And.intro huniq_adj
    (fun z hz hzne hzJ => ht.2.2.2 z hz hzne (fun j hj => mem_tightRows_iff.mp (hzJ hj)))))))

/-- For a simple vertex `v` of `P : Polytope n`, each incident facet `i in tightRows P.sys v`
yields a unique adjacent vertex `w` with `not (w in P.facet i)`. -/
theorem Polytope.simple_vertex_unique_swap {n : Nat} (P : Polytope n) {v : Fin n -> Rat}
    (hv : IsVertex P.sys.poly v) (hdeg : (tightRows P.sys v).card = affDim P.sys.poly)
    {i : Fin P.q} (hi : Membership.mem (tightRows P.sys v) i) :
    Exists fun w : Fin n -> Rat =>
      (IsAdjacent P.sys.poly v w /\ Not (Membership.mem (P.facet i) w)) /\
      (forall w' : Fin n -> Rat, IsAdjacent P.sys.poly v w' ->
        Not (Membership.mem (P.facet i) w') -> w' = w) := by
  cases P.simple_vertex_swap_char hv hdeg hi with | intro w hw =>
  exact Exists.intro w (And.intro (And.intro hw.1 hw.2.1) hw.2.2.2.1)

/-- In a simple `Polytope n`, two distinct vertices `u, v` are adjacent iff they share `d - 1` facets. -/
theorem Polytope.simple_adj_iff_inter_tightRows {n : Nat} (P : Polytope n)
    (hsimp : IsSimple P.sys.poly) {u v : Fin n -> Rat}
    (hu : IsVertex P.sys.poly u) (hv : IsVertex P.sys.poly v) :
    IsAdjacent P.sys.poly u v <->
      Not (u = v) /\ (Inter.inter (tightRows P.sys u) (tightRows P.sys v)).card = affDim P.sys.poly - 1 := by
  classical
  have hdeg_u := (P.isSimple_iff.mp hsimp) u hu
  constructor
  . intro hadj
    refine And.intro hadj.1 ?_
    have hne_inter : Not (tightRows P.sys u = Inter.inter (tightRows P.sys u) (tightRows P.sys v)) := by
      intro heq
      have hsub_uv : tightRows P.sys u <= tightRows P.sys v := by rw [heq]; exact Finset.inter_subset_right
      exact hadj.1 (isBasicSol_unique_of_eqSet ((isVertex_iff_feasible_basicSol P.sys u).mp hu).2 hv.1.1
        (fun i hi => mem_tightRows_iff.mp (hsub_uv (mem_tightRows_iff.mpr hi)))).symm
    have hlt_inter : (Inter.inter (tightRows P.sys u) (tightRows P.sys v)).card < (tightRows P.sys u).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr (And.intro Finset.inter_subset_left (Ne.symm hne_inter)))
    have hmiss : (tightRows P.sys u \ Inter.inter (tightRows P.sys u) (tightRows P.sys v)).Nonempty :=
      Finset.nonempty_of_ne_empty (fun hemp =>
        hne_inter (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp) Finset.inter_subset_left))
    cases hmiss with | intro i hi =>
    have hi_u := (Finset.mem_sdiff.mp hi).1
    have hi_not_v : Not (Membership.mem (P.facet i) v) := fun hmem =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mpr (And.intro hi_u (mem_tightRows_iff.mpr hmem.2)))
    cases P.simple_vertex_swap_char hu hdeg_u hi_u with | intro w hw =>
    have hvw : v = w := hw.2.2.2.1 v hadj hi_not_v
    have hsub_e : (tightRows P.sys u).erase i <= Inter.inter (tightRows P.sys u) (tightRows P.sys v) := by
      intro j hj
      refine Finset.mem_inter.mpr (And.intro (Finset.erase_subset i _ hj) ?_)
      rw [hvw]; exact hw.2.2.1 hj
    have hcard_e := Finset.card_le_card hsub_e
    rw [Finset.card_erase_of_mem hi_u] at hcard_e
    omega
  . intro h
    have hne := h.1
    have hcard := h.2
    have hpos : 0 < affDim P.sys.poly := by
      by_contra h0
      have h0' : affDim P.sys.poly = 0 := by omega
      have hcard_u : (tightRows P.sys u).card = 0 := by rw [hdeg_u, h0']
      have heq_empty : tightRows P.sys u = EmptyCollection.emptyCollection := Finset.card_eq_zero.mp hcard_u
      exact hne (isBasicSol_unique_of_eqSet ((isVertex_iff_feasible_basicSol P.sys u).mp hu).2 hv.1.1
        (fun i hi => by
          have := mem_tightRows_iff.mpr hi
          rw [heq_empty] at this
          exact absurd this (Finset.notMem_empty i))).symm
    have hdiff1 : (tightRows P.sys u \ Inter.inter (tightRows P.sys u) (tightRows P.sys v)).card = 1 := by
      have h1 := Finset.card_sdiff_add_card_inter (tightRows P.sys u) (tightRows P.sys v)
      have heq_sd : tightRows P.sys u \ Inter.inter (tightRows P.sys u) (tightRows P.sys v) =
          tightRows P.sys u \ tightRows P.sys v := by
        ext j; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
      rw [heq_sd]
      change (tightRows P.sys u \ tightRows P.sys v).card +
        (Inter.inter (tightRows P.sys u) (tightRows P.sys v)).card = (tightRows P.sys u).card at h1
      omega
    cases Finset.card_eq_one.mp hdiff1 with | intro i hi_sdiff =>
    have hi_u : Membership.mem (tightRows P.sys u) i := by
      have hm : Membership.mem ({i} : Finset (Fin P.q)) i := Finset.mem_singleton_self i
      rw [<- hi_sdiff] at hm
      exact (Finset.mem_sdiff.mp hm).1
    have hsub_erase : (tightRows P.sys u).erase i <= tightRows P.sys v := by
      intro j hj
      have hj_in : Membership.mem (tightRows P.sys u) j := Finset.erase_subset i _ hj
      have hji : Not (j = i) := (Finset.mem_erase.mp hj).1
      by_contra hj_not_v
      have hjm : Membership.mem (tightRows P.sys u \ Inter.inter (tightRows P.sys u) (tightRows P.sys v)) j :=
        Finset.mem_sdiff.mpr (And.intro hj_in (fun hm => hj_not_v (Finset.mem_inter.mp hm).2))
      rw [hi_sdiff, Finset.mem_singleton] at hjm
      exact hji hjm
    cases P.simple_vertex_swap_char hu hdeg_u hi_u with | intro w hw =>
    have hvw : v = w := hw.2.2.2.2 v hv (Ne.symm hne) hsub_erase
    rw [hvw]
    exact hw.1

/-- Finite adjacency path between two nodes in a symmetric or directed adjacency relation. -/
inductive AdjPath {V : Type} (adj : V -> V -> Prop) : V -> V -> Prop where
  | refl (x : V) : AdjPath adj x x
  | tail {x y z : V} : AdjPath adj x y -> adj y z -> AdjPath adj x z

/-- Single edge lifts to an `AdjPath`. -/
theorem AdjPath.single {V : Type} {adj : V -> V -> Prop} {x y : V} (h : adj x y) :
    AdjPath adj x y := AdjPath.tail (AdjPath.refl x) h

/-- Transitivity of `AdjPath`. -/
theorem AdjPath.trans {V : Type} {adj : V -> V -> Prop} {x y z : V}
    (h1 : AdjPath adj x y) (h2 : AdjPath adj y z) : AdjPath adj x z := by
  induction h2 with
  | refl => exact h1
  | tail _ hstep ih => exact AdjPath.tail ih hstep

/-- A relative interior point of a nonempty face `F` of `P : Polytope n`, together with the
exact kernel characterization `affDir F = P.kerRows (faceTightRows P.sys F)`. -/
theorem Polytope.faceRelInt {n : Nat} (P : Polytope n) {F : Set (Fin n -> Rat)}
    (hF : IsFace P.sys.poly F) (hFne : F.Nonempty) :
    (Exists fun x0 : Fin n -> Rat => Membership.mem F x0 /\
      forall i : Fin P.q, Not (Membership.mem (faceTightRows P.sys F) i) ->
        (P.sys.B.mulVec x0) i < P.sys.d i) /\
    affDir F = Submodule.map (affDir P.sys.poly).subtype (P.kerRows (faceTightRows P.sys F)) /\
    affDim F = Module.finrank Rat (P.kerRows (faceTightRows P.sys F)) := by
  classical
  let J := faceTightRows P.sys F
  let K := Finset.univ \ J
  have hFeq := face_eq_inter_faceTightRows P.sys hF hFne
  have hex_x0 : Exists fun x0 : Fin n -> Rat => Membership.mem F x0 /\
      forall i : Fin P.q, Not (Membership.mem J i) -> (P.sys.B.mulVec x0) i < P.sys.d i := by
    by_cases hK : K.Nonempty
    . have hpick : forall i : Fin P.q, Exists fun xi : Fin n -> Rat =>
          Membership.mem F xi /\ (Membership.mem K i -> (P.sys.B.mulVec xi) i < P.sys.d i) := by
        intro i
        by_cases hiK : Membership.mem K i
        . have hiJ : Not (Membership.mem J i) := (Finset.mem_sdiff.mp hiK).2
          have hne : Exists fun xi => Membership.mem F xi /\ Not ((P.sys.B.mulVec xi) i = P.sys.d i) := by
            by_contra hno
            exact hiJ (mem_faceTightRows_iff.mpr (fun x hx => by
              by_contra hne; exact hno (Exists.intro x (And.intro hx hne))))
          cases hne with | intro xi hxi =>
          exact Exists.intro xi (And.intro hxi.1 (fun _ =>
            lt_of_le_of_ne ((hF.1 hxi.1).2 i) hxi.2))
        . exact Exists.intro hFne.some (And.intro hFne.some_mem (fun h => absurd h hiK))
      choose xs hxs using hpick
      have hkpos : (0 : Rat) < K.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hK)
      let cK : Rat := 1 / (K.card : Rat)
      let x0 : Fin n -> Rat := HSMul.hSMul cK (K.sum xs)
      have hx0A : P.sys.A.mulVec x0 = P.sys.b := by
        change P.sys.A.mulVecLin (HSMul.hSMul cK (K.sum xs)) = P.sys.b
        rw [map_smul, map_sum]
        have hsum : K.sum (fun i => P.sys.A.mulVecLin (xs i)) =
            K.sum (fun _ => P.sys.b) := Finset.sum_congr rfl (fun i _ => (hF.1 (hxs i).1).1)
        rw [hsum, Finset.sum_const, <- Nat.cast_smul_eq_nsmul Rat, smul_smul]
        have h1 : cK * (K.card : Rat) = 1 := by dsimp only [cK]; field_simp [ne_of_gt hkpos]
        rw [h1, one_smul]
      have hx0_eval : forall m : Fin P.q,
          (P.sys.B.mulVec x0) m = cK * K.sum (fun i => (P.sys.B.mulVec (xs i)) m) := by
        intro m
        change (P.sys.B.mulVecLin (HSMul.hSMul cK (K.sum xs))) m = _
        rw [map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]; rfl
      have hx0B : forall m : Fin P.q, (P.sys.B.mulVec x0) m <= P.sys.d m := fun m => by
        rw [hx0_eval m]
        have hs : K.sum (fun i => (P.sys.B.mulVec (xs i)) m) <= K.sum (fun _ => P.sys.d m) :=
          Finset.sum_le_sum (fun i _ => (hF.1 (hxs i).1).2 m)
        rw [Finset.sum_const, nsmul_eq_mul] at hs
        have hle := mul_le_mul_of_nonneg_left hs (div_nonneg zero_le_one (le_of_lt hkpos))
        have h1 : cK * ((K.card : Rat) * P.sys.d m) = P.sys.d m := by
          dsimp only [cK]; field_simp [ne_of_gt hkpos]
        linarith
      have hx0F : Membership.mem F x0 := by
        rw [hFeq]; refine And.intro (And.intro hx0A hx0B) (fun m hm => ?_)
        rw [hx0_eval m]
        have hs : K.sum (fun i => (P.sys.B.mulVec (xs i)) m) = K.sum (fun _ => P.sys.d m) :=
          Finset.sum_congr rfl (fun i _ => (mem_faceTightRows_iff.mp hm) (xs i) (hxs i).1)
        rw [hs, Finset.sum_const, nsmul_eq_mul]
        dsimp only [cK]; field_simp [ne_of_gt hkpos]
      refine Exists.intro x0 (And.intro hx0F (fun m hm => ?_))
      have hmK : Membership.mem K m := Finset.mem_sdiff.mpr (And.intro (Finset.mem_univ m) hm)
      rw [hx0_eval m]
      have hs : K.sum (fun i => (P.sys.B.mulVec (xs i)) m) < K.sum (fun _ => P.sys.d m) :=
        Finset.sum_lt_sum (fun i _ => (hF.1 (hxs i).1).2 m)
          (Exists.intro m (And.intro hmK ((hxs m).2 hmK)))
      rw [Finset.sum_const, nsmul_eq_mul] at hs
      have h1 : cK * ((K.card : Rat) * P.sys.d m) = P.sys.d m := by
        dsimp only [cK]; field_simp [ne_of_gt hkpos]
      linarith [mul_lt_mul_of_pos_left hs (div_pos zero_lt_one hkpos)]
    . refine Exists.intro hFne.some (And.intro hFne.some_mem (fun i hi => ?_))
      exfalso; exact hK (Exists.intro i (Finset.mem_sdiff.mpr (And.intro (Finset.mem_univ i) hi)))
  cases hex_x0 with | intro x0 hx0 =>
  have hdir_eq : affDir F = Submodule.map (affDir P.sys.poly).subtype (P.kerRows J) := by
    apply le_antisymm
    . unfold affDir
      rw [Submodule.span_le]
      intro z hz
      cases hz with | intro a ha =>
      cases ha.2 with | intro b hb =>
      have haz : Membership.mem (affDir P.sys.poly) z := Submodule.subset_span
        (Exists.intro a (And.intro (hF.1 ha.1) (Exists.intro b (And.intro (hF.1 hb.1) hb.2))))
      refine Exists.intro (Subtype.mk z haz) (And.intro (fun j hj => ?_) rfl)
      change dotProduct (P.sys.B j) z = 0
      rw [hb.2, dotProduct_sub]
      change (P.sys.B.mulVec a) j - (P.sys.B.mulVec b) j = 0
      rw [(mem_faceTightRows_iff.mp hj) a ha.1, (mem_faceTightRows_iff.mp hj) b hb.1, sub_self]
    . intro w hw
      cases hw with | intro wsub hwsub =>
      have hwker := hwsub.1
      have hweq := hwsub.2
      rw [<- hweq]
      have hcone : forall i : Fin P.q, (P.sys.B.mulVec x0) i = P.sys.d i -> (P.sys.B.mulVec wsub.1) i <= 0 := by
        intro i hi
        by_cases hiJ : Membership.mem J i
        . exact le_of_eq (hwker i hiJ)
        . exact absurd hi (ne_of_lt (hx0.2 i hiJ))
      cases P.exists_pos_step_mem (hF.1 hx0.1) wsub.2 hcone with | intro eps heps =>
      have hstep_F : Membership.mem F (x0 + HSMul.hSMul eps wsub.1) := by
        rw [hFeq]; refine And.intro heps.2 (fun j hj => ?_)
        have hw0 : (P.sys.B.mulVec wsub.1) j = 0 := hwker j hj
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          (mem_faceTightRows_iff.mp hj) x0 hx0.1, hw0, mul_zero, add_zero]
      have hsub_dir : Membership.mem (affDir F) (HSMul.hSMul eps wsub.1) := by
        have h1 : HSMul.hSMul eps wsub.1 = (x0 + HSMul.hSMul eps wsub.1) - x0 := by module
        exact Submodule.subset_span (Exists.intro _ (And.intro hstep_F (Exists.intro x0 (And.intro hx0.1 h1))))
      have h2 : HSMul.hSMul (1 / eps) (HSMul.hSMul eps wsub.1) = wsub.1 := by
        rw [smul_smul, (by field_simp [ne_of_gt heps.1] : (1 / eps) * eps = 1), one_smul]
      change Membership.mem (affDir F) wsub.1
      rw [<- h2]
      exact Submodule.smul_mem _ _ hsub_dir
  refine And.intro (Exists.intro x0 hx0) (And.intro hdir_eq ?_)
  unfold affDim
  rw [hdir_eq, Submodule.finrank_map_subtype_eq]

/-- In any bounded rational `Polytope n`, the 1-skeleton (`IsAdjacent`) is connected. -/
theorem Polytope.one_skeleton_connected {n : Nat} (P : Polytope n)
    {u v : Fin n -> Rat} (hu : IsVertex P.sys.poly u) (hv : IsVertex P.sys.poly v) :
    AdjPath (IsAdjacent P.sys.poly) u v := by
  classical
  let c : Fin n -> Rat := (tightRows P.sys v).sum (fun i => P.sys.B i)
  have hc_dot : forall x : Fin n -> Rat,
      dotProduct c x = (tightRows P.sys v).sum (fun i => (P.sys.B.mulVec x) i) := by
    intro x; dsimp only [c]
    have aux : forall s : Finset (Fin P.q),
        dotProduct (s.sum (fun i => P.sys.B i)) x = s.sum (fun i => (P.sys.B.mulVec x) i) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty (f := fun i => P.sys.B i), zero_dotProduct,
          Finset.sum_empty (f := fun i => (P.sys.B.mulVec x) i)]
      | @insert i s hi ih =>
        have h1 : (insert i s).sum (fun j => P.sys.B j) = P.sys.B i + s.sum (fun j => P.sys.B j) :=
          Finset.sum_insert hi
        have h2 : (insert i s).sum (fun j => (P.sys.B.mulVec x) j) =
            (P.sys.B.mulVec x) i + s.sum (fun j => (P.sys.B.mulVec x) j) := Finset.sum_insert hi
        rw [h1, h2, add_dotProduct, ih]; rfl
    exact aux (tightRows P.sys v)
  have hc_le : forall x, Membership.mem P.sys.poly x -> dotProduct c x <= dotProduct c v := by
    intro x hxP
    rw [hc_dot x, hc_dot v]
    exact Finset.sum_le_sum (fun i hi => by rw [mem_tightRows_iff.mp hi]; exact hxP.2 i)
  have hc_lt : forall x, Membership.mem P.sys.poly x -> Not (x = v) ->
      dotProduct c x < dotProduct c v := by
    intro x hxP hxne
    refine lt_of_le_of_ne (hc_le x hxP) (fun heq => hxne ?_)
    rw [hc_dot x, hc_dot v] at heq
    have hall : forall i : Fin P.q, (P.sys.B.mulVec v) i = P.sys.d i ->
        (P.sys.B.mulVec x) i = P.sys.d i := by
      intro i hi
      by_contra hnei
      have hlt : (tightRows P.sys v).sum (fun j => (P.sys.B.mulVec x) j) <
          (tightRows P.sys v).sum (fun j => (P.sys.B.mulVec v) j) :=
        Finset.sum_lt_sum (fun j hj => by rw [mem_tightRows_iff.mp hj]; exact hxP.2 j)
          (Exists.intro i (And.intro (mem_tightRows_iff.mpr hi)
            (by rw [hi]; exact lt_of_le_of_ne (hxP.2 i) hnei)))
      exact ne_of_lt hlt heq
    exact isBasicSol_unique_of_eqSet ((isVertex_iff_feasible_basicSol P.sys v).mp hv).2 hxP.1 hall
  cases finite_vertices P.sys with | intro verts hverts =>
  have hmain : forall (k : Nat) (x : Fin n -> Rat), IsVertex P.sys.poly x ->
      (verts.filter (fun z => dotProduct c x < dotProduct c z)).card <= k ->
      AdjPath (IsAdjacent P.sys.poly) x v := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x hx hcard
      by_cases hxv : x = v
      . rw [hxv]; exact AdjPath.refl v
      . let Sx : LinSys P.p P.q n :=
          { A := P.sys.A
            b := 0
            B := Matrix.of (fun i => if Membership.mem (tightRows P.sys x) i then P.sys.B i else 0)
            d := 0 }
        have h0_Sx : Membership.mem Sx.poly 0 := And.intro (Matrix.mulVec_zero _) (fun i => by
          change (Sx.B.mulVec 0) i <= 0; rw [Matrix.mulVec_zero, Pi.zero_apply])
        have hpt_Sx : IsPointed Sx := fun y hyA hyB => by
          have hbas := ((isVertex_iff_feasible_basicSol P.sys x).mp hx).2
          exact hbas.2 y hyA (fun i hi => by
            have h1 := congrFun hyB i
            change (Sx.B.mulVec y) i = 0 at h1
            change dotProduct (Sx.B i) y = 0 at h1
            dsimp only [Sx] at h1
            rw [matrix_of_row_dot] at h1
            simp only [mem_tightRows_iff.mpr hi, ite_true] at h1
            exact h1)
        have hrec_eq : Sx.recCone = Sx.poly := by
          ext y; simp [LinSys.recCone, LinSys.poly, Sx]
        have hvu_rec : Membership.mem Sx.recCone (v - x) := by
          refine And.intro (by rw [Matrix.mulVec_sub, hv.1.1, hx.1.1, sub_self]) (fun i => ?_)
          change dotProduct (Sx.B i) (v - x) <= 0
          dsimp only [Sx]; rw [matrix_of_row_dot]
          split
          next hi =>
            rw [dotProduct_sub]
            change (P.sys.B.mulVec v) i - (P.sys.B.mulVec x) i <= 0
            linarith [hv.1.2 i, mem_tightRows_iff.mp hi]
          . simp
        have hhull := pointed_hcone_eq_hull_extremeRays Sx hpt_Sx (Exists.intro 0 h0_Sx)
        have hvu_hull : Membership.mem (PointedCone.hull Rat {r | IsExtremeRay Sx.poly r}) (v - x) := by
          change Membership.mem (PointedCone.hull Rat {r | IsExtremeRay Sx.poly r} : Set (Fin n -> Rat)) (v - x)
          rw [<- hhull]; exact hvu_rec
        rw [PointedCone.mem_hull_set] at hvu_hull
        cases hvu_hull with | intro fc hfc =>
        cases hfc with | intro hsupp hsum_spec =>
        have hc_vu : 0 < dotProduct c (v - x) := by
          rw [dotProduct_sub]; linarith [hc_lt x hx.1 hxv]
        have hex_e : Exists fun e : Fin n -> Rat =>
            IsExtremeRay Sx.poly e /\ 0 < dotProduct c e := by
          by_contra hno
          have hle0 : dotProduct c (v - x) <= 0 := by
            rw [<- hsum_spec.2, Finsupp.sum]
            change dotProduct c (fc.support.sum (fun r => HSMul.hSMul (fc r) r)) <= 0
            rw [dotProduct_sum]
            refine Finset.sum_nonpos (fun r hr => ?_)
            rw [dotProduct_smul, smul_eq_mul]
            have hle_r : dotProduct c r <= 0 := by
              by_contra hgt; exact hno (Exists.intro r (And.intro (hsupp hr) (not_le.mp hgt)))
            exact mul_nonpos_of_nonneg_of_nonpos (hsum_spec.1 r) hle_r
          linarith
        cases hex_e with | intro e he =>
        have he_ext := he.1
        have he_rec : Membership.mem Sx.recCone e := by
          rw [<- Sx.recSet_eq_recCone (Exists.intro 0 h0_Sx)]; exact he_ext.2.1
        have he_aff : Membership.mem (affDir P.sys.poly) e := by
          rw [<- P.minDesc.ker_eq_affDir]; exact he_rec.1
        have he_cone : forall i, Membership.mem (tightRows P.sys x) i ->
            (P.sys.B.mulVec e) i <= 0 := fun i hi => by
          have h1 := he_rec.2 i
          change dotProduct (Sx.B i) e <= 0 at h1
          dsimp only [Sx] at h1
          rw [matrix_of_row_dot] at h1
          simp only [hi, ite_true] at h1
          exact h1
        let J := (tightRows P.sys x).filter (fun j => (P.sys.B.mulVec e) j = 0)
        have hJ_rank1 : forall z, Membership.mem P.sys.poly z ->
            (forall j, Membership.mem J j -> (P.sys.B.mulVec z) j = P.sys.d j) ->
            Exists fun s : Rat => 0 <= s /\ z = x + HSMul.hSMul s e := by
          intro z hzP hzJ
          let y := z - x
          have hy_rec : Membership.mem Sx.recCone y := by
            refine And.intro (by rw [Matrix.mulVec_sub, hzP.1, hx.1.1, sub_self]) (fun i => ?_)
            change dotProduct (Sx.B i) (z - x) <= 0
            dsimp only [Sx]; rw [matrix_of_row_dot]
            split
            next hi =>
              rw [dotProduct_sub]
              change (P.sys.B.mulVec z) i - (P.sys.B.mulVec x) i <= 0
              linarith [hzP.2 i, mem_tightRows_iff.mp hi]
            . simp
          let Sneg := (tightRows P.sys x).filter (fun i => (P.sys.B.mulVec e) i < 0)
          let eps : Rat := if hne : Sneg.Nonempty then
              let i0 := (Finset.exists_min_image Sneg
                (fun i => (-(P.sys.B.mulVec e) i) / (|(P.sys.B.mulVec y) i| + 1)) hne).choose
              (-(P.sys.B.mulVec e) i0) / (|(P.sys.B.mulVec y) i0| + 1)
            else 1
          have heps_pos : 0 < eps := by
            dsimp only [eps]; split
            next hne =>
              let i0 := (Finset.exists_min_image Sneg
                (fun i => (-(P.sys.B.mulVec e) i) / (|(P.sys.B.mulVec y) i| + 1)) hne).choose
              have hi0 := (Finset.exists_min_image Sneg
                (fun i => (-(P.sys.B.mulVec e) i) / (|(P.sys.B.mulVec y) i| + 1)) hne).choose_spec.1
              exact div_pos (neg_pos.mpr (Finset.mem_filter.mp hi0).2) (by positivity)
            . norm_num
          have heps_bound : forall i, Membership.mem Sneg i ->
              eps <= (-(P.sys.B.mulVec e) i) / (|(P.sys.B.mulVec y) i| + 1) := by
            intro i hi
            dsimp only [eps]; split
            next hne =>
              exact (Finset.exists_min_image Sneg
                (fun j => (-(P.sys.B.mulVec e) j) / (|(P.sys.B.mulVec y) j| + 1)) hne).choose_spec.2 i hi
            . exact absurd (Exists.intro i hi) (by assumption)
          let y1 := e - HSMul.hSMul eps y
          let y2 := HSMul.hSMul eps y
          have hy1_rec : Membership.mem (recSet Sx.poly) y1 := by
            rw [Sx.recSet_eq_recCone (Exists.intro 0 h0_Sx)]
            refine And.intro (by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, he_rec.1, hy_rec.1, smul_zero, sub_zero])
              (fun i => ?_)
            change dotProduct (Sx.B i) (e - HSMul.hSMul eps y) <= 0
            dsimp only [Sx]; rw [matrix_of_row_dot]
            split
            next hi =>
              rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
              change (P.sys.B.mulVec e) i - eps * (P.sys.B.mulVec y) i <= 0
              by_cases hneg : (P.sys.B.mulVec e) i < 0
              . have hb := heps_bound i (Finset.mem_filter.mpr (And.intro hi hneg))
                have hden : (0 : Rat) < |(P.sys.B.mulVec y) i| + 1 := by positivity
                have hmul := mul_le_mul_of_nonneg_right hb (le_of_lt hden)
                have hdiv : ((-(P.sys.B.mulVec e) i) / (|(P.sys.B.mulVec y) i| + 1)) *
                    (|(P.sys.B.mulVec y) i| + 1) = -(P.sys.B.mulVec e) i := by
                  field_simp [ne_of_gt hden]
                have hneg_le : -(eps * (P.sys.B.mulVec y) i) <= eps * |(P.sys.B.mulVec y) i| := by
                  have := neg_le_abs ((P.sys.B.mulVec y) i)
                  nlinarith [heps_pos]
                linarith
              . have he0 : (P.sys.B.mulVec e) i = 0 := le_antisymm (he_cone i hi) (not_lt.mp hneg)
                have hy0 : (P.sys.B.mulVec y) i = 0 := by
                  dsimp only [y]; rw [Matrix.mulVec_sub, Pi.sub_apply,
                    hzJ i (Finset.mem_filter.mpr (And.intro hi he0)), mem_tightRows_iff.mp hi, sub_self]
                rw [he0, hy0, mul_zero, sub_zero]
            . simp
          have hy2_rec : Membership.mem (recSet Sx.poly) y2 := by
            rw [Sx.recSet_eq_recCone (Exists.intro 0 h0_Sx)]
            refine And.intro (by rw [Matrix.mulVec_smul, hy_rec.1, smul_zero]) (fun i => ?_)
            change dotProduct (Sx.B i) (HSMul.hSMul eps y) <= 0
            rw [dotProduct_smul, smul_eq_mul]
            exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt heps_pos) (hy_rec.2 i)
          cases he_ext.2.2 y1 hy1_rec y2 hy2_rec (by module) with | intro a1 ha1 =>
          cases ha1 with | intro a2 ha2 =>
          refine Exists.intro (a2 / eps) (And.intro (div_nonneg ha2.2.1 (le_of_lt heps_pos)) ?_)
          have hye : y = HSMul.hSMul (a2 / eps) e := by
            have h1 : HSMul.hSMul eps y = HSMul.hSMul a2 e := ha2.2.2.2
            calc y = HSMul.hSMul (1 / eps) (HSMul.hSMul eps y) := by
                  rw [smul_smul, (by field_simp [ne_of_gt heps_pos] : (1 / eps) * eps = 1), one_smul]
              _ = HSMul.hSMul (1 / eps) (HSMul.hSMul a2 e) := by rw [h1]
              _ = HSMul.hSMul (a2 / eps) e := by rw [smul_smul]; congr 1; ring
          calc z = x + y := by dsimp only [y]; module
            _ = x + HSMul.hSMul (a2 / eps) e := by rw [hye]
        cases P.shoot_extreme_ray hx he_aff he_ext.1 he_cone J (Finset.filter_subset _ _)
            (fun j hj => (Finset.mem_filter.mp hj).2) hJ_rank1 with | intro tStar ht =>
        let w := x + HSMul.hSMul tStar e
        have hw_vert : IsVertex P.sys.poly w := ht.2.1.2.2.1
        have hcw : dotProduct c x < dotProduct c w := by
          change dotProduct c x < dotProduct c (x + HSMul.hSMul tStar e)
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
          nlinarith [ht.1, he.2]
        have hw_sub : verts.filter (fun z => dotProduct c w < dotProduct c z) <=
            (verts.filter (fun z => dotProduct c x < dotProduct c z)).erase w := by
          intro z hz
          have hz' := Finset.mem_filter.mp hz
          exact Finset.mem_erase.mpr (And.intro (fun hzw => by rw [hzw] at hz'; linarith [hz'.2])
            (Finset.mem_filter.mpr (And.intro hz'.1 (lt_trans hcw hz'.2))))
        have hw_in : Membership.mem (verts.filter (fun z => dotProduct c x < dotProduct c z)) w :=
          Finset.mem_filter.mpr (And.intro ((hverts w).mpr hw_vert) hcw)
        have hcard_w : (verts.filter (fun z => dotProduct c w < dotProduct c z)).card <
            (verts.filter (fun z => dotProduct c x < dotProduct c z)).card := by
          have h1 := Finset.card_le_card hw_sub
          rw [Finset.card_erase_of_mem hw_in] at h1
          have hpos : 0 < (verts.filter (fun z => dotProduct c x < dotProduct c z)).card :=
            Finset.card_pos.mpr (Exists.intro w hw_in)
          omega
        have hpath := ih _ (lt_of_lt_of_le hcard_w hcard) w hw_vert le_rfl
        exact AdjPath.trans (AdjPath.single ht.2.1) hpath
  exact hmain _ u hu le_rfl

/-- `one_skeleton_connected` on raw bounded rational polyhedra. -/
theorem one_skeleton_connected {n : Nat} {P : Set (Fin n -> Rat)}
    (hrat : IsRationalPolyhedron P) (hbnd : IsBounded P)
    {u v : Fin n -> Rat} (hu : IsVertex P u) (hv : IsVertex P v) :
    AdjPath (IsAdjacent P) u v := by
  let Pn := Polytope.ofRational hrat (Exists.intro u hu.1) hbnd
  have hu' : IsVertex Pn.1.sys.poly u := by rw [Pn.2]; exact hu
  have hv' : IsVertex Pn.1.sys.poly v := by rw [Pn.2]; exact hv
  have h := Pn.1.one_skeleton_connected hu' hv'
  rwa [Pn.2] at h

/-- Extract a coordinate basis `(b0, b1, coord)` for any 2-dimensional `Rat`-submodule `W`,
keeping `Module.finBasis` opaque to downstream arithmetic tactics. -/
theorem two_dim_basis_coords {V : Type} [AddCommGroup V] [Module Rat V]
    (W : Submodule Rat V) (hdim : Module.finrank Rat W = 2) :
    Exists fun b0 : W => Exists fun b1 : W => Exists fun coord : W -> Prod Rat Rat =>
      (forall w : W, w = HSMul.hSMul (coord w).1 b0 + HSMul.hSMul (coord w).2 b1) /\
      (forall t1 t2 : Rat, HSMul.hSMul t1 b0 + HSMul.hSMul t2 b1 = 0 -> t1 = 0 /\ t2 = 0) := by
  have : Module.Free Rat W := Module.Free.of_divisionRing Rat W
  have : Module.Finite Rat W := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  let b := (Module.finBasis Rat W).reindex (finCongr hdim)
  refine Exists.intro (b 0) (Exists.intro (b 1) (Exists.intro (fun w => (b.repr w 0, b.repr w 1))
    (And.intro (fun w => ?_) (fun t1 t2 ht => ?_))))
  . have hsum := b.sum_repr w; rw [Fin.sum_univ_two] at hsum; exact hsum.symm
  . have h1 : b.repr (HSMul.hSMul t1 (b 0) + HSMul.hSMul t2 (b 1)) = 0 := by rw [ht, map_zero]
    rw [map_add, map_smul, map_smul, b.repr_self, b.repr_self] at h1
    have h0' := congrFun (congrArg DFunLike.coe h1) 0
    have h1' := congrFun (congrArg DFunLike.coe h1) 1
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_zero, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false,
      mul_one, mul_zero, add_zero, zero_add] at h0' h1'
    exact And.intro h0' h1'

/-- Any facet `F` contained in a facet `G` of the same polyhedron equals `G`. -/
theorem facet_subset_eq {n : Nat} {P F G : Set (Fin n -> Rat)}
    (hF : IsFacet P F) (hG : IsFacet P G) (hsub : Set.Subset F G) : F = G := by
  by_contra hne
  have hlt := affDim_lt_of_proper_face hF.1 (Set.ssubset_iff_subset_ne.mpr (And.intro hsub hne))
    (isFace_of_subset hF.2.2.1 hsub hG.2.1.1)
  have h1 := hF.2.2.2
  have h2 := hG.2.2.2
  omega

/-- Diamond property on a bounded rational `Polytope n`: any ridge `R` (`IsFace P.sys.poly R`,
`R.Nonempty`, `affDim R + 2 = affDim P.sys.poly`) is contained in exactly two distinct facets
`P.facet i1` and `P.facet i2`, and `R = Inter.inter (P.facet i1) (P.facet i2)`. -/
theorem Polytope.ridge_diamond {n : Nat} (P : Polytope n) {R : Set (Fin n -> Rat)}
    (hR : IsFace P.sys.poly R) (hRne : R.Nonempty)
    (hRdim : affDim R + 2 = affDim P.sys.poly) :
    Exists fun i1 : Fin P.q => Exists fun i2 : Fin P.q =>
      Not (i1 = i2) /\ R = Inter.inter (P.facet i1) (P.facet i2) /\
      (forall k : Fin P.q, Set.Subset R (P.facet k) -> k = i1 \/ k = i2) := by
  classical
  let J := faceTightRows P.sys R
  have hrelR := P.faceRelInt hR hRne
  cases hrelR.1 with | intro x0 hx0 =>
  have hx0P : Membership.mem P.sys.poly x0 := hR.1 hx0.1
  have hnot_all : forall i : Fin P.q, Not (Membership.mem (faceTightRows P.sys P.sys.poly) i) := by
    intro i hi
    have hss := (P.facet_isFacet i).2.1
    cases Set.ssubset_iff_subset_ne.mp hss with | intro hsub hne =>
    have hdiff : Set.Subset P.sys.poly (P.facet i) -> False := fun hsub2 =>
      hne (Set.Subset.antisymm hsub hsub2)
    apply hdiff
    intro z hzP
    exact And.intro hzP ((mem_faceTightRows_iff.mp hi) z hzP)
  have hrelP := P.faceRelInt (isFace_self P.sys.poly) (Exists.intro x0 hx0P)
  cases hrelP.1 with | intro y0 hy0 =>
  have hy0_lt : forall i : Fin P.q, (P.sys.B.mulVec y0) i < P.sys.d i :=
    fun i => hy0.2 i (hnot_all i)
  have hReq := face_eq_inter_faceTightRows P.sys hR hRne
  have hJ_ne : J.Nonempty := by
    by_contra hemp
    have hJe : J = EmptyCollection.emptyCollection := Finset.not_nonempty_iff_eq_empty.mp hemp
    have htop : P.kerRows J = Top.top := by ext w; simp [Polytope.kerRows, hJe]
    have hdim_eq : affDim R = affDim P.sys.poly := by
      rw [hrelR.2.2, htop, finrank_top]; rfl
    omega
  cases Submodule.exists_isCompl (P.kerRows J) with | intro W hW =>
  have hW_dim : Module.finrank Rat W = 2 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hW
    have hdimK : Module.finrank Rat (P.kerRows J) = affDim R := hrelR.2.2.symm
    have hdimP : Module.finrank Rat (affDir P.sys.poly) = affDim P.sys.poly := rfl
    omega
  cases two_dim_basis_coords W hW_dim with | intro b0 h_ =>
  cases h_ with | intro b1 h__ =>
  cases h__ with | intro coord hbasis =>
  let e1 : Fin n -> Rat := b0.1.1
  let e2 : Fin n -> Rat := b1.1.1
  let dot2 (a b : Prod Rat Rat) : Rat := a.1 * b.1 + a.2 * b.2
  let g (i : Fin P.q) : Prod Rat Rat := (dotProduct (P.sys.B i) e1, dotProduct (P.sys.B i) e2)
  have hcoord_spec : forall w : W, w.1.1 = HSMul.hSMul (coord w).1 e1 + HSMul.hSMul (coord w).2 e2 := fun w =>
    congrArg (fun u : W => u.1.1) (hbasis.1 w)
  have hB_coord : forall (i : Fin P.q) (w : W),
      dotProduct (P.sys.B i) w.1.1 = dot2 (g i) (coord w) := by
    intro i w
    rw [hcoord_spec w, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    dsimp only [dot2, g]; ring
  have hdecomp : forall z : Fin n -> Rat, Membership.mem (affDir P.sys.poly) z ->
      Exists fun r : P.kerRows J => Exists fun w : W => z = r.1.1 + w.1.1 := by
    intro z hz
    have hmem : Membership.mem (Top.top : Submodule Rat (affDir P.sys.poly)) (Subtype.mk z hz) :=
      Submodule.mem_top
    rw [<- hW.sup_eq_top] at hmem
    cases Submodule.mem_sup.mp hmem with | intro r hr =>
    cases hr.2 with | intro w hw =>
    have hval := congrArg Subtype.val hw.2
    exact Exists.intro (Subtype.mk r hr.1) (Exists.intro (Subtype.mk w hw.1) hval.symm)
  have hy_dir : Membership.mem (affDir P.sys.poly) (y0 - x0) := Submodule.subset_span
    (Exists.intro y0 (And.intro hy0.1 (Exists.intro x0 (And.intro hx0P rfl))))
  cases hdecomp (y0 - x0) hy_dir with | intro r0 hr0 =>
  cases hr0 with | intro w0 hw0 =>
  let t0 := coord w0
  have ht0_neg : forall j, Membership.mem J j -> dot2 (g j) t0 < 0 := by
    intro j hj
    rw [<- hB_coord j w0]
    have hsub : w0.1.1 = (y0 - x0) - r0.1.1 := by rw [hw0]; module
    rw [hsub, dotProduct_sub, dotProduct_sub]
    have hrj : dotProduct (P.sys.B j) r0.1.1 = 0 := r0.2 j hj
    have hyj : dotProduct (P.sys.B j) y0 < P.sys.d j := hy0_lt j
    have hxj : dotProduct (P.sys.B j) x0 = P.sys.d j := (mem_faceTightRows_iff.mp hj) x0 hx0.1
    linarith
  let n0 : Prod Rat Rat := (- J.sum (fun j => (g j).1), - J.sum (fun j => (g j).2))
  have hn0_dot : forall t : Prod Rat Rat, dot2 n0 t = - J.sum (fun j => dot2 (g j) t) := by
    intro t; dsimp only [n0, dot2]
    rw [neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul, <- neg_add_rev, <- Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl (fun j _ => by ring)
  have hn0_cone : forall t : Prod Rat Rat, (forall j, Membership.mem J j -> dot2 (g j) t <= 0) ->
      0 <= dot2 n0 t /\ (dot2 n0 t = 0 -> t = (0, 0)) := by
    intro t ht
    rw [hn0_dot t]
    refine And.intro ?_ ?_
    . linarith [Finset.sum_nonpos (fun j hj => ht j hj)]
    . intro heq0
      have hall0 : forall j, Membership.mem J j -> dot2 (g j) t = 0 := by
        intro j hj
        by_contra hne0
        have hlt := Finset.sum_lt_sum (fun m hm => ht m hm)
          (Exists.intro j (And.intro hj (lt_of_le_of_ne (ht j hj) hne0)))
        simp at hlt
        linarith
      let wt : W := HSMul.hSMul t.1 b0 + HSMul.hSMul t.2 b1
      have hwt_val : wt.1.1 = HSMul.hSMul t.1 e1 + HSMul.hSMul t.2 e2 := rfl
      have hwt_K : Membership.mem (P.kerRows J) wt.1 := fun j hj => by
        rw [hwt_val, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have h0 := hall0 j hj; dsimp only [dot2, g] at h0; linarith
      have hwt_0 : wt = 0 := Subtype.ext (Submodule.disjoint_def.mp hW.disjoint wt.1 hwt_K wt.2)
      have ht00 := hbasis.2 t.1 t.2 hwt_0
      exact Prod.ext ht00.1 ht00.2
  have hn0_t0 : 0 < dot2 n0 t0 := by
    have h := hn0_cone t0 (fun j hj => le_of_lt (ht0_neg j hj))
    refine lt_of_le_of_ne h.1 (fun heq => ?_)
    have ht00 := h.2 heq.symm
    cases hJ_ne with | intro j0 hj0 =>
    have hlt := ht0_neg j0 hj0
    rw [ht00] at hlt
    simp [dot2] at hlt
  have hn0_sq : 0 < n0.1 * n0.1 + n0.2 * n0.2 := by
    by_contra hle
    have hn0_0 : n0 = (0, 0) := Prod.ext (by nlinarith) (by nlinarith)
    rw [hn0_0] at hn0_t0
    simp [dot2] at hn0_t0
  let p0 : Prod Rat Rat := ((1 / dot2 n0 t0) * t0.1, (1 / dot2 n0 t0) * t0.2)
  let perp : Prod Rat Rat := (-n0.2, n0.1)
  have hp0_norm : dot2 n0 p0 = 1 := by
    dsimp only [p0, dot2]
    calc n0.1 * ((1 / dot2 n0 t0) * t0.1) + n0.2 * ((1 / dot2 n0 t0) * t0.2)
        = (1 / dot2 n0 t0) * dot2 n0 t0 := by dsimp only [dot2]; ring
      _ = 1 := by field_simp [ne_of_gt hn0_t0]
  have hp0_neg : forall j, Membership.mem J j -> dot2 (g j) p0 < 0 := fun j hj => by
    have hmul : dot2 (g j) p0 = (1 / dot2 n0 t0) * dot2 (g j) t0 := by
      dsimp only [p0, dot2]; ring
    rw [hmul]
    exact mul_neg_of_pos_of_neg (div_pos zero_lt_one hn0_t0) (ht0_neg j hj)
  have hperp_orth : dot2 n0 perp = 0 := by dsimp only [perp, dot2]; ring
  have hperp_ne : Not (perp = (0, 0)) := fun heq => by
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only [perp] at h1 h2
    linarith [hn0_sq, (by nlinarith : n0.1 * n0.1 + n0.2 * n0.2 = 0)]
  let Jpos := J.filter (fun j => 0 < dot2 (g j) perp)
  let Jneg := J.filter (fun j => dot2 (g j) perp < 0)
  have hJpos_ne : Jpos.Nonempty := by
    by_contra hemp
    have hall : forall j, Membership.mem J j -> dot2 (g j) perp <= 0 := fun j hj => by
      by_contra hgt
      exact hemp (Exists.intro j (Finset.mem_filter.mpr (And.intro hj (not_le.mp hgt))))
    have hc := (hn0_cone perp hall).2 hperp_orth
    exact hperp_ne hc
  have hJneg_ne : Jneg.Nonempty := by
    by_contra hemp
    have hall : forall j, Membership.mem J j -> dot2 (g j) (-perp.1, -perp.2) <= 0 := fun j hj => by
      have hge : 0 <= dot2 (g j) perp := by
        by_contra hlt
        exact hemp (Exists.intro j (Finset.mem_filter.mpr (And.intro hj (not_le.mp hlt))))
      dsimp only [dot2] at hge; dsimp only [dot2]; linarith
    have hc := (hn0_cone (-perp.1, -perp.2) hall).2
      (by dsimp only [dot2] at hperp_orth; dsimp only [dot2]; linarith)
    apply hperp_ne
    exact Prod.ext (by linarith [congrArg Prod.fst hc]) (by linarith [congrArg Prod.snd hc])
  let phi (j : Fin P.q) : Rat := (- dot2 (g j) p0) / dot2 (g j) perp
  cases Finset.exists_min_image Jpos phi hJpos_ne with | intro i1 hi1_spec =>
  cases Finset.exists_max_image Jneg phi hJneg_ne with | intro i2 hi2_spec =>
  have hi1_J : Membership.mem J i1 := (Finset.mem_filter.mp hi1_spec.1).1
  have hi1_pos : 0 < dot2 (g i1) perp := (Finset.mem_filter.mp hi1_spec.1).2
  have hi2_J : Membership.mem J i2 := (Finset.mem_filter.mp hi2_spec.1).1
  have hi2_neg : dot2 (g i2) perp < 0 := (Finset.mem_filter.mp hi2_spec.1).2
  let smax := phi i1
  let smin := phi i2
  have hsmax_pos : 0 < smax := div_pos (neg_pos.mpr (hp0_neg i1 hi1_J)) hi1_pos
  have hsmin_neg : smin < 0 := div_neg_of_pos_of_neg (neg_pos.mpr (hp0_neg i2 hi2_J)) hi2_neg
  have hx_param : forall x, Membership.mem P.sys.poly x ->
      Exists fun r : P.kerRows J => Exists fun w : W =>
        x - x0 = r.1.1 + w.1.1 /\
        (w = 0 \/ Exists fun lam : Rat => Exists fun s : Rat =>
          0 < lam /\ smin <= s /\ s <= smax /\
          coord w = (lam * (p0.1 + s * perp.1), lam * (p0.2 + s * perp.2))) := by
    intro x hxP
    have hxdir : Membership.mem (affDir P.sys.poly) (x - x0) := Submodule.subset_span
      (Exists.intro x (And.intro hxP (Exists.intro x0 (And.intro hx0P rfl))))
    cases hdecomp (x - x0) hxdir with | intro rx hrx =>
    cases hrx with | intro wx hwx =>
    refine Exists.intro rx (Exists.intro wx (And.intro hwx ?_))
    by_cases hw0 : wx = 0
    . exact Or.inl hw0
    . right
      let tx := coord wx
      have htx_cone : forall j, Membership.mem J j -> dot2 (g j) tx <= 0 := fun j hj => by
        rw [<- hB_coord j wx]
        have hsub : wx.1.1 = (x - x0) - rx.1.1 := by rw [hwx]; module
        rw [hsub, dotProduct_sub, dotProduct_sub]
        have hrj : dotProduct (P.sys.B j) rx.1.1 = 0 := rx.2 j hj
        have hxj : dotProduct (P.sys.B j) x <= P.sys.d j := hxP.2 j
        have hx0j : dotProduct (P.sys.B j) x0 = P.sys.d j := (mem_faceTightRows_iff.mp hj) x0 hx0.1
        linarith
      have htx_ne : Not (tx = (0, 0)) := fun heq => hw0 (Subtype.ext (Subtype.ext (by
        have h1 := hcoord_spec wx; dsimp only [tx] at heq; rw [heq] at h1
        simp only [zero_smul, add_zero] at h1; exact h1)))
      have hlam_pos : 0 < dot2 n0 tx :=
        lt_of_le_of_ne (hn0_cone tx htx_cone).1 (fun heq => htx_ne ((hn0_cone tx htx_cone).2 heq.symm))
      let lam := dot2 n0 tx
      let u1 : Rat := (1 / lam) * tx.1 - p0.1
      let u2 : Rat := (1 / lam) * tx.2 - p0.2
      have hu_orth : n0.1 * u1 + n0.2 * u2 = 0 := by
        dsimp only [u1, u2]
        have h1 : n0.1 * ((1 / lam) * tx.1 - p0.1) + n0.2 * ((1 / lam) * tx.2 - p0.2) =
            (1 / lam) * dot2 n0 tx - dot2 n0 p0 := by dsimp only [dot2]; ring
        rw [h1, hp0_norm]
        dsimp only [lam]; field_simp [ne_of_gt hlam_pos]; ring
      let s : Rat := (n0.1 * u2 - n0.2 * u1) / (n0.1 * n0.1 + n0.2 * n0.2)
      have hu_eq : (u1, u2) = (s * perp.1, s * perp.2) := by
        refine Prod.ext ?_ ?_
        . dsimp only [s, perp]
          calc u1 = ((n0.1 * n0.1 + n0.2 * n0.2) * u1) / (n0.1 * n0.1 + n0.2 * n0.2) :=
                ((div_eq_iff (ne_of_gt hn0_sq)).mpr (by ring)).symm
            _ = ((n0.1 * u2 - n0.2 * u1) * -n0.2) / (n0.1 * n0.1 + n0.2 * n0.2) := by
                congr 1; linear_combination n0.1 * hu_orth
            _ = ((n0.1 * u2 - n0.2 * u1) / (n0.1 * n0.1 + n0.2 * n0.2)) * -n0.2 := by ring
        . dsimp only [s, perp]
          calc u2 = ((n0.1 * n0.1 + n0.2 * n0.2) * u2) / (n0.1 * n0.1 + n0.2 * n0.2) :=
                ((div_eq_iff (ne_of_gt hn0_sq)).mpr (by ring)).symm
            _ = ((n0.1 * u2 - n0.2 * u1) * n0.1) / (n0.1 * n0.1 + n0.2 * n0.2) := by
                congr 1; linear_combination n0.2 * hu_orth
            _ = ((n0.1 * u2 - n0.2 * u1) / (n0.1 * n0.1 + n0.2 * n0.2)) * n0.1 := by ring
      have htx_eq : tx = (lam * (p0.1 + s * perp.1), lam * (p0.2 + s * perp.2)) := by
        have h1 := congrArg Prod.fst hu_eq
        have h2 := congrArg Prod.snd hu_eq
        dsimp only [u1, u2] at h1 h2
        have hl1 : lam * (1 / lam) = 1 := mul_one_div_cancel (ne_of_gt hlam_pos)
        refine Prod.ext ?_ ?_
        . calc tx.1 = (lam * (1 / lam)) * tx.1 := by rw [hl1, one_mul]
            _ = lam * (p0.1 + s * perp.1) := by linear_combination lam * h1
        . calc tx.2 = (lam * (1 / lam)) * tx.2 := by rw [hl1, one_mul]
            _ = lam * (p0.2 + s * perp.2) := by linear_combination lam * h2
      have hs_ub : s <= smax := by
        have hi1_le := htx_cone i1 hi1_J
        rw [htx_eq] at hi1_le
        have hmul : dot2 (g i1) (p0.1 + s * perp.1, p0.2 + s * perp.2) <= 0 := by
          nlinarith [hlam_pos, (by dsimp only [dot2]; ring :
            dot2 (g i1) (lam * (p0.1 + s * perp.1), lam * (p0.2 + s * perp.2)) =
              lam * dot2 (g i1) (p0.1 + s * perp.1, p0.2 + s * perp.2))]
        have hlin : dot2 (g i1) p0 + s * dot2 (g i1) perp <= 0 := by
          dsimp only [dot2] at hmul; dsimp only [dot2]; linarith
        have hdiv : (s * dot2 (g i1) perp) / dot2 (g i1) perp <=
            (-dot2 (g i1) p0) / dot2 (g i1) perp :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hi1_pos)
        calc s = (s * dot2 (g i1) perp) / dot2 (g i1) perp := by field_simp [ne_of_gt hi1_pos]
          _ <= smax := hdiv
      have hs_lb : smin <= s := by
        have hi2_le := htx_cone i2 hi2_J
        rw [htx_eq] at hi2_le
        have hmul : dot2 (g i2) (p0.1 + s * perp.1, p0.2 + s * perp.2) <= 0 := by
          nlinarith [hlam_pos, (by dsimp only [dot2]; ring :
            dot2 (g i2) (lam * (p0.1 + s * perp.1), lam * (p0.2 + s * perp.2)) =
              lam * dot2 (g i2) (p0.1 + s * perp.1, p0.2 + s * perp.2))]
        have hlin : dot2 (g i2) p0 + s * dot2 (g i2) perp <= 0 := by
          dsimp only [dot2] at hmul; dsimp only [dot2]; linarith
        have hneg_pos : 0 < -dot2 (g i2) perp := neg_pos.mpr hi2_neg
        have hdiv : (dot2 (g i2) p0) / (-dot2 (g i2) perp) <=
            (s * (-dot2 (g i2) perp)) / (-dot2 (g i2) perp) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hneg_pos)
        have hphi : smin = (dot2 (g i2) p0) / (-dot2 (g i2) perp) := by
          dsimp only [smin, phi]; field_simp [ne_of_lt hi2_neg]
        calc smin = (dot2 (g i2) p0) / (-dot2 (g i2) perp) := hphi
          _ <= (s * (-dot2 (g i2) perp)) / (-dot2 (g i2) perp) := hdiv
          _ = s := (div_eq_iff (ne_of_gt hneg_pos)).mpr (by ring)
      exact Exists.intro lam (Exists.intro s (And.intro hlam_pos (And.intro hs_lb (And.intro hs_ub htx_eq))))
  have hi12_ne : Not (i1 = i2) := fun heq => by rw [heq] at hi1_pos; linarith
  have hR_inter : R = Inter.inter (P.facet i1) (P.facet i2) := by
    apply Set.Subset.antisymm
    . intro x hxR
      exact And.intro (And.intro (hR.1 hxR) ((mem_faceTightRows_iff.mp hi1_J) x hxR))
        (And.intro (hR.1 hxR) ((mem_faceTightRows_iff.mp hi2_J) x hxR))
    . intro x hx
      cases hx_param x hx.1.1 with | intro rx hrx =>
      cases hrx with | intro wx hwx =>
      rcases hwx.2 with hw0 | hlam
      . rw [hReq]; refine And.intro hx.1.1 (fun j hj => ?_)
        have hdiff : x - x0 = rx.1.1 := by rw [hwx.1, hw0]; simp
        have hdot : dotProduct (P.sys.B j) (x - x0) = 0 := by rw [hdiff]; exact rx.2 j hj
        rw [dotProduct_sub] at hdot
        change (P.sys.B.mulVec x) j - (P.sys.B.mulVec x0) j = 0 at hdot
        linarith [(mem_faceTightRows_iff.mp hj) x0 hx0.1]
      . exfalso
        cases hlam with | intro lam hlam' =>
        cases hlam' with | intro s hs =>
        have hsub_w : wx.1.1 = (x - x0) - rx.1.1 := by rw [hwx.1]; module
        have hdot1 : dot2 (g i1) (coord wx) = 0 := by
          rw [<- hB_coord i1 wx, hsub_w, dotProduct_sub, dotProduct_sub]
          have hrx1 : dotProduct (P.sys.B i1) rx.1.1 = 0 := rx.2 i1 hi1_J
          have hx1 : dotProduct (P.sys.B i1) x = P.sys.d i1 := hx.1.2
          have hx01 : dotProduct (P.sys.B i1) x0 = P.sys.d i1 := (mem_faceTightRows_iff.mp hi1_J) x0 hx0.1
          linarith
        have hdot2 : dot2 (g i2) (coord wx) = 0 := by
          rw [<- hB_coord i2 wx, hsub_w, dotProduct_sub, dotProduct_sub]
          have hrx2 : dotProduct (P.sys.B i2) rx.1.1 = 0 := rx.2 i2 hi2_J
          have hx2 : dotProduct (P.sys.B i2) x = P.sys.d i2 := hx.2.2
          have hx02 : dotProduct (P.sys.B i2) x0 = P.sys.d i2 := (mem_faceTightRows_iff.mp hi2_J) x0 hx0.1
          linarith
        rw [hs.2.2.2] at hdot1 hdot2
        have h1 : dot2 (g i1) p0 + s * dot2 (g i1) perp = 0 := by
          have hmul : lam * (dot2 (g i1) p0 + s * dot2 (g i1) perp) = 0 := by
            have he := (by dsimp only [dot2]; ring :
              dot2 (g i1) (lam * (p0.1 + s * perp.1), lam * (p0.2 + s * perp.2)) =
                lam * (dot2 (g i1) p0 + s * dot2 (g i1) perp))
            linarith
          exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hs.1)
        have h2 : dot2 (g i2) p0 + s * dot2 (g i2) perp = 0 := by
          have hmul : lam * (dot2 (g i2) p0 + s * dot2 (g i2) perp) = 0 := by
            have he := (by dsimp only [dot2]; ring :
              dot2 (g i2) (lam * (p0.1 + s * perp.1), lam * (p0.2 + s * perp.2)) =
                lam * (dot2 (g i2) p0 + s * dot2 (g i2) perp))
            linarith
          exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hs.1)
        have hs1 : 0 < s := by
          have hpos : 0 < s * dot2 (g i1) perp := by linarith [hp0_neg i1 hi1_J]
          exact pos_of_mul_pos_left hpos (le_of_lt hi1_pos)
        have hs2 : s < 0 := by
          have hpos : 0 < s * dot2 (g i2) perp := by linarith [hp0_neg i2 hi2_J]
          exact neg_of_mul_pos_left hpos (le_of_lt hi2_neg)
        linarith
  refine Exists.intro i1 (Exists.intro i2 (And.intro hi12_ne (And.intro hR_inter (fun k hk => ?_))))
  have hkJ : Membership.mem J k := mem_faceTightRows_iff.mpr (fun x hxR => (hk hxR).2)
  have hFk_ne_R : Not (P.facet k = R) := fun heq => by
    have hdimk := (P.facet_isFacet k).2.2.2
    rw [heq] at hdimk
    omega
  have hz_ex : Exists fun z : Fin n -> Rat => Membership.mem (P.facet k) z /\ Not (Membership.mem R z) := by
    by_contra hno
    apply hFk_ne_R
    apply Set.Subset.antisymm _ hk
    intro z hz; by_contra hnotR; exact hno (Exists.intro z (And.intro hz hnotR))
  cases hz_ex with | intro z hz =>
  cases hx_param z hz.1.1 with | intro rz hrz =>
  cases hrz with | intro wz hwz =>
  rcases hwz.2 with hw0 | hlam
  . exfalso; apply hz.2; rw [hReq]; refine And.intro hz.1.1 (fun j hj => ?_)
    have hdiff : z - x0 = rz.1.1 := by rw [hwz.1, hw0]; simp
    have hdot : dotProduct (P.sys.B j) (z - x0) = 0 := by rw [hdiff]; exact rz.2 j hj
    rw [dotProduct_sub] at hdot
    change (P.sys.B.mulVec z) j - (P.sys.B.mulVec x0) j = 0 at hdot
    linarith [(mem_faceTightRows_iff.mp hj) x0 hx0.1]
  . cases hlam with | intro lam hlam' =>
    cases hlam' with | intro s hs =>
    have hsub_w : wz.1.1 = (z - x0) - rz.1.1 := by rw [hwz.1]; module
    have hdotk : dot2 (g k) (coord wz) = 0 := by
      rw [<- hB_coord k wz, hsub_w, dotProduct_sub, dotProduct_sub]
      have hrzk : dotProduct (P.sys.B k) rz.1.1 = 0 := rz.2 k hkJ
      have hzk : dotProduct (P.sys.B k) z = P.sys.d k := hz.1.2
      have hx0k : dotProduct (P.sys.B k) x0 = P.sys.d k := (mem_faceTightRows_iff.mp hkJ) x0 hx0.1
      linarith
    rw [hs.2.2.2] at hdotk
    have hk_eq0 : dot2 (g k) p0 + s * dot2 (g k) perp = 0 := by
      have := (by dsimp only [dot2]; ring :
        dot2 (g k) (lam * (p0.1 + s * perp.1), lam * (p0.2 + s * perp.2)) =
          lam * (dot2 (g k) p0 + s * dot2 (g k) perp))
      nlinarith [hs.1]
    have hface_sub_eq : forall a : Fin P.q, Set.Subset (P.facet a) (P.facet k) -> k = a :=
      fun a hak => (P.facet_inj (facet_subset_eq (P.facet_isFacet a) (P.facet_isFacet k) hak)).symm
    have hsame_extreme : forall (ie : Fin P.q) (se : Rat), Membership.mem J ie ->
        Not (dot2 (g ie) perp = 0) -> se = phi ie ->
        Not (dot2 (g k) perp = 0) -> phi k = se -> k = ie := by
      intro ie se hieJ hiep hse hk_nz hphi
      apply hface_sub_eq ie
      intro x hxe
      refine And.intro hxe.1 ?_
      cases hx_param x hxe.1 with | intro rx hrx =>
      cases hrx with | intro wx hwx =>
      rcases hwx.2 with hwx0 | hxlam
      . have hdot : dotProduct (P.sys.B k) (x - x0) = 0 := by
          rw [show x - x0 = rx.1.1 by rw [hwx.1, hwx0]; simp]; exact rx.2 k hkJ
        rw [dotProduct_sub] at hdot
        change (P.sys.B.mulVec x) k - (P.sys.B.mulVec x0) k = 0 at hdot
        linarith [(mem_faceTightRows_iff.mp hkJ) x0 hx0.1]
      . cases hxlam with | intro lx hlx =>
        cases hlx with | intro sx hsx =>
        have hsubx : wx.1.1 = (x - x0) - rx.1.1 := by rw [hwx.1]; module
        have hdot_e : dot2 (g ie) (coord wx) = 0 := by
          rw [<- hB_coord ie wx, hsubx, dotProduct_sub, dotProduct_sub]
          have := rx.2 ie hieJ; have hxe' := hxe.2
          have hx0e := (mem_faceTightRows_iff.mp hieJ) x0 hx0.1
          change dotProduct (P.sys.B ie) x = P.sys.d ie at hxe'
          change dotProduct (P.sys.B ie) x0 = P.sys.d ie at hx0e; linarith
        rw [hsx.2.2.2] at hdot_e
        have he' : dot2 (g ie) p0 + sx * dot2 (g ie) perp = 0 := by
          have hmul : lx * (dot2 (g ie) p0 + sx * dot2 (g ie) perp) = 0 := by
            have := (by dsimp only [dot2]; ring :
              dot2 (g ie) (lx * (p0.1 + sx * perp.1), lx * (p0.2 + sx * perp.2)) =
                lx * (dot2 (g ie) p0 + sx * dot2 (g ie) perp))
            linarith
          exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hsx.1)
        have hsx_eq : sx = se := by
          rw [hse]; dsimp only [phi]; exact (eq_div_iff hiep).mpr (by linarith)
        have hgk_0 : dot2 (g k) p0 + sx * dot2 (g k) perp = 0 := by
          have hdiv : ((-dot2 (g k) p0) / dot2 (g k) perp) * dot2 (g k) perp = -dot2 (g k) p0 :=
            (eq_div_iff hk_nz).mp rfl
          rw [hsx_eq, <- hphi]; dsimp only [phi]; linarith
        have hdot_k : dot2 (g k) (coord wx) = 0 := by
          rw [hsx.2.2.2]
          have := (by dsimp only [dot2]; ring :
            dot2 (g k) (lx * (p0.1 + sx * perp.1), lx * (p0.2 + sx * perp.2)) =
              lx * (dot2 (g k) p0 + sx * dot2 (g k) perp))
          rw [this, hgk_0, mul_zero]
        rw [<- hB_coord k wx, hsubx, dotProduct_sub, dotProduct_sub] at hdot_k
        have := rx.2 k hkJ
        have hx0k := (mem_faceTightRows_iff.mp hkJ) x0 hx0.1
        change dotProduct (P.sys.B k) x0 = P.sys.d k at hx0k
        change dotProduct (P.sys.B k) x = P.sys.d k; linarith
    rcases lt_trichotomy (dot2 (g k) perp) 0 with hk_neg | hk_0 | hk_pos
    . have hs_eq : s = phi k := by dsimp only [phi]; exact (eq_div_iff (ne_of_lt hk_neg)).mpr (by linarith)
      have hk_le : phi k <= smin := hi2_spec.2 k (Finset.mem_filter.mpr (And.intro hkJ hk_neg))
      exact Or.inr (hsame_extreme i2 smin hi2_J (ne_of_lt hi2_neg) rfl (ne_of_lt hk_neg)
        (le_antisymm hk_le (by linarith [hs.2.1])))
    . exfalso; rw [hk_0, mul_zero, add_zero] at hk_eq0; linarith [hp0_neg k hkJ]
    . have hs_eq : s = phi k := by dsimp only [phi]; exact (eq_div_iff (ne_of_gt hk_pos)).mpr (by linarith)
      have hsmax_le : smax <= phi k := hi1_spec.2 k (Finset.mem_filter.mpr (And.intro hkJ hk_pos))
      exact Or.inl (hsame_extreme i1 smax hi1_J (ne_of_gt hi1_pos) rfl (ne_of_gt hk_pos)
        (le_antisymm (by linarith [hs.2.2.1]) hsmax_le))

/-- Ridge-adjacency relation between facet indices of `P : Polytope n`: distinct facets
intersecting in a common nonempty ridge (`affDim = affDim P - 2`). -/
def Polytope.FacetRidgeAdj {n : Nat} (P : Polytope n) (i j : Fin P.q) : Prop :=
  Not (i = j) /\
  (Inter.inter (P.facet i) (P.facet j)).Nonempty /\
  affDim (Inter.inter (P.facet i) (P.facet j)) + 2 = affDim P.sys.poly

/-- Helper: every nonempty face `F` of a `Polytope n` contains at least one vertex of `P`. -/
theorem Polytope.exists_vertex_in_face {n : Nat} (P : Polytope n) {F : Set (Fin n -> Rat)}
    (hF : IsFace P.sys.poly F) (hFne : F.Nonempty) :
    Exists fun v : Fin n -> Rat => IsVertex P.sys.poly v /\ Membership.mem F v := by
  have hratF := face_isRationalPolyhedron P.sys hF
  cases exists_linSys_of_isRationalPolyhedron hratF with | intro p' h1 =>
  cases h1 with | intro q' h2 =>
  cases h2 with | intro SF hSF =>
  have hSFne : SF.poly.Nonempty := by rw [hSF]; exact hFne
  have hSFbnd : IsBounded SF.poly := by rw [hSF]; exact isBounded_subset hF.1 P.bounded
  cases exists_vertex_of_pointed_nonempty SF (SF.isPointed_of_isBounded hSFne hSFbnd) hSFne with
    | intro v hv =>
  rw [hSF] at hv
  exact Exists.intro v (And.intro ((isVertex_face_iff P.sys hF v).mp hv).1 hv.1)

/-- For distinct facet indices `a, b` of `P : Polytope n`, if `Inter.inter (P.facet a) (P.facet b)`
is nonempty, it has affine dimension strictly smaller than `affDim P - 1`. -/
theorem Polytope.facet_inter_dim_lt {n : Nat} (P : Polytope n) {a b : Fin P.q}
    (hne : Not (a = b)) (hne_inter : (Inter.inter (P.facet a) (P.facet b)).Nonempty) :
    affDim (Inter.inter (P.facet a) (P.facet b)) + 1 < affDim P.sys.poly := by
  have hinter_face : IsFace (P.facet a) (Inter.inter (P.facet a) (P.facet b)) := by
    have hs : {x | Membership.mem P.sys.poly x /\
        forall j, Membership.mem ({a, b} : Finset (Fin P.q)) j ->
          (P.sys.B.mulVec x) j = P.sys.d j} = Inter.inter (P.facet a) (P.facet b) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Polytope.facet, Finset.mem_insert,
        Finset.mem_singleton]; constructor
      . intro hx; exact And.intro (And.intro hx.1 (hx.2 a (Or.inl rfl)))
          (And.intro hx.1 (hx.2 b (Or.inr rfl)))
      . intro hx; refine And.intro hx.1.1 (fun j hj => by rcases hj with rfl | rfl; exact hx.1.2; exact hx.2.2)
    have hf := isFace_finset_inter P.sys ({a, b} : Finset (Fin P.q))
    rw [hs] at hf
    exact isFace_of_subset hf (Set.inter_subset_left (s := P.facet a) (t := P.facet b)) (P.facet_isFacet a).2.1.1
  have hinter_ss := Set.ssubset_iff_subset_ne.mpr
    (And.intro (Set.inter_subset_left (s := P.facet a) (t := P.facet b)) (fun heq => by
      have hsub_ab : Set.Subset (P.facet a) (P.facet b) := by
        rw [<- heq]; exact Set.inter_subset_right
      exact hne (P.facet_inj (facet_subset_eq (P.facet_isFacet a) (P.facet_isFacet b) hsub_ab))))
  have hlt := affDim_lt_of_proper_face hne_inter hinter_ss hinter_face
  have hda := (P.facet_isFacet a).2.2.2
  omega

/-- Any two facets of `P : Polytope n` (`2 <= affDim P.sys.poly`) are connected in the
facet-ridge graph `P.FacetRidgeAdj`. -/
theorem Polytope.facet_ridge_connected :
    forall (d : Nat), 2 <= d -> forall {n : Nat} (P : Polytope n),
      affDim P.sys.poly = d -> forall i0 i1 : Fin P.q, AdjPath P.FacetRidgeAdj i0 i1 := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd2 n P hPd i0 i1
    have hlocal : forall (u : Fin n -> Rat), IsVertex P.sys.poly u ->
        forall a b : Fin P.q, Membership.mem (P.facet a) u -> Membership.mem (P.facet b) u ->
        AdjPath P.FacetRidgeAdj a b := by
      intro u hu a b hau hbu
      by_cases hab : a = b
      . rw [hab]; exact AdjPath.refl b
      . have hinter_lt := P.facet_inter_dim_lt hab (Exists.intro u (And.intro hau hbu))
        by_cases hd2_eq : d = 2
        . have hadj_ab : P.FacetRidgeAdj a b :=
            And.intro hab (And.intro (Exists.intro u (And.intro hau hbu)) (by omega))
          exact AdjPath.single hadj_ab
        . have hd3 : 3 <= d := by omega
          let T := tightRows P.sys u
          have haT : Membership.mem T a := mem_tightRows_iff.mpr hau.2
          have hbT : Membership.mem T b := mem_tightRows_iff.mpr hbu.2
          let c : Fin n -> Rat := T.sum (fun i => P.sys.B i)
          have hc_dot : forall x : Fin n -> Rat,
              dotProduct c x = T.sum (fun i => (P.sys.B.mulVec x) i) := by
            intro x; dsimp only [c]
            have aux : forall s : Finset (Fin P.q),
                dotProduct (s.sum (fun i => P.sys.B i)) x = s.sum (fun i => (P.sys.B.mulVec x) i) := by
              intro s; induction s using Finset.induction_on with
              | empty =>
        rw [Finset.sum_empty (f := fun i => P.sys.B i), zero_dotProduct,
          Finset.sum_empty (f := fun i => (P.sys.B.mulVec x) i)]
              | @insert i s hi ihs =>
                have h1 : (insert i s).sum (fun j => P.sys.B j) = P.sys.B i + s.sum (fun j => P.sys.B j) :=
                  Finset.sum_insert hi
                have h2 : (insert i s).sum (fun j => (P.sys.B.mulVec x) j) =
                    (P.sys.B.mulVec x) i + s.sum (fun j => (P.sys.B.mulVec x) j) := Finset.sum_insert hi
                rw [h1, h2, add_dotProduct, ihs]; rfl
            exact aux T
          have hc_lt : forall x, Membership.mem P.sys.poly x -> Not (x = u) ->
              dotProduct c x < dotProduct c u := by
            intro x hxP hxne
            have hle : dotProduct c x <= dotProduct c u := by
              rw [hc_dot x, hc_dot u]
              exact Finset.sum_le_sum (fun i hi => by rw [mem_tightRows_iff.mp hi]; exact hxP.2 i)
            refine lt_of_le_of_ne hle (fun heq => hxne ?_)
            rw [hc_dot x, hc_dot u] at heq
            exact isBasicSol_unique_of_eqSet ((isVertex_iff_feasible_basicSol P.sys u).mp hu).2 hxP.1
              (fun i hi => by
                by_contra hnei
                have hlt : T.sum (fun j => (P.sys.B.mulVec x) j) <
                    T.sum (fun j => (P.sys.B.mulVec u) j) :=
                  Finset.sum_lt_sum
                    (fun j hj => by rw [mem_tightRows_iff.mp hj]; exact hxP.2 j)
                    (Exists.intro i (And.intro (mem_tightRows_iff.mpr hi)
                      (by rw [hi]; exact lt_of_le_of_ne (hxP.2 i) hnei)))
                exact ne_of_lt hlt heq)
          cases finite_vertices P.sys with | intro verts hverts =>
          let vertsOther := verts.erase u
          have hvo_ne : vertsOther.Nonempty := by
            by_contra hemp
            have heq_e : vertsOther = EmptyCollection.emptyCollection :=
              Finset.not_nonempty_iff_eq_empty.mp hemp
            have hsub_u : Set.Subset {v | IsVertex P.sys.poly v} {u} := fun v hv => by
              by_contra hvu
              have hm : Membership.mem vertsOther v :=
                Finset.mem_erase.mpr (And.intro hvu ((hverts v).mpr hv))
              rw [heq_e] at hm; exact Finset.notMem_empty v hm
            have hP_sub : Set.Subset P.sys.poly ({u} : Set (Fin n -> Rat)) := by
              rw [bounded_polyhedron_eq_conv_vertices P.sys P.nonempty P.bounded]
              exact convexHull_min (fun v hv => hsub_u hv) (convex_singleton u)
            have hdir0 : affDir P.sys.poly = Bot.bot := by
              unfold affDir; rw [eq_bot_iff, Submodule.span_le]
              intro z hz; cases hz with | intro x hx => cases hx.2 with | intro y hy =>
              have hxu : x = u := Set.mem_singleton_iff.mp (hP_sub hx.1)
              have hyu : y = u := Set.mem_singleton_iff.mp (hP_sub hy.1)
              rw [hy.2, hxu, hyu, sub_self]; exact Submodule.zero_mem _
            have hdim0 : affDim P.sys.poly = 0 := by unfold affDim; rw [hdir0, finrank_bot]
            omega
          have hT_card : d <= T.card := by rw [<- hPd]; exact P.affDim_le_card_tightRows hu
          have hnot_all : forall i : Fin P.q, Not (Membership.mem (faceTightRows P.sys P.sys.poly) i) := by
            intro i hi
            cases Set.ssubset_iff_subset_ne.mp (P.facet_isFacet i).2.1 with | intro hsub hne =>
            exact hne (Set.Subset.antisymm hsub (fun z hzP => And.intro hzP ((mem_faceTightRows_iff.mp hi) z hzP)))
          have hrelP := P.faceRelInt (isFace_self P.sys.poly) P.nonempty
          cases hrelP.1 with | intro yP hyP =>
          have hyP_lt : forall i : Fin P.q, (P.sys.B.mulVec yP) i < P.sys.d i :=
            fun i => hyP.2 i (hnot_all i)
          have hyP_ne : Not (yP = u) := fun heq => by
            have := hyP_lt a; rw [heq, mem_tightRows_iff.mp haT] at this; linarith
          have hfacet_rel : forall i : Fin P.q, Membership.mem T i -> Exists fun yi : Fin n -> Rat =>
              Membership.mem (P.facet i) yi /\ Not (yi = u) /\
              forall j : Fin P.q, Not (j = i) -> (P.sys.B.mulVec yi) j < P.sys.d j := by
            intro i hiT
            have hf := P.facet_isFacet i
            have hrel := P.faceRelInt hf.2.2.1 hf.1
            cases hrel.1 with | intro yi hyi =>
            have hlt : forall j : Fin P.q, Not (j = i) -> (P.sys.B.mulVec yi) j < P.sys.d j := by
              intro j hji
              refine hyi.2 j (fun hm => hji ?_)
              have hsub_ij : Set.Subset (P.facet i) (P.facet j) := fun z hz =>
                And.intro hz.1 ((mem_faceTightRows_iff.mp hm) z hz)
              have heqF := facet_subset_eq hf (P.facet_isFacet j) hsub_ij
              exact (P.facet_inj heqF).symm
            have hj_ex : Exists fun j : Fin P.q => Membership.mem T j /\ Not (j = i) := by
              by_contra hno
              have hsub : T <= {i} := fun j hj => by
                by_contra hji; exact hno (Exists.intro j (And.intro hj (Finset.mem_singleton.not.mp hji)))
              have hc := Finset.card_le_card hsub; rw [Finset.card_singleton] at hc; omega
            cases hj_ex with | intro j hj =>
            have hyi_ne : Not (yi = u) := fun heq => by
              have h1 := hlt j hj.2; rw [heq, mem_tightRows_iff.mp hj.1] at h1; linarith
            exact Exists.intro yi (And.intro hyi.1 (And.intro hyi_ne hlt))
          choose ys hys using fun i : T => hfacet_rel i.1 i.2
          have hT_ne : T.Nonempty := Exists.intro a haT
          cases Finset.exists_min_image vertsOther (fun w => dotProduct c u - dotProduct c w) hvo_ne with
            | intro w0 hw0 =>
          cases Finset.exists_min_image T.attach (fun i => dotProduct c u - dotProduct c (ys i))
              (Exists.intro (Subtype.mk a haT) (Finset.mem_attach _ _)) with | intro i0 hi0 =>
          let g_other : Rat := dotProduct c u - dotProduct c w0
          let g_P : Rat := dotProduct c u - dotProduct c yP
          let g_fac : Rat := dotProduct c u - dotProduct c (ys i0)
          have hg_other : 0 < g_other := sub_pos.mpr
            (hc_lt w0 ((hverts w0).mp (Finset.mem_erase.mp hw0.1).2).1 (Finset.mem_erase.mp hw0.1).1)
          have hg_P : 0 < g_P := sub_pos.mpr (hc_lt yP hyP.1 hyP_ne)
          have hg_fac : 0 < g_fac := sub_pos.mpr (hc_lt (ys i0) (hys i0).1.1 (hys i0).2.1)
          let gap : Rat := min g_other (min g_P g_fac)
          have hgap_pos : 0 < gap := lt_min hg_other (lt_min hg_P hg_fac)
          let K := Finset.univ \ T
          let M : Rat := 1 + vertsOther.sum (fun w => K.sum (fun k =>
            |(P.sys.B.mulVec w) k - (P.sys.B.mulVec u) k|))
          have hM_ge : 1 <= M := by
            have hnn : 0 <= vertsOther.sum (fun w => K.sum (fun k =>
                |(P.sys.B.mulVec w) k - (P.sys.B.mulVec u) k|)) :=
              Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
            dsimp only [M]; linarith
          let eps : Rat := if hK : K.Nonempty then
              let k0 := (Finset.exists_min_image K (fun k => P.sys.d k - (P.sys.B.mulVec u) k) hK).choose
              min (gap / 2) (gap * (P.sys.d k0 - (P.sys.B.mulVec u) k0) / (2 * M))
            else gap / 2
          have heps_pos : 0 < eps := by
            dsimp only [eps]; split
            next hK =>
              let s := Finset.exists_min_image K (fun k => P.sys.d k - (P.sys.B.mulVec u) k) hK
              have hk0K := s.choose_spec.1
              have hlt_k0 : (P.sys.B.mulVec u) s.choose < P.sys.d s.choose :=
                lt_of_le_of_ne (hu.1.2 _) (fun heq => (Finset.mem_sdiff.mp hk0K).2 (mem_tightRows_iff.mpr heq))
              exact lt_min (half_pos hgap_pos)
                (div_pos (mul_pos hgap_pos (sub_pos.mpr hlt_k0)) (by linarith))
            . exact half_pos hgap_pos
          have heps_lt_gap : eps < gap := by
            have h1 : eps <= gap / 2 := by
              dsimp only [eps]; split; exact min_le_left _ _; exact le_rfl
            linarith
          let delta : Rat := dotProduct c u - eps
          let SQ := addEqSys P.sys c delta
          let Q := SQ.poly
          have hQ_eq : Q = {x | Membership.mem P.sys.poly x /\ dotProduct c x = delta} :=
            addEqSys_poly P.sys c delta
          have hQ_noK : forall x, Membership.mem Q x -> forall k, Not (Membership.mem T k) ->
              (P.sys.B.mulVec x) k < P.sys.d k := by
            intro x hxQ k hkT
            have hkK : Membership.mem K k := Finset.mem_sdiff.mpr (And.intro (Finset.mem_univ k) hkT)
            have hK_ne : K.Nonempty := Exists.intro k hkK
            let Hk : Set (Fin n -> Rat) := {z |
              gap * ((P.sys.B.mulVec z) k - (P.sys.B.mulVec u) k) <=
                M * (dotProduct c u - dotProduct c z)}
            have hHk_conv : Convex Rat Hk := fun x1 hx1 x2 hx2 r1 r2 hr1 hr2 hr12 => by
              change gap * ((P.sys.B.mulVec (HSMul.hSMul r1 x1 + HSMul.hSMul r2 x2)) k -
                  (P.sys.B.mulVec u) k) <= _
              rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
                Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, dotProduct_add,
                dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
              have hr1' := mul_le_mul_of_nonneg_left hx1 hr1
              have hr2' := mul_le_mul_of_nonneg_left hx2 hr2
              have hsum : r1 * (gap * ((P.sys.B.mulVec x1) k - (P.sys.B.mulVec u) k)) +
                  r2 * (gap * ((P.sys.B.mulVec x2) k - (P.sys.B.mulVec u) k)) <=
                  r1 * (M * (dotProduct c u - dotProduct c x1)) +
                  r2 * (M * (dotProduct c u - dotProduct c x2)) := by linarith
              have hu1 : (P.sys.B.mulVec u) k = (r1 + r2) * (P.sys.B.mulVec u) k := by rw [hr12, one_mul]
              have hu2 : dotProduct c u = (r1 + r2) * dotProduct c u := by rw [hr12, one_mul]
              rw [hu1, hu2]
              linarith
            have hHk_P : Set.Subset P.sys.poly Hk := by
              rw [bounded_polyhedron_eq_conv_vertices P.sys P.nonempty P.bounded]
              refine convexHull_min (fun v hv => ?_) hHk_conv
              by_cases hvu : v = u
              . rw [hvu]; change gap * ((P.sys.B.mulVec u) k - (P.sys.B.mulVec u) k) <= _; simp
              . have hvO : Membership.mem vertsOther v := Finset.mem_erase.mpr (And.intro hvu ((hverts v).mpr hv))
                have hg_le : gap <= dotProduct c u - dotProduct c v :=
                  le_trans (min_le_left _ _) (hw0.2 v hvO)
                have hv_le_M : (P.sys.B.mulVec v) k - (P.sys.B.mulVec u) k <= M := by
                  have h1 : (P.sys.B.mulVec v) k - (P.sys.B.mulVec u) k <=
                      |(P.sys.B.mulVec v) k - (P.sys.B.mulVec u) k| := le_abs_self _
                  have h2 : |(P.sys.B.mulVec v) k - (P.sys.B.mulVec u) k| <=
                      K.sum (fun j => |(P.sys.B.mulVec v) j - (P.sys.B.mulVec u) j|) :=
                    Finset.single_le_sum (f := fun j => |(P.sys.B.mulVec v) j - (P.sys.B.mulVec u) j|)
                      (fun _ _ => abs_nonneg _) hkK
                  have h3 : K.sum (fun j => |(P.sys.B.mulVec v) j - (P.sys.B.mulVec u) j|) <= M - 1 := by
                    dsimp only [M]
                    linarith [Finset.single_le_sum (f := fun w => K.sum (fun j =>
                      |(P.sys.B.mulVec w) j - (P.sys.B.mulVec u) j|))
                      (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hvO]
                  linarith
                change gap * ((P.sys.B.mulVec v) k - (P.sys.B.mulVec u) k) <=
                  M * (dotProduct c u - dotProduct c v)
                nlinarith
            rw [hQ_eq] at hxQ
            have hHx := hHk_P hxQ.1
            change gap * ((P.sys.B.mulVec x) k - (P.sys.B.mulVec u) k) <=
              M * (dotProduct c u - dotProduct c x) at hHx
            have hcx : dotProduct c u - dotProduct c x = eps := by rw [hxQ.2]; ring
            rw [hcx] at hHx
            have heps_k : eps <= gap * (P.sys.d k - (P.sys.B.mulVec u) k) / (2 * M) := by
              have hex_min := Finset.exists_min_image K (fun j => P.sys.d j - (P.sys.B.mulVec u) j) hK_ne
              let k0 := hex_min.choose
              have hmin : eps <= gap * (P.sys.d k0 - (P.sys.B.mulVec u) k0) / (2 * M) := by
                dsimp only [eps]
                split
                next hK' => exact min_le_right _ _
                . exact absurd hK_ne (by assumption)
              have hk_ge := hex_min.choose_spec.2 k hkK
              have hmul : gap * (P.sys.d k0 - (P.sys.B.mulVec u) k0) <=
                  gap * (P.sys.d k - (P.sys.B.mulVec u) k) :=
                mul_le_mul_of_nonneg_left hk_ge (le_of_lt hgap_pos)
              exact le_trans hmin (div_le_div_of_nonneg_right hmul (by linarith))
            have hmul_k : M * eps <= gap * (P.sys.d k - (P.sys.B.mulVec u) k) / 2 := by
              have := mul_le_mul_of_nonneg_left heps_k (by linarith : (0 : Rat) <= M)
              have h1 : M * (gap * (P.sys.d k - (P.sys.B.mulVec u) k) / (2 * M)) =
                  gap * (P.sys.d k - (P.sys.B.mulVec u) k) / 2 := by
                field_simp [ne_of_gt (by linarith : (0 : Rat) < M)]
              linarith
            have hslack_k : 0 < P.sys.d k - (P.sys.B.mulVec u) k := sub_pos.mpr
              (lt_of_le_of_ne (hu.1.2 k) (fun heq => hkT (mem_tightRows_iff.mpr heq)))
            have hlt_gap : gap * ((P.sys.B.mulVec x) k - (P.sys.B.mulVec u) k) <
                gap * (P.sys.d k - (P.sys.B.mulVec u) k) := by nlinarith
            nlinarith
          let segPt (y : Fin n -> Rat) (t : Rat) := HSMul.hSMul (1 - t) u + HSMul.hSMul t y
          have hseg_Q : forall y : Fin n -> Rat, Membership.mem P.sys.poly y ->
              eps < dotProduct c u - dotProduct c y ->
              let t := eps / (dotProduct c u - dotProduct c y)
              0 < t /\ t < 1 /\ Membership.mem Q (segPt y t) := by
            intro y hyP hgap_y t
            have hden : 0 < dotProduct c u - dotProduct c y := lt_trans heps_pos hgap_y
            have ht_pos : 0 < t := div_pos heps_pos hden
            have ht_lt : t < 1 := (div_lt_one hden).mpr hgap_y
            refine And.intro ht_pos (And.intro ht_lt ?_)
            rw [hQ_eq]
            refine And.intro (P.sys.poly_convex hu.1 hyP (sub_nonneg.mpr (le_of_lt ht_lt))
              (le_of_lt ht_pos) (by ring)) ?_
            dsimp only [segPt]
            rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
            have ht_eq : t * (dotProduct c u - dotProduct c y) = eps := by
              dsimp only [t]; field_simp [ne_of_gt hden]
            dsimp only [delta]; linarith
          have hgP_lt : eps < g_P := lt_of_lt_of_le heps_lt_gap (le_trans (min_le_right _ _) (min_le_left _ _))
          have hzP_spec := hseg_Q yP hyP.1 hgP_lt
          let tP := eps / g_P
          let zP := segPt yP tP
          have hzP_lt : forall j : Fin P.q, (P.sys.B.mulVec zP) j < P.sys.d j := fun j => by
            dsimp only [zP, segPt]
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
              Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
            have h1 : (P.sys.B.mulVec u) j <= P.sys.d j := hu.1.2 j
            have h2 : (P.sys.B.mulVec yP) j < P.sys.d j := hyP_lt j
            nlinarith [hzP_spec.1, hzP_spec.2.1]
          let lQ : RatLM (affDir P.sys.poly) Rat :=
            { toFun := fun w => dotProduct c w.1
              map_add' := fun x1 x2 => dotProduct_add c x1.1 x2.1
              map_smul' := fun r x1 => by simp [dotProduct_smul] }
          have hdirQ : affDir Q = Submodule.map (affDir P.sys.poly).subtype (LinearMap.ker lQ) := by
            apply le_antisymm
            . unfold affDir; rw [Submodule.span_le]
              intro z hz; cases hz with | intro x1 hx1 => cases hx1.2 with | intro x2 hx2 =>
              rw [hQ_eq] at hx1 hx2
              have hzP : Membership.mem (affDir P.sys.poly) z := Submodule.subset_span
                (Exists.intro x1 (And.intro hx1.1.1 (Exists.intro x2 (And.intro hx2.1.1 hx2.2))))
              refine Exists.intro (Subtype.mk z hzP) (And.intro ?_ rfl)
              change dotProduct c z = 0
              rw [hx2.2, dotProduct_sub, hx1.1.2, hx2.1.2, sub_self]
            . intro w hw; cases hw with | intro wsub hwsub =>
              rw [<- hwsub.2]
              have hzP_Q := hzP_spec.2.2
              rw [hQ_eq] at hzP_Q
              cases P.exists_pos_step_mem hzP_Q.1 wsub.2
                  (fun j hj => absurd hj (ne_of_lt (hzP_lt j))) with | intro s0 hs0 =>
              have hstep_Q : Membership.mem Q (zP + HSMul.hSMul s0 wsub.1) := by
                rw [hQ_eq]; refine And.intro hs0.2 ?_
                rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hzP_Q.2]
                have hw0 : dotProduct c wsub.1 = 0 := hwsub.1
                rw [hw0, mul_zero, add_zero]
              have h1 : HSMul.hSMul s0 wsub.1 = (zP + HSMul.hSMul s0 wsub.1) - zP := by module
              have hdir : Membership.mem (affDir Q) (HSMul.hSMul s0 wsub.1) := Submodule.subset_span
                (Exists.intro (zP + HSMul.hSMul s0 wsub.1)
                  (And.intro hstep_Q (Exists.intro zP (And.intro hzP_spec.2.2 h1))))
              have h2 : HSMul.hSMul (1 / s0) (HSMul.hSMul s0 wsub.1) = wsub.1 := by
                rw [smul_smul, (by field_simp [ne_of_gt hs0.1] : (1 / s0) * s0 = 1), one_smul]
              change Membership.mem (affDir Q) wsub.1
              rw [<- h2]; exact Submodule.smul_mem _ _ hdir
          have hdimQ : affDim Q + 1 = d := by
            have hrn := LinearMap.finrank_range_add_finrank_ker lQ
            have hker_eq : Module.finrank Rat (LinearMap.ker lQ) = affDim Q := by
              unfold affDim; rw [hdirQ, Submodule.finrank_map_subtype_eq]
            have hrange_le : Module.finrank Rat (LinearMap.range lQ) <= 1 := by
              have h := Submodule.finrank_le (LinearMap.range lQ)
              rwa [Module.finrank_self] at h
            have hrange_pos : 0 < Module.finrank Rat (LinearMap.range lQ) := by
              have hbot : Not (LinearMap.range lQ = Bot.bot) := fun heq => by
                have hy_dir : Membership.mem (affDir P.sys.poly) (yP - u) := Submodule.subset_span
                  (Exists.intro yP (And.intro hyP.1 (Exists.intro u (And.intro hu.1 rfl))))
                have hmem : Membership.mem (LinearMap.range lQ) (lQ (Subtype.mk (yP - u) hy_dir)) :=
                  LinearMap.mem_range_self lQ _
                rw [heq, Submodule.mem_bot] at hmem
                change dotProduct c (yP - u) = 0 at hmem
                rw [dotProduct_sub] at hmem; linarith [hc_lt yP hyP.1 hyP_ne]
              exact Nat.pos_of_ne_zero (fun h0 => hbot ((Submodule.finrank_eq_zero).mp h0))
            have haffP : Module.finrank Rat (affDir P.sys.poly) = d := hPd
            omega
          let zfac (i : T) : Fin n -> Rat :=
            segPt (ys i) (eps / (dotProduct c u - dotProduct c (ys i)))
          have hzfac_spec : forall i : T, Membership.mem Q (zfac i) /\
              Membership.mem (P.facet i.1) (zfac i) /\
              forall j : Fin P.q, Not (j = i.1) -> (P.sys.B.mulVec (zfac i)) j < P.sys.d j := by
            intro i
            have hg_i : eps < dotProduct c u - dotProduct c (ys i) := lt_of_lt_of_le heps_lt_gap
              (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (hi0.2 i (Finset.mem_attach _ _))))
            have hseg := hseg_Q (ys i) (hys i).1.1 hg_i
            have hsegQ := hseg.2.2
            rw [hQ_eq] at hsegQ
            refine And.intro hseg.2.2 (And.intro (And.intro hsegQ.1 ?_) (fun j hji => ?_))
            . dsimp only [zfac, segPt]
              rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
                Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
                mem_tightRows_iff.mp i.2, (hys i).1.2]
              ring
            . dsimp only [zfac, segPt]
              rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
                Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
              have h1 : (P.sys.B.mulVec u) j <= P.sys.d j := hu.1.2 j
              have h2 : (P.sys.B.mulVec (ys i)) j < P.sys.d j := (hys i).2.2 j hji
              nlinarith [hseg.1, hseg.2.1]
          have hGi_facet : forall i : T, IsFacet Q (Inter.inter Q (P.facet i.1)) := by
            intro i
            have hface_Gi : IsFace Q (Inter.inter Q (P.facet i.1)) := by
              have hs : {x | Membership.mem SQ.poly x /\
                  forall j, Membership.mem ({i.1} : Finset (Fin P.q)) j ->
                    (SQ.B.mulVec x) j = SQ.d j} = Inter.inter Q (P.facet i.1) := by
                ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Polytope.facet,
                  Finset.mem_singleton]
                constructor
                . intro hx
                  have hx' : Membership.mem Q x := hx.1
                  rw [hQ_eq] at hx'
                  exact And.intro hx.1 (And.intro hx'.1 (hx.2 i.1 rfl))
                . intro hx; refine And.intro hx.1 (fun j hj => by rw [hj]; exact hx.2.2)
              have hf := isFace_finset_inter SQ ({i.1} : Finset (Fin P.q))
              rwa [hs] at hf
            have hss_Gi := Set.ssubset_iff_subset_ne.mpr
              (And.intro (Set.inter_subset_left (s := Q) (t := P.facet i.1)) (fun heq => by
                have hm : Membership.mem (Inter.inter Q (P.facet i.1)) zP := by
                  rw [heq]; exact hzP_spec.2.2
                linarith [hzP_lt i.1, hm.2.2]))
            have hdim_lt := affDim_lt_of_proper_face
              (Exists.intro (zfac i) (And.intro (hzfac_spec i).1 (hzfac_spec i).2.1))
              hss_Gi hface_Gi
            let li : RatLM (affDir Q) Rat :=
              { toFun := fun w => dotProduct (P.sys.B i.1) w.1
                map_add' := fun x1 x2 => dotProduct_add _ x1.1 x2.1
                map_smul' := fun r x1 => by simp [dotProduct_smul] }
            have hker_sub : Submodule.map (affDir Q).subtype (LinearMap.ker li) <=
                affDir (Inter.inter Q (P.facet i.1)) := by
              intro w hw; cases hw with | intro wsub hwsub =>
              rw [<- hwsub.2]
              have hwP : Membership.mem (affDir P.sys.poly) wsub.1 :=
                affDir_mono (fun _ hx => by rw [hQ_eq] at hx; exact hx.1) wsub.2
              have hwc : dotProduct c wsub.1 = 0 := by
                have hwmem : Membership.mem (Submodule.map (affDir P.sys.poly).subtype (LinearMap.ker lQ))
                    wsub.1 := by rw [<- hdirQ]; exact wsub.2
                cases hwmem with | intro ws hws =>
                rw [<- hws.2]; exact hws.1
              have hcone : forall j : Fin P.q, (P.sys.B.mulVec (zfac i)) j = P.sys.d j ->
                  (P.sys.B.mulVec wsub.1) j <= 0 := fun j hj => by
                by_cases hji : j = i.1
                . rw [hji]; exact le_of_eq hwsub.1
                . exact absurd hj (ne_of_lt ((hzfac_spec i).2.2 j hji))
              have hzfacQ := (hzfac_spec i).1
              rw [hQ_eq] at hzfacQ
              cases P.exists_pos_step_mem hzfacQ.1 hwP hcone with
                | intro s0 hs0 =>
              have hstep_Gi : Membership.mem (Inter.inter Q (P.facet i.1))
                  (zfac i + HSMul.hSMul s0 wsub.1) := by
                refine And.intro ?_ (And.intro hs0.2 ?_)
                . refine (Set.ext_iff.mp hQ_eq _).mpr (And.intro hs0.2 ?_)
                  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hzfacQ.2,
                    hwc, mul_zero, add_zero]
                . change dotProduct (P.sys.B i.1) (zfac i + HSMul.hSMul s0 wsub.1) = P.sys.d i.1
                  have hzi : dotProduct (P.sys.B i.1) (zfac i) = P.sys.d i.1 := (hzfac_spec i).2.1.2
                  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hzi]
                  have h0 : dotProduct (P.sys.B i.1) wsub.1 = 0 := hwsub.1
                  rw [h0, mul_zero, add_zero]
              have h1 : HSMul.hSMul s0 wsub.1 = (zfac i + HSMul.hSMul s0 wsub.1) - zfac i := by module
              have hdir : Membership.mem (affDir (Inter.inter Q (P.facet i.1)))
                  (HSMul.hSMul s0 wsub.1) := Submodule.subset_span (Exists.intro
                (zfac i + HSMul.hSMul s0 wsub.1)
                (And.intro hstep_Gi (Exists.intro (zfac i)
                  (And.intro (And.intro (hzfac_spec i).1 (hzfac_spec i).2.1) h1))))
              have h2 : HSMul.hSMul (1 / s0) (HSMul.hSMul s0 wsub.1) = wsub.1 := by
                rw [smul_smul, (by field_simp [ne_of_gt hs0.1] : (1 / s0) * s0 = 1), one_smul]
              change Membership.mem (affDir (Inter.inter Q (P.facet i.1))) wsub.1
              rw [<- h2]; exact Submodule.smul_mem _ _ hdir
            have hfin_ge : affDim Q <= affDim (Inter.inter Q (P.facet i.1)) + 1 := by
              have hrn := LinearMap.finrank_range_add_finrank_ker li
              have hr1 : Module.finrank Rat (LinearMap.range li) <= 1 := by
                have h := Submodule.finrank_le (LinearMap.range li); rwa [Module.finrank_self] at h
              have hk_le : Module.finrank Rat (LinearMap.ker li) <=
                  affDim (Inter.inter Q (P.facet i.1)) := by
                have hm := Submodule.finrank_mono hker_sub
                rwa [Submodule.finrank_map_subtype_eq] at hm
              change Module.finrank Rat (LinearMap.range li) +
                Module.finrank Rat (LinearMap.ker li) = affDim Q at hrn
              omega
            exact And.intro (Exists.intro (zfac i) (And.intro (hzfac_spec i).1 (hzfac_spec i).2.1))
              (And.intro hss_Gi (And.intro hface_Gi (by omega)))
          let PQ := Polytope.ofRational SQ.isRationalPolyhedron
            (Exists.intro zP hzP_spec.2.2)
            (isBounded_subset (fun x hx => by
              have hx' : Membership.mem Q x := hx; rw [hQ_eq] at hx'; exact hx'.1) P.bounded)
          have hPQd : affDim PQ.1.sys.poly = d - 1 := by
            rw [PQ.2]; change affDim Q = d - 1; omega
          have hfacet_eq_Q : forall F G : Set (Fin n -> Rat),
              IsFacet Q F -> IsFacet Q G -> Set.Subset F G -> F = G := fun F G hF hG hFG =>
            facet_subset_eq hF hG hFG
          have hlift : forall idx : Fin PQ.1.q, Exists fun i : Fin P.q =>
              Membership.mem T i /\ PQ.1.facet idx = Inter.inter Q (P.facet i) := by
            intro idx
            have hidx : IsFacet Q (PQ.1.facet idx) := by
              have h1 := PQ.1.facet_isFacet idx
              rw [PQ.2] at h1
              exact h1
            have heq_f := face_eq_inter_faceTightRows SQ hidx.2.2.1 hidx.1
            let Jx := faceTightRows SQ (PQ.1.facet idx)
            have hJx_sub : Jx <= T := fun j hj => by
              by_contra hjT
              cases hidx.1 with | intro x hx =>
              exact ne_of_lt (hQ_noK x (hidx.2.1.1 hx) j hjT) ((mem_faceTightRows_iff.mp hj) x hx)
            have hJx_ne : Jx.Nonempty := by
              by_contra hemp
              have hJe := Finset.not_nonempty_iff_eq_empty.mp hemp
              have hQ_sub : Set.Subset Q (PQ.1.facet idx) := fun x hxQ => by
                rw [heq_f]; exact And.intro hxQ (fun j hj => by
                  dsimp only [Jx] at hJe; rw [hJe] at hj; exact absurd hj (Finset.notMem_empty j))
              exact hidx.2.1.2 hQ_sub
            cases hJx_ne with | intro i hi =>
            refine Exists.intro i (And.intro (hJx_sub hi) (hfacet_eq_Q _ _ hidx
              (hGi_facet (Subtype.mk i (hJx_sub hi)))
              (fun x hx => by
                have hxQ := hidx.2.1.1 hx
                have hxQ' := hxQ; rw [hQ_eq] at hxQ'
                exact And.intro hxQ (And.intro hxQ'.1 ((mem_faceTightRows_iff.mp hi) x hx)))))
          have hGa : IsFacet PQ.1.sys.poly (Inter.inter Q (P.facet a)) := by
            have h := hGi_facet (Subtype.mk a haT)
            change IsFacet SQ.poly (Inter.inter Q (P.facet a)) at h
            rwa [<- PQ.2] at h
          have hGb : IsFacet PQ.1.sys.poly (Inter.inter Q (P.facet b)) := by
            have h := hGi_facet (Subtype.mk b hbT)
            change IsFacet SQ.poly (Inter.inter Q (P.facet b)) at h
            rwa [<- PQ.2] at h
          cases PQ.1.existsUnique_facet_idx hGa with | intro ia hia =>
          cases PQ.1.existsUnique_facet_idx hGb with | intro ib hib =>
          have hPQ_path := ih (d - 1) (by omega) (by omega) PQ.1 hPQd ia ib
          have hlifting : forall k : Fin PQ.1.q, AdjPath PQ.1.FacetRidgeAdj ia k ->
              forall j : Fin P.q, Membership.mem T j ->
                PQ.1.facet k = Inter.inter Q (P.facet j) -> AdjPath P.FacetRidgeAdj a j := by
            intro k hp
            induction hp with
            | refl =>
              intro j hjT hkj
              have hza_j : Membership.mem (P.facet j) (zfac (Subtype.mk a haT)) := by
                have hm : Membership.mem (Inter.inter Q (P.facet a)) (zfac (Subtype.mk a haT)) :=
                  And.intro (hzfac_spec (Subtype.mk a haT)).1 (hzfac_spec (Subtype.mk a haT)).2.1
                rw [hia.1, hkj] at hm
                exact hm.2
              have hja : j = a := by
                by_contra hne
                linarith [(hzfac_spec (Subtype.mk a haT)).2.2 j hne, hza_j.2]
              rw [hja]; exact AdjPath.refl a
            | @tail k1 k2 _ hstep ihk =>
              intro j2 hj2T hk2j2
              cases hlift k1 with | intro j1 hj1 =>
              have h1 := ihk j1 hj1.1 hj1.2
              have hj12_ne : Not (j1 = j2) := fun heq => hstep.1 (PQ.1.facet_inj (by
                rw [hj1.2, hk2j2, heq]))
              let RQ := Inter.inter (PQ.1.facet k1) (PQ.1.facet k2)
              have hRQ_sub : Set.Subset RQ (Inter.inter (P.facet j1) (P.facet j2)) := by
                intro x hx
                change Membership.mem (Inter.inter (PQ.1.facet k1) (PQ.1.facet k2)) x at hx
                rw [hj1.2, hk2j2] at hx; exact And.intro hx.1.2 hx.2.2
              have hRQ_dim : affDim RQ + 2 = d - 1 := by
                have := hstep.2.2; rw [hPQd] at this; exact this
              cases hstep.2.1 with | intro z0 hz0 =>
              have hz0_Q : Membership.mem Q z0 := by
                have hm := hz0.1; rw [hj1.2] at hm; exact hm.1
              have hz0_in : Membership.mem (Inter.inter (P.facet j1) (P.facet j2)) z0 := hRQ_sub hz0
              have hu_in : Membership.mem (Inter.inter (P.facet j1) (P.facet j2)) u :=
                And.intro (And.intro hu.1 (mem_tightRows_iff.mp hj1.1))
                  (And.intro hu.1 (mem_tightRows_iff.mp hj2T))
              let F12 := Inter.inter (P.facet j1) (P.facet j2)
              let l12 : RatLM (affDir F12) Rat :=
                { toFun := fun w => dotProduct c w.1
                  map_add' := fun x1 x2 => dotProduct_add _ x1.1 x2.1
                  map_smul' := fun r x1 => by simp [dotProduct_smul] }
              have hker12 : Submodule.map (Submodule.inclusion (affDir_mono hRQ_sub)) Top.top <=
                  LinearMap.ker l12 := by
                intro w hw
                cases hw with | intro ws hws =>
                rw [<- hws.2]
                change dotProduct c ws.1 = 0
                have hRQ_sub_Q : Set.Subset RQ Q := fun x hx => by
                  change Membership.mem (Inter.inter (PQ.1.facet k1) (PQ.1.facet k2)) x at hx
                  rw [hj1.2] at hx; exact hx.1.1
                have hwsQ : Membership.mem (affDir Q) ws.1 := affDir_mono hRQ_sub_Q ws.2
                have hwmem : Membership.mem (Submodule.map (affDir P.sys.poly).subtype (LinearMap.ker lQ))
                    ws.1 := by rw [<- hdirQ]; exact hwsQ
                cases hwmem with | intro wq hwq => rw [<- hwq.2]; exact hwq.1
              have hrange12_pos : 0 < Module.finrank Rat (LinearMap.range l12) := by
                have hbot : Not (LinearMap.range l12 = Bot.bot) := fun heq => by
                  have hdir : Membership.mem (affDir F12) (z0 - u) := Submodule.subset_span
                    (Exists.intro z0 (And.intro hz0_in (Exists.intro u (And.intro hu_in rfl))))
                  have hmem := LinearMap.mem_range_self l12 (Subtype.mk (z0 - u) hdir)
                  rw [heq, Submodule.mem_bot] at hmem
                  change dotProduct c (z0 - u) = 0 at hmem
                  have hz0' := hz0_Q
                  rw [hQ_eq] at hz0'
                  rw [dotProduct_sub, hz0'.2] at hmem
                  dsimp only [delta] at hmem; linarith [heps_pos]
                exact Nat.pos_of_ne_zero (fun h0 => hbot ((Submodule.finrank_eq_zero).mp h0))
              have hdim12_ge : d <= affDim F12 + 2 := by
                have hrn := LinearMap.finrank_range_add_finrank_ker l12
                have hmono := Submodule.finrank_mono hker12
                have htop : Module.finrank Rat (Submodule.map (Submodule.inclusion (affDir_mono hRQ_sub))
                    Top.top) = affDim RQ := by
                  rw [<- LinearMap.range_eq_map,
                    LinearMap.finrank_range_of_inj (Submodule.inclusion_injective _)]
                  rfl
                have h1 : affDim RQ <= Module.finrank Rat (LinearMap.ker l12) := by
                  rw [<- htop]; exact hmono
                have h2 : Module.finrank Rat (LinearMap.range l12) +
                    Module.finrank Rat (LinearMap.ker l12) = affDim F12 := hrn
                omega
              have hlt12 : affDim F12 + 1 < affDim P.sys.poly := P.facet_inter_dim_lt hj12_ne (Exists.intro u hu_in)
              have hadj12 : P.FacetRidgeAdj j1 j2 := And.intro hj12_ne (And.intro (Exists.intro u hu_in)
                (by change affDim F12 + 2 = affDim P.sys.poly; omega))
              exact AdjPath.tail h1 hadj12
          exact hlifting ib hPQ_path b hbT hib.1.symm
    cases P.exists_vertex_in_face (P.facet_isFacet i0).2.2.1 (P.facet_isFacet i0).1 with | intro u0 hu0 =>
    cases P.exists_vertex_in_face (P.facet_isFacet i1).2.2.1 (P.facet_isFacet i1).1 with | intro u1 hu1 =>
    have h1sk := P.one_skeleton_connected hu0.1 hu1.1
    have hwalk : forall v : Fin n -> Rat, AdjPath (IsAdjacent P.sys.poly) u0 v ->
        forall b : Fin P.q, Membership.mem (P.facet b) v -> AdjPath P.FacetRidgeAdj i0 b := by
      intro v hp
      induction hp with
      | refl => intro b hbv; exact hlocal u0 hu0.1 i0 b hu0.2 hbv
      | @tail v1 v2 _ hadj ihv =>
        intro b hbv2
        have hE_face := hadj.2.2.2
        have hv1E : Membership.mem (convexHull Rat {v1, v2}) v1 := subset_convexHull Rat _ (by simp)
        have hv2E : Membership.mem (convexHull Rat {v1, v2}) v2 := subset_convexHull Rat _ (by simp)
        have hE_le : affDim (convexHull Rat {v1, v2}) <= 1 := affDim_convexHull_pair_le_one v1 v2
        have hE_pos : 1 <= affDim (convexHull Rat {v1, v2}) := by
          have hbot : Not (affDir (convexHull Rat {v1, v2}) = Bot.bot) := fun heq => hadj.1 (by
            have hm : Membership.mem (affDir (convexHull Rat {v1, v2})) (v2 - v1) :=
              Submodule.subset_span (Exists.intro v2 (And.intro hv2E (Exists.intro v1 (And.intro hv1E rfl))))
            rw [heq, Submodule.mem_bot] at hm
            exact (sub_eq_zero.mp hm).symm)
          exact Nat.pos_of_ne_zero (fun h0 => hbot ((Submodule.finrank_eq_zero).mp h0))
        have hE_ss : Not (convexHull Rat {v1, v2} = P.sys.poly) := fun heq => by
          have h1 : affDim (convexHull Rat {v1, v2}) = d := by rw [heq, hPd]
          omega
        cases exists_facet_superset P hE_face (Exists.intro v1 hv1E) hE_ss with | intro k hk =>
        have hk1 := ihv k (hk hv1E)
        have hk2 := hlocal v2 hadj.2.2.1 k b (hk hv2E) hbv2
        exact AdjPath.trans hk1 hk2
    exact hwalk u1 h1sk i1 hu1.2

/-- Separating linear functional: for any proper `Rat`-submodule `W` of `Fin n -> Rat` and vector
`y` outside `W`, there exists `c` orthogonal to `W` with `dotProduct c y = 1`. -/
theorem exists_dot_vanish_sep {n : Nat} (W : Submodule Rat (Fin n -> Rat)) {y : Fin n -> Rat}
    (hy : Not (Membership.mem W y)) :
    Exists fun c : Fin n -> Rat =>
      (forall w, Membership.mem W w -> dotProduct c w = 0) /\ dotProduct c y = 1 := by
  let Wp : Submodule Rat (Fin n -> Rat) :=
    { carrier := {z | forall w, Membership.mem W w -> dotProduct z w = 0}
      add_mem' := fun ha hb w hw => by rw [add_dotProduct, ha w hw, hb w hw, add_zero]
      zero_mem' := fun w _ => zero_dotProduct w
      smul_mem' := fun r z ha w hw => by rw [smul_dotProduct, smul_eq_mul, ha w hw, mul_zero] }
  have hdisj : Disjoint W Wp := by
    rw [Submodule.disjoint_def]; intro w hwW hwWp; by_contra hw0
    linarith [dotProduct_self_pos hw0, hwWp w hwW]
  have : Module.Free Rat W := Module.Free.of_divisionRing Rat W
  have : Module.Finite Rat W := inferInstance
  let bW := Module.finBasis Rat W
  let Phi : RatLM (Fin n -> Rat) (Fin (Module.finrank Rat W) -> Rat) :=
    { toFun := fun z i => dotProduct (bW i).1 z
      map_add' := fun a d => by ext i; exact dotProduct_add _ a d
      map_smul' := fun r a => by ext i; simp [dotProduct_smul] }
  have hker_le : LinearMap.ker Phi <= Wp := fun z hz w hw => by
    have hwval : w = (Finset.univ.sum (fun i => HSMul.hSMul (bW.repr (Subtype.mk w hw) i) (bW i))).1 :=
      congrArg Subtype.val (bW.sum_repr (Subtype.mk w hw)).symm
    rw [hwval, AddSubmonoidClass.coe_finsetSum, dotProduct_sum]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have hzi : (Phi z) i = 0 := congrFun hz i
    change dotProduct (bW i).1 z = 0 at hzi
    change dotProduct z (HSMul.hSMul (bW.repr (Subtype.mk w hw) i) (bW i).1) = 0
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm, hzi, mul_zero]
  have hfin_ge : Module.finrank Rat (Fin n -> Rat) <= Module.finrank Rat W + Module.finrank Rat Wp := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Phi
    have hrange_le : Module.finrank Rat (LinearMap.range Phi) <= Module.finrank Rat W := by
      have h := Submodule.finrank_le (LinearMap.range Phi); rwa [Module.finrank_fin_fun] at h
    have hk_le := Submodule.finrank_mono hker_le; omega
  have hsup_top : Max.max W Wp = Top.top := by
    apply Submodule.eq_top_of_finrank_eq
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq W Wp
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd
    have hle := Submodule.finrank_le (Max.max W Wp); omega
  cases Submodule.mem_sup.mp (show Membership.mem (Max.max W Wp) y by
      rw [hsup_top]; exact Submodule.mem_top) with | intro w0 hw0 =>
  cases hw0.2 with | intro z0 hz0 =>
  have hz0_ne : Not (z0 = 0) := fun h0 => hy (by rw [show y = w0 by rw [<- hz0.2, h0, add_zero]]; exact hw0.1)
  have hzz_pos : 0 < dotProduct z0 z0 := dotProduct_self_pos hz0_ne
  let c : Fin n -> Rat := HSMul.hSMul (1 / dotProduct z0 z0) z0
  refine Exists.intro c (And.intro (fun w hw => ?_) ?_)
  . dsimp only [c]; rw [smul_dotProduct, smul_eq_mul, hz0.1 w hw, mul_zero]
  . dsimp only [c]; rw [<- hz0.2, dotProduct_add, smul_dotProduct, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, hz0.1 w0 hw0.1, mul_zero, zero_add]; field_simp [ne_of_gt hzz_pos]

/-- Affine dimension of the convex hull of a nonempty finite set `S` is at most `S.card - 1`. -/
theorem affDim_convexHull_finset_le {n : Nat} (S : Finset (Fin n -> Rat)) (hSne : S.Nonempty) :
    affDim (convexHull Rat (S : Set (Fin n -> Rat))) + 1 <= S.card := by
  classical
  cases hSne with | intro s0 hs0 =>
  let T := S.erase s0
  let U : Submodule Rat (Fin n -> Rat) :=
    Submodule.span Rat ((T.image (fun t => t - s0) : Finset (Fin n -> Rat)) : Set (Fin n -> Rat))
  have hconv_U : Set.Subset (convexHull Rat (S : Set (Fin n -> Rat)))
      {x | Membership.mem U (x - s0)} := by
    refine convexHull_min (fun x hx => ?_) (fun x1 hx1 x2 hx2 a b ha hb hab => ?_)
    . change Membership.mem U (x - s0)
      by_cases hxs : x = s0
      . rw [hxs, sub_self]; exact U.zero_mem
      . exact Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image.mpr (Exists.intro x (And.intro (Finset.mem_erase.mpr (And.intro hxs hx)) rfl))))
    . change Membership.mem U ((HSMul.hSMul a x1 + HSMul.hSMul b x2) - s0)
      have hdecomp : (HSMul.hSMul a x1 + HSMul.hSMul b x2) - s0 =
          HSMul.hSMul a (x1 - s0) + HSMul.hSMul b (x2 - s0) := by
        calc (HSMul.hSMul a x1 + HSMul.hSMul b x2) - s0 =
              (HSMul.hSMul a x1 + HSMul.hSMul b x2) - HSMul.hSMul (a + b) s0 := by rw [hab, one_smul]
          _ = HSMul.hSMul a (x1 - s0) + HSMul.hSMul b (x2 - s0) := by module
      rw [hdecomp]
      exact U.add_mem (U.smul_mem a hx1) (U.smul_mem b hx2)
  have hdir_le : affDir (convexHull Rat (S : Set (Fin n -> Rat))) <= U := by
    unfold affDir; rw [Submodule.span_le]
    intro z hz; cases hz with | intro x hx => cases hx.2 with | intro y hy =>
    rw [hy.2]
    have hxy : x - y = (x - s0) - (y - s0) := by module
    rw [hxy]; exact U.sub_mem (hconv_U hx.1) (hconv_U hy.1)
  have hfin_le : affDim (convexHull Rat (S : Set (Fin n -> Rat))) <=
      (T.image (fun t => t - s0)).card := by
    have h1 := Submodule.finrank_mono hdir_le
    have h2 : Module.finrank Rat U <= (T.image (fun t => t - s0)).card := by
      change Set.finrank Rat ((T.image (fun t => t - s0) : Finset (Fin n -> Rat)) :
        Set (Fin n -> Rat)) <= (T.image (fun t => t - s0)).card
      exact finrank_span_finset_le_card (R := Rat) (T.image (fun t => t - s0))
    exact le_trans h1 h2
  have hT_card : T.card + 1 = S.card := by
    have := Finset.card_erase_add_one hs0; exact this
  have him_le := Finset.card_image_le (s := T) (f := fun t => t - s0)
  omega

/-- Abstract simple-polytope incidence structure (`Node` = vertices of a simple `d`-polytope or
facets of a simplicial `d`-polytope `Gamma^*(P)`, `Wall` = facets / dual vertices), bundling
dimension `d > 1`, `dim`-regular incidence, unique wall-swap adjacency, and connectivity. -/
structure SimpleIncidence where
  -- Type of incidence-graph nodes (vertices in `P`, facets in dual `Gamma^*(P)`).
  Node : Type
  -- Type of incidence walls (facets in `P`, vertices in dual `Gamma^*(P)`).
  Wall : Type
  -- Finiteness of nodes.
  [finNode : Fintype Node]
  -- Decidable equality on nodes.
  [decNode : DecidableEq Node]
  -- Finiteness of walls.
  [finWall : Fintype Wall]
  -- Decidable equality on walls.
  [decWall : DecidableEq Wall]
  -- Ambient polytope dimension `d >= 2`.
  dim : Nat
  -- Dimension strictly greater than `1`.
  dim_gt_one : 1 < dim
  -- Incidence predicate between a node and a wall.
  inc : Node -> Wall -> Prop
  -- Decidability of incidence.
  [decInc : DecidableRel inc]
  -- Symmetric adjacency relation on nodes (polytope edges / ridge-adjacent facets).
  adj : Node -> Node -> Prop
  -- Decidability of adjacency.
  [decAdj : DecidableRel adj]
  -- Symmetry of adjacency.
  adj_symm : forall {a b}, adj a b -> adj b a
  -- Irreflexivity of adjacency.
  adj_irrefl : forall a, Not (adj a a)
  -- Regularity: every node is incident to exactly `dim` walls.
  degree_eq : forall a, (Finset.univ.filter (fun w => inc a w)).card = dim
  -- Distinct nodes have distinct wall sets.
  inc_inj : forall {a b},
    (Finset.univ.filter (fun w => inc a w)) = (Finset.univ.filter (fun w => inc b w)) -> a = b
  -- Adjacency characterization: two nodes are adjacent iff distinct and sharing `dim - 1` walls.
  adj_iff_inter : forall {a b}, adj a b <-> Not (a = b) /\
    (Inter.inter (Finset.univ.filter (fun w => inc a w))
      (Finset.univ.filter (fun w => inc b w))).card = dim - 1
  -- Unique swap: dropping one incident wall `w` from `a` determines a unique neighbor `b`.
  unique_swap : forall (a : Node) (w : Wall), inc a w ->
    Exists fun b : Node => (adj a b /\ Not (inc b w)) /\
      (forall b' : Node, adj a b' -> Not (inc b' w) -> b' = b)
  -- Global connectivity of the adjacency graph.
  connected : forall a b : Node, AdjPath adj a b

attribute [instance] SimpleIncidence.finNode SimpleIncidence.decNode
  SimpleIncidence.finWall SimpleIncidence.decWall SimpleIncidence.decInc SimpleIncidence.decAdj

/-- Construct a `SimpleIncidence` from any bounded simple `d`-dimensional `Polytope n` (`1 < d`). -/
noncomputable def simplePolytopeIncidence {n : Nat} (P : Polytope n)
    (hd : 1 < affDim P.sys.poly) (hsimp : IsSimple P.sys.poly) : SimpleIncidence :=
  let verts := (finite_vertices P.sys).choose
  let hverts : forall v, Membership.mem verts v <-> IsVertex P.sys.poly v :=
    (finite_vertices P.sys).choose_spec
  letI : DecidableRel (fun a b : {v : Fin n -> Rat // Membership.mem verts v} =>
      IsAdjacent P.sys.poly a.1 b.1) := Classical.decRel _
  have hfilt : forall u : {v : Fin n -> Rat // Membership.mem verts v},
      Finset.univ.filter (fun i : Fin P.q => (P.sys.B.mulVec u.1) i = P.sys.d i) =
        tightRows P.sys u.1 := fun u => by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_tightRows_iff]
  { Node := {v : Fin n -> Rat // Membership.mem verts v}
    Wall := Fin P.q
    dim := affDim P.sys.poly
    dim_gt_one := hd
    inc := fun v i => (P.sys.B.mulVec v.1) i = P.sys.d i
    adj := fun u v => IsAdjacent P.sys.poly u.1 v.1
    adj_symm := fun hadj => And.intro (Ne.symm hadj.1)
      (And.intro hadj.2.2.1 (And.intro hadj.2.1 (by rw [Set.pair_comm]; exact hadj.2.2.2)))
    adj_irrefl := fun a hadj => hadj.1 rfl
    degree_eq := fun a => by
      rw [hfilt a]
      exact (P.isSimple_iff.mp hsimp) a.1 ((hverts a.1).mp a.2)
    inc_inj := fun {a b} heq => by
      rw [hfilt a, hfilt b] at heq
      have ha := (hverts a.1).mp a.2
      have hb := (hverts b.1).mp b.2
      have hba : b.1 = a.1 := isBasicSol_unique_of_eqSet
        ((isVertex_iff_feasible_basicSol P.sys a.1).mp ha).2 hb.1.1
        (fun i hi => by
          have hm : Membership.mem (tightRows P.sys b.1) i := by
            rw [<- heq]; exact mem_tightRows_iff.mpr hi
          exact mem_tightRows_iff.mp hm)
      exact Subtype.ext hba.symm
    adj_iff_inter := fun {a b} => by
      have ha := (hverts a.1).mp a.2
      have hb := (hverts b.1).mp b.2
      have hiff := P.simple_adj_iff_inter_tightRows hsimp ha hb
      rw [hfilt a, hfilt b]
      constructor
      . intro hadj
        have h := hiff.mp hadj
        exact And.intro (fun heq => h.1 (congrArg Subtype.val heq)) h.2
      . intro h
        exact hiff.mpr (And.intro (fun heq => h.1 (Subtype.ext heq)) h.2)
    unique_swap := fun a i hi => by
      have ha := (hverts a.1).mp a.2
      have hdeg := (P.isSimple_iff.mp hsimp) a.1 ha
      cases P.simple_vertex_unique_swap ha hdeg (mem_tightRows_iff.mpr hi) with | intro w hw =>
      let b : {v : Fin n -> Rat // Membership.mem verts v} :=
        Subtype.mk w ((hverts w).mpr hw.1.1.2.2.1)
      refine Exists.intro b (And.intro (And.intro hw.1.1 (fun hbw => hw.1.2 (And.intro hw.1.1.2.2.1.1 hbw))) ?_)
      intro b' hb' hnot
      apply Subtype.ext
      exact hw.2 b'.1 hb' (fun hmem => hnot hmem.2)
    connected := fun a b => by
      have ha := (hverts a.1).mp a.2
      have hb := (hverts b.1).mp b.2
      have aux : forall y : Fin n -> Rat, AdjPath (IsAdjacent P.sys.poly) a.1 y ->
          forall hy : IsVertex P.sys.poly y,
            AdjPath (fun u v => IsAdjacent P.sys.poly u.1 v.1) a (Subtype.mk y ((hverts y).mpr hy)) := by
        intro y hp
        induction hp with
        | refl => intro hy; exact AdjPath.refl a
        | @tail y1 y2 _ hadj ih =>
          intro hy2
          have hp1 := ih hadj.2.1
          exact AdjPath.tail hp1 hadj
      exact aux b.1 (P.one_skeleton_connected ha hb) hb }

/-- On a simplicial `d`-polytope `P` (`1 < d`), erasing one vertex `v` from a facet `P.facet i`
leaves a `(d - 2)`-face (ridge) `R = convexHull Rat (vs.erase v)`. -/
theorem simplicial_erase_vertex_is_ridge {n : Nat} (P : Polytope n)
    (hd : 1 < affDim P.sys.poly) (i : Fin P.q)
    {vs : Finset (Fin n -> Rat)} (hvs_card : vs.card = affDim P.sys.poly)
    (hvs_spec : forall w, Membership.mem vs w <-> (IsVertex P.sys.poly w /\ Membership.mem (P.facet i) w))
    {v : Fin n -> Rat} (hv_in : Membership.mem vs v) :
    let R := convexHull Rat ((vs.erase v : Finset (Fin n -> Rat)) : Set (Fin n -> Rat))
    IsFace P.sys.poly R /\ R.Nonempty /\ affDim R + 2 = affDim P.sys.poly := by
  classical
  let S := vs.erase v
  let R := convexHull Rat (S : Set (Fin n -> Rat))
  have hS_card : S.card = affDim P.sys.poly - 1 := by
    have h1 := Finset.card_erase_add_one hv_in
    change S.card + 1 = vs.card at h1
    omega
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  cases hS_ne with | intro s0 hs0 =>
  have hs0_R : Membership.mem R s0 := subset_convexHull Rat _ (Finset.mem_coe.mpr hs0)
  have hR_le : affDim R + 1 <= S.card := affDim_convexHull_finset_le S (Exists.intro s0 hs0)
  have hFi_eq : P.facet i = convexHull Rat (vs : Set (Fin n -> Rat)) := by
    have h := face_eq_convexHull_vertices P.sys P.bounded (P.facet_isFacet i).2.2.1 (P.facet_isFacet i).1
    have hs : {w | IsVertex P.sys.poly w /\ Membership.mem (P.facet i) w} = (vs : Set (Fin n -> Rat)) := by
      ext w; simp only [Set.mem_ofPred_eq, Finset.mem_coe, hvs_spec]
    rwa [hs] at h
  have hvs_eq : insert v S = vs := Finset.insert_erase hv_in
  have hnot_W : Not (Membership.mem (affDir R) (v - s0)) := by
    intro hv_in_W
    have hconv_W : Set.Subset (P.facet i) {x | Membership.mem (affDir R) (x - s0)} := by
      rw [hFi_eq]
      refine convexHull_min (fun x hx => ?_) (fun x1 hx1 x2 hx2 a b _ _ hab => ?_)
      . rw [Finset.mem_coe, <- hvs_eq, Finset.mem_insert] at hx
        rcases hx with rfl | hxS
        . exact hv_in_W
        . exact Submodule.subset_span (Exists.intro x (And.intro
            (subset_convexHull Rat _ (Finset.mem_coe.mpr hxS)) (Exists.intro s0 (And.intro hs0_R rfl))))
      . change Membership.mem (affDir R) ((HSMul.hSMul a x1 + HSMul.hSMul b x2) - s0)
        have hdecomp : (HSMul.hSMul a x1 + HSMul.hSMul b x2) - s0 =
            HSMul.hSMul a (x1 - s0) + HSMul.hSMul b (x2 - s0) := by
          calc (HSMul.hSMul a x1 + HSMul.hSMul b x2) - s0 =
                (HSMul.hSMul a x1 + HSMul.hSMul b x2) - HSMul.hSMul (a + b) s0 := by rw [hab, one_smul]
            _ = HSMul.hSMul a (x1 - s0) + HSMul.hSMul b (x2 - s0) := by module
        rw [hdecomp]
        exact (affDir R).add_mem ((affDir R).smul_mem a hx1) ((affDir R).smul_mem b hx2)
    have hdir_le : affDir (P.facet i) <= affDir R := by
      unfold affDir; rw [Submodule.span_le]
      intro z hz; cases hz with | intro x hx => cases hx.2 with | intro y hy =>
      rw [hy.2]
      have hxy : x - y = (x - s0) - (y - s0) := by module
      rw [hxy]; exact (affDir R).sub_mem (hconv_W hx.1) (hconv_W hy.1)
    have hfin := Submodule.finrank_mono hdir_le
    have hdi := (P.facet_isFacet i).2.2.2
    change affDim (P.facet i) <= affDim R at hfin
    omega
  cases exists_dot_vanish_sep (affDir R) hnot_W with | intro c hc =>
  let c' : Fin n -> Rat := -c
  let delta : Rat := dotProduct c' s0
  have hc'_R : forall x, Membership.mem R x -> dotProduct c' x = delta := by
    intro x hxR
    have hdir : Membership.mem (affDir R) (x - s0) :=
      Submodule.subset_span (Exists.intro x (And.intro hxR (Exists.intro s0 (And.intro hs0_R rfl))))
    have h0 := hc.1 (x - s0) hdir
    dsimp only [c', delta]
    rw [dotProduct_sub] at h0; rw [neg_dotProduct, neg_dotProduct]; linarith
  have hc'_v : dotProduct c' v = delta - 1 := by
    dsimp only [c', delta]; have h1 := hc.2; rw [dotProduct_sub] at h1
    rw [neg_dotProduct, neg_dotProduct]; linarith
  have hFi_le : forall x, Membership.mem (P.facet i) x -> dotProduct c' x <= delta := by
    have hsub_le : Set.Subset (P.facet i) {z | dotProduct c' z <= delta} := by
      rw [hFi_eq]
      refine convexHull_min (fun z hz => ?_) (fun x1 hx1 x2 hx2 a b ha hb hab => ?_)
      . rw [Finset.mem_coe, <- hvs_eq, Finset.mem_insert] at hz
        rcases hz with rfl | hzS
        . change dotProduct c' _ <= delta; linarith [hc'_v]
        . exact le_of_eq (hc'_R z (subset_convexHull Rat _ (Finset.mem_coe.mpr hzS)))
      . change dotProduct c' (HSMul.hSMul a x1 + HSMul.hSMul b x2) <= delta
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have hd1 : delta = (a + b) * delta := by rw [hab, one_mul]
        have ha1 := mul_le_mul_of_nonneg_left hx1 ha
        have hb1 := mul_le_mul_of_nonneg_left hx2 hb
        linarith
    exact fun x hxFi => hsub_le hxFi
  let A : Set (Fin n -> Rat) := {x | Exists fun alpha : Rat => Exists fun beta : Rat =>
    0 <= alpha /\ 0 <= beta /\ alpha + beta = 1 /\
    Exists fun s : Fin n -> Rat => Membership.mem R s /\ x = HSMul.hSMul alpha s + HSMul.hSMul beta v}
  have hA_conv : Convex Rat A := by
    intro x1 hx1 x2 hx2 r1 r2 hr1 hr2 hr12
    cases hx1 with | intro a1 ha1 => cases ha1 with | intro b1 hb1 =>
    cases hb1.2.2.2 with | intro s1 hs1 =>
    cases hx2 with | intro a2 ha2 => cases ha2 with | intro b2 hb2 =>
    cases hb2.2.2.2 with | intro s2 hs2 =>
    let a' := r1 * a1 + r2 * a2
    let b' := r1 * b1 + r2 * b2
    have ha'_nn : 0 <= a' := add_nonneg (mul_nonneg hr1 hb1.1) (mul_nonneg hr2 hb2.1)
    have hb'_nn : 0 <= b' := add_nonneg (mul_nonneg hr1 hb1.2.1) (mul_nonneg hr2 hb2.2.1)
    have hab' : a' + b' = 1 := by
      calc a' + b' = r1 * (a1 + b1) + r2 * (a2 + b2) := by dsimp only [a', b']; ring
        _ = 1 := by rw [hb1.2.2.1, hb2.2.2.1]; linarith
    refine Exists.intro a' (Exists.intro b' (And.intro ha'_nn (And.intro hb'_nn (And.intro hab' ?_))))
    by_cases ha0 : a' = 0
    . have hra1 : r1 * a1 = 0 := by linarith [mul_nonneg hr1 hb1.1, mul_nonneg hr2 hb2.1]
      have hra2 : r2 * a2 = 0 := by linarith [mul_nonneg hr1 hb1.1, mul_nonneg hr2 hb2.1]
      refine Exists.intro s0 (And.intro hs0_R ?_)
      rw [ha0, zero_smul, zero_add, hs1.2, hs2.2]
      dsimp only [b']
      simp only [smul_add, smul_smul, hra1, hra2, zero_smul, zero_add, add_smul]
    . have ha'_pos : 0 < a' := lt_of_le_of_ne ha'_nn (Ne.symm ha0)
      let s' := HSMul.hSMul ((r1 * a1) / a') s1 + HSMul.hSMul ((r2 * a2) / a') s2
      have hs'_R : Membership.mem R s' := (convex_convexHull Rat _) hs1.1 hs2.1
        (div_nonneg (mul_nonneg hr1 hb1.1) (le_of_lt ha'_pos))
        (div_nonneg (mul_nonneg hr2 hb2.1) (le_of_lt ha'_pos))
        (by rw [<- add_div]; exact div_self ha0)
      refine Exists.intro s' (And.intro hs'_R ?_)
      have hm1 : a' * ((r1 * a1) / a') = r1 * a1 := by field_simp [ha0]
      have hm2 : a' * ((r2 * a2) / a') = r2 * a2 := by field_simp [ha0]
      rw [hs1.2, hs2.2]
      dsimp only [s', b']
      simp only [smul_add, smul_smul, hm1, hm2, add_smul]
      module
  have hFi_sub_A : Set.Subset (P.facet i) A := by
    rw [hFi_eq]
    refine convexHull_min (fun x hx => ?_) hA_conv
    rw [Finset.mem_coe, <- hvs_eq, Finset.mem_insert] at hx
    rcases hx with rfl | hxS
    . exact Exists.intro 0 (Exists.intro 1 (And.intro le_rfl (And.intro zero_le_one
        (And.intro (by ring) (Exists.intro s0 (And.intro hs0_R (by module)))))))
    . exact Exists.intro 1 (Exists.intro 0 (And.intro zero_le_one (And.intro le_rfl
        (And.intro (by ring) (Exists.intro x (And.intro (subset_convexHull Rat _ (Finset.mem_coe.mpr hxS))
          (by module)))))))
  have hR_eq_exp : R = {x | Membership.mem (P.facet i) x /\ dotProduct c' x = delta} := by
    apply Set.Subset.antisymm
    . intro x hxR
      have hxFi : Membership.mem (P.facet i) x := by
        rw [hFi_eq]
        exact convexHull_mono (Finset.coe_subset.mpr
          (by rw [<- hvs_eq]; exact Finset.subset_insert v S)) hxR
      exact And.intro hxFi (hc'_R x hxR)
    . intro x hx
      cases hFi_sub_A hx.1 with | intro alpha h_ => cases h_ with | intro beta hb =>
      cases hb.2.2.2 with | intro s hs =>
      have hdot := hx.2
      rw [hs.2, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hc'_R s hs.1, hc'_v] at hdot
      have hbeta0 : beta = 0 := by
        have hd1 : (alpha + beta) * delta = delta := by rw [hb.2.2.1, one_mul]
        calc beta = (alpha + beta) * delta - (alpha * delta + beta * (delta - 1)) := by ring
          _ = delta - delta := by rw [hd1, hdot]
          _ = 0 := sub_self delta
      have halpha1 : alpha = 1 := by linarith [hb.2.2.1]
      rw [hs.2, halpha1, hbeta0, one_smul, zero_smul, add_zero]; exact hs.1
  have hR_face_Fi : IsFace (P.facet i) R :=
    And.intro (fun _ hx => by have hx' := hx; rw [hR_eq_exp] at hx'; exact hx'.1)
      (Or.inr (Exists.intro c' (Exists.intro delta (And.intro hFi_le hR_eq_exp))))
  have hR_face : IsFace P.sys.poly R := isFace_trans P.sys (P.facet_isFacet i).2.2.1 hR_face_Fi
  have hfin_ge : affDim (P.facet i) <= affDim R + 1 := by
    let Msup := Max.max (affDir R) (Submodule.span Rat ({v - s0} : Set (Fin n -> Rat)))
    have hdir_le : affDir (P.facet i) <= Msup := by
      unfold affDir; rw [Submodule.span_le]
      intro z hz; cases hz with | intro x1 hx1 => cases hx1.2 with | intro x2 hx2 =>
      cases hFi_sub_A hx1.1 with | intro a1 ha1 => cases ha1 with | intro b1 hb1 =>
      cases hb1.2.2.2 with | intro s1 hs1 =>
      cases hFi_sub_A hx2.1 with | intro a2 ha2 => cases ha2 with | intro b2 hb2 =>
      cases hb2.2.2.2 with | intro s2 hs2 =>
      have hdecomp : x1 - x2 = (HSMul.hSMul a1 (s1 - s0) - HSMul.hSMul a2 (s2 - s0)) +
          HSMul.hSMul (b1 - b2) (v - s0) := by
        have hs0_eq : HSMul.hSMul (a1 + b1) s0 - HSMul.hSMul (a2 + b2) s0 = 0 := by
          rw [hb1.2.2.1, hb2.2.2.1, sub_self]
        rw [hs1.2, hs2.2]
        calc (HSMul.hSMul a1 s1 + HSMul.hSMul b1 v) - (HSMul.hSMul a2 s2 + HSMul.hSMul b2 v) =
              (HSMul.hSMul a1 s1 + HSMul.hSMul b1 v) - (HSMul.hSMul a2 s2 + HSMul.hSMul b2 v) -
                (HSMul.hSMul (a1 + b1) s0 - HSMul.hSMul (a2 + b2) s0) := by rw [hs0_eq, sub_zero]
          _ = (HSMul.hSMul a1 (s1 - s0) - HSMul.hSMul a2 (s2 - s0)) + HSMul.hSMul (b1 - b2) (v - s0) := by module
      rw [hx2.2, hdecomp]
      have hw1 : Membership.mem (affDir R) (s1 - s0) := Submodule.subset_span
        (Exists.intro s1 (And.intro hs1.1 (Exists.intro s0 (And.intro hs0_R rfl))))
      have hw2 : Membership.mem (affDir R) (s2 - s0) := Submodule.subset_span
        (Exists.intro s2 (And.intro hs2.1 (Exists.intro s0 (And.intro hs0_R rfl))))
      exact Msup.add_mem
        (Submodule.mem_sup_left ((affDir R).sub_mem ((affDir R).smul_mem a1 hw1) ((affDir R).smul_mem a2 hw2)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton (v - s0)))))
    have hfin1 := Submodule.finrank_mono hdir_le
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (affDir R)
      (Submodule.span Rat ({v - s0} : Set (Fin n -> Rat)))
    have hsp1 : Module.finrank Rat (Submodule.span Rat ({v - s0} : Set (Fin n -> Rat))) <= 1 := by
      rw [<- Finset.coe_singleton (v - s0)]
      have hcard := finrank_span_finset_le_card (R := Rat) ({v - s0} : Finset (Fin n -> Rat))
      rwa [Finset.card_singleton] at hcard
    change affDim (P.facet i) <= Module.finrank Rat Msup at hfin1
    change Module.finrank Rat Msup + _ =
      affDim R + Module.finrank Rat (Submodule.span Rat ({v - s0} : Set (Fin n -> Rat))) at hsup
    omega
  have hdi := (P.facet_isFacet i).2.2.2
  exact And.intro hR_face (And.intro (Exists.intro s0 hs0_R)
    (by change affDim R + 2 = affDim P.sys.poly; omega))

/-- `[Burton12-P2-1]` Direct dual simplicial ridge-diamond incidence `Gamma^*(P)`:
for any bounded simplicial `d`-polytope `P` (`1 < d`), facets form `Node`, vertices form `Wall`,
and facet-ridge adjacency satisfies all `SimpleIncidence` axioms. -/
noncomputable def simplicialPolytopeIncidence {n : Nat} (P : Polytope n)
    (hd : 1 < affDim P.sys.poly) (hsimpl : IsSimplicial P.sys.poly) : SimpleIncidence :=
  let verts := (finite_vertices P.sys).choose
  let hverts : forall v, Membership.mem verts v <-> IsVertex P.sys.poly v :=
    (finite_vertices P.sys).choose_spec
  let Node := Fin P.q
  let Wall := {v : Fin n -> Rat // Membership.mem verts v}
  let inc : Node -> Wall -> Prop := fun i w => Membership.mem (P.facet i) w.1
  letI decInc : DecidableRel inc := fun _ _ => Classical.propDecidable _
  letI : DecidableRel P.FacetRidgeAdj := Classical.decRel _
  let vertsOf (i : Fin P.q) : Finset Wall := Finset.univ.filter (fun w => inc i w)
  have hmem_vo : forall {i : Fin P.q} {w : Wall}, Membership.mem (vertsOf i) w <-> inc i w :=
    fun {i w} => by simp only [vertsOf, Finset.mem_filter, Finset.mem_univ, true_and]
  have hverts_eq : forall i : Fin P.q, Exists fun vs : Finset (Fin n -> Rat) =>
      vs.card = affDim P.sys.poly /\
      (forall w, Membership.mem vs w <-> (IsVertex P.sys.poly w /\ Membership.mem (P.facet i) w)) /\
      (vertsOf i).image Subtype.val = vs := fun i => by
    cases hsimpl (P.facet i) (P.facet_isFacet i) with | intro vs hvs =>
    refine Exists.intro vs (And.intro hvs.1 (And.intro hvs.2 ?_))
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, vertsOf, inc]
    constructor
    . intro hx; cases hx with | intro w hw =>
      rw [<- hw.2]; exact (hvs.2 w.1).mpr (And.intro ((hverts w.1).mp w.2) hw.1)
    . intro hx
      have hv := (hvs.2 x).mp hx
      exact Exists.intro (Subtype.mk x ((hverts x).mpr hv.1)) (And.intro hv.2 rfl)
  have hcard_vo : forall i : Fin P.q, (vertsOf i).card = affDim P.sys.poly := fun i => by
    cases hverts_eq i with | intro vs hvs =>
    rw [<- Finset.card_image_of_injective _ Subtype.val_injective, hvs.2.2, hvs.1]
  have heq_of_verts : forall {a b : Fin P.q}, vertsOf a = vertsOf b -> a = b := fun {a b} heq => by
    have hsame : forall x : Fin n -> Rat, IsVertex P.sys.poly x ->
        (Membership.mem (P.facet a) x <-> Membership.mem (P.facet b) x) := fun x hx =>
      let w : Wall := Subtype.mk x ((hverts x).mpr hx)
      Iff.intro
        (fun hxa => by
          have hm : Membership.mem (vertsOf a) w := hmem_vo.mpr hxa
          rw [heq] at hm; exact hmem_vo.mp hm)
        (fun hxb => by
          have hm : Membership.mem (vertsOf b) w := hmem_vo.mpr hxb
          rw [<- heq] at hm; exact hmem_vo.mp hm)
    exact P.facet_inj (faces_eq_of_same_vertices P.sys P.bounded
      (P.facet_isFacet a).2.2.1 (P.facet_isFacet b).2.2.1 hsame)
  have hfacet_conv : forall j : Fin P.q, Convex Rat (P.facet j) := fun j x1 hx1 x2 hx2 r1 r2 hr1 hr2 hr12 => by
    refine And.intro (P.sys.poly_convex hx1.1 hx2.1 hr1 hr2 hr12) ?_
    change dotProduct (P.sys.B j) (HSMul.hSMul r1 x1 + HSMul.hSMul r2 x2) = P.sys.d j
    have hx1' : dotProduct (P.sys.B j) x1 = P.sys.d j := hx1.2
    have hx2' : dotProduct (P.sys.B j) x2 = P.sys.d j := hx2.2
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hx1', hx2']
    have hd : (r1 + r2) * P.sys.d j = P.sys.d j := by rw [hr12, one_mul]
    linarith
  have hswap_aux : forall (a : Fin P.q) (w0 : Wall), Membership.mem (vertsOf a) w0 ->
      Exists fun b : Fin P.q =>
        (P.FacetRidgeAdj a b /\ Not (inc b w0)) /\
        (forall k : Fin P.q, Not (k = a) ->
          (forall w : Wall, Membership.mem ((vertsOf a).erase w0) w -> inc k w) -> k = b) := by
    intro a w0 hw0_a
    cases hverts_eq a with | intro vsA hvsA =>
    have hw0_vs : Membership.mem vsA w0.1 := by
      rw [<- hvsA.2.2]; exact Finset.mem_image.mpr (Exists.intro w0 (And.intro hw0_a rfl))
    have hR := simplicial_erase_vertex_is_ridge P hd a hvsA.1 hvsA.2.1 hw0_vs
    let R := convexHull Rat ((vsA.erase w0.1 : Finset (Fin n -> Rat)) : Set (Fin n -> Rat))
    have hR_a : Set.Subset R (P.facet a) := convexHull_min (fun x hx =>
      ((hvsA.2.1 x).mp (Finset.erase_subset _ _ (Finset.mem_coe.mp hx))).2) (hfacet_conv a)
    cases P.ridge_diamond hR.1 hR.2.1 hR.2.2 with | intro i1 hi1 => cases hi1 with | intro i2 hi2 =>
    have ha_eq : a = i1 \/ a = i2 := hi2.2.2 a hR_a
    let b := if a = i1 then i2 else i1
    have hab_ne : Not (a = b) := by
      dsimp only [b]; rcases ha_eq with h1 | h2; simp [h1, hi2.1]; simp [h2, Ne.symm hi2.1]
    have hR_ab : R = Inter.inter (P.facet a) (P.facet b) := by
      dsimp only [R, b]; rcases ha_eq with h1 | h2
      . rw [h1]; simp only [ite_true]; exact hi2.2.1
      . rw [h2]; simp only [Ne.symm hi2.1, ite_false]; rw [Set.inter_comm]; exact hi2.2.1
    have hadj_ab : P.FacetRidgeAdj a b :=
      And.intro hab_ne (And.intro (by rw [<- hR_ab]; exact hR.2.1) (by rw [<- hR_ab]; exact hR.2.2))
    have hnot_w0 : Not (inc b w0) := by
      intro hbw0
      have hRb : Set.Subset R (P.facet b) := by rw [hR_ab]; exact Set.inter_subset_right
      have hsub_ab : Set.Subset (P.facet a) (P.facet b) := by
        have hFi_eq : P.facet a = convexHull Rat (vsA : Set (Fin n -> Rat)) := by
          have h := face_eq_convexHull_vertices P.sys P.bounded
            (P.facet_isFacet a).2.2.1 (P.facet_isFacet a).1
          have hs : {w | IsVertex P.sys.poly w /\ Membership.mem (P.facet a) w} =
              (vsA : Set (Fin n -> Rat)) := by
            ext w; simp only [Set.mem_ofPred_eq, Finset.mem_coe, hvsA.2.1]
          rwa [hs] at h
        rw [hFi_eq]
        refine convexHull_min (fun x hx => ?_) (hfacet_conv b)
        by_cases hxw : x = w0.1
        . rw [hxw]; exact hbw0
        . exact hRb (subset_convexHull Rat _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr
            (And.intro hxw (Finset.mem_coe.mp hx)))))
      exact hab_ne (P.facet_inj (facet_subset_eq (P.facet_isFacet a) (P.facet_isFacet b) hsub_ab))
    refine Exists.intro b (And.intro (And.intro hadj_ab hnot_w0) (fun k hka hsub_k => ?_))
    have hRk : Set.Subset R (P.facet k) := by
      refine convexHull_min (fun x hx => ?_) (hfacet_conv k)
      have hxs : Membership.mem (vsA.erase w0.1) x := Finset.mem_coe.mp hx
      have hxv := ((hvsA.2.1 x).mp (Finset.erase_subset _ _ hxs)).1
      let w : Wall := Subtype.mk x ((hverts x).mpr hxv)
      have hwa : Membership.mem ((vertsOf a).erase w0) w := Finset.mem_erase.mpr
        (And.intro (fun hww0 => (Finset.mem_erase.mp hxs).1 (congrArg Subtype.val hww0))
          (Finset.mem_filter.mpr (And.intro (Finset.mem_univ w)
            ((hvsA.2.1 x).mp (Finset.erase_subset _ _ hxs)).2)))
      exact hsub_k w hwa
    rcases hi2.2.2 k hRk with rfl | rfl
    . dsimp only [b]; rcases ha_eq with h1 | h2
      . exact absurd h1.symm hka
      . simp [h2, Ne.symm hi2.1]
    . dsimp only [b]; rcases ha_eq with h1 | h2
      . simp [h1]
      . exact absurd h2.symm hka
  have hadj_fwd : forall {a b : Fin P.q}, P.FacetRidgeAdj a b ->
      Not (a = b) /\ (Inter.inter (vertsOf a) (vertsOf b)).card = affDim P.sys.poly - 1 :=
    fun {a b} hadj => by
      refine And.intro hadj.1 ?_
      let S := Inter.inter (vertsOf a) (vertsOf b)
      let F := Inter.inter (P.facet a) (P.facet b)
      have hF_face : IsFace P.sys.poly F := by
        have hs : {x | Membership.mem P.sys.poly x /\ forall j, Membership.mem ({a, b} : Finset (Fin P.q)) j ->
            (P.sys.B.mulVec x) j = P.sys.d j} = F := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Polytope.facet, Finset.mem_insert,
            Finset.mem_singleton, F]
          exact Iff.intro (fun hx => And.intro (And.intro hx.1 (hx.2 a (Or.inl rfl)))
              (And.intro hx.1 (hx.2 b (Or.inr rfl))))
            (fun hx => And.intro hx.1.1 (fun j hj => by rcases hj with rfl | rfl; exact hx.1.2; exact hx.2.2))
        have hf := isFace_finset_inter P.sys ({a, b} : Finset (Fin P.q)); rwa [hs] at hf
      have hF_conv : F = convexHull Rat ((S.image Subtype.val : Finset (Fin n -> Rat)) : Set (Fin n -> Rat)) := by
        have h := face_eq_convexHull_vertices P.sys P.bounded hF_face hadj.2.1
        have hs : {v | IsVertex P.sys.poly v /\ Membership.mem F v} =
            ((S.image Subtype.val : Finset (Fin n -> Rat)) : Set (Fin n -> Rat)) := by
          ext x; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_inter,
            Finset.mem_filter, Finset.mem_univ, true_and, S, vertsOf, inc, F, Set.mem_inter_iff]
          exact Iff.intro (fun hx => Exists.intro (Subtype.mk x ((hverts x).mpr hx.1))
              (And.intro (And.intro hx.2.1 hx.2.2) rfl))
            (fun hx => by cases hx with | intro w hw => rw [<- hw.2]; exact And.intro ((hverts w.1).mp w.2) hw.1)
        rwa [hs] at h
      have hS_ne : S.Nonempty := by
        cases P.exists_vertex_in_face hF_face hadj.2.1 with | intro v hv =>
        exact Exists.intro (Subtype.mk v ((hverts v).mpr hv.1)) (Finset.mem_inter.mpr
          (And.intro (hmem_vo.mpr hv.2.1) (hmem_vo.mpr hv.2.2)))
      have hdim_le := affDim_convexHull_finset_le (S.image Subtype.val) (Finset.Nonempty.image hS_ne _)
      rw [<- hF_conv, Finset.card_image_of_injective _ Subtype.val_injective] at hdim_le
      have hS_lt : S.card < (vertsOf a).card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          (And.intro Finset.inter_subset_left (fun heq => hadj.1 ?_)))
        have hsub_ab : vertsOf a <= vertsOf b := by rw [<- heq]; exact Finset.inter_subset_right
        have hca := hcard_vo a; have hcb := hcard_vo b
        exact heq_of_verts (Finset.eq_of_subset_of_card_le hsub_ab (by omega))
      have hca := hcard_vo a; have hF_dim : affDim F + 2 = affDim P.sys.poly := hadj.2.2
      change affDim F + 1 <= S.card at hdim_le; change S.card = affDim P.sys.poly - 1; omega
  { Node := Node
    Wall := Wall
    dim := affDim P.sys.poly
    dim_gt_one := hd
    inc := inc
    decInc := decInc
    adj := P.FacetRidgeAdj
    adj_symm := fun hadj => And.intro (Ne.symm hadj.1) (by simpa only [Set.inter_comm] using hadj.2)
    adj_irrefl := fun a hadj => hadj.1 rfl
    degree_eq := hcard_vo
    inc_inj := heq_of_verts
    adj_iff_inter := fun {a b} => by
      constructor
      . exact hadj_fwd
      . intro h
        have hne := h.1
        have hcard : (Inter.inter (vertsOf a) (vertsOf b)).card = affDim P.sys.poly - 1 := h.2
        have hcardA := hcard_vo a
        have hdiff1 : (vertsOf a \ Inter.inter (vertsOf a) (vertsOf b)).card = 1 := by
          have h1 := Finset.card_sdiff_add_card_inter (vertsOf a) (vertsOf b)
          have heq_sd : vertsOf a \ Inter.inter (vertsOf a) (vertsOf b) = vertsOf a \ vertsOf b := by
            ext w; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
          rw [heq_sd]
          change (vertsOf a \ vertsOf b).card + (Inter.inter (vertsOf a) (vertsOf b)).card = (vertsOf a).card at h1
          omega
        cases Finset.card_eq_one.mp hdiff1 with | intro w0 hw0 =>
        have hw0_a : Membership.mem (vertsOf a) w0 := by
          have hm : Membership.mem ({w0} : Finset Wall) w0 := Finset.mem_singleton_self w0
          rw [<- hw0] at hm; exact (Finset.mem_sdiff.mp hm).1
        cases hswap_aux a w0 hw0_a with | intro c hc =>
        have hbc : b = c := hc.2 b (Ne.symm hne) (fun w hw => by
          have hwa := Finset.erase_subset w0 _ hw; have hne_w := (Finset.mem_erase.mp hw).1
          by_contra hnot
          have hm : Membership.mem (vertsOf a \ Inter.inter (vertsOf a) (vertsOf b)) w :=
            Finset.mem_sdiff.mpr (And.intro hwa (fun hm => hnot (hmem_vo.mp (Finset.mem_inter.mp hm).2)))
          rw [hw0, Finset.mem_singleton] at hm; exact hne_w hm)
        rw [hbc]; exact hc.1.1
    unique_swap := fun a w0 hw0 => by
      have hw0_a : Membership.mem (vertsOf a) w0 := hmem_vo.mpr hw0
      cases hswap_aux a w0 hw0_a with | intro b hb =>
      refine Exists.intro b (And.intro hb.1 (fun b' hb' hnot => ?_))
      have hf := hadj_fwd hb'
      have hinter_sub : Inter.inter (vertsOf a) (vertsOf b') <= (vertsOf a).erase w0 := by
        intro w hw; refine Finset.mem_erase.mpr (And.intro ?_ (Finset.mem_inter.mp hw).1)
        intro hww0; rw [hww0] at hw; exact hnot (hmem_vo.mp (Finset.mem_inter.mp hw).2)
      have herase_card : ((vertsOf a).erase w0).card = affDim P.sys.poly - 1 := by
        rw [Finset.card_erase_of_mem hw0_a, hcard_vo a]
      have hf_card : (Inter.inter (vertsOf a) (vertsOf b')).card = affDim P.sys.poly - 1 := hf.2
      have heq_er : Inter.inter (vertsOf a) (vertsOf b') = (vertsOf a).erase w0 :=
        Finset.eq_of_subset_of_card_le hinter_sub (by omega)
      exact hb.2 b' (Ne.symm hf.1) (fun w hw => by
        rw [<- heq_er] at hw; exact hmem_vo.mp (Finset.mem_inter.mp hw).2)
    connected := Polytope.facet_ridge_connected (affDim P.sys.poly) (by omega) P rfl }

end SimplePolytopesAndConnectivity

end PNP.Burton12
