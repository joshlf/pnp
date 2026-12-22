/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.RationalPolyhedronBitSizeCore
import PNP.FMP18TwoLevelConfigAndSimplicialCore

/-!
# Chvatal-Gomory Closure, Face Invariance, Dual-BFS Polyhedrality, and Cube-Face Termination

This module builds the self-contained, pure-rational (`Rat`/`Int`/`Nat`, zero `Real`, zero
black-box axioms) polyhedral and Chvatal-Gomory closure foundation for Yohann Benchetrit, Samuel
Fiorini, Tony Huynh, and Stefan Weltge, *"Characterizing Polytopes in the 0/1-Cube with Bounded
Chvatal-Gomory Rank"* (*Mathematics of Operations Research* 43(3):718-725, 2018,
`doi:10.1287/moor.2017.0880`; `arXiv:1611.06593v3`), anchored on
`PNP.RationalPolyhedronBitSizeCore` and `PNP.FMP18TwoLevelConfigAndSimplicialCore`.

## Main Components

1. **Unit Cube, `0/1` Vertices, Cube Faces, Coordinate Flips, and Signed Forms (`Section 1`):**
   - `unitCube`, `cubeVertices`, `boolToRat`, `cubeFace`, coordinate-flipping involution
     `flipVec`, signed linear forms `signedForm` / `signedNatForm`, and integer `>=`-form
     conversion `isRationalPolyhedron_int_ge_form` together with `farkas_affine_ge_iff`.
2. **Exact Pure-`Rat` Chvatal-Gomory Closure and Rank (`Section 2`):**
   - Supremum-free `gcClosure`, iterated closure `gcClosureIter`, and `chvatalRank`, with
     monotonicity, convexity, integer-hull inclusion, rational-polyhedron containment, and
     coordinate-flip invariance (`gcClosure_flipVec`, `chvatalRank_flipVec`).
3. **Strict Farkas Gap and Inline Face Invariance (`Section 3`):**
   - `farkas_strict_pos_gap` and inline face invariance `face_invariance_step`
     (`(R cap {a . x = beta})' = R' cap {a . x = beta}` for valid integer face inequalities),
     specialized to cube faces via a single exposed integer normal `cubeFaceNormal`.
4. **Dual-LP BFS Pivot Reduction, Lemma 5, and Inline Schrijver Polyhedrality (`Section 4`):**
   - `dual_bfs_support_reduction` reduces any nonnegative dual Farkas certificate to support size
     at most `n` via kernel pivots preserving `lam . b >= d`.
   - `lemma5_chvatal_closure_linf_bound` proves both Lemma 5 (`||B||_inf <= n * ||A||_inf`) and
     Schrijver polyhedrality (`isRationalPolyhedron_gcClosure`,
     `isRationalPolyhedron_gcClosureIter`), unlocking iterated face invariance
     `face_invariance_iter` and `cubeFace_invariance_iter`.
5. **Inline Empty-Face Termination and Lemma 10 (`Section 5`):**
   - `empty_cubeFace_termination` proves `gcClosureIter (n - (|I| + |J|)) R = empty` for every
     rational polyhedron `R` inside a cube face disjoint from `{0, 1}^n`, yielding Lemma 10
     (`lemma10_unit_signed_ineq`).
6. **Inline Cube-Corner Rank Lower Bound (`Section 6`):**
   - `cornerRelaxation d` and `cube_corner_half_mem_iter` prove by induction on `d` and integer
     parity that `(1/2, ..., 1/2)` survives `d - 1` Chvatal-Gomory rounds, giving exact rank
     `cube_corner_exact_rank` (`chvatalRank (cornerRelaxation d) = d`) and cube-face embedding
     functoriality `gcClosureIter_embedCubeFace`.
-/

set_option autoImplicit false

namespace PNP.BenchetritFHW16

open PNP.RationalPolyhedronBitSizeCore
open PNP.FMP18TwoLevelConfigAndSimplicialCore

/-! ## Section 1: Unit Cube, Cube Faces, Coordinate Flips, and Integer Inequality Systems -/

section CubeAndFaces

/-- Standard transpose-dot identity `(A^T *v y) . x = y . (A *v x)` over `Rat`. -/
theorem dotProduct_transpose_mulVec {m n : Nat} (A : Matrix (Fin m) (Fin n) Rat)
    (y : Fin m -> Rat) (x : Fin n -> Rat) :
    dotProduct (Matrix.mulVec (Matrix.transpose A) y) x = dotProduct y (Matrix.mulVec A x) := by
  unfold Matrix.mulVec dotProduct
  simp only [Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The unit `0/1` hypercube `[0, 1]^n` inside `Rat^n`. -/
def unitCube (n : Nat) : Set (Fin n -> Rat) :=
  {x | forall i : Fin n, 0 <= x i /\ x i <= 1}

/-- The `0/1` vertex family `{0, 1}^n` inside `Rat^n`, matching `zeroOneVectors (Fin n)`. -/
def cubeVertices (n : Nat) : Set (Fin n -> Rat) :=
  zeroOneVectors (Fin n)

/-- Every `0/1` vertex belongs to the unit cube `[0, 1]^n`. -/
theorem cubeVertices_subset_unitCube (n : Nat) : Set.Subset (cubeVertices n) (unitCube n) :=
  fun _ hx i => And.intro (hx i).nonneg (hx i).le_one
/-- Every `0/1` vertex is an integer point of `Rat^n`. -/
theorem cubeVertices_subset_integerPoints (n : Nat) : Set.Subset (cubeVertices n) (integerPoints n) := by
  rw [<- intVectors_fin n]; exact zeroOneVectors_subset_intVectors (Fin n)

/-- The integer points inside `[0, 1]^n` are exactly the `0/1` vertices `{0, 1}^n`. -/
theorem unitCube_inter_integerPoints (n : Nat) :
    Inter.inter (unitCube n) (integerPoints n) = cubeVertices n := by
  ext x
  constructor
  . intro hx
    cases hx.2 with
    | intro z hz =>
      intro i
      have hci := hx.1 i
      have hxi : x i = (z i : Rat) := (congrFun hz i).symm
      rw [hxi] at hci
      rw [hxi]
      have h0 : (0 : Int) <= z i := by exact_mod_cast hci.1
      have h1 : z i <= (1 : Int) := by exact_mod_cast hci.2
      have hcases : z i = 0 \/ z i = 1 := by omega
      rcases hcases with hz0 | hz1
      . left; simp [hz0]
      . right; simp [hz1]
  . intro hx
    exact And.intro (cubeVertices_subset_unitCube n hx) (cubeVertices_subset_integerPoints n hx)

/-- For any subset `R` of `[0, 1]^n`, its integer points equal its `0/1` vertices. -/
theorem inter_integerPoints_eq_inter_cubeVertices {n : Nat} {R : Set (Fin n -> Rat)}
    (hR : Set.Subset R (unitCube n)) :
    Inter.inter R (integerPoints n) = Inter.inter R (cubeVertices n) := by
  ext x
  constructor
  . intro hx
    have hmem : Membership.mem (Inter.inter (unitCube n) (integerPoints n)) x :=
      And.intro (hR hx.1) hx.2
    rw [unitCube_inter_integerPoints] at hmem
    exact And.intro hx.1 hmem
  . intro hx
    exact And.intro hx.1 (cubeVertices_subset_integerPoints n hx.2)

/-- For any subset `R` of `[0, 1]^n`, `integerHull R` equals `convexHull Rat (R cap {0, 1}^n)`. -/
theorem integerHull_eq_convexHull_cubeVertices {n : Nat} {R : Set (Fin n -> Rat)}
    (hR : Set.Subset R (unitCube n)) :
    integerHull R = convexHull Rat (Inter.inter R (cubeVertices n)) := by
  unfold integerHull
  rw [inter_integerPoints_eq_inter_cubeVertices hR]

/-- Map a Boolean vector `v : Fin n -> Bool` to its `0/1` rational vector. -/
def boolToRat {n : Nat} (v : Fin n -> Bool) : Fin n -> Rat :=
  fun i => if v i then 1 else 0

/-- Every `boolToRat v` lies in `cubeVertices n`. -/
theorem boolToRat_mem_cubeVertices {n : Nat} (v : Fin n -> Bool) :
    Membership.mem (cubeVertices n) (boolToRat v) := by
  intro i
  unfold boolToRat
  cases h : v i
  . left; rfl
  . right; rfl

/-- `boolToRat` is injective on `Fin n -> Bool`. -/
theorem boolToRat_injective (n : Nat) : Function.Injective (@boolToRat n) := by
  intro u v huv; funext i; have hi := congrFun huv i; unfold boolToRat at hi
  cases hu : u i <;> cases hv : v i <;> simp [hu, hv] at hi; rfl; rfl

/-- Every `0/1` rational vector `x` is the image `boolToRat v` of a Boolean vector `v`. -/
theorem exists_boolToRat_of_mem_cubeVertices {n : Nat} {x : Fin n -> Rat}
    (hx : Membership.mem (cubeVertices n) x) :
    exists v : Fin n -> Bool, boolToRat v = x := by
  classical
  refine Exists.intro (fun i => decide (x i = 1)) ?_
  funext i
  unfold boolToRat
  rcases hx i with h0 | h1
  . simp [h0]
  . simp [h1]

/-- The cube face of `[0, 1]^n` fixing coordinates in `I` to `0` and coordinates in `J` to `1`. -/
def cubeFace {n : Nat} (I J : Finset (Fin n)) : Set (Fin n -> Rat) :=
  {x | Membership.mem (unitCube n) x /\
    (forall i, Membership.mem I i -> x i = 0) /\
    (forall j, Membership.mem J j -> x j = 1)}

/-- Every cube face is contained in `unitCube n`. -/
theorem cubeFace_subset_unitCube {n : Nat} (I J : Finset (Fin n)) : Set.Subset (cubeFace I J) (unitCube n) :=
  fun _ hx => hx.1
/-- The full cube is the cube face with empty index families `I = empty` and `J = empty`. -/
theorem cubeFace_empty_empty (n : Nat) :
    cubeFace (EmptyCollection.emptyCollection : Finset (Fin n)) EmptyCollection.emptyCollection = unitCube n := by
  ext x; simp [cubeFace]

/-- Coordinate-flipping involution on `Rat^n`: flips `x i` to `1 - x i` for `i in J`. -/
def flipVec {n : Nat} (J : Finset (Fin n)) (x : Fin n -> Rat) : Fin n -> Rat :=
  fun i => if Membership.mem J i then 1 - x i else x i

/-- Flipping the same coordinate family `J` twice recovers the original vector. -/
theorem flipVec_involutive {n : Nat} (J : Finset (Fin n)) (x : Fin n -> Rat) :
    flipVec J (flipVec J x) = x := by
  funext i
  unfold flipVec
  by_cases h : Membership.mem J i <;> simp [h]

/-- `flipVec J` is bijective on `Rat^n`. -/
theorem flipVec_bijective {n : Nat} (J : Finset (Fin n)) : Function.Bijective (@flipVec n J) :=
  Function.Involutive.bijective (flipVec_involutive J)

/-- Image of a flipped image under the same `flipVec J` returns the original subset. -/
theorem flipVec_image_involutive {n : Nat} (J : Finset (Fin n)) (S : Set (Fin n -> Rat)) :
    flipVec J '' (flipVec J '' S) = S := by
  ext x
  constructor
  . intro hx
    cases hx with
    | intro y hy =>
      cases hy.1 with
      | intro z hz =>
        have hEq : z = x := by rw [<- hy.2, <- hz.2, flipVec_involutive]
        exact Eq.subst hEq hz.1
  . intro hx
    exact Exists.intro (flipVec J x)
      (And.intro (Exists.intro x (And.intro hx rfl)) (flipVec_involutive J x))

/-- `flipVec J` preserves membership in `unitCube n`. -/
theorem flipVec_mem_unitCube_iff {n : Nat} (J : Finset (Fin n)) (x : Fin n -> Rat) :
    Membership.mem (unitCube n) (flipVec J x) <-> Membership.mem (unitCube n) x := by
  have hdir : forall y : Fin n -> Rat,
      Membership.mem (unitCube n) y -> Membership.mem (unitCube n) (flipVec J y) := by
    intro y hy i
    have hi := hy i
    unfold flipVec
    by_cases h : Membership.mem J i
    . simp [h]; exact And.intro (by linarith) (by linarith)
    . simp [h]; exact hi
  exact Iff.intro (fun h => Eq.subst (flipVec_involutive J x) (hdir _ h)) (hdir x)

/-- `flipVec J` preserves membership in `cubeVertices n`. -/
theorem flipVec_mem_cubeVertices_iff {n : Nat} (J : Finset (Fin n)) (x : Fin n -> Rat) :
    Membership.mem (cubeVertices n) (flipVec J x) <-> Membership.mem (cubeVertices n) x := by
  have hdir : forall y : Fin n -> Rat,
      Membership.mem (cubeVertices n) y -> Membership.mem (cubeVertices n) (flipVec J y) := by
    intro y hy i
    unfold flipVec
    by_cases h : Membership.mem J i
    . simp [h]
      rcases hy i with h0 | h1
      . right; linarith
      . left; linarith
    . simp [h]; exact hy i
  exact Iff.intro (fun h => Eq.subst (flipVec_involutive J x) (hdir _ h)) (hdir x)

/-- `flipVec J` preserves membership in `integerPoints n`. -/
theorem flipVec_mem_integerPoints_iff {n : Nat} (J : Finset (Fin n)) (x : Fin n -> Rat) :
    Membership.mem (integerPoints n) (flipVec J x) <-> Membership.mem (integerPoints n) x := by
  have hdir : forall y : Fin n -> Rat,
      Membership.mem (integerPoints n) y -> Membership.mem (integerPoints n) (flipVec J y) := by
    intro y hy
    cases hy with
    | intro z hz =>
      refine Exists.intro (fun i => if Membership.mem J i then 1 - z i else z i) ?_
      funext i
      have hi := congrFun hz i
      unfold flipVec
      by_cases h : Membership.mem J i
      . simp [h, <- hi]
      . simp [h, hi]
  exact Iff.intro (fun h => Eq.subst (flipVec_involutive J x) (hdir _ h)) (hdir x)

/-- `flipVec J` as a `Rat`-affine equivalence of `Fin n -> Rat`. -/
def flipAffineEquiv {n : Nat} (J : Finset (Fin n)) :
    AffineEquiv Rat (Fin n -> Rat) (Fin n -> Rat) :=
  { toFun := flipVec J
    invFun := flipVec J
    left_inv := flipVec_involutive J
    right_inv := flipVec_involutive J
    linear :=
      { toFun := fun v i => if Membership.mem J i then -v i else v i
        map_add' := by
          intro u v; funext i
          by_cases h : Membership.mem J i <;> simp [h]; ring
        map_smul' := by
          intro r v; funext i
          by_cases h : Membership.mem J i <;> simp [h]
        invFun := fun v i => if Membership.mem J i then -v i else v i
        left_inv := by
          intro v; funext i
          by_cases h : Membership.mem J i <;> simp [h]
        right_inv := by
          intro v; funext i
          by_cases h : Membership.mem J i <;> simp [h] }
    map_vadd' := by
      intro p v; funext i
      show flipVec J (v + p) i = (if Membership.mem J i then -v i else v i) + flipVec J p i
      unfold flipVec
      by_cases h : Membership.mem J i <;> simp [h]; ring }

/-- `flipVec J` commutes with `convexHull Rat`. -/
theorem flipVec_convexHull {n : Nat} (J : Finset (Fin n)) (S : Set (Fin n -> Rat)) :
    flipVec J '' convexHull Rat S = convexHull Rat (flipVec J '' S) :=
  AffineMap.image_convexHull (flipAffineEquiv J).toAffineMap S

/-- Signed rational linear form `sum_{i in I} c_i x_i + sum_{j in J} c_j (1 - x_j)`. -/
def signedForm {n : Nat} (c : Fin n -> Rat) (I J : Finset (Fin n)) (x : Fin n -> Rat) : Rat :=
  Finset.sum I (fun i => c i * x i) + Finset.sum J (fun j => c j * (1 - x j))

/-- Signed nonnegative-integer linear form `sum_{i in I} c_i x_i + sum_{j in J} c_j (1 - x_j)`. -/
def signedNatForm {n : Nat} (c : Fin n -> Nat) (I J : Finset (Fin n)) (x : Fin n -> Rat) : Rat :=
  signedForm (fun i => (c i : Rat)) I J x

/-- The underlying normal vector of `signedForm c I J` (for `Disjoint I J`). -/
def signedNormal {n : Nat} (c : Fin n -> Rat) (I J : Finset (Fin n)) : Fin n -> Rat :=
  fun i => if Membership.mem I i then c i else if Membership.mem J i then -c i else 0

/-- The integer normal vector of `signedNatForm c I J`. -/
def signedNormalInt {n : Nat} (c : Fin n -> Nat) (I J : Finset (Fin n)) : Fin n -> Int :=
  fun i => if Membership.mem I i then (c i : Int) else if Membership.mem J i then -(c i : Int) else 0

/-- The shifted RHS `delta - sum_{j in J} c_j` for `signedForm c I J x >= delta`. -/
def signedRhs {n : Nat} (c : Fin n -> Rat) (J : Finset (Fin n)) (delta : Rat) : Rat :=
  delta - Finset.sum J c

/-- The integer shifted RHS `delta - sum_{j in J} c_j` for `signedNatForm c I J x >= delta`. -/
def signedRhsInt {n : Nat} (c : Fin n -> Nat) (J : Finset (Fin n)) (delta : Nat) : Int :=
  (delta : Int) - Finset.sum J (fun j => (c j : Int))

/-- `intVecToRat` of `signedNormalInt` equals `signedNormal` on casted `Nat` coefficients. -/
theorem intVecToRat_signedNormalInt {n : Nat} (c : Fin n -> Nat) (I J : Finset (Fin n)) :
    intVecToRat (signedNormalInt c I J) = signedNormal (fun i => (c i : Rat)) I J := by
  funext i
  unfold intVecToRat signedNormalInt signedNormal
  by_cases hI : Membership.mem I i
  . simp [hI]
  . by_cases hJ : Membership.mem J i <;> simp [hI, hJ]

/-- `signedForm` equals `dotProduct (signedNormal c I J) x + sum_{j in J} c_j` for disjoint `I, J`. -/
theorem signedForm_eq_dotProduct_add {n : Nat} (c : Fin n -> Rat) {I J : Finset (Fin n)}
    (hdisj : Disjoint I J) (x : Fin n -> Rat) :
    signedForm c I J x = dotProduct (signedNormal c I J) x + Finset.sum J c := by
  unfold signedForm dotProduct signedNormal
  have hnotI : forall j, Membership.mem J j -> Not (Membership.mem I j) :=
    fun j hj => Finset.disjoint_right.mp hdisj hj
  have hsum_dot :
      Finset.sum Finset.univ
        (fun i => (if Membership.mem I i then c i else if Membership.mem J i then -c i else 0) * x i)
      = Finset.sum I (fun i => c i * x i) + Finset.sum J (fun j => (-c j) * x j) := by
    have hsplit :
        Finset.sum Finset.univ
          (fun i => (if Membership.mem I i then c i else if Membership.mem J i then -c i else 0) * x i)
        = Finset.sum (Union.union I J)
          (fun i => (if Membership.mem I i then c i else if Membership.mem J i then -c i else 0) * x i) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro i _ hni
      have h1 : Not (Membership.mem I i) := fun h => hni (Finset.mem_union_left J h)
      have h2 : Not (Membership.mem J i) := fun h => hni (Finset.mem_union_right I h)
      simp [h1, h2]
    rw [hsplit, Finset.sum_union hdisj]
    congr 1
    . exact Finset.sum_congr rfl fun i hi => by simp [hi]
    . exact Finset.sum_congr rfl fun j hj => by simp [hnotI j hj, hj]
  rw [hsum_dot, add_assoc]
  congr 1
  rw [<- Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Inequality `delta <= signedForm c I J x` is equivalent to `signedRhs c J delta <= dotProduct`. -/
theorem signedForm_ge_iff {n : Nat} (c : Fin n -> Rat) {I J : Finset (Fin n)}
    (hdisj : Disjoint I J) (delta : Rat) (x : Fin n -> Rat) :
    delta <= signedForm c I J x <->
      signedRhs c J delta <= dotProduct (signedNormal c I J) x := by
  rw [signedForm_eq_dotProduct_add c hdisj x]; unfold signedRhs
  exact Iff.intro (fun h => by linarith) (fun h => by linarith)

/-- Equality `signedForm c I J x = delta` is equivalent to `dotProduct = signedRhs c J delta`. -/
theorem signedForm_eq_iff {n : Nat} (c : Fin n -> Rat) {I J : Finset (Fin n)}
    (hdisj : Disjoint I J) (delta : Rat) (x : Fin n -> Rat) :
    signedForm c I J x = delta <->
      dotProduct (signedNormal c I J) x = signedRhs c J delta := by
  rw [signedForm_eq_dotProduct_add c hdisj x]; unfold signedRhs
  exact Iff.intro (fun h => by linarith) (fun h => by linarith)

/-- Flipping the `J` coordinates turns `signedForm c I J x` into an all-positive sum over `I cup J`. -/
theorem signedForm_flipVec {n : Nat} (c : Fin n -> Rat) {I J : Finset (Fin n)}
    (hdisj : Disjoint I J) (x : Fin n -> Rat) :
    signedForm c I J x =
      signedForm c (Union.union I J) EmptyCollection.emptyCollection (flipVec J x) := by
  unfold signedForm flipVec
  simp only [Finset.sum_empty, add_zero]
  rw [Finset.sum_union hdisj]
  congr 1
  . refine Finset.sum_congr rfl fun i hi => ?_
    have hnotJ : Not (Membership.mem J i) := Finset.disjoint_left.mp hdisj hi
    simp [hnotJ]
  . exact Finset.sum_congr rfl fun j hj => by simp [hj]

/-- Rewriting a dot product under `flipVec J` negates the `J`-coordinates and adds `sum_{j in J} c_j`. -/
theorem dotProduct_flipVec {n : Nat} (c : Fin n -> Rat) (J : Finset (Fin n)) (x : Fin n -> Rat) :
    dotProduct c (flipVec J x) =
      dotProduct (fun i => if Membership.mem J i then -c i else c i) x +
      Finset.sum J c := by
  unfold dotProduct flipVec
  have hsumJ : Finset.sum J c =
      Finset.sum Finset.univ (fun i => if Membership.mem J i then c i else 0) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsumJ, <- Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : Membership.mem J i
  . simp [h]; ring
  . simp [h]

/-- Intersecting a rational polyhedron with one linear inequality preserves rationality. -/
theorem isRationalPolyhedron_inter_le {n : Nat} {P : Set (Fin n -> Rat)}
    (hP : IsRationalPolyhedron P) (a : Fin n -> Rat) (beta : Rat) :
    IsRationalPolyhedron (Inter.inter P {x | dotProduct a x <= beta}) := by
  cases hP with
  | intro m hm =>
    cases hm with
    | intro A hA =>
      cases hA with
      | intro b hPeq =>
        let A' : Matrix (Fin (m + 1)) (Fin n) Rat :=
          Matrix.of fun r => Fin.cases a (fun i j => A i j) r
        let b' : Fin (m + 1) -> Rat := Fin.cases beta b
        have hA0 : A' 0 = a := by funext j; change Fin.cases a (fun i j => A i j) 0 j = a j; rw [Fin.cases_zero]
        have hAs : forall i : Fin m, A' i.succ = A i := by
          intro i; funext j; change Fin.cases a (fun i j => A i j) i.succ j = A i j; rw [Fin.cases_succ]
        refine Exists.intro (m + 1) (Exists.intro A' (Exists.intro b' ?_))
        ext x; rw [hPeq]
        constructor
        . intro hx r
          refine Fin.cases ?_ (fun i => ?_) r
          . show dotProduct (A' 0) x <= b' 0; rw [hA0]; exact hx.2
          . show dotProduct (A' i.succ) x <= b' i.succ; rw [hAs]; exact hx.1 i
        . intro hx
          refine And.intro (fun i => ?_) ?_
          . have hi : dotProduct (A' i.succ) x <= b' i.succ := hx i.succ
            rw [hAs] at hi; exact hi
          . have h0 : dotProduct (A' 0) x <= b' 0 := hx 0
            rw [hA0] at h0; exact h0

/-- Intersecting a rational polyhedron with one linear hyperplane preserves rationality. -/
theorem isRationalPolyhedron_inter_eq {n : Nat} {P : Set (Fin n -> Rat)}
    (hP : IsRationalPolyhedron P) (a : Fin n -> Rat) (beta : Rat) :
    IsRationalPolyhedron (Inter.inter P {x | dotProduct a x = beta}) := by
  have h2 := isRationalPolyhedron_inter_le (isRationalPolyhedron_inter_le hP a beta) (-a) (-beta)
  have heq :
      Inter.inter (Inter.inter P {x | dotProduct a x <= beta}) {x | dotProduct (-a) x <= -beta} =
      Inter.inter P {x | dotProduct a x = beta} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, neg_dotProduct]
    exact Iff.intro
      (fun h => And.intro h.1.1 (by linarith [h.1.2, h.2]))
      (fun h => And.intro (And.intro h.1 (by linarith [h.2])) (by linarith [h.2]))
  rw [<- heq]; exact h2

/-- `unitCube n` is a rational polyhedron. -/
theorem unitCube_isRationalPolyhedron (n : Nat) :
    IsRationalPolyhedron (unitCube n) := by
  have hfin : forall S : Finset (Fin n),
      IsRationalPolyhedron {x : Fin n -> Rat | forall i, Membership.mem S i -> 0 <= x i /\ x i <= 1} := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine Exists.intro 0 (Exists.intro (Matrix.of fun i => i.elim0) (Exists.intro (fun i => i.elim0) ?_))
      ext x; simp
    | @insert k S' _ ih =>
      let ek : Fin n -> Rat := fun j => if j = k then 1 else 0
      have hdot_ek : forall x : Fin n -> Rat, dotProduct ek x = x k := by
        intro x; unfold dotProduct ek; rw [Finset.sum_eq_single k]
        . simp
        . intro j _ hne; simp [hne]
        . intro hm; exact absurd (Finset.mem_univ k) hm
      have hstep := isRationalPolyhedron_inter_le (isRationalPolyhedron_inter_le ih ek 1) (-ek) 0
      have heq :
          Inter.inter (Inter.inter {x : Fin n -> Rat | forall i, Membership.mem S' i -> 0 <= x i /\ x i <= 1}
            {x | dotProduct ek x <= 1}) {x | dotProduct (-ek) x <= 0} =
          {x : Fin n -> Rat | forall i, Membership.mem (insert k S') i -> 0 <= x i /\ x i <= 1} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, neg_dotProduct, hdot_ek, Finset.mem_insert]
        constructor
        . intro h i hi
          rcases hi with rfl | hi'
          . exact And.intro (by linarith [h.2]) h.1.2
          . exact h.1.1 i hi'
        . intro h; have hk := h k (Or.inl rfl)
          exact And.intro (And.intro (fun i hi => h i (Or.inr hi)) hk.2) (by linarith [hk.1])
      rw [<- heq]; exact hstep
  have heq : {x : Fin n -> Rat | forall i, Membership.mem (Finset.univ : Finset (Fin n)) i ->
      0 <= x i /\ x i <= 1} = unitCube n := by ext x; simp [unitCube]
  rw [<- heq]; exact hfin Finset.univ

/-- `flipVec J` preserves rational polyhedra. -/
theorem flipVec_isRationalPolyhedron {n : Nat} (J : Finset (Fin n)) {P : Set (Fin n -> Rat)}
    (hP : IsRationalPolyhedron P) :
    IsRationalPolyhedron (flipVec J '' P) := by
  cases hP with
  | intro m hm =>
    cases hm with
    | intro A hA =>
      cases hA with
      | intro b hPeq =>
        let A' : Matrix (Fin m) (Fin n) Rat := fun r j => if Membership.mem J j then -A r j else A r j
        let b' : Fin m -> Rat := fun r => b r - Finset.sum J (fun j => A r j)
        refine Exists.intro m (Exists.intro A' (Exists.intro b' ?_))
        ext y; constructor
        . intro hy
          cases hy with
          | intro x hx =>
            rw [<- hx.2]
            have hx1 := hx.1
            have hxA : Matrix.mulVec A x <= b := by rwa [hPeq] at hx1
            intro r
            have hflip := dotProduct_flipVec (A r) J (flipVec J x)
            rw [flipVec_involutive] at hflip
            show dotProduct (A' r) (flipVec J x) <= b' r
            have hr : dotProduct (A r) x <= b r := hxA r
            unfold A' b'; linarith
        . intro hy
          refine Exists.intro (flipVec J y) (And.intro ?_ (flipVec_involutive J y))
          rw [hPeq]; intro r
          have hr : dotProduct (A' r) y <= b' r := hy r
          have hflip := dotProduct_flipVec (A r) J y
          unfold A' b' at hr
          show dotProduct (A r) (flipVec J y) <= b r; linarith

/-- Clearing denominators of a single rational inequality `a . x <= beta` produces an integer
inequality `c . x >= d` with the identical halfspace. -/
theorem clear_row_to_int_ge {n : Nat} (a : Fin n -> Rat) (beta : Rat) :
    exists (c : Fin n -> Int) (d : Int),
      forall x : Fin n -> Rat,
        dotProduct a x <= beta <-> (d : Rat) <= dotProduct (intVecToRat c) x := by
  let D : Nat := beta.den * Finset.prod Finset.univ (fun j : Fin n => (a j).den)
  have hD_pos : 0 < D := Nat.mul_pos beta.den_pos (Finset.prod_pos fun j _ => (a j).den_pos)
  have hD_rat_pos : (0 : Rat) < (D : Rat) := by exact_mod_cast hD_pos
  let d : Int := -(beta.num * (Finset.prod Finset.univ (fun j : Fin n => (a j).den) : Int))
  let c : Fin n -> Int := fun j =>
    -((a j).num * ((beta.den * Finset.prod (Finset.univ.erase j) (fun k : Fin n => (a k).den)) : Int))
  have hd_eq : (d : Rat) = -(D : Rat) * beta := by
    unfold d D
    have hbeta : (beta.den : Rat) * beta = (beta.num : Rat) := by
      rw [mul_comm]; exact Rat.mul_den_eq_num beta
    push_cast; rw [<- hbeta]; ring
  have hc_eq : forall j : Fin n, intVecToRat c j = -(D : Rat) * a j := by
    intro j; unfold intVecToRat c D
    have ha : ((a j).den : Rat) * a j = ((a j).num : Rat) := by
      rw [mul_comm]; exact Rat.mul_den_eq_num (a j)
    have hprod :
        Finset.prod Finset.univ (fun k : Fin n => ((a k).den : Rat)) =
          ((a j).den : Rat) * Finset.prod (Finset.univ.erase j) (fun k : Fin n => ((a k).den : Rat)) :=
      (Finset.mul_prod_erase Finset.univ (fun k : Fin n => ((a k).den : Rat)) (Finset.mem_univ j)).symm
    push_cast; rw [hprod, <- ha]; ring
  refine Exists.intro c (Exists.intro d ?_)
  intro x
  have hdot : dotProduct (intVecToRat c) x = -(D : Rat) * dotProduct a x := by
    unfold dotProduct
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hc_eq j]; ring
  rw [hdot, hd_eq]
  constructor
  . intro hle
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hD_rat_pos)
    linarith
  . intro hge
    exact le_of_mul_le_mul_left (by linarith) hD_rat_pos

/-- Every rational polyhedron admits an integer `>=` description `{x | forall i, b_i <= A_i . x}`. -/
theorem isRationalPolyhedron_int_ge_form {n : Nat} {P : Set (Fin n -> Rat)}
    (hP : IsRationalPolyhedron P) :
    exists (m : Nat) (A : Matrix (Fin m) (Fin n) Int) (b : Fin m -> Int),
      P = {x | forall i : Fin m, (b i : Rat) <= dotProduct (intVecToRat (A i)) x} := by
  classical
  cases hP with
  | intro m hm =>
    cases hm with
    | intro AQ hAQ =>
      cases hAQ with
      | intro bQ hPeq =>
        have hrows : forall i : Fin m, exists (c : Fin n -> Int) (d : Int),
            forall x : Fin n -> Rat,
              dotProduct (AQ i) x <= bQ i <-> (d : Rat) <= dotProduct (intVecToRat c) x :=
          fun i => clear_row_to_int_ge (AQ i) (bQ i)
        choose A b hab using hrows
        refine Exists.intro m (Exists.intro A (Exists.intro b ?_))
        rw [hPeq]; ext x
        exact Iff.intro (fun hx i => (hab i x).mp (hx i)) (fun hx i => (hab i x).mpr (hx i))

/-- Every integer `>=` system `{x | forall i, b_i <= A_i . x}` defines a rational polyhedron. -/
theorem isRationalPolyhedron_of_int_ge {m n : Nat} (A : Matrix (Fin m) (Fin n) Int)
    (b : Fin m -> Int) :
    IsRationalPolyhedron
      {x : Fin n -> Rat | forall i : Fin m, (b i : Rat) <= dotProduct (intVecToRat (A i)) x} := by
  let AQ : Matrix (Fin m) (Fin n) Rat := fun i j => -((A i j : Int) : Rat)
  let bQ : Fin m -> Rat := fun i => -(b i : Rat)
  have hrow : forall i x, dotProduct (AQ i) x = -dotProduct (intVecToRat (A i)) x := by
    intro i x; unfold dotProduct AQ intVecToRat
    rw [<- Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp
  refine Exists.intro m (Exists.intro AQ (Exists.intro bQ ?_))
  ext x
  exact Iff.intro
    (fun hx i => by show dotProduct (AQ i) x <= bQ i; rw [hrow]; unfold bQ; linarith [hx i])
    (fun hx i => by have hi : dotProduct (AQ i) x <= bQ i := hx i; rw [hrow] at hi; unfold bQ at hi; linarith)

/-- Affine Farkas' Lemma in `>=` form over `Rat`. -/
theorem farkas_affine_ge_iff {m d : Nat} (A : Matrix (Fin m) (Fin d) Rat) (b : Fin m -> Rat)
    (c : Fin d -> Rat) (d0 : Rat)
    (hne : exists x0 : Fin d -> Rat, forall i : Fin m, b i <= dotProduct (A i) x0) :
    (forall x : Fin d -> Rat, (forall i : Fin m, b i <= dotProduct (A i) x) ->
        d0 <= dotProduct c x) <->
      exists y : Fin m -> Rat, (forall i, 0 <= y i) /\
        Matrix.mulVec (Matrix.transpose A) y = c /\ d0 <= dotProduct y b := by
  have hneg_row : forall (i : Fin m) (x : Fin d -> Rat),
      dotProduct ((-A) i) x = -dotProduct (A i) x := by
    intro i x; unfold dotProduct; rw [<- Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp
  have hne' : exists x0 : Fin d -> Rat, Matrix.mulVec (-A) x0 <= -b := by
    cases hne with
    | intro x0 hx0 =>
      refine Exists.intro x0 fun i => ?_
      show dotProduct ((-A) i) x0 <= -b i
      rw [hneg_row]; linarith [hx0 i]
  have hf := farkas_affine_iff (-A) (-b) (-c) (-d0) hne'
  constructor
  . intro himp
    have himp' : forall x : Fin d -> Rat, Matrix.mulVec (-A) x <= -b -> dotProduct (-c) x <= -d0 := by
      intro x hx
      have hx' : forall i : Fin m, b i <= dotProduct (A i) x := by
        intro i; have hi : dotProduct ((-A) i) x <= -b i := hx i
        rw [hneg_row] at hi; linarith
      rw [neg_dotProduct]; linarith [himp x hx']
    cases hf.mp himp' with
    | intro y hy =>
      refine Exists.intro y (And.intro hy.1 (And.intro ?_ ?_))
      . have hAy := hy.2.1; rw [Matrix.transpose_neg, Matrix.neg_mulVec] at hAy; exact neg_inj.mp hAy
      . have hyb := hy.2.2; rw [dotProduct_neg] at hyb; linarith
  . intro h x hx
    cases h with
    | intro y hy =>
      rw [<- hy.2.1, dotProduct_transpose_mulVec]
      have hle : dotProduct y b <= dotProduct y (Matrix.mulVec A x) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hy.1 i)
      linarith [hy.2.2]

end CubeAndFaces

/-! ## Section 2: Exact Pure-`Rat` Chvatal-Gomory Closure, Iteration, and Rank -/

section CGClosure

/-- The first Chvatal-Gomory closure `R'` of a subset `R` of `Rat^n`, defined without `Real` or
`sInf` via all integer valid lower bounds `c . y >= d` rounded up to `ceil(d)`. -/
def gcClosure {n : Nat} (R : Set (Fin n -> Rat)) : Set (Fin n -> Rat) :=
  {x | forall (c : Fin n -> Int) (d : Rat),
    (forall y, Membership.mem R y -> d <= dotProduct (intVecToRat c) y) ->
    (Int.ceil d : Rat) <= dotProduct (intVecToRat c) x}

/-- The `t`-th iterated Chvatal-Gomory closure `R^(t)`. -/
def gcClosureIter {n : Nat} : Nat -> Set (Fin n -> Rat) -> Set (Fin n -> Rat)
  | 0, R => R
  | t + 1, R => gcClosure (gcClosureIter t R)

/-- The Chvatal-Gomory rank of `R`: the least `t` such that `R^(t) = integerHull R`. -/
noncomputable def chvatalRank {n : Nat} (R : Set (Fin n -> Rat)) : Nat :=
  sInf {t : Nat | gcClosureIter t R = integerHull R}

/-- The Chvatal-Gomory closure of the empty subset is empty. -/
theorem gcClosure_empty (n : Nat) : gcClosure (EmptyCollection.emptyCollection : Set (Fin n -> Rat)) =
    EmptyCollection.emptyCollection := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have h := hx 0 1 (fun _ hy => False.elim hy)
  have hzero : dotProduct (intVecToRat (0 : Fin n -> Int)) x = 0 := by unfold dotProduct intVecToRat; simp
  rw [hzero, Int.ceil_one] at h
  norm_num at h

/-- `gcClosure` is monotone with respect to inclusion. -/
theorem gcClosure_mono {n : Nat} {R1 R2 : Set (Fin n -> Rat)} (h : Set.Subset R1 R2) :
    Set.Subset (gcClosure R1) (gcClosure R2) :=
  fun _ hx c d hd => hx c d (fun y hy => hd y (h hy))

/-- `gcClosure R` is convex over `Rat`. -/
theorem gcClosure_convex {n : Nat} (R : Set (Fin n -> Rat)) :
    Convex Rat (gcClosure R) := by
  intro x hx y hy a b ha hb hab c d hd
  have hcx := hx c d hd
  have hcy := hy c d hd
  have hlin : dotProduct (intVecToRat c) (HSMul.hSMul a x + HSMul.hSMul b y) =
      a * dotProduct (intVecToRat c) x + b * dotProduct (intVecToRat c) y := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rw [hlin]
  have h1 := mul_le_mul_of_nonneg_left hcx ha
  have h2 := mul_le_mul_of_nonneg_left hcy hb
  calc (Int.ceil d : Rat) = (a + b) * (Int.ceil d : Rat) := by rw [hab, one_mul]
    _ = a * (Int.ceil d : Rat) + b * (Int.ceil d : Rat) := by ring
    _ <= a * dotProduct (intVecToRat c) x + b * dotProduct (intVecToRat c) y := add_le_add h1 h2

/-- Every integer point of `R` survives `gcClosure R`. -/
theorem inter_integerPoints_subset_gcClosure {n : Nat} (R : Set (Fin n -> Rat)) :
    Set.Subset (Inter.inter R (integerPoints n)) (gcClosure R) := by
  intro x hx c d hd
  cases hx.2 with
  | intro z hz =>
    have hdx : d <= dotProduct (intVecToRat c) x := hd x hx.1
    have hint : dotProduct (intVecToRat c) x =
        ((Finset.sum Finset.univ (fun i => c i * z i) : Int) : Rat) := by
      unfold dotProduct intVecToRat; rw [<- hz]; push_cast; rfl
    rw [hint] at hdx
    rw [hint]
    exact_mod_cast (Int.ceil_le.mpr hdx)

/-- The integer hull `conv(R cap Z^n)` is contained in `gcClosure R`. -/
theorem integerHull_subset_gcClosure {n : Nat} (R : Set (Fin n -> Rat)) :
    Set.Subset (integerHull R) (gcClosure R) :=
  convexHull_min (inter_integerPoints_subset_gcClosure R) (gcClosure_convex R)

/-- For every rational polyhedron `R`, `gcClosure R` is contained in `R`. -/
theorem gcClosure_subset_of_isRationalPolyhedron {n : Nat} {R : Set (Fin n -> Rat)}
    (hR : IsRationalPolyhedron R) :
    Set.Subset (gcClosure R) R := by
  cases isRationalPolyhedron_int_ge_form hR with
  | intro m hm =>
    cases hm with
    | intro A hA =>
      cases hA with
      | intro b hReq =>
        intro x hx
        rw [hReq] at hx
        rw [hReq]
        intro i
        have hi := hx (A i) (b i : Rat) (fun y hy => hy i)
        rwa [Int.ceil_intCast] at hi

/-- `gcClosureIter 0 R = R`. -/
theorem gcClosureIter_zero {n : Nat} (R : Set (Fin n -> Rat)) : gcClosureIter 0 R = R := rfl

/-- `gcClosureIter (t + 1) R = gcClosure (gcClosureIter t R)`. -/
theorem gcClosureIter_succ {n : Nat} (t : Nat) (R : Set (Fin n -> Rat)) :
    gcClosureIter (t + 1) R = gcClosure (gcClosureIter t R) := rfl

/-- Additivity of iterated Chvatal-Gomory closure. -/
theorem gcClosureIter_add {n : Nat} (s t : Nat) (R : Set (Fin n -> Rat)) :
    gcClosureIter (s + t) R = gcClosureIter t (gcClosureIter s R) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.add_succ, gcClosureIter_succ, gcClosureIter_succ, ih]

/-- Iterated Chvatal-Gomory closure of the empty subset is empty. -/
theorem gcClosureIter_empty {n : Nat} (t : Nat) :
    gcClosureIter t (EmptyCollection.emptyCollection : Set (Fin n -> Rat)) =
      EmptyCollection.emptyCollection := by
  induction t with
  | zero => rfl
  | succ t ih => rw [gcClosureIter_succ, ih, gcClosure_empty]

/-- `gcClosureIter t` is monotone with respect to inclusion. -/
theorem gcClosureIter_mono {n : Nat} (t : Nat) {R1 R2 : Set (Fin n -> Rat)} (h : Set.Subset R1 R2) :
    Set.Subset (gcClosureIter t R1) (gcClosureIter t R2) := by
  induction t with | zero => exact h | succ _ ih => exact gcClosure_mono ih
/-- `integerHull R` is contained in `gcClosureIter (t + 1) R` for every `t` and every `R`. -/
theorem integerHull_subset_gcClosureIter_succ {n : Nat} (t : Nat) (R : Set (Fin n -> Rat)) :
    Set.Subset (integerHull R) (gcClosureIter (t + 1) R) := by
  induction t with
  | zero => exact integerHull_subset_gcClosure R
  | succ t ih =>
    have hsub : Set.Subset (Inter.inter R (integerPoints n))
        (Inter.inter (gcClosureIter (t + 1) R) (integerPoints n)) :=
      fun x hx => And.intro (ih (subset_convexHull Rat _ hx)) hx.2
    exact Set.Subset.trans (convexHull_mono hsub) (integerHull_subset_gcClosure (gcClosureIter (t + 1) R))

/-- One-direction coordinate-flip inclusion for `gcClosure`. -/
theorem gcClosure_flipVec_subset {n : Nat} (J : Finset (Fin n)) (R : Set (Fin n -> Rat)) :
    Set.Subset (flipVec J '' gcClosure R) (gcClosure (flipVec J '' R)) := by
  intro y hy
  cases hy with
  | intro x hx =>
    rw [<- hx.2]
    intro c d hd
    let c' : Fin n -> Int := fun i => if Membership.mem J i then -c i else c i
    let shift : Int := Finset.sum J c
    have hc' : intVecToRat c' =
        fun i => if Membership.mem J i then -intVecToRat c i else intVecToRat c i := by
      funext i; unfold intVecToRat c'; by_cases h : Membership.mem J i <;> simp [h]
    have hsh : Finset.sum J (intVecToRat c) = (shift : Rat) := by
      unfold intVecToRat shift; push_cast; rfl
    have hvalid : forall w, Membership.mem R w ->
        d - (shift : Rat) <= dotProduct (intVecToRat c') w := by
      intro w hw
      have hdw := hd (flipVec J w) (Exists.intro w (And.intro hw rfl))
      have hdot := dotProduct_flipVec (intVecToRat c) J w
      rw [hc']; rw [hsh] at hdot; linarith
    have hcx := hx.1 c' (d - (shift : Rat)) hvalid
    have hdotx := dotProduct_flipVec (intVecToRat c) J x
    have hceil : Int.ceil (d - (shift : Rat)) = Int.ceil d - shift := by
      rw [sub_eq_add_neg, <- Int.cast_neg, Int.ceil_add_intCast, <- sub_eq_add_neg]
    rw [hceil, hc'] at hcx
    push_cast at hcx
    rw [hsh] at hdotx
    linarith

/-- `gcClosure` commutes with coordinate flipping `flipVec J`. -/
theorem gcClosure_flipVec {n : Nat} (J : Finset (Fin n)) (R : Set (Fin n -> Rat)) :
    gcClosure (flipVec J '' R) = flipVec J '' gcClosure R := by
  refine Set.Subset.antisymm ?_ (gcClosure_flipVec_subset J R)
  have h := gcClosure_flipVec_subset J (flipVec J '' R)
  rw [flipVec_image_involutive] at h
  intro y hy
  exact Exists.intro (flipVec J y) (And.intro (h (Exists.intro y (And.intro hy rfl))) (flipVec_involutive J y))

/-- `gcClosureIter t` commutes with coordinate flipping `flipVec J`. -/
theorem gcClosureIter_flipVec {n : Nat} (t : Nat) (J : Finset (Fin n)) (R : Set (Fin n -> Rat)) :
    gcClosureIter t (flipVec J '' R) = flipVec J '' gcClosureIter t R := by
  induction t with
  | zero => rfl
  | succ t ih => rw [gcClosureIter_succ, gcClosureIter_succ, ih, gcClosure_flipVec]

/-- `integerHull` commutes with coordinate flipping `flipVec J`. -/
theorem integerHull_flipVec {n : Nat} (J : Finset (Fin n)) (R : Set (Fin n -> Rat)) :
    integerHull (flipVec J '' R) = flipVec J '' integerHull R := by
  unfold integerHull
  rw [flipVec_convexHull]
  congr 1
  ext y
  constructor
  . intro hy
    cases hy.1 with
    | intro x hx =>
      refine Exists.intro x (And.intro (And.intro hx.1 ?_) hx.2)
      have h2 := hy.2; rw [<- hx.2] at h2
      exact (flipVec_mem_integerPoints_iff J x).mp h2
  . intro hy
    cases hy with
    | intro x hx =>
      rw [<- hx.2]
      exact And.intro (Exists.intro x (And.intro hx.1.1 rfl))
        ((flipVec_mem_integerPoints_iff J x).mpr hx.1.2)

/-- `chvatalRank` is invariant under coordinate flipping `flipVec J`. -/
theorem chvatalRank_flipVec {n : Nat} (J : Finset (Fin n)) (R : Set (Fin n -> Rat)) :
    chvatalRank (flipVec J '' R) = chvatalRank R := by
  unfold chvatalRank
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, gcClosureIter_flipVec, integerHull_flipVec]
  exact Set.image_eq_image (flipVec_bijective J).injective

/-- If `gcClosureIter t R = integerHull R`, then `chvatalRank R <= t`. -/
theorem chvatalRank_le_of_eq {n : Nat} {R : Set (Fin n -> Rat)} {t : Nat}
    (ht : gcClosureIter t R = integerHull R) :
    chvatalRank R <= t :=
  Nat.sInf_le ht

end CGClosure

/-! ## Section 3: Strict Farkas Gap and Inline Face Invariance -/

section FaceInvariance

/-- **Strict Farkas Positive Gap.** If a nonempty rational polyhedron `{x | A *v x <= b}` lies
strictly inside `{x | beta < a . x}`, then there is a uniform rational margin `eps > 0` such that
`beta + eps <= a . x` for all `x` in the polyhedron. -/
theorem farkas_strict_pos_gap {m d : Nat} (A : Matrix (Fin m) (Fin d) Rat) (b : Fin m -> Rat)
    (a : Fin d -> Rat) (beta : Rat)
    (hne : exists x0 : Fin d -> Rat, Matrix.mulVec A x0 <= b)
    (hstrict : forall x : Fin d -> Rat, Matrix.mulVec A x <= b -> beta < dotProduct a x) :
    exists eps : Rat, 0 < eps /\
      forall x : Fin d -> Rat, Matrix.mulVec A x <= b -> beta + eps <= dotProduct a x := by
  let M : Matrix (Fin (m + 2)) (Fin (d + 1)) Rat := Matrix.of fun r =>
    Fin.cases (Fin.cons (-1) 0)
      (fun r1 => Fin.cases (Fin.cons (-beta) a) (fun i => Fin.cons (-b i) (A i)) r1) r
  let e0 : Fin (d + 1) -> Rat := Fin.cons 1 0
  have hhom : forall z : Fin (d + 1) -> Rat, Matrix.mulVec M z <= 0 -> dotProduct e0 z <= 0 := by
    intro z hz
    have hdot0 : dotProduct e0 z = z 0 := by simp [e0, dotProduct, Fin.sum_univ_succ]
    rw [hdot0]
    by_contra hpos
    have ht_pos : 0 < z 0 := lt_of_not_ge hpos
    let x : Fin d -> Rat := fun j => (1 / z 0) * z j.succ
    have hscale : forall (u : Fin d -> Rat) (rhs : Rat),
        (-rhs) * z 0 + Finset.sum Finset.univ (fun j => u j * z j.succ) <= 0 ->
        dotProduct u x <= rhs := by
      intro u rhs hle
      have hmul : dotProduct u x = (1 / z 0) * Finset.sum Finset.univ (fun j => u j * z j.succ) := by
        unfold dotProduct x; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hmul]
      have h1 : Finset.sum Finset.univ (fun j => u j * z j.succ) <= rhs * z 0 := by linarith
      calc (1 / z 0) * Finset.sum Finset.univ (fun j => u j * z j.succ)
          <= (1 / z 0) * (rhs * z 0) :=
            mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr (le_of_lt ht_pos))
        _ = rhs := by field_simp [ne_of_gt ht_pos]
    have hxA : Matrix.mulVec A x <= b := by
      intro i
      have hi : dotProduct (M i.succ.succ) z <= 0 := hz i.succ.succ
      simp only [M, Matrix.of_apply, Fin.cases_succ, dotProduct, Fin.sum_univ_succ,
        Fin.cons_zero, Fin.cons_succ] at hi
      exact hscale (A i) (b i) hi
    have ha_le : dotProduct a x <= beta := by
      have h1 : dotProduct (M (Fin.succ 0)) z <= 0 := hz (Fin.succ 0)
      simp only [M, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, dotProduct, Fin.sum_univ_succ,
        Fin.cons_zero, Fin.cons_succ] at h1
      exact hscale a beta h1
    linarith [hstrict x hxA]
  cases (farkas_homogeneous_iff M e0).mp hhom with
  | intro w hw_all =>
    let lam : Rat := w 0
    let mu : Rat := w (Fin.succ 0)
    let y : Fin m -> Rat := fun i => w i.succ.succ
    have hlam : 0 <= lam := hw_all.1 0
    have hmu : 0 <= mu := hw_all.1 (Fin.succ 0)
    have hy : forall i, 0 <= y i := fun i => hw_all.1 i.succ.succ
    have hcoord0 : -lam - mu * beta - dotProduct y b = 1 := by
      have h0 := congrFun hw_all.2 0
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply,
        Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero, e0] at h0
      have hsum : Finset.sum Finset.univ (fun i : Fin m => (-b i) * w i.succ.succ) = -dotProduct y b := by
        unfold dotProduct y; rw [<- Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum] at h0; linarith
    have hcoordTail : forall j : Fin d, mu * a j + (Matrix.mulVec (Matrix.transpose A) y) j = 0 := by
      intro j
      have hj := congrFun hw_all.2 j.succ
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply,
        Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, Fin.cons_succ, Pi.zero_apply,
        zero_mul, zero_add, e0] at hj
      show mu * a j + Finset.sum Finset.univ (fun i : Fin m => A i j * y i) = 0
      have heq : mu * a j = a j * w (Fin.succ 0) := by ring
      rw [heq]; exact hj
    have hineq_all : forall x : Fin d -> Rat, Matrix.mulVec A x <= b ->
        1 + mu * beta <= mu * dotProduct a x := by
      intro x hx
      have h0 : dotProduct (fun j => mu * a j + (Matrix.mulVec (Matrix.transpose A) y) j) x = 0 := by
        unfold dotProduct; simp [hcoordTail]
      have hsplit : dotProduct (fun j => mu * a j + (Matrix.mulVec (Matrix.transpose A) y) j) x =
          mu * dotProduct a x + dotProduct y (Matrix.mulVec A x) := by
        rw [<- dotProduct_transpose_mulVec]
        unfold dotProduct
        rw [Finset.mul_sum, <- Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit] at h0
      have hyAx : dotProduct y (Matrix.mulVec A x) <= dotProduct y b :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hy i)
      linarith
    have hmu_pos : 0 < mu := by
      cases hne with
      | intro x0 hx0 =>
        have h0 := hineq_all x0 hx0
        by_contra hle
        have hmu0 : mu = 0 := le_antisymm (le_of_not_gt hle) hmu
        rw [hmu0] at h0; linarith
    refine Exists.intro (1 / mu) (And.intro (one_div_pos.mpr hmu_pos) ?_)
    intro x hx
    have hmul := mul_le_mul_of_nonneg_left (hineq_all x hx) (one_div_nonneg.mpr (le_of_lt hmu_pos))
    have hne_mu : Ne mu 0 := ne_of_gt hmu_pos
    have hlhs : (1 / mu) * (1 + mu * beta) = beta + (1 / mu) := by field_simp [hne_mu]; ring
    have hrhs : (1 / mu) * (mu * dotProduct a x) = dotProduct a x := by field_simp [hne_mu]
    linarith

/-- Helper: if a nonempty rational polyhedron `Q` satisfies `beta < a . y` for all `y in Q` with
integer `(a, beta)`, then every `x in gcClosure Q` satisfies `beta + 1 <= a . x`. -/
theorem gcClosure_strict_int_cut {n : Nat} {Q : Set (Fin n -> Rat)}
    (hQ : IsRationalPolyhedron Q) (a : Fin n -> Int) (beta : Int)
    (hstrict : forall y, Membership.mem Q y -> (beta : Rat) < dotProduct (intVecToRat a) y) :
    forall x, Membership.mem (gcClosure Q) x ->
      ((beta + 1 : Int) : Rat) <= dotProduct (intVecToRat a) x := by
  intro x hx
  by_cases hneQ : Q.Nonempty
  . cases hQ with
    | intro m hm =>
      cases hm with
      | intro A hA =>
        cases hA with
        | intro b hQeq =>
          have hneA : exists y0 : Fin n -> Rat, Matrix.mulVec A y0 <= b := by
            cases hneQ with
            | intro y0 hy0 => rw [hQeq] at hy0; exact Exists.intro y0 hy0
          have hstA : forall y : Fin n -> Rat, Matrix.mulVec A y <= b ->
              (beta : Rat) < dotProduct (intVecToRat a) y :=
            fun y hy => hstrict y (by rwa [hQeq])
          cases farkas_strict_pos_gap A b (intVecToRat a) (beta : Rat) hneA hstA with
          | intro eps heps =>
            have hcut := hx a ((beta : Rat) + eps) (fun y hy => heps.2 y (by rwa [hQeq] at hy))
            have hlt : (beta : Rat) < (Int.ceil ((beta : Rat) + eps) : Rat) :=
              lt_of_lt_of_le (by linarith [heps.1]) (Int.le_ceil _)
            have hltI : beta < Int.ceil ((beta : Rat) + eps) := by exact_mod_cast hlt
            have hgeI : beta + 1 <= Int.ceil ((beta : Rat) + eps) := by omega
            have hgeQ : ((beta + 1 : Int) : Rat) <= (Int.ceil ((beta : Rat) + eps) : Rat) := by
              exact_mod_cast hgeI
            linarith
  . rw [Set.not_nonempty_iff_eq_empty.mp hneQ, gcClosure_empty] at hx
    exact False.elim hx

/-- **Inline Face Invariance (`[CCZ14] Lem. 5.17`).** For any rational polyhedron `R` and any
integer inequality `a . x >= beta` valid on `R`, the Chvatal-Gomory closure commutes with taking
the exposed face `{x in R | a . x = beta}`. -/
theorem face_invariance_step {n : Nat} {R : Set (Fin n -> Rat)}
    (hR : IsRationalPolyhedron R) (a : Fin n -> Int) (beta : Int)
    (hvalid : forall x, Membership.mem R x -> (beta : Rat) <= dotProduct (intVecToRat a) x) :
    gcClosure (Inter.inter R {x | dotProduct (intVecToRat a) x = (beta : Rat)}) =
      Inter.inter (gcClosure R) {x | dotProduct (intVecToRat a) x = (beta : Rat)} := by
  ext x
  constructor
  . intro hx
    refine And.intro (gcClosure_mono Set.inter_subset_left hx) ?_
    have hlo := hx a (beta : Rat) (fun y hy => le_of_eq hy.2.symm)
    have hneg : intVecToRat (-a) = -intVecToRat a := by funext j; unfold intVecToRat; simp
    have hhi := hx (-a) (-(beta : Rat)) (fun y hy => by rw [hneg, neg_dotProduct, hy.2])
    rw [hneg, neg_dotProduct] at hhi
    rw [Int.ceil_intCast] at hlo
    have hc2 : Int.ceil (-(beta : Rat)) = -beta := by rw [<- Int.cast_neg, Int.ceil_intCast]
    rw [hc2] at hhi; push_cast at hhi
    show dotProduct (intVecToRat a) x = (beta : Rat); linarith
  . intro hx c d hd
    by_cases hneF : (Inter.inter R {y | dotProduct (intVecToRat a) y = (beta : Rat)}).Nonempty
    . cases hR with
      | intro m hm =>
        cases hm with
        | intro A hA =>
          cases hA with
          | intro b hReq =>
            let A' : Matrix (Fin (m + 1)) (Fin n) Rat :=
              Matrix.of fun r => Fin.cases (intVecToRat a) (fun i j => A i j) r
            let b' : Fin (m + 1) -> Rat := Fin.cases (beta : Rat) b
            have hA0 : A' 0 = intVecToRat a := by
              funext j; change Fin.cases (intVecToRat a) (fun i j => A i j) 0 j = intVecToRat a j
              rw [Fin.cases_zero]
            have hAs : forall i : Fin m, A' i.succ = A i := by
              intro i; funext j; change Fin.cases (intVecToRat a) (fun i j => A i j) i.succ j = A i j
              rw [Fin.cases_succ]
            have hface_eq : forall y : Fin n -> Rat,
                Matrix.mulVec A' y <= b' <->
                  Membership.mem (Inter.inter R {z | dotProduct (intVecToRat a) z = (beta : Rat)}) y := by
              intro y; rw [hReq]
              constructor
              . intro hy
                have hyR : Matrix.mulVec A y <= b := fun i => by
                  have hi : dotProduct (A' i.succ) y <= b' i.succ := hy i.succ
                  rw [hAs] at hi; exact hi
                have hya : dotProduct (intVecToRat a) y <= (beta : Rat) := by
                  have h0 : dotProduct (A' 0) y <= b' 0 := hy 0
                  rw [hA0] at h0; exact h0
                exact And.intro hyR (le_antisymm hya (hvalid y (by rwa [hReq])))
              . intro hy r
                refine Fin.cases ?_ (fun i => ?_) r
                . show dotProduct (A' 0) y <= b' 0; rw [hA0]; exact le_of_eq hy.2
                . show dotProduct (A' i.succ) y <= b' i.succ; rw [hAs]; exact hy.1 i
            have hne' : exists y0 : Fin n -> Rat, Matrix.mulVec A' y0 <= b' := by
              cases hneF with
              | intro y0 hy0 => exact Exists.intro y0 ((hface_eq y0).mpr hy0)
            have himp : forall y : Fin n -> Rat, Matrix.mulVec A' y <= b' ->
                dotProduct (-intVecToRat c) y <= -d := by
              intro y hy; rw [neg_dotProduct]; linarith [hd y ((hface_eq y).mp hy)]
            cases (farkas_affine_iff A' b' (-intVecToRat c) (-d) hne').mp himp with
            | intro w hw =>
              let mu : Rat := w 0
              let yv : Fin m -> Rat := fun i => w i.succ
              let M : Int := Int.ceil mu
              have hM_ge : mu <= (M : Rat) := Int.le_ceil mu
              let c' : Fin n -> Int := fun j => c j + M * a j
              have hc'_dot : forall z, dotProduct (intVecToRat c') z =
                  dotProduct (intVecToRat c) z + (M : Rat) * dotProduct (intVecToRat a) z := by
                intro z; unfold dotProduct intVecToRat c'
                rw [Finset.mul_sum, <- Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun j _ => by push_cast; ring
              have hc'_valid : forall z, Membership.mem R z ->
                  d + ((M * beta : Int) : Rat) <= dotProduct (intVecToRat c') z := by
                intro z hz
                have hzA : Matrix.mulVec A z <= b := by rwa [hReq] at hz
                have hcz : -dotProduct (intVecToRat c) z =
                    mu * dotProduct (intVecToRat a) z + dotProduct yv (Matrix.mulVec A z) := by
                  have h1 : dotProduct (-intVecToRat c) z = dotProduct w (Matrix.mulVec A' z) := by
                    rw [<- hw.2.1, dotProduct_transpose_mulVec]
                  rw [neg_dotProduct] at h1; rw [h1]
                  unfold dotProduct; rw [Fin.sum_univ_succ]; rfl
                have hwb : mu * (beta : Rat) + dotProduct yv b <= -d := by
                  have h2 := hw.2.2; unfold dotProduct at h2; rw [Fin.sum_univ_succ] at h2; exact h2
                have hyAz : dotProduct yv (Matrix.mulVec A z) <= dotProduct yv b :=
                  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hzA i) (hw.1 i.succ)
                have hM_mul := mul_le_mul_of_nonneg_left (hvalid z hz) (by linarith : 0 <= (M : Rat) - mu)
                rw [hc'_dot z]; push_cast; linarith
              have hx' := hx.1 c' (d + ((M * beta : Int) : Rat)) hc'_valid
              rw [hc'_dot x, hx.2, Int.ceil_add_intCast] at hx'
              push_cast at hx'; linarith
    . exfalso
      have hstrict : forall y, Membership.mem R y -> (beta : Rat) < dotProduct (intVecToRat a) y :=
        fun y hy => lt_of_le_of_ne (hvalid y hy) (fun heq => hneF (Exists.intro y (And.intro hy heq.symm)))
      have hcut := gcClosure_strict_int_cut hR a beta hstrict x hx.1
      rw [hx.2] at hcut; push_cast at hcut; linarith

/-- Integer normal vector exposing `cubeFace I J` as a single face of `unitCube n`. -/
def cubeFaceNormal {n : Nat} (I J : Finset (Fin n)) : Fin n -> Int :=
  signedNormalInt (fun _ => 1) I J

/-- On `unitCube n`, `cubeFaceNormal I J` satisfies `-(|J|) <= a . x`, with equality iff
`x in cubeFace I J`. -/
theorem cubeFace_eq_exposed_face {n : Nat} {I J : Finset (Fin n)} (hdisj : Disjoint I J) :
    (forall x, Membership.mem (unitCube n) x ->
      (-(J.card : Int) : Rat) <= dotProduct (intVecToRat (cubeFaceNormal I J)) x) /\
    (forall x, Membership.mem (unitCube n) x ->
      (Membership.mem (cubeFace I J) x <->
        dotProduct (intVecToRat (cubeFaceNormal I J)) x = (-(J.card : Int) : Rat))) := by
  have hform : forall x, signedForm (fun _ => (1 : Rat)) I J x =
      dotProduct (intVecToRat (cubeFaceNormal I J)) x + (J.card : Rat) := by
    intro x; unfold cubeFaceNormal; rw [intVecToRat_signedNormalInt]
    simpa using signedForm_eq_dotProduct_add (fun _ => (1 : Rat)) hdisj x
  have hnn1 : forall x, Membership.mem (unitCube n) x ->
      0 <= Finset.sum I (fun i => (1 : Rat) * x i) :=
    fun x hx => Finset.sum_nonneg fun i _ => by rw [one_mul]; exact (hx i).1
  have hnn2 : forall x, Membership.mem (unitCube n) x ->
      0 <= Finset.sum J (fun j => (1 : Rat) * (1 - x j)) :=
    fun x hx => Finset.sum_nonneg fun j _ => by rw [one_mul]; linarith [(hx j).2]
  constructor
  . intro x hx
    have h1 := add_nonneg (hnn1 x hx) (hnn2 x hx)
    have h2 := hform x; unfold signedForm at h2; push_cast; linarith
  . intro x hx
    have h2 := hform x
    constructor
    . intro hcf
      have s1 : Finset.sum I (fun i => (1 : Rat) * x i) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hcf.2.1 i hi, mul_zero]
      have s2 : Finset.sum J (fun j => (1 : Rat) * (1 - x j)) = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hcf.2.2 j hj]; ring
      unfold signedForm at h2; rw [s1, s2, add_zero] at h2; push_cast; linarith
    . intro heq
      have h0 : Finset.sum I (fun i => (1 : Rat) * x i) + Finset.sum J (fun j => (1 : Rat) * (1 - x j)) = 0 := by
        unfold signedForm at h2; push_cast at heq; linarith
      have s1_0 : Finset.sum I (fun i => (1 : Rat) * x i) = 0 := by linarith [hnn1 x hx, hnn2 x hx]
      have s2_0 : Finset.sum J (fun j => (1 : Rat) * (1 - x j)) = 0 := by linarith [hnn1 x hx, hnn2 x hx]
      refine And.intro hx (And.intro ?_ ?_)
      . intro i hi
        have hmem := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by rw [one_mul]; exact (hx k).1)).mp s1_0 i hi
        linarith
      . intro j hj
        have hmem := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by rw [one_mul]; linarith [(hx k).2])).mp s2_0 j hj
        linarith

/-- Intersecting a rational polyhedron inside `unitCube n` with `cubeFace I J` stays rational. -/
theorem isRationalPolyhedron_inter_cubeFace {n : Nat} {R : Set (Fin n -> Rat)}
    (hR : IsRationalPolyhedron R) (hRsub : Set.Subset R (unitCube n))
    {I J : Finset (Fin n)} (hdisj : Disjoint I J) :
    IsRationalPolyhedron (Inter.inter R (cubeFace I J)) := by
  have hface := (cubeFace_eq_exposed_face hdisj).2
  have heq : Inter.inter R (cubeFace I J) =
      Inter.inter R {x | dotProduct (intVecToRat (cubeFaceNormal I J)) x = (-(J.card : Int) : Rat)} := by
    ext x
    exact Iff.intro
      (fun hx => And.intro hx.1 ((hface x (hRsub hx.1)).mp hx.2))
      (fun hx => And.intro hx.1 ((hface x (hRsub hx.1)).mpr hx.2))
  rw [heq]
  exact isRationalPolyhedron_inter_eq hR (intVecToRat (cubeFaceNormal I J)) (-(J.card : Int) : Rat)

end FaceInvariance

/-! ## Section 4: Dual-BFS Pivot Reduction, Lemma 5, and Inline Schrijver Polyhedrality -/

section Lemma5AndSchrijver

/-- The `l_inf` norm of an integer matrix `A : Matrix (Fin m) (Fin n) Int`. -/
def matLinfNormInt {m n : Nat} (A : Matrix (Fin m) (Fin n) Int) : Nat :=
  Finset.sup Finset.univ (fun i : Fin m => Finset.sup Finset.univ (fun j : Fin n => (A i j).natAbs))

/-- Every entry of `A` has `natAbs` bounded by `matLinfNormInt A`. -/
theorem natAbs_le_matLinfNormInt {m n : Nat} (A : Matrix (Fin m) (Fin n) Int)
    (i : Fin m) (j : Fin n) :
    (A i j).natAbs <= matLinfNormInt A := by
  unfold matLinfNormInt
  exact le_trans
    (Finset.le_sup (f := fun c : Fin n => (A i c).natAbs) (Finset.mem_univ j))
    (Finset.le_sup (f := fun r : Fin m => Finset.sup Finset.univ (fun c : Fin n => (A r c).natAbs))
      (Finset.mem_univ i))

/-- `matLinfNormInt A <= M` iff every entry satisfies `(A i j).natAbs <= M`. -/
theorem matLinfNormInt_le_iff {m n : Nat} (A : Matrix (Fin m) (Fin n) Int) (M : Nat) :
    matLinfNormInt A <= M <-> forall (i : Fin m) (j : Fin n), (A i j).natAbs <= M :=
  Iff.intro (fun h i j => le_trans (natAbs_le_matLinfNormInt A i j) h)
    (fun h => Finset.sup_le fun i _ => Finset.sup_le fun j _ => h i j)

/-- Helper for dual-LP BFS pivoting: if `P = {x | A x >= b}` is nonempty and `v in ker(A^T)` has
`v . b > 0`, then `v` must have a strictly negative entry. -/
theorem ker_pos_rhs_has_neg_entry {m n : Nat} (A : Matrix (Fin m) (Fin n) Rat) (b : Fin m -> Rat)
    (hne : exists x0 : Fin n -> Rat, forall i : Fin m, b i <= dotProduct (A i) x0)
    (v : Fin m -> Rat) (hker : Matrix.mulVec (Matrix.transpose A) v = 0)
    (hpos : 0 < dotProduct v b) :
    exists i : Fin m, v i < 0 := by
  by_contra hno
  have hall : forall i, 0 <= v i := fun i => le_of_not_gt (fun hlt => hno (Exists.intro i hlt))
  cases hne with
  | intro x0 hx0 =>
    have htrans := dotProduct_transpose_mulVec A v x0
    rw [hker, zero_dotProduct] at htrans
    have hle0 : dotProduct v b <= dotProduct v (Matrix.mulVec A x0) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx0 i) (hall i)
    linarith

/-- **Dual-LP BFS Pivot Reduction (`[BFHW16-E2]`):** Given a nonempty system
`P = {x | forall i, b_i <= A_i . x}` and any nonnegative dual multiplier `lam : Fin m -> Rat` with
`A^T *v lam = c` and `lam . b >= d`, there exists a nonnegative multiplier `lam'` supported on at
most `n` rows (`|supp(lam')| <= n`) with `A^T *v lam' = c` and `lam' . b >= d`. -/
theorem dual_bfs_support_reduction {m n : Nat} (A : Matrix (Fin m) (Fin n) Rat) (b : Fin m -> Rat)
    (c : Fin n -> Rat) (d : Rat)
    (hne : exists x0 : Fin n -> Rat, forall i : Fin m, b i <= dotProduct (A i) x0)
    (lam : Fin m -> Rat) (hlam_nn : forall i, 0 <= lam i)
    (hlam_eq : Matrix.mulVec (Matrix.transpose A) lam = c)
    (hlam_rhs : d <= dotProduct lam b) :
    exists lam' : Fin m -> Rat,
      (forall i, 0 <= lam' i) /\
      (Finset.univ.filter (fun i : Fin m => Ne (lam' i) 0)).card <= n /\
      Matrix.mulVec (Matrix.transpose A) lam' = c /\
      d <= dotProduct lam' b := by
  classical
  suffices hrec : forall k : Nat, forall lam : Fin m -> Rat,
      (Finset.univ.filter (fun i : Fin m => Ne (lam i) 0)).card = k ->
      (forall i, 0 <= lam i) ->
      Matrix.mulVec (Matrix.transpose A) lam = c ->
      d <= dotProduct lam b ->
      exists lam' : Fin m -> Rat,
        (forall i, 0 <= lam' i) /\
        (Finset.univ.filter (fun i : Fin m => Ne (lam' i) 0)).card <= n /\
        Matrix.mulVec (Matrix.transpose A) lam' = c /\
        d <= dotProduct lam' b by
    exact hrec _ lam rfl hlam_nn hlam_eq hlam_rhs
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro lam hcard hnn heq hrhs
    by_cases hle : k <= n
    . exact Exists.intro lam (And.intro hnn (And.intro (by omega) (And.intro heq hrhs)))
    . let S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => Ne (lam i) 0)
      have hS_gt : n < S.card := by change n < (Finset.univ.filter (fun i : Fin m => Ne (lam i) 0)).card; omega
      have hnot_li : Not (LinearIndependent Rat (fun idx : S => A idx.1)) := by
        intro hli
        have hle_fin := LinearIndependent.fintype_card_le_finrank hli
        simp only [Fintype.card_coe, Module.finrank_fin_fun] at hle_fin
        omega
      rw [Fintype.not_linearIndependent_iff] at hnot_li
      cases hnot_li with
      | intro g hg =>
        cases hg.2 with
        | intro idx0 hidx0 =>
          let v0 : Fin m -> Rat := fun i => if h : Membership.mem S i then g (Subtype.mk i h) else 0
          have hv0_supp : forall i, Not (Membership.mem S i) -> v0 i = 0 := by
            intro i hi; unfold v0; simp [hi]
          have hv0_ker : Matrix.mulVec (Matrix.transpose A) v0 = 0 := by
            funext j
            show Finset.sum Finset.univ (fun i : Fin m => A i j * v0 i) = 0
            have h1 : Finset.sum Finset.univ (fun i : Fin m => A i j * v0 i) =
                Finset.sum S (fun i => A i j * v0 i) := by
              symm; refine Finset.sum_subset (Finset.subset_univ S) ?_
              intro i _ hi; rw [hv0_supp i hi, mul_zero]
            have h2 : Finset.sum S (fun i => A i j * v0 i) =
                Finset.sum Finset.univ (fun idx : S => g idx * A idx.1 j) := by
              rw [<- Finset.sum_attach S (fun i => A i j * v0 i)]
              refine Finset.sum_congr rfl fun idx _ => ?_
              unfold v0; simp only [idx.2, dite_true]; ring
            rw [h1, h2]
            simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg.1 j
          have hv0_ne : Ne (v0 idx0.1) 0 := by unfold v0; simp only [idx0.2, dite_true]; exact hidx0
          have hv_exists : exists v : Fin m -> Rat,
              (forall i, Not (Membership.mem S i) -> v i = 0) /\
              Matrix.mulVec (Matrix.transpose A) v = 0 /\
              0 <= dotProduct v b /\
              exists i : Fin m, v i < 0 := by
            rcases lt_trichotomy 0 (dotProduct v0 b) with hpos | hzero | hneg
            . exact Exists.intro v0 (And.intro hv0_supp (And.intro hv0_ker
                (And.intro (le_of_lt hpos) (ker_pos_rhs_has_neg_entry A b hne v0 hv0_ker hpos))))
            . by_cases hneg_i : exists i : Fin m, v0 i < 0
              . exact Exists.intro v0 (And.intro hv0_supp (And.intro hv0_ker (And.intro (by linarith) hneg_i)))
              . refine Exists.intro (-v0) (And.intro (fun i hi => by simp [hv0_supp i hi])
                  (And.intro (by rw [Matrix.mulVec_neg, hv0_ker, neg_zero])
                  (And.intro (by rw [neg_dotProduct]; linarith) ?_)))
                have hge : 0 <= v0 idx0.1 := le_of_not_gt (fun hlt => hneg_i (Exists.intro idx0.1 hlt))
                have hgt : 0 < v0 idx0.1 := lt_of_le_of_ne hge (Ne.symm hv0_ne)
                exact Exists.intro idx0.1 (by simp; linarith)
            . have hker_neg : Matrix.mulVec (Matrix.transpose A) (-v0) = 0 := by
                rw [Matrix.mulVec_neg, hv0_ker, neg_zero]
              have hpos_neg : 0 < dotProduct (-v0) b := by rw [neg_dotProduct]; linarith
              exact Exists.intro (-v0) (And.intro (fun i hi => by simp [hv0_supp i hi])
                (And.intro hker_neg (And.intro (le_of_lt hpos_neg)
                  (ker_pos_rhs_has_neg_entry A b hne (-v0) hker_neg hpos_neg))))
          cases hv_exists with
          | intro v hv =>
            let Neg : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => v i < 0)
            have hNeg_ne : Neg.Nonempty := by
              cases hv.2.2.2 with
              | intro i0 hi0 => exact Exists.intro i0 (Finset.mem_filter.mpr (And.intro (Finset.mem_univ i0) hi0))
            cases Finset.exists_min_image Neg (fun i => lam i / (-v i)) hNeg_ne with
            | intro iStar hiStar =>
              have hiStar_v : v iStar < 0 := (Finset.mem_filter.mp hiStar.1).2
              have hiStar_S : Membership.mem S iStar := by
                by_contra hnotS; linarith [hv.1 iStar hnotS]
              have hiStar_lam_pos : 0 < lam iStar :=
                lt_of_le_of_ne (hnn iStar) (Ne.symm (Finset.mem_filter.mp hiStar_S).2)
              let t : Rat := lam iStar / (-v iStar)
              have ht_pos : 0 < t := div_pos hiStar_lam_pos (by linarith)
              let lam1 : Fin m -> Rat := fun i => lam i + t * v i
              have hlam1_nn : forall i, 0 <= lam1 i := by
                intro i; unfold lam1
                by_cases hvi : v i < 0
                . have htle : t <= lam i / (-v i) :=
                    hiStar.2 i (Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) hvi))
                  have hpos_nv : 0 < -v i := by linarith
                  have h1 := mul_le_mul_of_nonneg_right htle (le_of_lt hpos_nv)
                  have h2 : lam i / (-v i) * (-v i) = lam i := by field_simp [ne_of_lt hvi]
                  linarith
                . exact add_nonneg (hnn i) (mul_nonneg (le_of_lt ht_pos) (le_of_not_gt hvi))
              have hadd : lam1 = lam + HSMul.hSMul t v := by funext i; rfl
              have hlam1_eq : Matrix.mulVec (Matrix.transpose A) lam1 = c := by
                rw [hadd, Matrix.mulVec_add, Matrix.mulVec_smul, heq, hv.2.1, smul_zero, add_zero]
              have hlam1_rhs : d <= dotProduct lam1 b := by
                rw [hadd, add_dotProduct, smul_dotProduct, smul_eq_mul]
                linarith [mul_nonneg (le_of_lt ht_pos) hv.2.2.1]
              have hlam1_iStar : lam1 iStar = 0 := by
                unfold lam1 t
                have hne_v : Ne (v iStar) 0 := ne_of_lt hiStar_v
                field_simp [hne_v]; ring
              have hsub : LE.le (Finset.univ.filter (fun i : Fin m => Ne (lam1 i) 0)) S := by
                intro i hi
                have hne1 := (Finset.mem_filter.mp hi).2
                by_contra hnotS
                have hlam0 : lam i = 0 := by
                  by_contra hne0
                  exact hnotS (Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) hne0))
                exact hne1 (by unfold lam1; rw [hlam0, hv.1 i hnotS]; ring)
              have hstrict_sub : LT.lt (Finset.univ.filter (fun i : Fin m => Ne (lam1 i) 0)) S := by
                rw [Finset.ssubset_iff_subset_ne]
                refine And.intro hsub fun heqS => ?_
                have hmem : Membership.mem (Finset.univ.filter (fun i : Fin m => Ne (lam1 i) 0)) iStar := by
                  rw [heqS]; exact hiStar_S
                exact (Finset.mem_filter.mp hmem).2 hlam1_iStar
              have hlt_card : (Finset.univ.filter (fun i : Fin m => Ne (lam1 i) 0)).card < k := by
                rw [<- hcard]; exact Finset.card_lt_card hstrict_sub
              exact ih _ hlt_card lam1 rfl hlam1_nn hlam1_eq hlam1_rhs

/-- Any nonempty predicate on `Int` bounded above by `U` attains a maximum element. -/
theorem exists_max_int_of_bddAbove {Q : Int -> Prop} (hne : exists z, Q z)
    (hbdd : exists U : Int, forall z, Q z -> z <= U) :
    exists zMax : Int, Q zMax /\ forall z, Q z -> z <= zMax := by
  classical
  cases hne with
  | intro z0 hz0 =>
    cases hbdd with
    | intro U hU =>
      suffices h : forall g : Nat, forall lo : Int,
          Q lo -> (forall z, Q z -> z <= lo + (g : Int)) ->
          exists zMax : Int, Q zMax /\ forall z, Q z -> z <= zMax by
        refine h (U - z0).toNat z0 hz0 fun z hz => ?_
        have hzU := hU z hz; have hz0U := hU z0 hz0; omega
      intro g
      induction g with
      | zero =>
        intro lo hlo hle
        exact Exists.intro lo (And.intro hlo (fun z hz => by have h1 := hle z hz; omega))
      | succ g ih =>
        intro lo hlo hle
        by_cases htop : Q (lo + ((g + 1 : Nat) : Int))
        . exact Exists.intro (lo + ((g + 1 : Nat) : Int)) (And.intro htop hle)
        . refine ih lo hlo fun z hz => ?_
          have h1 := hle z hz
          have hne_top : Ne z (lo + ((g + 1 : Nat) : Int)) := fun heq => htop (Eq.subst heq hz)
          omega

/-- **Lemma 5 (`[BFHW16-E2]` + Inline Schrijver Polyhedrality):** For any integer system
`P = {x | forall i, b_i <= A_i . x}`, its first Chvatal-Gomory closure `gcClosure P` is again a
rational polyhedron described by an integer system `{x | forall i, c_i <= B_i . x}` with
`matLinfNormInt B <= n * matLinfNormInt A`. -/
theorem lemma5_chvatal_closure_linf_bound {m n : Nat}
    (A : Matrix (Fin m) (Fin n) Int) (b : Fin m -> Int) :
    let P : Set (Fin n -> Rat) :=
      {x | forall i : Fin m, (b i : Rat) <= dotProduct (intVecToRat (A i)) x}
    exists (m' : Nat) (B : Matrix (Fin m') (Fin n) Int) (c : Fin m' -> Int),
      gcClosure P = {x | forall i : Fin m', (c i : Rat) <= dotProduct (intVecToRat (B i)) x} /\
      matLinfNormInt B <= n * matLinfNormInt A := by
  classical
  intro P
  let M : Nat := matLinfNormInt A
  by_cases hne : P.Nonempty
  . by_cases hn0 : n = 0
    . subst hn0
      let B0 : Matrix (Fin 0) (Fin 0) Int := Matrix.of fun i => i.elim0
      refine Exists.intro 0 (Exists.intro B0 (Exists.intro (fun i => i.elim0) ?_))
      constructor
      . ext x
        simp only [Set.mem_ofPred_eq, IsEmpty.forall_iff, iff_true]
        intro c d hd
        cases hne with
        | intro x0 hx0 =>
          have hx_eq : x = x0 := funext fun i => i.elim0
          have hd0 := hd x0 hx0
          have hdot0 : dotProduct (intVecToRat c) x0 = 0 := by unfold dotProduct; simp
          rw [hdot0] at hd0; rw [hx_eq, hdot0]
          exact_mod_cast (Int.ceil_le.mpr (by simpa using hd0))
      . rw [matLinfNormInt_le_iff]; intro i; exact i.elim0
    . have hn_pos : 1 <= n := Nat.pos_of_ne_zero hn0
      cases hne with
      | intro x0 hx0 =>
        let K : Nat := n * M
        let BoxIcc : Finset Int := Finset.Icc (-(K : Int)) (K : Int)
        let Box : Finset (Fin n -> Int) := Fintype.piFinset (fun _ : Fin n => BoxIcc)
        have hmem_Box : forall u : Fin n -> Int,
            Membership.mem Box u <-> forall j : Fin n, (u j).natAbs <= K := by
          intro u; simp only [Box, Fintype.mem_piFinset, BoxIcc, Finset.mem_Icc]
          exact Iff.intro (fun h j => by have hj := h j; omega) (fun h j => by have hj := h j; omega)
        let hasLB : (Fin n -> Int) -> Prop :=
          fun u => exists d : Rat, forall y, Membership.mem P y -> d <= dotProduct (intVecToRat u) y
        let Active : Finset (Fin n -> Int) := Box.filter hasLB
        have hmax_ex : forall u : Active, exists kMax : Int,
            (exists d : Rat, (forall y, Membership.mem P y -> d <= dotProduct (intVecToRat u.1) y) /\
              Int.ceil d = kMax) /\
            (forall d : Rat, (forall y, Membership.mem P y -> d <= dotProduct (intVecToRat u.1) y) ->
              Int.ceil d <= kMax) := by
          intro u
          have huLB : hasLB u.1 := (Finset.mem_filter.mp u.2).2
          have hneZ : exists z : Int, exists d : Rat,
              (forall y, Membership.mem P y -> d <= dotProduct (intVecToRat u.1) y) /\ Int.ceil d = z := by
            cases huLB with
            | intro d hd => exact Exists.intro (Int.ceil d) (Exists.intro d (And.intro hd rfl))
          have hbddZ : exists U : Int, forall z : Int,
              (exists d : Rat, (forall y, Membership.mem P y -> d <= dotProduct (intVecToRat u.1) y) /\
                Int.ceil d = z) -> z <= U := by
            refine Exists.intro (Int.ceil (dotProduct (intVecToRat u.1) x0)) fun z hz => ?_
            cases hz with
            | intro d hd => rw [<- hd.2]; exact Int.ceil_mono (hd.1 x0 hx0)
          cases exists_max_int_of_bddAbove hneZ hbddZ with
          | intro kMax hk =>
            exact Exists.intro kMax (And.intro hk.1 (fun d hd => hk.2 (Int.ceil d) (Exists.intro d (And.intro hd rfl))))
        choose kMax hkMax_wit hkMax_ge using hmax_ex
        let e : Equiv (Fin Active.card) Active := Active.equivFin.symm
        let B : Matrix (Fin Active.card) (Fin n) Int := fun r => (e r).1
        let c : Fin Active.card -> Int := fun r => kMax (e r)
        refine Exists.intro Active.card (Exists.intro B (Exists.intro c ?_))
        constructor
        . ext x
          constructor
          . intro hx r
            cases hkMax_wit (e r) with
            | intro d hd =>
              have hcut := hx (e r).1 d hd.1
              rw [hd.2] at hcut; exact hcut
          . intro hx
            have hxP : Membership.mem P x := by
              intro i
              have hi_box : Membership.mem Box (A i) := by
                rw [hmem_Box]; intro j
                exact le_trans (natAbs_le_matLinfNormInt A i j) (by simpa using Nat.mul_le_mul_right M hn_pos)
              have hi_act : Membership.mem Active (A i) :=
                Finset.mem_filter.mpr (And.intro hi_box (Exists.intro (b i : Rat) (fun y hy => hy i)))
              let r : Fin Active.card := e.symm (Subtype.mk (A i) hi_act)
              have hre : e r = Subtype.mk (A i) hi_act := e.apply_symm_apply _
              have hge : b i <= c r := by
                have h1 := hkMax_ge (e r) (b i : Rat) (fun y hy => by rw [hre]; exact hy i)
                rwa [Int.ceil_intCast] at h1
              have hr := hx r
              have hBr : B r = A i := by show (e r).1 = A i; rw [hre]
              rw [hBr] at hr
              have hgeQ : (b i : Rat) <= (c r : Rat) := by exact_mod_cast hge
              linarith
            intro c0 d0 hd0
            let AQ : Matrix (Fin m) (Fin n) Rat := Matrix.of fun i j => (A i j : Rat)
            let bQ : Fin m -> Rat := fun i => (b i : Rat)
            have hneQ : exists y0 : Fin n -> Rat, forall i : Fin m, bQ i <= dotProduct (AQ i) y0 :=
              Exists.intro x0 fun i => by simpa [AQ, bQ, intVecToRat, dotProduct] using hx0 i
            have hd0Q : forall y : Fin n -> Rat, (forall i : Fin m, bQ i <= dotProduct (AQ i) y) ->
                d0 <= dotProduct (intVecToRat c0) y :=
              fun y hy => hd0 y fun i => by simpa [AQ, bQ, intVecToRat, dotProduct] using hy i
            cases (farkas_affine_ge_iff AQ bQ (intVecToRat c0) d0 hneQ).mp hd0Q with
            | intro lam0 hlam0 =>
              cases dual_bfs_support_reduction AQ bQ (intVecToRat c0) d0 hneQ lam0
                  hlam0.1 hlam0.2.1 hlam0.2.2 with
              | intro lam hlam =>
                let q : Fin m -> Int := fun i => Int.floor (lam i)
                let f : Fin m -> Rat := fun i => lam i - (q i : Rat)
                have hq_nn : forall i, 0 <= q i := fun i => Int.floor_nonneg.mpr (hlam.1 i)
                have hf_nn : forall i, 0 <= f i := fun i => sub_nonneg.mpr (Int.floor_le (lam i))
                have hf_lt1 : forall i, f i < 1 := fun i => sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (lam i))
                let u : Fin n -> Int := fun j => c0 j - Finset.sum Finset.univ (fun i : Fin m => q i * A i j)
                have hu_eq : intVecToRat u = Matrix.mulVec (Matrix.transpose AQ) f := by
                  funext j
                  have hj := congrFun hlam.2.2.1 j
                  unfold Matrix.mulVec dotProduct at hj
                  unfold intVecToRat u Matrix.mulVec dotProduct
                  simp only [Matrix.transpose_apply, AQ, Matrix.of_apply, intVecToRat] at hj
                  simp only [Matrix.transpose_apply, AQ, Matrix.of_apply]
                  push_cast
                  rw [<- hj, <- Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun i _ => by unfold f; ring
                have hu_box : Membership.mem Box u := by
                  rw [hmem_Box]; intro j
                  let S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => Ne (lam i) 0)
                  have hf_zero : forall i, Not (Membership.mem S i) -> f i = 0 := by
                    intro i hi
                    have hl0 : lam i = 0 := by
                      by_contra hne0; exact hi (Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) hne0))
                    unfold f q; simp [hl0]
                  have hsum_S : (u j : Rat) = Finset.sum S (fun i => (A i j : Rat) * f i) := by
                    have h1 := congrFun hu_eq j
                    unfold intVecToRat Matrix.mulVec dotProduct at h1
                    simp only [Matrix.transpose_apply, AQ, Matrix.of_apply] at h1
                    rw [h1]; symm
                    refine Finset.sum_subset (Finset.subset_univ S) ?_
                    intro i _ hi; rw [hf_zero i hi, mul_zero]
                  have habs : |(u j : Rat)| <= (K : Rat) := by
                    rw [hsum_S]
                    calc |Finset.sum S (fun i => (A i j : Rat) * f i)|
                        <= Finset.sum S (fun i => |(A i j : Rat) * f i|) := Finset.abs_sum_le_sum_abs _ _
                      _ <= Finset.sum S (fun _ => (M : Rat)) := by
                          refine Finset.sum_le_sum fun i _ => ?_
                          rw [abs_mul, abs_of_nonneg (hf_nn i)]
                          have hA : |(A i j : Rat)| <= (M : Rat) := by
                            have hq : ((A i j).natAbs : Rat) <= (M : Rat) := by
                              exact_mod_cast natAbs_le_matLinfNormInt A i j
                            have hi_abs : |(A i j : Rat)| = ((A i j).natAbs : Rat) := by
                              rw [<- Int.cast_abs, Int.abs_eq_natAbs]; rfl
                            linarith
                          calc |(A i j : Rat)| * f i <= (M : Rat) * 1 :=
                                mul_le_mul hA (le_of_lt (hf_lt1 i)) (hf_nn i) (Nat.cast_nonneg M)
                            _ = (M : Rat) := mul_one _
                      _ = (S.card : Rat) * (M : Rat) := by simp
                      _ <= (n : Rat) * (M : Rat) :=
                          mul_le_mul_of_nonneg_right (by exact_mod_cast hlam.2.1) (Nat.cast_nonneg M)
                      _ = (K : Rat) := by unfold K; push_cast; rfl
                  have habs_int : ((u j).natAbs : Rat) = |(u j : Rat)| := by
                    rw [<- Int.cast_abs, Int.abs_eq_natAbs]; rfl
                  rw [<- habs_int] at habs; exact_mod_cast habs
                have hu_valid : forall y, Membership.mem P y ->
                    dotProduct f bQ <= dotProduct (intVecToRat u) y := by
                  intro y hy
                  rw [hu_eq, dotProduct_transpose_mulVec]
                  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hy i) (hf_nn i)
                have hu_act : Membership.mem Active u :=
                  Finset.mem_filter.mpr (And.intro hu_box (Exists.intro (dotProduct f bQ) hu_valid))
                let r : Fin Active.card := e.symm (Subtype.mk u hu_act)
                have hre : e r = Subtype.mk u hu_act := e.apply_symm_apply _
                have hux : (c r : Rat) <= dotProduct (intVecToRat u) x := by
                  have hr := hx r; have hBr : B r = u := by show (e r).1 = u; rw [hre]
                  rwa [hBr] at hr
                have hceil_le : Int.ceil (dotProduct f bQ) <= c r :=
                  hkMax_ge (e r) (dotProduct f bQ) (fun y hy => by rw [hre]; exact hu_valid y hy)
                have hceil_leQ : (Int.ceil (dotProduct f bQ) : Rat) <= (c r : Rat) := by
                  exact_mod_cast hceil_le
                have hqb_int : dotProduct lam bQ =
                    dotProduct f bQ + ((Finset.sum Finset.univ (fun i : Fin m => q i * b i) : Int) : Rat) := by
                  unfold dotProduct f bQ; push_cast; rw [<- Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun i _ => by ring
                have hqx : ((Finset.sum Finset.univ (fun i : Fin m => q i * b i) : Int) : Rat) <=
                    Finset.sum Finset.univ (fun i : Fin m => (q i : Rat) * dotProduct (intVecToRat (A i)) x) := by
                  push_cast
                  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hxP i) (by exact_mod_cast hq_nn i)
                have hcx_split : dotProduct (intVecToRat c0) x =
                    dotProduct (intVecToRat u) x +
                    Finset.sum Finset.univ (fun i : Fin m => (q i : Rat) * dotProduct (intVecToRat (A i)) x) := by
                  unfold dotProduct intVecToRat u
                  simp only [Finset.mul_sum]; rw [Finset.sum_comm, <- Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  push_cast; rw [sub_mul, Finset.sum_mul]
                  have h1 : Finset.sum Finset.univ (fun i : Fin m => (q i : Rat) * (A i j : Rat) * x j) =
                      Finset.sum Finset.univ (fun i : Fin m => (q i : Rat) * ((A i j : Rat) * x j)) :=
                    Finset.sum_congr rfl fun i _ => by ring
                  rw [h1]; ring
                have hceil_d0 : Int.ceil d0 <=
                    Int.ceil (dotProduct f bQ) + Finset.sum Finset.univ (fun i : Fin m => q i * b i) := by
                  calc Int.ceil d0 <= Int.ceil (dotProduct lam bQ) := Int.ceil_mono hlam.2.2.2
                    _ = Int.ceil (dotProduct f bQ +
                          ((Finset.sum Finset.univ (fun i : Fin m => q i * b i) : Int) : Rat)) := by rw [hqb_int]
                    _ = Int.ceil (dotProduct f bQ) + Finset.sum Finset.univ (fun i : Fin m => q i * b i) :=
                        Int.ceil_add_intCast _ _
                have hceil_d0Q : (Int.ceil d0 : Rat) <=
                    (Int.ceil (dotProduct f bQ) : Rat) +
                    ((Finset.sum Finset.univ (fun i : Fin m => q i * b i) : Int) : Rat) := by
                  exact_mod_cast hceil_d0
                linarith
        . rw [matLinfNormInt_le_iff]; intro r j
          exact (hmem_Box (e r).1).mp (Finset.mem_filter.mp (e r).2).1 j
  . have hPempty : P = EmptyCollection.emptyCollection := Set.not_nonempty_iff_eq_empty.mp hne
    refine Exists.intro 1 (Exists.intro 0 (Exists.intro (fun _ => 1) ?_))
    constructor
    . rw [hPempty, gcClosure_empty]
      ext x; simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff]
      intro h; have h0 := h 0
      have hz : dotProduct (intVecToRat ((0 : Matrix (Fin 1) (Fin n) Int) 0)) x = 0 := by
        unfold dotProduct intVecToRat; simp
      rw [hz] at h0; norm_num at h0
    . rw [matLinfNormInt_le_iff]; intro i j; simp

/-- **Inline Schrijver Polyhedrality:** The Chvatal-Gomory closure of any rational polyhedron is
again a rational polyhedron. -/
theorem isRationalPolyhedron_gcClosure {n : Nat} {P : Set (Fin n -> Rat)}
    (hP : IsRationalPolyhedron P) :
    IsRationalPolyhedron (gcClosure P) := by
  cases isRationalPolyhedron_int_ge_form hP with
  | intro m hm =>
    cases hm with
    | intro A hA =>
      cases hA with
      | intro b hPeq =>
        cases lemma5_chvatal_closure_linf_bound A b with
        | intro m' hm' =>
          cases hm' with
          | intro B hB =>
            cases hB with
            | intro c hc =>
              rw [hPeq, hc.1]; exact isRationalPolyhedron_of_int_ge B c

/-- Every iterated Chvatal-Gomory closure `gcClosureIter t P` of a rational polyhedron is rational. -/
theorem isRationalPolyhedron_gcClosureIter {n : Nat} (t : Nat) {P : Set (Fin n -> Rat)}
    (hP : IsRationalPolyhedron P) :
    IsRationalPolyhedron (gcClosureIter t P) := by
  induction t with
  | zero => exact hP
  | succ t ih => exact isRationalPolyhedron_gcClosure ih

/-- Every rational polyhedron is convex over `Rat`. -/
theorem isRationalPolyhedron_convex {n : Nat} {P : Set (Fin n -> Rat)}
    (hP : IsRationalPolyhedron P) :
    Convex Rat P := by
  cases hP with
  | intro m hm =>
    cases hm with
    | intro A hA =>
      cases hA with
      | intro b hPeq =>
        rw [hPeq]
        intro x hx y hy a b0 ha hb0 hab i
        show dotProduct (A i) (HSMul.hSMul a x + HSMul.hSMul b0 y) <= b i
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have h1 := mul_le_mul_of_nonneg_left (hx i) ha
        have h2 := mul_le_mul_of_nonneg_left (hy i) hb0
        calc a * dotProduct (A i) x + b0 * dotProduct (A i) y
            <= a * b i + b0 * b i := add_le_add h1 h2
          _ = (a + b0) * b i := by ring
          _ = b i := by rw [hab, one_mul]

/-- For every rational polyhedron `R`, `integerHull R` is contained in `gcClosureIter t R`. -/
theorem integerHull_subset_gcClosureIter_of_polyhedron {n : Nat} (t : Nat) {R : Set (Fin n -> Rat)}
    (hR : IsRationalPolyhedron R) :
    Set.Subset (integerHull R) (gcClosureIter t R) := by
  induction t with
  | zero =>
    unfold integerHull
    exact convexHull_min Set.inter_subset_left (isRationalPolyhedron_convex hR)
  | succ t ih =>
    have hsub : Set.Subset (Inter.inter R (integerPoints n))
        (Inter.inter (gcClosureIter t R) (integerPoints n)) :=
      fun x hx => And.intro (ih (subset_convexHull Rat _ hx)) hx.2
    exact Set.Subset.trans (convexHull_mono hsub) (integerHull_subset_gcClosure (gcClosureIter t R))

/-- Iterated Chvatal-Gomory closures of a rational polyhedron form a descending chain. -/
theorem gcClosureIter_antitone_of_isRationalPolyhedron {n : Nat} {R : Set (Fin n -> Rat)}
    (hR : IsRationalPolyhedron R) {s t : Nat} (hst : s <= t) :
    Set.Subset (gcClosureIter t R) (gcClosureIter s R) := by
  induction hst with
  | refl => exact Set.Subset.rfl
  | @step k _ ih =>
    exact Set.Subset.trans
      (gcClosure_subset_of_isRationalPolyhedron (isRationalPolyhedron_gcClosureIter k hR)) ih

/-- If `x in gcClosureIter t R` and `x notin integerHull R` for a finite-rank rational polyhedron
`R`, then `t < chvatalRank R`. -/
theorem chvatalRank_gt_of_witness {n : Nat} {R : Set (Fin n -> Rat)}
    (hR : IsRationalPolyhedron R) {t : Nat} {x : Fin n -> Rat}
    (hx_in : Membership.mem (gcClosureIter t R) x)
    (hx_out : Not (Membership.mem (integerHull R) x))
    (hfin : exists k : Nat, gcClosureIter k R = integerHull R) :
    t < chvatalRank R := by
  have hmem : Membership.mem {k : Nat | gcClosureIter k R = integerHull R} (chvatalRank R) :=
    Nat.sInf_mem hfin
  by_contra hle
  have hx_r : Membership.mem (gcClosureIter (chvatalRank R) R) x :=
    gcClosureIter_antitone_of_isRationalPolyhedron hR (le_of_not_gt hle) hx_in
  rw [hmem] at hx_r
  exact hx_out hx_r

/-- Iterated Face Invariance: `gcClosureIter t` commutes with taking an exposed integer face. -/
theorem face_invariance_iter {n : Nat} (t : Nat) {R : Set (Fin n -> Rat)}
    (hR : IsRationalPolyhedron R) (a : Fin n -> Int) (beta : Int)
    (hvalid : forall x, Membership.mem R x -> (beta : Rat) <= dotProduct (intVecToRat a) x) :
    gcClosureIter t (Inter.inter R {x | dotProduct (intVecToRat a) x = (beta : Rat)}) =
      Inter.inter (gcClosureIter t R) {x | dotProduct (intVecToRat a) x = (beta : Rat)} := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [gcClosureIter_succ, gcClosureIter_succ, ih]
    exact face_invariance_step (isRationalPolyhedron_gcClosureIter t hR) a beta
      (fun x hx => hvalid x (gcClosureIter_antitone_of_isRationalPolyhedron hR (Nat.zero_le t) hx))

/-- Iterated Cube-Face Invariance for `R subseteq unitCube n`. -/
theorem cubeFace_invariance_iter {n : Nat} (t : Nat) {R : Set (Fin n -> Rat)}
    (hR : IsRationalPolyhedron R) (hRsub : Set.Subset R (unitCube n))
    {I J : Finset (Fin n)} (hdisj : Disjoint I J) :
    gcClosureIter t (Inter.inter R (cubeFace I J)) =
      Inter.inter (gcClosureIter t R) (cubeFace I J) := by
  have hface := cubeFace_eq_exposed_face hdisj
  have heqR : Inter.inter R (cubeFace I J) =
      Inter.inter R {x | dotProduct (intVecToRat (cubeFaceNormal I J)) x = (-(J.card : Int) : Rat)} := by
    ext x
    exact Iff.intro (fun hx => And.intro hx.1 ((hface.2 x (hRsub hx.1)).mp hx.2))
      (fun hx => And.intro hx.1 ((hface.2 x (hRsub hx.1)).mpr hx.2))
  have hsubt := gcClosureIter_antitone_of_isRationalPolyhedron hR (Nat.zero_le t)
  have heqRt : Inter.inter (gcClosureIter t R) (cubeFace I J) =
      Inter.inter (gcClosureIter t R)
        {x | dotProduct (intVecToRat (cubeFaceNormal I J)) x = (-(J.card : Int) : Rat)} := by
    ext x
    exact Iff.intro (fun hx => And.intro hx.1 ((hface.2 x (hRsub (hsubt hx.1))).mp hx.2))
      (fun hx => And.intro hx.1 ((hface.2 x (hRsub (hsubt hx.1))).mpr hx.2))
  rw [heqR, heqRt]
  exact face_invariance_iter t hR (cubeFaceNormal I J) (-(J.card : Int))
    (fun x hx => hface.1 x (hRsub hx))

end Lemma5AndSchrijver

/-! ## Section 5: Inline Empty-Face Termination (`[ES03] Lem. 2.2`) and Lemma 10 -/

section EmptyFaceAndLemma10

/-- **Inline Empty-Face Termination (`[ES03] Lem. 2.2`).** If `R` is a rational polyhedron inside
the cube face `cubeFace I J` (of dimension `k = n - (|I| + |J|)`) containing no `0/1` vertex,
then `gcClosureIter k R = empty`. -/
theorem empty_cubeFace_termination {n : Nat} :
    forall (k : Nat) (I J : Finset (Fin n)) (R : Set (Fin n -> Rat)),
      Disjoint I J ->
      n - (I.card + J.card) = k ->
      IsRationalPolyhedron R ->
      Set.Subset R (cubeFace I J) ->
      Inter.inter R (cubeVertices n) = EmptyCollection.emptyCollection ->
      gcClosureIter k R = EmptyCollection.emptyCollection := by
  intro k
  induction k with
  | zero =>
    intro I J R hdisj hdim _ hRsub hempty
    have hcard_union : (Union.union I J).card = n := by
      have hle : (Union.union I J).card <= n := by simpa using Finset.card_le_univ (Union.union I J)
      rw [Finset.card_union_of_disjoint hdisj] at hle
      rw [Finset.card_union_of_disjoint hdisj]; omega
    have hunion : Union.union I J = Finset.univ :=
      Finset.eq_univ_of_card (Union.union I J) (by simpa using hcard_union)
    ext x; simp only [gcClosureIter_zero, Set.mem_empty_iff_false, iff_false]
    intro hx
    have h01 : Membership.mem (cubeVertices n) x := by
      intro i
      have hmem : Membership.mem (Union.union I J) i := by rw [hunion]; exact Finset.mem_univ i
      rcases Finset.mem_union.mp hmem with hi | hj
      . left; exact (hRsub hx).2.1 i hi
      . right; exact (hRsub hx).2.2 i hj
    have hmemE : Membership.mem (Inter.inter R (cubeVertices n)) x := And.intro hx h01
    rw [hempty] at hmemE; exact hmemE
  | succ k ih =>
    intro I J R hdisj hdim hR hRsub hempty
    have hcard_lt : (Union.union I J).card < n := by rw [Finset.card_union_of_disjoint hdisj]; omega
    have hne_univ : Ne (Union.union I J) Finset.univ := by
      intro heq; rw [heq, Finset.card_univ, Fintype.card_fin] at hcard_lt; omega
    have hss : LT.lt (Union.union I J) Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr (And.intro (Finset.subset_univ _) hne_univ)
    cases Finset.exists_of_ssubset hss with
    | intro idx hidx =>
      have hnotI : Not (Membership.mem I idx) := fun h => hidx.2 (Finset.mem_union_left J h)
      have hnotJ : Not (Membership.mem J idx) := fun h => hidx.2 (Finset.mem_union_right I h)
      let eIdx : Fin n -> Int := fun j => if j = idx then 1 else 0
      have hdot_eIdx : forall x : Fin n -> Rat, dotProduct (intVecToRat eIdx) x = x idx := by
        intro x; unfold dotProduct intVecToRat eIdx
        rw [Finset.sum_eq_single idx]
        . simp
        . intro j _ hne; simp [hne]
        . intro hm; exact absurd (Finset.mem_univ idx) hm
      have hdot_neg_eIdx : forall x : Fin n -> Rat, dotProduct (intVecToRat (-eIdx)) x = -x idx := by
        intro x
        have hneg : intVecToRat (-eIdx) = -intVecToRat eIdx := by funext j; unfold intVecToRat; simp
        rw [hneg, neg_dotProduct, hdot_eIdx]
      let R0 : Set (Fin n -> Rat) := Inter.inter R {x | dotProduct (intVecToRat eIdx) x = (0 : Int)}
      let R1 : Set (Fin n -> Rat) := Inter.inter R {x | dotProduct (intVecToRat (-eIdx)) x = (-1 : Int)}
      have hR0_sub : Set.Subset R0 (cubeFace (insert idx I) J) := by
        intro x hx; have hcf := hRsub hx.1
        refine And.intro hcf.1 (And.intro (fun i hi => ?_) hcf.2.2)
        rcases Finset.mem_insert.mp hi with rfl | hiI
        . have h0 : dotProduct (intVecToRat eIdx) x = ((0 : Int) : Rat) := hx.2
          rw [hdot_eIdx] at h0; simpa using h0
        . exact hcf.2.1 i hiI
      have hR1_sub : Set.Subset R1 (cubeFace I (insert idx J)) := by
        intro x hx; have hcf := hRsub hx.1
        refine And.intro hcf.1 (And.intro hcf.2.1 (fun j hj => ?_))
        rcases Finset.mem_insert.mp hj with rfl | hjJ
        . have h1 : dotProduct (intVecToRat (-eIdx)) x = ((-1 : Int) : Rat) := hx.2
          rw [hdot_neg_eIdx] at h1; push_cast at h1; linarith
        . exact hcf.2.2 j hjJ
      have hk0 := ih (insert idx I) J R0 (Finset.disjoint_insert_left.mpr (And.intro hnotJ hdisj))
        (by rw [Finset.card_insert_of_notMem hnotI]; omega)
        (isRationalPolyhedron_inter_eq hR (intVecToRat eIdx) 0) hR0_sub
        (by ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx
            have h : Membership.mem (Inter.inter R (cubeVertices n)) x := And.intro hx.1.1 hx.2
            rw [hempty] at h; exact h)
      have hk1 := ih I (insert idx J) R1 (Finset.disjoint_insert_right.mpr (And.intro hnotI hdisj))
        (by rw [Finset.card_insert_of_notMem hnotJ]; omega)
        (isRationalPolyhedron_inter_eq hR (intVecToRat (-eIdx)) (-1)) hR1_sub
        (by ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx
            have h : Membership.mem (Inter.inter R (cubeVertices n)) x := And.intro hx.1.1 hx.2
            rw [hempty] at h; exact h)
      have hfi0 := face_invariance_iter k hR eIdx 0 (fun x hx => by
        rw [hdot_eIdx]; simpa using ((hRsub hx).1 idx).1)
      have hfi1 := face_invariance_iter k hR (-eIdx) (-1) (fun x hx => by
        rw [hdot_neg_eIdx]; push_cast; linarith [((hRsub hx).1 idx).2])
      let Q : Set (Fin n -> Rat) := gcClosureIter k R
      have hQrat : IsRationalPolyhedron Q := isRationalPolyhedron_gcClosureIter k hR
      have hQsub : Set.Subset Q (unitCube n) :=
        Set.Subset.trans (gcClosureIter_antitone_of_isRationalPolyhedron hR (Nat.zero_le k))
          (Set.Subset.trans hRsub (cubeFace_subset_unitCube I J))
      have hstrict0 : forall y, Membership.mem Q y -> (0 : Rat) < dotProduct (intVecToRat eIdx) y := by
        intro y hy; rw [hdot_eIdx]
        refine lt_of_le_of_ne (hQsub hy idx).1 fun heq => ?_
        have hm : Membership.mem (Inter.inter Q {z | dotProduct (intVecToRat eIdx) z = (0 : Int)}) y :=
          And.intro hy (by show dotProduct (intVecToRat eIdx) y = ((0 : Int) : Rat)
                           rw [hdot_eIdx]; simpa using heq.symm)
        rw [<- hfi0] at hm; rw [hk0] at hm; exact hm
      have hstrict1 : forall y, Membership.mem Q y -> ((-1 : Int) : Rat) < dotProduct (intVecToRat (-eIdx)) y := by
        intro y hy; rw [hdot_neg_eIdx]; push_cast
        refine lt_of_le_of_ne (by linarith [(hQsub hy idx).2]) fun heq => ?_
        have hm : Membership.mem (Inter.inter Q {z | dotProduct (intVecToRat (-eIdx)) z = (-1 : Int)}) y :=
          And.intro hy (by show dotProduct (intVecToRat (-eIdx)) y = ((-1 : Int) : Rat)
                           rw [hdot_neg_eIdx]; push_cast; linarith)
        rw [<- hfi1] at hm; rw [hk1] at hm; exact hm
      rw [gcClosureIter_succ]
      ext x; simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have hcut0 := gcClosure_strict_int_cut hQrat eIdx 0 hstrict0 x hx
      have hcut1 := gcClosure_strict_int_cut hQrat (-eIdx) (-1) hstrict1 x hx
      rw [hdot_eIdx] at hcut0; rw [hdot_neg_eIdx] at hcut1
      push_cast at hcut0 hcut1; linarith

/-- **Lemma 10 (`BenchetritFHW16`).** If `R subseteq unitCube n` is a rational polyhedron and
`sum_{i in I} x_i + sum_{j in J} (1 - x_j) >= 1` holds on `R cap {0, 1}^n` (with `Disjoint I J`),
then it is valid on `gcClosureIter (n + 1 - (I.card + J.card)) R`. -/
theorem lemma10_unit_signed_ineq {n : Nat} {R : Set (Fin n -> Rat)}
    (hR : IsRationalPolyhedron R) (hRsub : Set.Subset R (unitCube n))
    {I J : Finset (Fin n)} (hdisj : Disjoint I J)
    (hvalid : forall x, Membership.mem (Inter.inter R (cubeVertices n)) x ->
      (1 : Rat) <= signedForm (fun _ => 1) I J x) :
    forall x, Membership.mem (gcClosureIter (n + 1 - (I.card + J.card)) R) x ->
      (1 : Rat) <= signedForm (fun _ => 1) I J x := by
  have hle_n : I.card + J.card <= n := by
    rw [<- Finset.card_union_of_disjoint hdisj]; simpa using Finset.card_le_univ (Union.union I J)
  let k : Nat := n - (I.card + J.card)
  have hk_succ : n + 1 - (I.card + J.card) = k + 1 := by omega
  rw [hk_succ, gcClosureIter_succ]
  let F : Set (Fin n -> Rat) := Inter.inter R (cubeFace I J)
  have hF_emp : Inter.inter F (cubeVertices n) = EmptyCollection.emptyCollection := by
    ext x; simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have hge1 := hvalid x (And.intro hx.1.1 hx.2)
    have h0 : signedForm (fun _ => (1 : Rat)) I J x = 0 := by
      unfold signedForm
      have s1 : Finset.sum I (fun i => (1 : Rat) * x i) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hx.1.2.2.1 i hi, mul_zero]
      have s2 : Finset.sum J (fun j => (1 : Rat) * (1 - x j)) = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hx.1.2.2.2 j hj]; ring
      rw [s1, s2, add_zero]
    linarith
  have hFk_emp := empty_cubeFace_termination k I J F hdisj rfl
    (isRationalPolyhedron_inter_cubeFace hR hRsub hdisj) Set.inter_subset_right hF_emp
  have hinv := cubeFace_invariance_iter k hR hRsub hdisj
  let Q : Set (Fin n -> Rat) := gcClosureIter k R
  have hQ_disj : Inter.inter Q (cubeFace I J) = EmptyCollection.emptyCollection := by
    change Inter.inter (gcClosureIter k R) (cubeFace I J) = EmptyCollection.emptyCollection
    rw [<- hinv]; exact hFk_emp
  have hQrat : IsRationalPolyhedron Q := isRationalPolyhedron_gcClosureIter k hR
  have hQsub : Set.Subset Q (unitCube n) :=
    Set.Subset.trans (gcClosureIter_antitone_of_isRationalPolyhedron hR (Nat.zero_le k)) hRsub
  have hface := cubeFace_eq_exposed_face hdisj
  have hstrict : forall y, Membership.mem Q y ->
      (-(J.card : Int) : Rat) < dotProduct (intVecToRat (cubeFaceNormal I J)) y := by
    intro y hy
    refine lt_of_le_of_ne (hface.1 y (hQsub hy)) fun heq => ?_
    have hmem : Membership.mem (Inter.inter Q (cubeFace I J)) y :=
      And.intro hy ((hface.2 y (hQsub hy)).mpr heq.symm)
    rw [hQ_disj] at hmem; exact hmem
  intro x hx
  have hcut := gcClosure_strict_int_cut hQrat (cubeFaceNormal I J) (-(J.card : Int)) hstrict x hx
  have hform : signedForm (fun _ => (1 : Rat)) I J x =
      dotProduct (intVecToRat (cubeFaceNormal I J)) x + (J.card : Rat) := by
    unfold cubeFaceNormal; rw [intVecToRat_signedNormalInt]
    simpa using signedForm_eq_dotProduct_add (fun _ => (1 : Rat)) hdisj x
  rw [hform]; push_cast at hcut; linarith

end EmptyFaceAndLemma10

/-! ## Section 6: Inline Cube-Corner Rank Lower Bound (`[CCH89] Lem. 7.2`) and Face Embedding -/

section CubeCornerRank

/-- The canonical cube-corner relaxation in `[0, 1]^d` cutting off every `0/1` vertex `a` at
`l1`-distance `1/2`: `sum_{a_i = false} x_i + sum_{a_i = true} (1 - x_i) >= 1/2`. -/
def cornerRelaxation (d : Nat) : Set (Fin d -> Rat) :=
  {x | Membership.mem (unitCube d) x /\
    forall a : Fin d -> Bool,
      (1 : Rat) / 2 <= Finset.sum Finset.univ (fun i : Fin d => if a i then 1 - x i else x i)}

/-- The center point `(1/2, ..., 1/2)` of `[0, 1]^d`. -/
def halfOnes (d : Nat) : Fin d -> Rat :=
  fun _ => (1 : Rat) / 2

/-- `cornerRelaxation d` is contained in `unitCube d`. -/
theorem cornerRelaxation_subset_unitCube (d : Nat) :
    Set.Subset (cornerRelaxation d) (unitCube d) :=
  fun _ hx => hx.1

/-- `cornerRelaxation d` contains no `0/1` vertex. -/
theorem cornerRelaxation_inter_cubeVertices_empty (d : Nat) :
    Inter.inter (cornerRelaxation d) (cubeVertices d) = EmptyCollection.emptyCollection := by
  ext x; simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  cases exists_boolToRat_of_mem_cubeVertices hx.2 with
  | intro a ha =>
    have h := hx.1.2 a
    have hsum : Finset.sum Finset.univ (fun i : Fin d => if a i then 1 - x i else x i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [<- ha]; unfold boolToRat; cases a i <;> simp
    rw [hsum] at h; norm_num at h

/-- `cornerRelaxation d` is a rational polyhedron. -/
theorem cornerRelaxation_isRationalPolyhedron (d : Nat) :
    IsRationalPolyhedron (cornerRelaxation d) := by
  have hfin : forall (S : Finset (Fin d -> Bool)),
      IsRationalPolyhedron
        {x | Membership.mem (unitCube d) x /\
          forall a, Membership.mem S a ->
            (1 : Rat) / 2 <= Finset.sum Finset.univ (fun i : Fin d => if a i then 1 - x i else x i)} := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have heq : {x : Fin d -> Rat | Membership.mem (unitCube d) x /\
          forall a, Membership.mem (EmptyCollection.emptyCollection : Finset (Fin d -> Bool)) a ->
            (1 : Rat) / 2 <= Finset.sum Finset.univ (fun i : Fin d => if a i then 1 - x i else x i)} =
          unitCube d := by ext x; simp
      rw [heq]; exact unitCube_isRationalPolyhedron d
    | @insert a0 S' _ ih =>
      let normA : Fin d -> Rat := fun i => if a0 i then 1 else -1
      let rhsA : Rat := (Finset.univ.filter (fun i : Fin d => a0 i = true)).card - (1 : Rat) / 2
      have hstep := isRationalPolyhedron_inter_le ih normA rhsA
      have heq :
          Inter.inter {x | Membership.mem (unitCube d) x /\
            forall a, Membership.mem S' a ->
              (1 : Rat) / 2 <= Finset.sum Finset.univ (fun i : Fin d => if a i then 1 - x i else x i)}
            {x | dotProduct normA x <= rhsA} =
          {x | Membership.mem (unitCube d) x /\
            forall a, Membership.mem (insert a0 S') a ->
              (1 : Rat) / 2 <= Finset.sum Finset.univ (fun i : Fin d => if a i then 1 - x i else x i)} := by
        ext x
        have hdot : dotProduct normA x <= rhsA <->
            (1 : Rat) / 2 <= Finset.sum Finset.univ (fun i : Fin d => if a0 i then 1 - x i else x i) := by
          unfold dotProduct normA rhsA
          have hcard : ((Finset.univ.filter (fun i : Fin d => a0 i = true)).card : Rat) =
              Finset.sum Finset.univ (fun i : Fin d => if a0 i then (1 : Rat) else 0) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcomb :
              Finset.sum Finset.univ (fun i : Fin d => if a0 i then 1 - x i else x i) =
              Finset.sum Finset.univ (fun i : Fin d => if a0 i then (1 : Rat) else 0) -
              Finset.sum Finset.univ (fun i : Fin d => (if a0 i then (1 : Rat) else -1) * x i) := by
            rw [<- Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by cases a0 i <;> simp
          rw [hcomb, <- hcard]
          exact Iff.intro (fun h => by linarith) (fun h => by linarith)
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert, hdot]
        constructor
        . intro h
          refine And.intro h.1.1 fun a ha => ?_
          rcases ha with rfl | ha'
          . exact h.2
          . exact h.1.2 a ha'
        . intro h
          exact And.intro (And.intro h.1 (fun a ha => h.2 a (Or.inr ha))) (h.2 a0 (Or.inl rfl))
      rw [<- heq]; exact hstep
  have huniv := hfin Finset.univ
  have heq :
      {x : Fin d -> Rat | Membership.mem (unitCube d) x /\
        forall a, Membership.mem (Finset.univ : Finset (Fin d -> Bool)) a ->
          (1 : Rat) / 2 <= Finset.sum Finset.univ (fun i : Fin d => if a i then 1 - x i else x i)} =
      cornerRelaxation d := by ext x; simp [cornerRelaxation]
  rw [<- heq]; exact huniv

/-- Functoriality of `gcClosure` under an integral affine coordinate map. -/
theorem gcClosure_image_int_affine {d n : Nat} (f : (Fin d -> Rat) -> (Fin n -> Rat))
    (T : Matrix (Fin n) (Fin d) Int) (shift : Fin n -> Int)
    (hf : forall x j, f x j = dotProduct (intVecToRat (T j)) x + (shift j : Rat))
    (P : Set (Fin d -> Rat)) :
    Set.Subset (f '' gcClosure P) (gcClosure (f '' P)) := by
  intro y hy
  cases hy with
  | intro x hx =>
    rw [<- hx.2]
    intro c rhs hrhs
    let c' : Fin d -> Int := fun k => Finset.sum Finset.univ (fun j : Fin n => c j * T j k)
    let s : Int := Finset.sum Finset.univ (fun j : Fin n => c j * shift j)
    have hdot : forall z : Fin d -> Rat,
        dotProduct (intVecToRat c) (f z) = dotProduct (intVecToRat c') z + (s : Rat) := by
      intro z; unfold dotProduct intVecToRat c' s
      simp only [hf, mul_add, Finset.sum_add_distrib]
      congr 1
      . simp only [dotProduct, intVecToRat, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      . push_cast; rfl
    have hvalid : forall z, Membership.mem P z -> rhs - (s : Rat) <= dotProduct (intVecToRat c') z := by
      intro z hz
      have h1 := hrhs (f z) (Exists.intro z (And.intro hz rfl))
      rw [hdot z] at h1; linarith
    have hcut := hx.1 c' (rhs - (s : Rat)) hvalid
    have hceil : Int.ceil (rhs - (s : Rat)) = Int.ceil rhs - s := by
      rw [sub_eq_add_neg, <- Int.cast_neg, Int.ceil_add_intCast, <- sub_eq_add_neg]
    rw [hceil] at hcut; rw [hdot x]; push_cast at hcut; linarith

/-- Iterated functoriality of `gcClosureIter` under an integral affine map. -/
theorem gcClosureIter_image_int_affine {d n : Nat} (t : Nat)
    (f : (Fin d -> Rat) -> (Fin n -> Rat))
    (T : Matrix (Fin n) (Fin d) Int) (shift : Fin n -> Int)
    (hf : forall x j, f x j = dotProduct (intVecToRat (T j)) x + (shift j : Rat))
    (P : Set (Fin d -> Rat)) :
    Set.Subset (f '' gcClosureIter t P) (gcClosureIter t (f '' P)) := by
  induction t with
  | zero => exact Set.Subset.rfl
  | succ t ih =>
    rw [gcClosureIter_succ, gcClosureIter_succ]
    exact Set.Subset.trans (gcClosure_image_int_affine f T shift hf (gcClosureIter t P))
      (gcClosure_mono ih)

/-- Key integer parity lemma for `[CCH89] Lem. 7.2`: for every integer `S`,
`ceil((S - 1) / 2) <= S / 2`. -/
theorem ceil_sub_one_div_two_le_div_two (S : Int) :
    (Int.ceil (((S : Rat) - 1) / 2) : Rat) <= (S : Rat) / 2 := by
  let k : Int := Int.ceil (((S : Rat) - 1) / 2)
  have hlt : (k : Rat) < ((S : Rat) - 1) / 2 + 1 := Int.ceil_lt_add_one _
  have h2k : (2 * k : Rat) < (S + 1 : Rat) := by linarith
  have h2kI : 2 * k < S + 1 := by exact_mod_cast h2k
  have hleI : 2 * k <= S := by omega
  have hleQ : (2 * k : Rat) <= (S : Rat) := by exact_mod_cast hleI
  linarith

/-- **Inline Cube-Corner Rank Lower Bound (`[CCH89] Lem. 7.2`).** For every `d : Nat`, the center
`(1/2, ..., 1/2)` survives `d` Chvatal-Gomory closure rounds on `cornerRelaxation (d + 1)`. -/
theorem cube_corner_half_mem_iter (d : Nat) :
    Membership.mem (gcClosureIter d (cornerRelaxation (d + 1))) (halfOnes (d + 1)) := by
  induction d with
  | zero =>
    refine And.intro (fun _ => by unfold halfOnes; norm_num) fun a => ?_
    rw [Fin.sum_univ_one]; unfold halfOnes; cases ha : a 0 <;> norm_num
  | succ d ih =>
    rw [gcClosureIter_succ]
    intro c rhs hrhs
    have hface_mem : forall (j0 : Fin (d + 2)) (bit : Bool),
        Membership.mem (gcClosureIter d (cornerRelaxation (d + 2)))
          (fun j : Fin (d + 2) => if j = j0 then (if bit then 1 else 0) else (1 : Rat) / 2) := by
      intro j0 bit
      let emb : (Fin (d + 1) -> Rat) -> (Fin (d + 2) -> Rat) :=
        fun x => Fin.insertNth j0 (if bit then (1 : Rat) else 0) x
      let T : Matrix (Fin (d + 2)) (Fin (d + 1)) Int := fun j k => if j = j0.succAbove k then 1 else 0
      let sh : Fin (d + 2) -> Int := fun j => if j = j0 then (if bit then 1 else 0) else 0
      have hemb_aff : forall x j, emb x j = dotProduct (intVecToRat (T j)) x + (sh j : Rat) := by
        intro x j
        refine Fin.succAboveCases j0 ?_ ?_ j
        . unfold emb T sh dotProduct intVecToRat
          simp only [Fin.insertNth_apply_same, ite_true]
          have hsum0 : Finset.sum Finset.univ
              (fun k : Fin (d + 1) => ((if j0 = j0.succAbove k then (1 : Int) else 0 : Int) : Rat) * x k) = 0 :=
            Finset.sum_eq_zero fun k _ => by simp [(Fin.succAbove_ne j0 k).symm]
          rw [hsum0, zero_add]; cases bit <;> simp
        . intro k
          unfold emb T sh dotProduct intVecToRat
          have hne : Ne (j0.succAbove k) j0 := Fin.succAbove_ne j0 k
          simp only [Fin.insertNth_apply_succAbove, hne, ite_false, Int.cast_zero, add_zero]
          rw [Finset.sum_eq_single k]
          . simp
          . intro k' _ hk'
            have hneq : Ne (j0.succAbove k) (j0.succAbove k') :=
              fun h => hk' (Fin.succAbove_right_injective h).symm
            simp [hneq]
          . intro hm; exact absurd (Finset.mem_univ k) hm
      have himg_sub : Set.Subset (emb '' cornerRelaxation (d + 1)) (cornerRelaxation (d + 2)) := by
        intro y hy
        cases hy with
        | intro x hx =>
          rw [<- hx.2]
          refine And.intro (fun j => ?_) (fun a => ?_)
          . refine Fin.succAboveCases j0 ?_ ?_ j
            . unfold emb; rw [Fin.insertNth_apply_same]; cases bit <;> norm_num
            . intro k; unfold emb; rw [Fin.insertNth_apply_succAbove]; exact hx.1.1 k
          . rw [Fin.sum_univ_succAbove _ j0]; unfold emb
            simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
            have htail := hx.1.2 (fun k => a (j0.succAbove k))
            have hhead : 0 <= (if a j0 then 1 - (if bit then (1 : Rat) else 0)
                else (if bit then (1 : Rat) else 0)) := by cases a j0 <;> cases bit <;> norm_num
            linarith
      have hmem_emb := gcClosureIter_mono d himg_sub
        (gcClosureIter_image_int_affine d emb T sh hemb_aff (cornerRelaxation (d + 1))
          (Exists.intro (halfOnes (d + 1)) (And.intro ih rfl)))
      have heq_vec : emb (halfOnes (d + 1)) =
          fun j : Fin (d + 2) => if j = j0 then (if bit then 1 else 0) else (1 : Rat) / 2 := by
        funext j
        refine Fin.succAboveCases j0 ?_ ?_ j
        . unfold emb; simp [Fin.insertNth_apply_same]
        . intro k; unfold emb halfOnes; simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne j0 k]
      rwa [<- heq_vec]
    by_cases hc0 : forall j : Fin (d + 2), c j = 0
    . have hr := hrhs _ (hface_mem 0 false)
      have hz1 : dotProduct (intVecToRat c)
          (fun j : Fin (d + 2) => if j = 0 then (if false = true then (1 : Rat) else 0) else (1 : Rat) / 2) = 0 := by
        unfold dotProduct intVecToRat; simp [hc0]
      have hz2 : dotProduct (intVecToRat c) (halfOnes (d + 2)) = 0 := by
        unfold dotProduct intVecToRat; simp [hc0]
      rw [hz1] at hr; rw [hz2]
      exact_mod_cast (Int.ceil_le.mpr hr)
    . have hex : exists j0 : Fin (d + 2), Ne (c j0) 0 := by
        by_contra hno
        exact hc0 (fun j => by by_contra hne; exact hno (Exists.intro j hne))
      cases hex with
      | intro j0 hj0 =>
        let bit : Bool := decide (c j0 < 0)
        let y : Fin (d + 2) -> Rat :=
          fun j => if j = j0 then (if bit then 1 else 0) else (1 : Rat) / 2
        have hry := hrhs y (hface_mem j0 bit)
        let S : Int := Finset.sum Finset.univ c
        have hhalf_dot : dotProduct (intVecToRat c) (halfOnes (d + 2)) = (S : Rat) / 2 := by
          unfold dotProduct intVecToRat halfOnes S
          rw [<- Finset.sum_mul]; push_cast; ring
        have hdiff : dotProduct (intVecToRat c) y <= ((S : Rat) - 1) / 2 := by
          have hrel : dotProduct (intVecToRat c) y - dotProduct (intVecToRat c) (halfOnes (d + 2)) =
              (c j0 : Rat) * ((if bit then (1 : Rat) else 0) - (1 : Rat) / 2) := by
            unfold dotProduct intVecToRat y halfOnes; rw [<- Finset.sum_sub_distrib, Finset.sum_eq_single j0]
            . cases bit <;> simp; ring
            . intro j _ hne; simp [hne]
            . intro hm; exact absurd (Finset.mem_univ j0) hm
          rw [hhalf_dot] at hrel
          have hstep : (c j0 : Rat) * ((if bit then (1 : Rat) else 0) - (1 : Rat) / 2) <= -((1 : Rat) / 2) := by
            unfold bit
            by_cases hneg : c j0 < 0
            . simp only [hneg, decide_true, ite_true]
              have hleQ : (c j0 : Rat) <= -1 := by exact_mod_cast (by omega : c j0 <= -1)
              linarith
            . simp only [hneg, decide_false, Bool.false_eq_true, ite_false]
              have hgeQ : (1 : Rat) <= (c j0 : Rat) := by exact_mod_cast (by omega : 1 <= c j0)
              linarith
          linarith
        rw [hhalf_dot]
        calc (Int.ceil rhs : Rat) <= (Int.ceil (((S : Rat) - 1) / 2) : Rat) := by
              exact_mod_cast Int.ceil_mono (le_trans hry hdiff)
          _ <= (S : Rat) / 2 := ceil_sub_one_div_two_le_div_two S

/-- Exact Chvatal-Gomory rank of `cornerRelaxation d`: `chvatalRank (cornerRelaxation d) = d`. -/
theorem cube_corner_exact_rank (d : Nat) :
    chvatalRank (cornerRelaxation d) = d := by
  have hrat := cornerRelaxation_isRationalPolyhedron d
  have hsub := cornerRelaxation_subset_unitCube d
  have hemp := cornerRelaxation_inter_cubeVertices_empty d
  have hih : integerHull (cornerRelaxation d) = EmptyCollection.emptyCollection := by
    rw [integerHull_eq_convexHull_cubeVertices hsub, hemp, convexHull_empty]
  have hterm : gcClosureIter d (cornerRelaxation d) = integerHull (cornerRelaxation d) := by
    rw [hih]
    exact empty_cubeFace_termination d EmptyCollection.emptyCollection EmptyCollection.emptyCollection
      (cornerRelaxation d) (Finset.disjoint_empty_left _) (by simp) hrat
      (by rw [cubeFace_empty_empty]; exact hsub) hemp
  have hle : chvatalRank (cornerRelaxation d) <= d := chvatalRank_le_of_eq hterm
  cases d with
  | zero => exact Nat.eq_zero_of_le_zero hle
  | succ d' =>
    have hgt : d' < chvatalRank (cornerRelaxation (d' + 1)) :=
      chvatalRank_gt_of_witness hrat (cube_corner_half_mem_iter d')
        (by rw [hih]; exact id) (Exists.intro (d' + 1) hterm)
    omega

/-- Embedding `Fin d -> Rat` into the free coordinates of `cubeFace I J`. -/
def embedCubeFace {n d : Nat} (I J : Finset (Fin n))
    (e : Equiv (Fin d) {k : Fin n // Not (Membership.mem I k) /\ Not (Membership.mem J k)})
    (x : Fin d -> Rat) : Fin n -> Rat :=
  fun k =>
    if hI : Membership.mem I k then 0
    else if hJ : Membership.mem J k then 1
    else x (e.symm (Subtype.mk k (And.intro hI hJ)))

/-- `embedCubeFace` maps `gcClosureIter t P` into `gcClosureIter t (embedCubeFace '' P)`. -/
theorem gcClosureIter_embedCubeFace {n d : Nat} (t : Nat) (I J : Finset (Fin n))
    (hdisj : Disjoint I J)
    (e : Equiv (Fin d) {k : Fin n // Not (Membership.mem I k) /\ Not (Membership.mem J k)})
    (P : Set (Fin d -> Rat)) :
    Set.Subset (embedCubeFace I J e '' gcClosureIter t P)
      (gcClosureIter t (embedCubeFace I J e '' P)) := by
  let T : Matrix (Fin n) (Fin d) Int := fun k j => if (e j).1 = k then 1 else 0
  let sh : Fin n -> Int := fun k => if Membership.mem J k then 1 else 0
  refine gcClosureIter_image_int_affine t (embedCubeFace I J e) T sh ?_ P
  intro x k
  unfold embedCubeFace T sh dotProduct intVecToRat
  by_cases hI : Membership.mem I k
  . have hnotJ : Not (Membership.mem J k) := Finset.disjoint_left.mp hdisj hI
    simp only [hI, hnotJ, dite_true, ite_false, Int.cast_zero, add_zero]
    symm
    exact Finset.sum_eq_zero fun j _ => by
      have hne : Ne (e j).1 k := fun heq => (e j).2.1 (Eq.subst heq.symm hI)
      simp [hne]
  . by_cases hJ : Membership.mem J k
    . simp only [hI, hJ, dite_false, dite_true, ite_true, Int.cast_one]
      have hsum0 : Finset.sum Finset.univ
          (fun j : Fin d => ((if (e j).1 = k then (1 : Int) else 0 : Int) : Rat) * x j) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have hne : Ne (e j).1 k := fun heq => (e j).2.2 (Eq.subst heq.symm hJ)
          simp [hne]
      rw [hsum0, zero_add]
    . simp only [hI, hJ, dite_false, ite_false, Int.cast_zero, add_zero]
      let j0 : Fin d := e.symm (Subtype.mk k (And.intro hI hJ))
      symm
      rw [Finset.sum_eq_single j0]
      . simp [j0]
      . intro j _ hne
        have hneq : Ne (e j).1 k := by
          intro heq
          have hsub : e j = Subtype.mk k (And.intro hI hJ) := Subtype.ext heq
          exact hne (by unfold j0; rw [<- hsub, Equiv.symm_apply_apply])
        simp [hneq]
      . intro hm; exact absurd (Finset.mem_univ j0) hm

end CubeCornerRank

end PNP.BenchetritFHW16
