/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BB23PolyhedralCircuitsCore

/-!
# Set-Covering Polyhedra, Up-Monotone Vertex Adjacency, and Unit-Hypercube Truncation

This module formalizes the foundational rational (`Rat`) polyhedral theory of Section 2 of
Nestor E. Aguilera, Ricardo D. Katz, and Paola B. Tolomei, *"Vertex adjacencies in the
Set-Covering polyhedron"* (*Discrete Applied Mathematics* 218:40-56, 2017;
`doi:10.1016/j.dam.2016.10.024`, `arXiv:1406.6015v3`), together with the complete 2018
Addendum (*"Addendum to 'Vertex adjacencies in the Set-Covering polyhedron'"*, *Discrete
Applied Mathematics* 2018; `doi:10.1016/j.dam.2017.12.034`, `arXiv:1710.02491v2`), anchored
directly on `PNP.BB23PolyhedralCircuitsCore`.

## Main Results

1. **Binary Clutters, Minimal Transversals, and Assumptions 2.3 (`Section 1`):**
   - Defines binary matrices `BinMat m n`, row supports `rowSupp`, characteristic vectors
     `charVec`, transversals `IsTransversal`, minimal transversals `IsMinimalTransversal`,
     no-dominating-rows `HasNoDomRows`, and `Assumptions23`.
   - Proves dimension guards `3 <= n /\ 2 <= m`, blocker duality `b(b(A)) = A`
     (`row_unique_hit_minimalTransversal`), and Remark 2.4 (`2 <= |T| <= n - 1` and full
     column coverage by minimal transversals).
2. **Set-Covering Polyhedra `Q(A)`, `Qbar(A)`, `Q*(A)`, `Qbar*(A)` (`Section 2`):**
   - Anchors `QPoly A` and `QBarPoly A` on `LinSys` from `PNP.BB23PolyhedralCircuitsCore`,
     proves pointedness, up-monotonicity, recession cone equality `recSet (QPoly A) = Q_+^n`,
     unit-cube vertex bounds `V(Q(A)) <= [0, 1]^n`, binary vertex characterization
     `IsVertex (QPoly A) (charVec T) <-> IsMinimalTransversal A T`, equation (2.1)
     `QStarPoly A = convexHull Rat {x | IsNonnegInt x /\ x in QPoly A}`, and exact vertex
     identification for `Q*(A)`.
3. **Farkas Infeasibility, Proposition 2.5, Proposition 2.6, and Strict-Cut Adjacency
   (`Section 3`):**
   - Derives exact rational Farkas infeasibility from `farkas_homogeneous_iff`.
   - Proves Addendum Lemma 2.1, Addendum Proposition 2.2 (with strictly positive supporting
     vector `w > 0`), and Proposition 2.5 `(a) <-> (b) <-> (c)` for every finitely generated
     up-monotone polyhedron `R = conv(V) + Q_+^n` (instantiated for both `Q(A)` and `Q*(A)`),
     plus the swap non-adjacency criterion Proposition 2.6 and the strict-cut adjacency
     invariance lemma `isAdjacent_cut_iff_of_strict`.
4. **2018 Addendum Unit-Hypercube Truncation and Induced 1-Skeleton (`Section 4`):**
   - Proves Addendum Lemma 3.1, Theorem 3.2 via direct coordinate-box lifting
     `R cap [0, 1]^n = conv {liftPhi I z | z in V(R)}`, Corollary 3.3, Lemma 3.4,
     Corollaries 3.5-3.6, Theorem 3.7, Corollary 3.8, and Claim 1.1
     (`QStarBarPoly A = QStarPoly A cap [0, 1]^n` and `IsAdjacent` equivalence between
     `Qbar*(A)` and `Q*(A)`).
5. **Addendum Equation (1.5) `C_3^2` Separation Certificate (`Section 5`):**
   - Formalizes `circulantConsec n k` (`C_n^k`) and proves for `C_3^2` that `(1, 1, 0)` and
     `(0, 1, 1)` are adjacent in `Qbar(C_3^2)` (explicit functional `(-1, 1, -1)`) and in
     `Q*(C_3^2)`, yet non-adjacent in unbounded `Q(C_3^2)` (via `(1/2, 1/2, 1/2)` and
     `(1/2, 3/2, 1/2)`), demonstrating failure of the Trubin property for `Q(C_3^2)`.
-/

set_option autoImplicit false

open scoped Matrix Pointwise BigOperators

namespace PNP.AguileraKT17SetCoverPolyhedronCore

open PNP.RationalPolyhedronBitSizeCore
open PNP.BB23PolyhedralCircuitsCore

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

private theorem rat_div_le_iff {a b c : Rat} (hb : 0 < b) : a / b <= c <-> a <= c * b := by
  have hne : Ne b 0 := ne_of_gt hb
  constructor
  . intro h
    have hm := mul_le_mul_of_nonneg_right h (le_of_lt hb)
    have hEq : a / b * b = a := by field_simp [hne]
    linarith
  . intro h
    have hinv : 0 <= Inv.inv b := inv_nonneg.mpr (le_of_lt hb)
    have hm := mul_le_mul_of_nonneg_right h hinv
    have h1 : a * Inv.inv b = a / b := (div_eq_mul_inv a b).symm
    have h2 : c * b * Inv.inv b = c := by field_simp [hne]
    linarith

private theorem dotProduct_sum_smul {iota : Type*} {n : Nat} (s : Finset iota)
    (c : Fin n -> Rat) (w : iota -> Rat) (u : iota -> Fin n -> Rat) :
    dotProduct c (Finset.sum s (fun i => HSMul.hSMul (w i) (u i))) =
      Finset.sum s (fun i => w i * dotProduct c (u i)) := by
  unfold dotProduct
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_congr rfl fun j _ => by ring


private theorem finset_sum_div {iota : Type*} (s : Finset iota) (f : iota -> Rat) (c : Rat) :
    Finset.sum s f / c = Finset.sum s (fun i => f i / c) := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

private theorem sum_smul_mem_convexHull {iota : Type*} {n : Nat}
    {S : Set (Fin n -> Rat)} (t : Finset iota) (w : iota -> Rat) (z : iota -> Fin n -> Rat)
    (hw : forall i, Membership.mem t i -> 0 <= w i)
    (hsum : Finset.sum t w = 1)
    (hz : forall i, Membership.mem t i -> Membership.mem S (z i)) :
    Membership.mem (convexHull Rat S) (Finset.sum t (fun i => HSMul.hSMul (w i) (z i))) := by
  classical
  suffices h : forall (u : Finset iota) (a : iota -> Rat),
      (forall i, Membership.mem u i -> 0 <= a i) ->
      0 < Finset.sum u a ->
      (forall i, Membership.mem u i -> Membership.mem S (z i)) ->
      Membership.mem (convexHull Rat S)
        (HSMul.hSMul (Inv.inv (Finset.sum u a)) (Finset.sum u (fun i => HSMul.hSMul (a i) (z i)))) by
    have h0 := h t w hw (by linarith) hz
    rw [hsum, inv_one, one_smul] at h0
    exact h0
  intro u
  induction u using Finset.induction with
  | empty =>
    intro a _ hpos _
    simp at hpos
  | insert k u hk ih =>
    intro a ha hpos hzu
    rw [Finset.sum_insert hk] at hpos
    rw [Finset.sum_insert hk]
    rw [Finset.sum_insert hk]
    have hak : 0 <= a k := ha k (Finset.mem_insert_self k u)
    have hau : 0 <= Finset.sum u a := Finset.sum_nonneg fun i hi => ha i (Finset.mem_insert_of_mem hi)
    by_cases hsum_u : Finset.sum u a = 0
    . have ha_zero : forall i, Membership.mem u i -> a i = 0 := fun i hi =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => ha j (Finset.mem_insert_of_mem hj))).mp hsum_u i hi
      have hvec_zero : Finset.sum u (fun i => HSMul.hSMul (a i) (z i)) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [ha_zero i hi, zero_smul]
      rw [hsum_u, add_zero, hvec_zero, add_zero]
      have hak_ne : Ne (a k) 0 := by linarith
      have heq : HSMul.hSMul (Inv.inv (a k)) (HSMul.hSMul (a k) (z k)) = z k := by
        ext j; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hak_ne]
      rw [heq]
      exact subset_convexHull Rat S (hzu k (Finset.mem_insert_self k u))
    . have hu_pos : 0 < Finset.sum u a := lt_of_le_of_ne hau (Ne.symm hsum_u)
      have htot_ne : Ne (a k + Finset.sum u a) 0 := ne_of_gt hpos
      have hu_ne : Ne (Finset.sum u a) 0 := ne_of_gt hu_pos
      have hih := ih a (fun i hi => ha i (Finset.mem_insert_of_mem hi)) hu_pos
        (fun i hi => hzu i (Finset.mem_insert_of_mem hi))
      let t1 : Rat := a k / (a k + Finset.sum u a)
      let t2 : Rat := Finset.sum u a / (a k + Finset.sum u a)
      have ht1 : 0 <= t1 := div_nonneg hak (le_of_lt hpos)
      have ht2 : 0 <= t2 := div_nonneg (le_of_lt hu_pos) (le_of_lt hpos)
      have ht12 : t1 + t2 = 1 := by simp only [t1, t2]; field_simp [htot_ne]
      have hcomb : HSMul.hSMul (Inv.inv (a k + Finset.sum u a))
          (HSMul.hSMul (a k) (z k) + Finset.sum u (fun i => HSMul.hSMul (a i) (z i))) =
          HSMul.hSMul t1 (z k) +
            HSMul.hSMul t2 (HSMul.hSMul (Inv.inv (Finset.sum u a))
              (Finset.sum u (fun i => HSMul.hSMul (a i) (z i)))) := by
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, t1, t2]
        field_simp [htot_ne, hu_ne]
      rw [hcomb]
      exact (convex_convexHull Rat S)
        (subset_convexHull Rat S (hzu k (Finset.mem_insert_self k u))) hih ht1 ht2 ht12

/-! ## Section 1: Binary Matrices, Clutters, Minimal Transversals, and Assumptions 2.3 -/

section CluttersAndTransversals

/-- A binary `m x n` matrix represented as a Boolean-valued function `Fin m -> Fin n -> Bool`. -/
abbrev BinMat (m n : Nat) : Type := Fin m -> Fin n -> Bool

/-- Support `C_t = {j : Fin n | A t j = true}` of the `t`-th row of a binary matrix `A`. -/
def rowSupp {m n : Nat} (A : BinMat m n) (t : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun j => A t j = true

/-- Membership in `rowSupp A t`. -/
@[simp]
theorem mem_rowSupp_iff {m n : Nat} {A : BinMat m n} {t : Fin m} {j : Fin n} :
    Membership.mem (rowSupp A t) j <-> A t j = true := by
  simp [rowSupp]

/-- Characteristic vector `chi_n(X) : Fin n -> Rat` of a finite subset `X : Finset (Fin n)`. -/
def charVec {n : Nat} (X : Finset (Fin n)) : Fin n -> Rat :=
  fun j => if Membership.mem X j then 1 else 0

/-- Evaluation of `charVec X` at `j` in `X`. -/
theorem charVec_of_mem {n : Nat} {X : Finset (Fin n)} {j : Fin n} (hj : Membership.mem X j) :
    charVec X j = 1 :=
  ite_eq_left hj

/-- Evaluation of `charVec X` at `j` not in `X`. -/
theorem charVec_of_notMem {n : Nat} {X : Finset (Fin n)} {j : Fin n}
    (hj : Not (Membership.mem X j)) : charVec X j = 0 :=
  ite_eq_right hj

/-- Every coordinate of `charVec X` is nonnegative. -/
theorem charVec_nonneg {n : Nat} (X : Finset (Fin n)) (j : Fin n) : 0 <= charVec X j := by
  by_cases hj : Membership.mem X j
  . rw [charVec_of_mem hj]; norm_num
  . rw [charVec_of_notMem hj]

/-- Every coordinate of `charVec X` is at most `1`. -/
theorem charVec_le_one {n : Nat} (X : Finset (Fin n)) (j : Fin n) : charVec X j <= 1 := by
  by_cases hj : Membership.mem X j
  . rw [charVec_of_mem hj]
  . rw [charVec_of_notMem hj]; norm_num

/-- Predicate asserting that every coordinate of `x : Fin n -> Rat` lies in `{0, 1}`. -/
def IsBinary {n : Nat} (x : Fin n -> Rat) : Prop :=
  forall j : Fin n, x j = 0 \/ x j = 1

/-- Predicate asserting that every coordinate of `x : Fin n -> Rat` is an integer. -/
def IsIntegral {n : Nat} (x : Fin n -> Rat) : Prop :=
  forall j : Fin n, exists k : Int, x j = (k : Rat)

/-- Predicate asserting that every coordinate of `x : Fin n -> Rat` is a natural number. -/
def IsNonnegInt {n : Nat} (x : Fin n -> Rat) : Prop :=
  forall j : Fin n, exists k : Nat, x j = (k : Rat)

/-- Every characteristic vector is binary. -/
theorem isBinary_charVec {n : Nat} (X : Finset (Fin n)) : IsBinary (charVec X) := by
  intro j
  by_cases hj : Membership.mem X j
  . exact Or.inr (charVec_of_mem hj)
  . exact Or.inl (charVec_of_notMem hj)

/-- Every binary vector is a nonnegative integer vector. -/
theorem isNonnegInt_of_isBinary {n : Nat} {x : Fin n -> Rat} (hx : IsBinary x) :
    IsNonnegInt x := by
  intro j
  rcases hx j with h0 | h1
  . exact Exists.intro 0 (by simp [h0])
  . exact Exists.intro 1 (by simp [h1])

/-- Every nonnegative integer vector is integral. -/
theorem isIntegral_of_isNonnegInt {n : Nat} {x : Fin n -> Rat} (hx : IsNonnegInt x) :
    IsIntegral x := by
  intro j
  cases hx j with | intro k hk =>
  exact Exists.intro (k : Int) (by simpa using hk)

/-- Every binary vector is integral. -/
theorem isIntegral_of_isBinary {n : Nat} {x : Fin n -> Rat} (hx : IsBinary x) :
    IsIntegral x :=
  isIntegral_of_isNonnegInt (isNonnegInt_of_isBinary hx)

/-- The support of `charVec X` equals `X`. -/
@[simp]
theorem supp_charVec {n : Nat} (X : Finset (Fin n)) : supp (charVec X) = X := by
  ext j
  rw [mem_supp_iff]
  by_cases hj : Membership.mem X j
  . rw [charVec_of_mem hj]; simp [hj]
  . rw [charVec_of_notMem hj]; simp [hj]

/-- Every binary vector equals the characteristic vector of its support. -/
theorem charVec_supp_of_isBinary {n : Nat} {x : Fin n -> Rat} (hx : IsBinary x) :
    charVec (supp x) = x := by
  ext j
  rcases hx j with h0 | h1
  . rw [charVec_of_notMem (by rw [mem_supp_iff]; simp [h0]), h0]
  . rw [charVec_of_mem (by rw [mem_supp_iff, h1]; norm_num), h1]

/-- Characteristic vectors are injective on `Finset (Fin n)`. -/
theorem charVec_injective {n : Nat} {X Y : Finset (Fin n)} (h : charVec X = charVec Y) :
    X = Y := by
  have hs := congrArg supp h
  simpa [supp_charVec] using hs

/-- Coordinatewise dominance of characteristic vectors corresponds to subset inclusion. -/
theorem charVec_le_iff_subset {n : Nat} {X Y : Finset (Fin n)} :
    (forall j : Fin n, charVec X j <= charVec Y j) <-> LE.le X Y := by
  constructor
  . intro h j hj
    have hle := h j
    rw [charVec_of_mem hj] at hle
    by_contra hnot
    rw [charVec_of_notMem hnot] at hle
    norm_num at hle
  . intro hsub j
    by_cases hj : Membership.mem X j
    . rw [charVec_of_mem hj, charVec_of_mem (hsub hj)]
    . rw [charVec_of_notMem hj]; exact charVec_nonneg Y j

/-- The all-ones vector `1_n : Fin n -> Rat`. -/
def onesVec (n : Nat) : Fin n -> Rat := fun _ => 1

/-- The `k`-th canonical basis vector `e_k : Fin n -> Rat`. -/
def basisVec {n : Nat} (k : Fin n) : Fin n -> Rat :=
  fun j => if j = k then 1 else 0

/-- Dot product of a characteristic vector `charVec S` with any vector `x` is the sum over `S`. -/
theorem dotProduct_charVec_left {n : Nat} (S : Finset (Fin n)) (x : Fin n -> Rat) :
    dotProduct (charVec S) x = Finset.sum S (fun j => x j) := by
  unfold dotProduct charVec
  calc Finset.sum Finset.univ (fun j => (if Membership.mem S j then (1 : Rat) else 0) * x j)
      = Finset.sum Finset.univ (fun j => if Membership.mem S j then x j else 0) :=
        Finset.sum_congr rfl fun j _ => by
          by_cases hj : Membership.mem S j
          . rw [ite_eq_left hj, ite_eq_left hj, one_mul]
          . rw [ite_eq_right hj, ite_eq_right hj, zero_mul]
    _ = Finset.sum (Finset.univ.filter (fun j => Membership.mem S j)) (fun j => x j) := by
        rw [<- Finset.sum_filter]
    _ = Finset.sum S (fun j => x j) := by
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp

/-- Dot product of two characteristic vectors equals the cardinality of their intersection. -/
theorem dotProduct_charVec_charVec {n : Nat} (S T : Finset (Fin n)) :
    dotProduct (charVec S) (charVec T) = ((Inter.inter S T).card : Rat) := by
  rw [dotProduct_charVec_left]
  unfold charVec
  rw [Finset.sum_boole]
  have h : Finset.filter (fun x => Membership.mem T x) S = Inter.inter S T := by
    ext j; simp [Finset.mem_inter]
  rw [h]

/-- Dot product with `onesVec n` sums all coordinates. -/
theorem dotProduct_onesVec {n : Nat} (x : Fin n -> Rat) :
    dotProduct (onesVec n) x = Finset.sum Finset.univ (fun j => x j) := by
  simp [dotProduct, onesVec]

/-- Dot product of `onesVec n` with `charVec T` equals `T.card`. -/
theorem dotProduct_onesVec_charVec {n : Nat} (T : Finset (Fin n)) :
    dotProduct (onesVec n) (charVec T) = (T.card : Rat) := by
  have h : onesVec n = charVec (Finset.univ : Finset (Fin n)) := by
    ext j; simp [onesVec, charVec]
  rw [h, dotProduct_charVec_charVec]
  simp

/-- Dot product with `basisVec k` selects coordinate `k`. -/
theorem dotProduct_basisVec_left {n : Nat} (k : Fin n) (x : Fin n -> Rat) :
    dotProduct (basisVec k) x = x k := by
  have h : basisVec k = charVec ({k} : Finset (Fin n)) := by
    ext j; simp [basisVec, charVec]
  rw [h, dotProduct_charVec_left, Finset.sum_singleton]

/-- Nonnegative orthant `Q_+^n = {y : Fin n -> Rat | forall j, 0 <= y j}`. -/
def nonnegOrthant (n : Nat) : Set (Fin n -> Rat) :=
  {y | forall j : Fin n, 0 <= y j}

/-- Unit hypercube `[0, 1]^n` in `Rat^n`. -/
def unitCube (n : Nat) : Set (Fin n -> Rat) :=
  {x | forall j : Fin n, 0 <= x j /\ x j <= 1}

/-- Rational matrix corresponding to a binary matrix `A : BinMat m n`. -/
def binMatToRat {m n : Nat} (A : BinMat m n) : Matrix (Fin m) (Fin n) Rat :=
  Matrix.of fun t j => if A t j = true then 1 else 0

/-- Each row of `binMatToRat A` equals `charVec (rowSupp A t)`. -/
theorem binMatToRat_row_eq_charVec {m n : Nat} (A : BinMat m n) (t : Fin m) :
    binMatToRat A t = charVec (rowSupp A t) := by
  ext j
  simp [binMatToRat, charVec, rowSupp]

/-- Evaluating `Matrix.mulVec (binMatToRat A) x` at row `t` sums `x` over `rowSupp A t`. -/
theorem binMatToRat_mulVec_apply {m n : Nat} (A : BinMat m n) (x : Fin n -> Rat) (t : Fin m) :
    Matrix.mulVec (binMatToRat A) x t = Finset.sum (rowSupp A t) (fun j => x j) := by
  change dotProduct (binMatToRat A t) x = _
  rw [binMatToRat_row_eq_charVec, dotProduct_charVec_left]

/-- A subset `T : Finset (Fin n)` is a transversal of `A` if it meets every row support `C_t`. -/
def IsTransversal {m n : Nat} (A : BinMat m n) (T : Finset (Fin n)) : Prop :=
  forall t : Fin m, (Inter.inter (rowSupp A t) T).Nonempty

/-- A subset `T` is a minimal transversal of `A` if it is an inclusion-minimal transversal. -/
def IsMinimalTransversal {m n : Nat} (A : BinMat m n) (T : Finset (Fin n)) : Prop :=
  IsTransversal A T /\ forall R : Finset (Fin n), LE.le R T -> IsTransversal A R -> R = T

/-- `A` has no dominating rows when no row support contains another distinct row support. -/
def HasNoDomRows {m n : Nat} (A : BinMat m n) : Prop :=
  forall s t : Fin m, LE.le (rowSupp A s) (rowSupp A t) -> s = t

/-- Assumptions 2.3 from Aguilera, Katz, and Tolomei (2017): no dominating rows, between `2`
and `n - 1` ones per row, and no all-zero or all-one columns, with `1 <= m` rows. -/
structure Assumptions23 {m n : Nat} (A : BinMat m n) : Prop where
  -- At least one row (`2 <= m` follows from column non-constancy).
  rows_pos : 1 <= m
  -- No row support is a subset of another distinct row support.
  no_dom_rows : HasNoDomRows A
  -- Every row has between `2` and `n - 1` ones.
  row_card_bounds : forall t : Fin m, 2 <= (rowSupp A t).card /\ (rowSupp A t).card <= n - 1
  -- Every column has at least one `1` and at least one `0`.
  col_nonconst : forall j : Fin n,
    (exists t : Fin m, A t j = true) /\ (exists t : Fin m, A t j = false)

/-- Assumptions 2.3 imply `3 <= n` and `2 <= m`. -/
theorem assumptions23_three_le_n_and_two_le_m {m n : Nat} {A : BinMat m n}
    (hA : Assumptions23 A) : 3 <= n /\ 2 <= m := by
  let t0 : Fin m := Fin.mk 0 hA.rows_pos
  have hcard := hA.row_card_bounds t0
  have hn3 : 3 <= n := by omega
  let j0 : Fin n := Fin.mk 0 (by omega)
  cases hA.col_nonconst j0 with | intro _h1 _h2 => cases _h1 with | intro t1 ht1 => cases _h2 with | intro t2 ht2 =>
  have hne : Ne t1 t2 := by
    intro heq
    rw [heq] at ht1
    rw [ht1] at ht2
    exact Bool.noConfusion ht2
  have hm2 : 2 <= m := by
    by_contra hlt
    exact hne (Fin.ext (by omega))
  exact And.intro hn3 hm2

/-- Every transversal contains a minimal transversal. -/
theorem exists_minimalTransversal_subset {m n : Nat} (A : BinMat m n) (U : Finset (Fin n))
    (hU : IsTransversal A U) :
    exists T : Finset (Fin n), LE.le T U /\ IsMinimalTransversal A T := by
  suffices h : forall k : Nat, forall S : Finset (Fin n), S.card <= k ->
      IsTransversal A S ->
      exists T : Finset (Fin n), LE.le T S /\ IsMinimalTransversal A T by
    exact h U.card U le_rfl hU
  intro k
  induction k with
  | zero =>
    intro S hcard hS
    refine Exists.intro S (And.intro (Finset.Subset.refl S) (And.intro hS fun R hRS _ => ?_))
    have hSemp : S = EmptyCollection.emptyCollection := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    rw [hSemp] at hRS; rw [hSemp]
    exact Finset.subset_empty.mp hRS
  | succ k ih =>
    intro S hcard hS
    by_cases hmin : forall R : Finset (Fin n), LE.le R S -> IsTransversal A R -> R = S
    . exact Exists.intro S (And.intro (Finset.Subset.refl S) (And.intro hS hmin))
    . have hex : exists R : Finset (Fin n), LE.le R S /\ IsTransversal A R /\ Ne R S := by
        by_contra hno
        apply hmin
        intro R hRS hR
        by_contra hne
        exact hno (Exists.intro R (And.intro hRS (And.intro hR hne)))
      cases hex with | intro R _h3 => cases _h3 with | intro hRS _h4 => cases _h4 with | intro hR hne =>
      have hss : LT.lt R S := Finset.ssubset_iff_subset_ne.mpr (And.intro hRS hne)
      have hlt : R.card < S.card := Finset.card_lt_card hss
      cases ih R (by omega) hR with | intro T _h5 => cases _h5 with | intro hTR hTmin =>
      exact Exists.intro T (And.intro (Finset.Subset.trans hTR hRS) hTmin)

/-- Every element `p` of a minimal transversal `T` is uniquely hit by some row `C_t`. -/
theorem minimalTransversal_unique_hit {m n : Nat} {A : BinMat m n} {T : Finset (Fin n)}
    (hT : IsMinimalTransversal A T) {p : Fin n} (hp : Membership.mem T p) :
    exists t : Fin m, Inter.inter (rowSupp A t) T = {p} := by
  have hnot : Not (IsTransversal A (T.erase p)) := by
    intro htr
    have heq := hT.2 (T.erase p) (Finset.erase_subset p T) htr
    have hmem : Membership.mem (T.erase p) p := by rw [heq]; exact hp
    exact (Finset.notMem_erase p T) hmem
  have hex : exists t : Fin m, Not ((Inter.inter (rowSupp A t) (T.erase p)).Nonempty) := by
    by_contra hno
    apply hnot
    intro t
    by_contra hne
    exact hno (Exists.intro t hne)
  cases hex with | intro t ht =>
  refine Exists.intro t ?_
  ext q
  simp only [Finset.mem_inter, Finset.mem_singleton]
  constructor
  . intro _h6
    cases _h6 with | intro hqC hqT =>
    by_contra hqp
    exact ht (Exists.intro q (Finset.mem_inter.mpr (And.intro hqC (Finset.mem_erase.mpr (And.intro hqp hqT)))))
  . intro heq; rw [heq]
    cases hT.1 t with | intro q hq => cases Finset.mem_inter.mp hq with | intro hqC hqT =>
    have hqp : q = p := by
      by_contra hne
      exact ht (Exists.intro q (Finset.mem_inter.mpr (And.intro hqC (Finset.mem_erase.mpr (And.intro hne hqT)))))
    rw [hqp] at hqC
    exact And.intro hqC hp

/-- Clutter blocker duality `b(b(A)) = A`: for a clutter without dominating rows, every element
`p` of row `C_t` is the unique intersection of `C_t` with some minimal transversal `T`. -/
theorem row_unique_hit_minimalTransversal {m n : Nat} {A : BinMat m n}
    (hnd : HasNoDomRows A) {t : Fin m} {p : Fin n} (hp : Membership.mem (rowSupp A t) p) :
    exists T : Finset (Fin n), IsMinimalTransversal A T /\ Inter.inter (rowSupp A t) T = {p} := by
  let U : Finset (Fin n) := Union.union (Finset.univ \ rowSupp A t) {p}
  have hU_tr : IsTransversal A U := by
    intro s
    by_cases hst : s = t
    . subst hst
      exact Exists.intro p (Finset.mem_inter.mpr
        (And.intro hp (Finset.mem_union_right _ (Finset.mem_singleton_self p))))
    . have hnsub : Not (LE.le (rowSupp A s) (rowSupp A t)) := fun hsub => hst (hnd s t hsub)
      have hex : exists q : Fin n, Membership.mem (rowSupp A s) q /\ Not (Membership.mem (rowSupp A t) q) := by
        by_contra hno
        apply hnsub
        intro q hq
        by_contra hnot
        exact hno (Exists.intro q (And.intro hq hnot))
      cases hex with | intro q _h7 => cases _h7 with | intro hqs hqt =>
      refine Exists.intro q (Finset.mem_inter.mpr (And.intro hqs (Finset.mem_union_left _ ?_)))
      exact Finset.mem_sdiff.mpr (And.intro (Finset.mem_univ q) hqt)
  cases exists_minimalTransversal_subset A U hU_tr with | intro T _h8 => cases _h8 with | intro hTU hTmin =>
  refine Exists.intro T (And.intro hTmin ?_)
  ext q
  simp only [Finset.mem_inter, Finset.mem_singleton]
  constructor
  . intro _h9
    cases _h9 with | intro hqt hqT =>
    rcases Finset.mem_union.mp (hTU hqT) with hsd | hsg
    . exact absurd hqt (Finset.mem_sdiff.mp hsd).2
    . exact Finset.mem_singleton.mp hsg
  . intro heq; rw [heq]
    cases hTmin.1 t with | intro q hq => cases Finset.mem_inter.mp hq with | intro hqt hqT =>
    have hqp : q = p := by
      rcases Finset.mem_union.mp (hTU hqT) with hsd | hsg
      . exact absurd hqt (Finset.mem_sdiff.mp hsd).2
      . exact Finset.mem_singleton.mp hsg
    rw [hqp] at hqT
    exact And.intro hp hqT

/-- Remark 2.4: under Assumptions 2.3, every minimal transversal `T` satisfies `2 <= |T| <= n - 1`
and every column `j` belongs to at least one minimal transversal. -/
theorem remark24_transversal_bounds {m n : Nat} {A : BinMat m n} (hA : Assumptions23 A) :
    (forall T : Finset (Fin n), IsMinimalTransversal A T -> 2 <= T.card /\ T.card <= n - 1) /\
    (forall j : Fin n, exists T : Finset (Fin n), IsMinimalTransversal A T /\ Membership.mem T j) := by
  have hdims := assumptions23_three_le_n_and_two_le_m hA
  constructor
  . intro T hT
    have hge2 : 2 <= T.card := by
      by_contra hlt
      by_cases hemp : T = EmptyCollection.emptyCollection
      . let t0 : Fin m := Fin.mk 0 hA.rows_pos
        cases hT.1 t0 with | intro q hq =>
        rw [hemp] at hq
        exact Finset.notMem_empty q (Finset.mem_inter.mp hq).2
      . cases Finset.nonempty_iff_ne_empty.mpr hemp with | intro p hp =>
        have hpos : 0 < T.card := Finset.card_pos.mpr (Exists.intro p hp)
        cases Finset.card_eq_one.mp (by omega : T.card = 1) with | intro q hq =>
        have hTsg : T = {p} := by
          rw [hq] at hp; rw [hq]
          rw [Finset.mem_singleton.mp hp]
        cases (hA.col_nonconst p).2 with | intro t ht => cases hT.1 t with | intro r hr =>
        cases Finset.mem_inter.mp hr with | intro hrt hrT =>
        rw [hTsg] at hrT
        rw [Finset.mem_singleton.mp hrT, mem_rowSupp_iff, ht] at hrt
        exact Bool.noConfusion hrt
    have hle : T.card <= n - 1 := by
      by_contra hgt
      have hTuniv : T = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Fintype.card_fin]
        have hle_n : T.card <= n := by simpa using Finset.card_le_univ T
        omega
      let t0 : Fin m := Fin.mk 0 hA.rows_pos
      have hct := (hA.row_card_bounds t0).1
      cases Finset.one_lt_card.mp (by omega : 1 < (rowSupp A t0).card) with | intro p _h10 =>
      cases _h10 with | intro _ _ =>
      cases minimalTransversal_unique_hit hT (by rw [hTuniv]; exact Finset.mem_univ p) with | intro s hs =>
      rw [hTuniv, Finset.inter_univ] at hs
      have hcs := (hA.row_card_bounds s).1
      rw [hs, Finset.card_singleton] at hcs
      omega
    exact And.intro hge2 hle
  . intro j
    cases (hA.col_nonconst j).1 with | intro t ht =>
    cases row_unique_hit_minimalTransversal hA.no_dom_rows (mem_rowSupp_iff.mpr ht) with | intro T _h11 =>
    cases _h11 with | intro hTmin hhit =>
    have hjT : Membership.mem T j := by
      have hj : Membership.mem (Inter.inter (rowSupp A t) T) j := by
        rw [hhit]; exact Finset.mem_singleton_self j
      exact (Finset.mem_inter.mp hj).2
    exact Exists.intro T (And.intro hTmin hjT)

end CluttersAndTransversals

/-! ## Section 2: Set-Covering Polyhedra Q(A), Qbar(A), Q*(A), and Qbar*(A) -/

section SetCoveringPolyhedra

/-- Extract a supporting functional and level from an `IsVertex` witness. -/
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

/-- Extract a supporting functional and level from an `IsAdjacent` witness. -/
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

/-- Linear system representing the linear relaxation `Q(A) = {x >= 0 | A x >= 1}` via
`-A x <= -1` and `-I x <= 0`, anchored directly on `PNP.BB23PolyhedralCircuitsCore.LinSys`. -/
def setCoverLinSys {m n : Nat} (A : BinMat m n) : LinSys 0 (m + n) n where
  A := 0
  b := 0
  B := Matrix.of fun r j =>
    if hr : r.val < m then
      -(binMatToRat A (Fin.mk r.val hr) j)
    else
      if j.val = r.val - m then -1 else 0
  d := fun r => if r.val < m then -1 else 0

/-- The unbounded linear relaxation `Q(A) = {x in Rat^n | A x >= 1, x >= 0}`. -/
def QPoly {m n : Nat} (A : BinMat m n) : Set (Fin n -> Rat) :=
  (setCoverLinSys A).poly

/-- Explicit coordinate characterization of membership in `QPoly A`. -/
theorem mem_QPoly_iff {m n : Nat} (A : BinMat m n) (x : Fin n -> Rat) :
    Membership.mem (QPoly A) x <->
      (forall j : Fin n, 0 <= x j) /\
      (forall t : Fin m, 1 <= Finset.sum (rowSupp A t) (fun j => x j)) := by
  unfold QPoly LinSys.poly
  simp only [Set.mem_ofPred_eq]
  constructor
  . intro _h12
    cases _h12 with | intro _ hB =>
    constructor
    . intro j
      have hj := hB (Fin.mk (m + j.val) (by omega))
      have hnot : Not (m + j.val < m) := by omega
      change dotProduct ((setCoverLinSys A).B (Fin.mk (m + j.val) (by omega))) x <=
        (setCoverLinSys A).d (Fin.mk (m + j.val) (by omega)) at hj
      have hd : (setCoverLinSys A).d (Fin.mk (m + j.val) (by omega)) = 0 := by
        simp [setCoverLinSys, hnot]
      have hdot : dotProduct ((setCoverLinSys A).B (Fin.mk (m + j.val) (by omega))) x = -x j := by
        unfold dotProduct
        rw [Finset.sum_eq_single j]
        . simp [setCoverLinSys, hnot]
        . intro k _ hkj
          have hkne : Ne k.val j.val := fun heq => hkj (Fin.ext heq)
          simp [setCoverLinSys, hnot, hkne]
        . intro hmem; exact absurd (Finset.mem_univ j) hmem
      rw [hdot, hd] at hj
      linarith
    . intro t
      have ht := hB (Fin.mk t.val (by omega))
      have hlt : t.val < m := t.isLt
      change dotProduct ((setCoverLinSys A).B (Fin.mk t.val (by omega))) x <=
        (setCoverLinSys A).d (Fin.mk t.val (by omega)) at ht
      have hd : (setCoverLinSys A).d (Fin.mk t.val (by omega)) = -1 := by
        simp [setCoverLinSys, hlt]
      have hrow : (setCoverLinSys A).B (Fin.mk t.val (by omega)) = -(binMatToRat A t) := by
        ext j; simp [setCoverLinSys, hlt]
      rw [hrow, neg_dotProduct, hd] at ht
      have hmul : dotProduct (binMatToRat A t) x = Finset.sum (rowSupp A t) (fun j => x j) := by
        simpa [Matrix.mulVec] using binMatToRat_mulVec_apply A x t
      linarith
  . intro _h13
    cases _h13 with | intro hx0 hxA =>
    refine And.intro (by ext i; exact Fin.elim0 i) fun r => ?_
    change dotProduct ((setCoverLinSys A).B r) x <= (setCoverLinSys A).d r
    by_cases hr : r.val < m
    . have hd : (setCoverLinSys A).d r = -1 := by simp [setCoverLinSys, hr]
      have hrow : (setCoverLinSys A).B r = -(binMatToRat A (Fin.mk r.val hr)) := by
        ext j; simp [setCoverLinSys, hr]
      rw [hrow, neg_dotProduct, hd]
      have hmul : dotProduct (binMatToRat A (Fin.mk r.val hr)) x =
          Finset.sum (rowSupp A (Fin.mk r.val hr)) (fun j => x j) := by
        simpa [Matrix.mulVec] using binMatToRat_mulVec_apply A x (Fin.mk r.val hr)
      linarith [hxA (Fin.mk r.val hr)]
    . have hd : (setCoverLinSys A).d r = 0 := by simp [setCoverLinSys, hr]
      let j : Fin n := Fin.mk (r.val - m) (by omega)
      have hdot : dotProduct ((setCoverLinSys A).B r) x = -x j := by
        unfold dotProduct
        rw [Finset.sum_eq_single j]
        . simp [setCoverLinSys, hr, j]
        . intro k _ hkj
          have hkne : Ne k.val (r.val - m) := fun heq => hkj (Fin.ext (by simp [j, heq]))
          simp [setCoverLinSys, hr, hkne]
        . intro hmem; exact absurd (Finset.mem_univ j) hmem
      rw [hdot, hd]
      linarith [hx0 j]

/-- `setCoverLinSys A` is always pointed (since `-I x <= 0` gives trivial kernel). -/
theorem setCoverLinSys_isPointed {m n : Nat} (A : BinMat m n) : IsPointed (setCoverLinSys A) := by
  intro y _ hB
  ext j
  have hj := congrFun hB (Fin.mk (m + j.val) (by omega))
  have hnot : Not (m + j.val < m) := by omega
  change dotProduct ((setCoverLinSys A).B (Fin.mk (m + j.val) (by omega))) y = 0 at hj
  have hdot : dotProduct ((setCoverLinSys A).B (Fin.mk (m + j.val) (by omega))) y = -y j := by
    unfold dotProduct
    rw [Finset.sum_eq_single j]
    . simp [setCoverLinSys, hnot]
    . intro k _ hkj
      have hkne : Ne k.val j.val := fun heq => hkj (Fin.ext heq)
      simp [setCoverLinSys, hnot, hkne]
    . intro hmem; exact absurd (Finset.mem_univ j) hmem
  rw [hdot] at hj
  simp only [Pi.zero_apply]; linarith

/-- If every row of `A` is nonempty, `onesVec n` belongs to `QPoly A`. -/
theorem onesVec_mem_QPoly {m n : Nat} {A : BinMat m n}
    (hne : forall t : Fin m, (rowSupp A t).Nonempty) : Membership.mem (QPoly A) (onesVec n) := by
  rw [mem_QPoly_iff]
  refine And.intro (fun _ => by norm_num [onesVec]) fun t => ?_
  simp only [onesVec, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hpos : 1 <= (rowSupp A t).card := Finset.card_pos.mpr (hne t)
  exact_mod_cast hpos

/-- `QPoly A` is up-monotone: increasing any coordinates preserves membership. -/
theorem QPoly_upMonotone {m n : Nat} {A : BinMat m n} {x y : Fin n -> Rat}
    (hx : Membership.mem (QPoly A) x) (hxy : forall j : Fin n, x j <= y j) :
    Membership.mem (QPoly A) y := by
  rw [mem_QPoly_iff] at hx; rw [mem_QPoly_iff]
  refine And.intro (fun j => le_trans (hx.1 j) (hxy j)) fun t => ?_
  exact le_trans (hx.2 t) (Finset.sum_le_sum fun j _ => hxy j)

/-- Whenever `QPoly A` is nonempty, its recession cone equals `nonnegOrthant n`. -/
theorem QPoly_recSet_eq_nonnegOrthant {m n : Nat} {A : BinMat m n}
    (hne : (QPoly A).Nonempty) : recSet (QPoly A) = nonnegOrthant n := by
  ext y
  constructor
  . intro hy j
    cases hne with | intro x0 hx0 =>
    by_contra hlt
    have hneg : y j < 0 := lt_of_not_ge hlt
    let t : Rat := (x0 j + 1) / (-y j)
    have ht_nn : 0 <= t :=
      div_nonneg (by linarith [((mem_QPoly_iff A x0).mp hx0).1 j]) (by linarith)
    have hmem := ((mem_QPoly_iff A _).mp (hy x0 hx0 t ht_nn)).1 j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, t] at hmem
    have hne0 : Ne (y j) 0 := by linarith
    have hcalc : (x0 j + 1) / (-y j) * y j = -(x0 j + 1) := by field_simp [hne0]
    linarith
  . intro hy x hx t ht
    exact QPoly_upMonotone hx fun j => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [mul_nonneg ht (hy j)]

/-- Every vertex of `QPoly A` lies in the unit hypercube `[0, 1]^n`. -/
theorem isVertex_QPoly_mem_unitCube {m n : Nat} {A : BinMat m n} {v : Fin n -> Rat}
    (hv : IsVertex (QPoly A) v) : Membership.mem (unitCube n) v := by
  have hvQ := (mem_QPoly_iff A v).mp hv.1
  intro j
  refine And.intro (hvQ.1 j) ?_
  by_contra hgt
  have hvj : 1 < v j := lt_of_not_ge hgt
  let eps : Rat := (v j - 1) / 2
  have heps_def : eps = (v j - 1) / 2 := rfl
  have heps : 0 < eps := by linarith
  let v1 : Fin n -> Rat := v + HSMul.hSMul eps (basisVec j)
  let v2 : Fin n -> Rat := v - HSMul.hSMul eps (basisVec j)
  have hv1Q : Membership.mem (QPoly A) v1 := QPoly_upMonotone hv.1 fun k => by
    simp only [v1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec]
    by_cases hk : k = j
    . rw [ite_eq_left hk]; linarith
    . rw [ite_eq_right hk]; linarith
  have hv2Q : Membership.mem (QPoly A) v2 := by
    rw [mem_QPoly_iff]
    refine And.intro (fun k => ?_) (fun t => ?_)
    . simp only [v2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, basisVec]
      by_cases hk : k = j
      . rw [ite_eq_left hk, hk]; linarith
      . rw [ite_eq_right hk]; linarith [hvQ.1 k]
    . by_cases hjt : Membership.mem (rowSupp A t) j
      . have hle : v2 j <= Finset.sum (rowSupp A t) (fun k => v2 k) :=
          Finset.single_le_sum (fun k _ => by
            simp only [v2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, basisVec]
            by_cases hk : k = j
            . rw [ite_eq_left hk, hk]; linarith
            . rw [ite_eq_right hk]; linarith [hvQ.1 k]) hjt
        have hv2j : 1 <= v2 j := by
          simp only [v2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, basisVec, ite_true]; linarith
        linarith
      . have heq : Finset.sum (rowSupp A t) (fun k => v2 k) =
            Finset.sum (rowSupp A t) (fun k => v k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkj : Ne k j := fun h => by rw [<- h] at hjt; exact hjt hk
          simp [v2, basisVec, ite_eq_right hkj]
        rw [heq]; exact hvQ.2 t
  cases isVertex_exists_supporting hv with | intro c hc => cases hc with | intro delta hd =>
  cases hd with | intro hval hd' => cases hd' with | intro hcv hEq =>
  have h1 := hval v1 hv1Q
  have h2 := hval v2 hv2Q
  have hsum : dotProduct c v1 + dotProduct c v2 = 2 * dotProduct c v := by
    simp only [v1, v2, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
  have hv1_in : Membership.mem ({v} : Set (Fin n -> Rat)) v1 := by
    rw [<- hEq]; exact And.intro hv1Q (by linarith)
  have hj_eq := congrFun hv1_in j
  simp only [v1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec, ite_true] at hj_eq
  linarith

/-- Linear system for the bounded linear relaxation `Qbar(A) = Q(A) cap [0, 1]^n`. -/
def setCoverBoundedLinSys {m n : Nat} (A : BinMat m n) : LinSys 0 (m + n + n) n where
  A := 0
  b := 0
  B := Matrix.of fun r j =>
    if hr : r.val < m + n then
      (setCoverLinSys A).B (Fin.mk r.val hr) j
    else
      if j.val = r.val - (m + n) then 1 else 0
  d := fun r =>
    if hr : r.val < m + n then
      (setCoverLinSys A).d (Fin.mk r.val hr)
    else 1

/-- The bounded linear relaxation `Qbar(A) = Q(A) cap [0, 1]^n`. -/
def QBarPoly {m n : Nat} (A : BinMat m n) : Set (Fin n -> Rat) :=
  (setCoverBoundedLinSys A).poly

/-- `QBarPoly A` equals `QPoly A cap unitCube n`. -/
theorem QBarPoly_eq_QPoly_inter_unitCube {m n : Nat} (A : BinMat m n) :
    QBarPoly A = Inter.inter (QPoly A) (unitCube n) := by
  ext x
  simp only [QBarPoly, QPoly, LinSys.poly, Set.mem_inter_iff, Set.mem_ofPred_eq, unitCube]
  constructor
  . intro _h14
    cases _h14 with | intro _ hB =>
    have hQ : Matrix.mulVec (setCoverLinSys A).A x = (setCoverLinSys A).b /\
        forall r : Fin (m + n), Matrix.mulVec (setCoverLinSys A).B x r <= (setCoverLinSys A).d r := by
      refine And.intro (by ext i; exact Fin.elim0 i) fun r => ?_
      have hr := hB (Fin.mk r.val (by omega))
      change dotProduct ((setCoverBoundedLinSys A).B (Fin.mk r.val (by omega))) x <=
        (setCoverBoundedLinSys A).d (Fin.mk r.val (by omega)) at hr
      have hB_eq : (setCoverBoundedLinSys A).B (Fin.mk r.val (by omega)) = (setCoverLinSys A).B r := by
        ext j; simp [setCoverBoundedLinSys, r.isLt]
      have hd_eq : (setCoverBoundedLinSys A).d (Fin.mk r.val (by omega)) = (setCoverLinSys A).d r := by
        simp [setCoverBoundedLinSys, r.isLt]
      rw [hB_eq, hd_eq] at hr
      exact hr
    refine And.intro hQ fun j => And.intro (((mem_QPoly_iff A x).mp hQ).1 j) ?_
    have hj := hB (Fin.mk (m + n + j.val) (by omega))
    have hnot : Not (m + n + j.val < m + n) := by omega
    change dotProduct ((setCoverBoundedLinSys A).B (Fin.mk (m + n + j.val) (by omega))) x <=
      (setCoverBoundedLinSys A).d (Fin.mk (m + n + j.val) (by omega)) at hj
    have hd : (setCoverBoundedLinSys A).d (Fin.mk (m + n + j.val) (by omega)) = 1 := by
      simp [setCoverBoundedLinSys, hnot]
    have hdot : dotProduct ((setCoverBoundedLinSys A).B (Fin.mk (m + n + j.val) (by omega))) x = x j := by
      unfold dotProduct
      rw [Finset.sum_eq_single j]
      . simp [setCoverBoundedLinSys, hnot]
      . intro k _ hkj
        have hkne : Ne k.val j.val := fun heq => hkj (Fin.ext heq)
        simp [setCoverBoundedLinSys, hnot, hkne]
      . intro hmem; exact absurd (Finset.mem_univ j) hmem
    rw [hdot, hd] at hj
    exact hj
  . intro _h15
    cases _h15 with | intro _h16 hcube => cases _h16 with | intro _ hQ =>
    refine And.intro (by ext i; exact Fin.elim0 i) fun r => ?_
    change dotProduct ((setCoverBoundedLinSys A).B r) x <= (setCoverBoundedLinSys A).d r
    by_cases hr : r.val < m + n
    . have hB_eq : (setCoverBoundedLinSys A).B r = (setCoverLinSys A).B (Fin.mk r.val hr) := by
        ext j; simp [setCoverBoundedLinSys, hr]
      have hd_eq : (setCoverBoundedLinSys A).d r = (setCoverLinSys A).d (Fin.mk r.val hr) := by
        simp [setCoverBoundedLinSys, hr]
      rw [hB_eq, hd_eq]
      exact hQ (Fin.mk r.val hr)
    . have hd : (setCoverBoundedLinSys A).d r = 1 := by simp [setCoverBoundedLinSys, hr]
      let j : Fin n := Fin.mk (r.val - (m + n)) (by omega)
      have hdot : dotProduct ((setCoverBoundedLinSys A).B r) x = x j := by
        unfold dotProduct
        rw [Finset.sum_eq_single j]
        . simp [setCoverBoundedLinSys, hr, j]
        . intro k _ hkj
          have hkne : Ne k.val (r.val - (m + n)) := fun heq => hkj (Fin.ext (by simp [j, heq]))
          simp [setCoverBoundedLinSys, hr, hkne]
        . intro hmem; exact absurd (Finset.mem_univ j) hmem
      rw [hdot, hd]
      exact (hcube j).2

/-- A characteristic vector `charVec T` lies in `QPoly A` iff `T` is a transversal of `A`. -/
theorem charVec_mem_QPoly_iff {m n : Nat} (A : BinMat m n) (T : Finset (Fin n)) :
    Membership.mem (QPoly A) (charVec T) <-> IsTransversal A T := by
  rw [mem_QPoly_iff]
  constructor
  . intro _h17 t
    cases _h17 with | intro _ hA =>
    have ht := hA t
    rw [<- dotProduct_charVec_left, dotProduct_charVec_charVec] at ht
    have hpos : 1 <= (Inter.inter (rowSupp A t) T).card := by exact_mod_cast ht
    exact Finset.card_pos.mp (by omega)
  . intro htr
    refine And.intro (charVec_nonneg T) fun t => ?_
    rw [<- dotProduct_charVec_left, dotProduct_charVec_charVec]
    have hpos : 1 <= (Inter.inter (rowSupp A t) T).card := Finset.card_pos.mpr (htr t)
    exact_mod_cast hpos

/-- Explicit face certificate showing `charVec T` is a vertex of `QPoly A` iff `T` is a
minimal transversal of `A`. -/
theorem isVertex_QPoly_charVec_iff {m n : Nat} (A : BinMat m n) (T : Finset (Fin n)) :
    IsVertex (QPoly A) (charVec T) <-> IsMinimalTransversal A T := by
  constructor
  . intro hv
    have htr : IsTransversal A T := (charVec_mem_QPoly_iff A T).mp hv.1
    refine And.intro htr fun R hRT hRtr => ?_
    by_contra hne
    let d : Fin n -> Rat := charVec T - charVec R
    have hd_nn : forall j : Fin n, 0 <= d j := fun j => by
      simp only [d, Pi.sub_apply]; linarith [charVec_le_iff_subset.mpr hRT j]
    have hR_in : Membership.mem (QPoly A) (charVec R) := (charVec_mem_QPoly_iff A R).mpr hRtr
    have hplus_in : Membership.mem (QPoly A) (charVec T + d) := QPoly_upMonotone hv.1 fun j => by
      simp only [Pi.add_apply]; linarith [hd_nn j]
    cases isVertex_exists_supporting hv with | intro c hc => cases hc with | intro delta hd =>
    cases hd with | intro hval hd' => cases hd' with | intro hcv hEq =>
    have h1 := hval _ hR_in
    have h2 := hval _ hplus_in
    have hsum : dotProduct c (charVec R) + dotProduct c (charVec T + d) =
        2 * dotProduct c (charVec T) := by
      have hlin : charVec R + (charVec T + d) = HSMul.hSMul (2 : Rat) (charVec T) := by
        ext j; simp only [d, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [<- dotProduct_add, hlin, dotProduct_smul, smul_eq_mul]
    have hR_mem : Membership.mem ({charVec T} : Set (Fin n -> Rat)) (charVec R) := by
      rw [<- hEq]; exact And.intro hR_in (by linarith)
    exact hne (charVec_injective hR_mem)
  . intro hmin
    have hmem : Membership.mem (QPoly A) (charVec T) := (charVec_mem_QPoly_iff A T).mpr hmin.1
    refine And.intro hmem (And.intro (Set.singleton_subset_iff.mpr hmem) (Or.inr ?_))
    have hpick : forall p : T, exists t : Fin m, Inter.inter (rowSupp A t) T = {p.1} :=
      fun p => minimalTransversal_unique_hit hmin p.2
    choose rowOf hrowOf using hpick
    let c : Fin n -> Rat := fun j =>
      -(if Membership.mem T j then 0 else 1) -
        Finset.sum T.attach (fun p => charVec (rowSupp A (rowOf p)) j)
    let delta : Rat := -(T.card : Rat)
    have hdot_c : forall x : Fin n -> Rat, dotProduct c x =
        -Finset.sum (Finset.univ \ T) (fun j => x j) -
          Finset.sum T.attach (fun p => Finset.sum (rowSupp A (rowOf p)) (fun j => x j)) := by
      intro x
      unfold dotProduct c
      simp only [sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      congr 1
      . congr 1
        calc Finset.sum Finset.univ (fun j => (if Membership.mem T j then (0 : Rat) else 1) * x j)
            = Finset.sum Finset.univ (fun j => if Not (Membership.mem T j) then x j else 0) :=
              Finset.sum_congr rfl fun j _ => by
                by_cases hj : Membership.mem T j
                . rw [ite_eq_left hj, ite_eq_right (not_not.mpr hj), zero_mul]
                . rw [ite_eq_right hj, ite_eq_left hj, one_mul]
          _ = Finset.sum (Finset.univ.filter (fun j => Not (Membership.mem T j))) (fun j => x j) := by
              rw [<- Finset.sum_filter]
          _ = Finset.sum (Finset.univ \ T) (fun j => x j) :=
              Finset.sum_congr (by ext j; simp [Finset.mem_sdiff]) fun _ _ => rfl
      . simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => dotProduct_charVec_left (rowSupp A (rowOf p)) x
    have hvalid : forall x, Membership.mem (QPoly A) x -> dotProduct c x <= delta := by
      intro x hx
      have hxQ := (mem_QPoly_iff A x).mp hx
      rw [hdot_c x]
      have h1 : 0 <= Finset.sum (Finset.univ \ T) (fun j => x j) :=
        Finset.sum_nonneg fun j _ => hxQ.1 j
      have h2 : (T.card : Rat) <=
          Finset.sum T.attach (fun p => Finset.sum (rowSupp A (rowOf p)) (fun j => x j)) := by
        calc (T.card : Rat) = Finset.sum T.attach (fun _ => (1 : Rat)) := by simp [Finset.sum_const]
          _ <= _ := Finset.sum_le_sum fun p _ => hxQ.2 (rowOf p)
      linarith
    refine Exists.intro c (Exists.intro delta (And.intro hvalid ?_))
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    . rintro rfl
      refine And.intro hmem ?_
      rw [hdot_c (charVec T)]
      have h1 : Finset.sum (Finset.univ \ T) (fun j => charVec T j) = 0 :=
        Finset.sum_eq_zero fun j hj => charVec_of_notMem (Finset.mem_sdiff.mp hj).2
      have h2 : Finset.sum T.attach (fun p => Finset.sum (rowSupp A (rowOf p)) (fun j => charVec T j)) =
          (T.card : Rat) := by
        calc _ = Finset.sum T.attach (fun _ => (1 : Rat)) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [<- dotProduct_charVec_left, dotProduct_charVec_charVec, hrowOf p, Finset.card_singleton]
              norm_num
          _ = (T.card : Rat) := by simp [Finset.sum_const]
      linarith
    . intro _h18
      cases _h18 with | intro hx hcx =>
      have hxQ := (mem_QPoly_iff A x).mp hx
      rw [hdot_c x] at hcx
      have h1 : 0 <= Finset.sum (Finset.univ \ T) (fun j => x j) :=
        Finset.sum_nonneg fun j _ => hxQ.1 j
      have h2 : (T.card : Rat) <=
          Finset.sum T.attach (fun p => Finset.sum (rowSupp A (rowOf p)) (fun j => x j)) := by
        calc (T.card : Rat) = Finset.sum T.attach (fun _ => (1 : Rat)) := by simp [Finset.sum_const]
          _ <= _ := Finset.sum_le_sum fun p _ => hxQ.2 (rowOf p)
      have hsum0 : Finset.sum (Finset.univ \ T) (fun j => x j) = 0 := by linarith
      have hsumT : Finset.sum T.attach (fun p => Finset.sum (rowSupp A (rowOf p)) (fun j => x j)) =
          (T.card : Rat) := by linarith
      have hx_out : forall j : Fin n, Not (Membership.mem T j) -> x j = 0 := fun j hj =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hxQ.1 k)).mp hsum0 j
          (Finset.mem_sdiff.mpr (And.intro (Finset.mem_univ j) hj))
      have hx_row : forall p : T, Finset.sum (rowSupp A (rowOf p)) (fun j => x j) = 1 := fun p => by
        by_contra hne
        have hgt : 1 < Finset.sum (rowSupp A (rowOf p)) (fun j => x j) :=
          lt_of_le_of_ne (hxQ.2 (rowOf p)) (Ne.symm hne)
        have hlt : Finset.sum T.attach (fun _ => (1 : Rat)) <
            Finset.sum T.attach (fun q => Finset.sum (rowSupp A (rowOf q)) (fun j => x j)) :=
          Finset.sum_lt_sum (fun q _ => hxQ.2 (rowOf q)) (Exists.intro p (And.intro (Finset.mem_attach T p) hgt))
        simp only [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one] at hlt
        linarith
      ext j
      by_cases hj : Membership.mem T j
      . rw [charVec_of_mem hj]
        let p : T := Subtype.mk j hj
        have hrow1 := hx_row p
        have hsplit : Finset.sum (rowSupp A (rowOf p)) (fun k => x k) = x j := by
          rw [Finset.sum_eq_single j]
          . intro k hk hkj
            have hkT : Not (Membership.mem T k) := by
              intro hkT
              have hmem_i : Membership.mem (Inter.inter (rowSupp A (rowOf p)) T) k :=
                Finset.mem_inter.mpr (And.intro hk hkT)
              rw [hrowOf p, Finset.mem_singleton] at hmem_i
              exact hkj hmem_i
            exact hx_out k hkT
          . intro hjnot
            have hjmem : Membership.mem (Inter.inter (rowSupp A (rowOf p)) T) j := by
              rw [hrowOf p]; exact Finset.mem_singleton_self j
            exact absurd (Finset.mem_inter.mp hjmem).1 hjnot
        linarith
      . rw [charVec_of_notMem hj]; exact hx_out j hj

/-- Blocker `b(A)` as the finite family of characteristic vectors of minimal transversals. -/
def blockerVerts {m n : Nat} (A : BinMat m n) : Set (Fin n -> Rat) :=
  {v | exists T : Finset (Fin n), IsMinimalTransversal A T /\ v = charVec T}

/-- The unbounded Set-Covering polyhedron `Q*(A) = conv(b(A)) + Q_+^n`. -/
def QStarPoly {m n : Nat} (A : BinMat m n) : Set (Fin n -> Rat) :=
  convexHull Rat (blockerVerts A) + nonnegOrthant n

/-- The bounded Set-Covering polytope `Qbar*(A) = conv({x in {0, 1}^n | A x >= 1})`. -/
def QStarBarPoly {m n : Nat} (A : BinMat m n) : Set (Fin n -> Rat) :=
  convexHull Rat {x | IsBinary x /\ Membership.mem (QPoly A) x}

/-- `QStarPoly A` is a subset of `QPoly A`. -/
theorem QStarPoly_subset_QPoly {m n : Nat} (A : BinMat m n) :
    Set.Subset (QStarPoly A) (QPoly A) := by
  intro x _h19
  cases _h19 with | intro y _h20 => cases _h20 with | intro hy _h21 => cases _h21 with | intro mu _h22 =>
  cases _h22 with | intro hmu _h23 =>
  subst _h23
  have hyQ : Membership.mem (QPoly A) y := by
    refine convexHull_min ?_ (setCoverLinSys A).poly_convex hy
    intro v _h24
    cases _h24 with | intro T _h25 => cases _h25 with | intro hT _h26 =>
    subst _h26
    exact (charVec_mem_QPoly_iff A T).mpr hT.1
  exact QPoly_upMonotone hyQ fun j => by simp only [Pi.add_apply]; linarith [hmu j]

/-- `QStarPoly A` is convex over `Rat`. -/
theorem QStarPoly_convex {m n : Nat} (A : BinMat m n) : Convex Rat (QStarPoly A) := by
  intro x1 hx1 x2 hx2 a b ha hb hab
  cases hx1 with | intro y1 _h27 => cases _h27 with | intro hy1 _h28 => cases _h28 with | intro m1 _h29 =>
  cases _h29 with | intro hm1 _h30 =>
  subst _h30
  cases hx2 with | intro y2 _h31 => cases _h31 with | intro hy2 _h32 => cases _h32 with | intro m2 _h33 =>
  cases _h33 with | intro hm2 _h34 =>
  subst _h34
  refine Exists.intro (HSMul.hSMul a y1 + HSMul.hSMul b y2)
    (And.intro ((convex_convexHull Rat _) hy1 hy2 ha hb hab)
      (Exists.intro (HSMul.hSMul a m1 + HSMul.hSMul b m2) (And.intro (fun j => ?_) ?_)))
  . simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hm1 j)) (mul_nonneg hb (hm2 j))
  . ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- `QStarPoly A` is up-monotone. -/
theorem QStarPoly_upMonotone {m n : Nat} {A : BinMat m n} {x y : Fin n -> Rat}
    (hx : Membership.mem (QStarPoly A) x) (hxy : forall j : Fin n, x j <= y j) :
    Membership.mem (QStarPoly A) y := by
  cases hx with | intro z _h35 => cases _h35 with | intro hz _h36 => cases _h36 with | intro mu _h37 =>
  cases _h37 with | intro hmu _h38 =>
  subst _h38
  refine Exists.intro z (And.intro hz (Exists.intro (mu + (y - (z + mu))) (And.intro (fun j => ?_) ?_)))
  . have hxyj := hxy j; dsimp only at hxyj
    simp only [Pi.add_apply] at hxyj; simp only [Pi.add_apply, Pi.sub_apply]; linarith [hmu j]
  . ext j; simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- Helper: every nonnegative rational vector `mu` scaled by a common positive integer denominator
`D >= 1` becomes a nonnegative integer vector. -/
private theorem exists_pos_nat_mul_nonnegInt {n : Nat} {mu : Fin n -> Rat}
    (hmu : Membership.mem (nonnegOrthant n) mu) :
    exists D : Nat, 1 <= D /\ IsNonnegInt (HSMul.hSMul (D : Rat) mu) := by
  let D : Nat := Finset.prod Finset.univ (fun j : Fin n => (mu j).den)
  have hDpos : 1 <= D := by
    have h : 0 < D := Finset.prod_pos fun j _ => (mu j).pos
    omega
  refine Exists.intro D (And.intro hDpos fun j => ?_)
  cases Finset.dvd_prod_of_mem (fun k : Fin n => (mu k).den) (Finset.mem_univ j) with | intro q hq =>
  have hnum_nn : 0 <= (mu j).num := Rat.num_nonneg.mpr (hmu j)
  refine Exists.intro ((mu j).num.toNat * q) ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  have hden_ne : Ne ((mu j).den : Rat) 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (mu j).pos)
  have hmu_eq : mu j = ((mu j).num : Rat) / ((mu j).den : Rat) := (Rat.num_div_den (mu j)).symm
  have htoNat : (((mu j).num.toNat : Nat) : Rat) = ((mu j).num : Rat) := by
    rw [<- Int.cast_natCast, Int.toNat_of_nonneg hnum_nn]
  have hD_eq : (D : Rat) = ((mu j).den : Rat) * (q : Rat) := by
    dsimp only [D]; rw [hq, Nat.cast_mul]
  calc (D : Rat) * mu j
      = ((mu j).den : Rat) * (q : Rat) * mu j := by rw [hD_eq]
    _ = ((mu j).den : Rat) * (q : Rat) * (((mu j).num : Rat) / ((mu j).den : Rat)) := by congr 1
    _ = ((mu j).num : Rat) * (q : Rat) := by field_simp [hden_ne]
    _ = (((mu j).num.toNat * q : Nat) : Rat) := by rw [Nat.cast_mul, htoNat]

/-- Equation (2.1): `Q*(A)` equals the convex hull of all nonnegative integer solutions of
`A x >= 1, x >= 0`. -/
theorem QStarPoly_eq_conv_nonnegInt {m n : Nat} (A : BinMat m n) :
    QStarPoly A = convexHull Rat {x | IsNonnegInt x /\ Membership.mem (QPoly A) x} := by
  apply Set.Subset.antisymm
  . intro x _h39
    cases _h39 with | intro y _h40 => cases _h40 with | intro hy _h41 => cases _h41 with | intro mu _h42 =>
    cases _h42 with | intro hmu _h43 =>
    subst _h43
    cases exists_pos_nat_mul_nonnegInt hmu with | intro D _h44 => cases _h44 with | intro hD hDint =>
    let S : Set (Fin n -> Rat) := {z | IsNonnegInt z /\ Membership.mem (QPoly A) z}
    have hconv : Convex Rat {w | Membership.mem (convexHull Rat S) (w + mu)} := by
      intro w1 hw1 w2 hw2 a b ha hb hab
      show Membership.mem (convexHull Rat S) ((HSMul.hSMul a w1 + HSMul.hSMul b w2) + mu)
      have hlin : (HSMul.hSMul a w1 + HSMul.hSMul b w2) + mu =
          HSMul.hSMul a (w1 + mu) + HSMul.hSMul b (w2 + mu) := by
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc a * w1 j + b * w2 j + mu j
            = a * w1 j + b * w2 j + (a + b) * mu j := by rw [hab, one_mul]
          _ = a * (w1 j + mu j) + b * (w2 j + mu j) := by ring
      rw [hlin]
      exact (convex_convexHull Rat S) hw1 hw2 ha hb hab
    refine convexHull_min ?_ hconv hy
    intro v _h45
    cases _h45 with | intro T _h46 => cases _h46 with | intro hT _h47 =>
    subst _h47
    show Membership.mem (convexHull Rat S) (charVec T + mu)
    have hvS : Membership.mem S (charVec T) :=
      And.intro (isNonnegInt_of_isBinary (isBinary_charVec T)) ((charVec_mem_QPoly_iff A T).mpr hT.1)
    have hvD_S : Membership.mem S (charVec T + HSMul.hSMul (D : Rat) mu) := by
      refine And.intro (fun j => ?_) (QPoly_upMonotone hvS.2 fun j => ?_)
      . cases hvS.1 j with | intro k1 hk1 =>
        cases hDint j with | intro k2 hk2 =>
        exact Exists.intro (k1 + k2) (by simp only [Pi.add_apply, Nat.cast_add, hk1, hk2])
      . simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith [mul_nonneg (Nat.cast_nonneg D : (0 : Rat) <= (D : Rat)) (hmu j)]
    have hDne : Ne (D : Rat) 0 := Nat.cast_ne_zero.mpr (by omega)
    have hDge1 : (1 : Rat) <= (D : Rat) := by exact_mod_cast hD
    let a : Rat := 1 - (1 : Rat) / (D : Rat)
    let b : Rat := (1 : Rat) / (D : Rat)
    have ha : 0 <= a := by
      have hle : (1 : Rat) / (D : Rat) <= 1 := (div_le_one (by linarith)).mpr hDge1
      linarith
    have hb : 0 <= b := div_nonneg (by norm_num) (by linarith)
    have heq : charVec T + mu =
        HSMul.hSMul a (charVec T) + HSMul.hSMul b (charVec T + HSMul.hSMul (D : Rat) mu) := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b]
      field_simp [hDne]; ring
    rw [heq]
    exact (convex_convexHull Rat S) (subset_convexHull Rat S hvS)
      (subset_convexHull Rat S hvD_S) ha hb (by simp only [a, b]; ring)
  . refine convexHull_min ?_ (QStarPoly_convex A)
    intro z _h48
    cases _h48 with | intro hz_int hz_Q =>
    have htr : IsTransversal A (supp z) := by
      intro t
      have ht := ((mem_QPoly_iff A z).mp hz_Q).2 t
      by_contra hemp
      have hsum0 : Finset.sum (rowSupp A t) (fun j => z j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        by_contra hne0
        exact hemp (Exists.intro j (Finset.mem_inter.mpr (And.intro hj (mem_supp_iff.mpr hne0))))
      linarith
    cases exists_minimalTransversal_subset A (supp z) htr with | intro T _h49 =>
    cases _h49 with | intro hTsub hTmin =>
    have hdiff_nn : Membership.mem (nonnegOrthant n) (z - charVec T) := by
      intro j
      simp only [Pi.sub_apply]
      by_cases hj : Membership.mem T j
      . rw [charVec_of_mem hj]
        cases hz_int j with | intro k hk =>
        have hk0 : Ne k 0 := by
          intro h0; rw [h0, Nat.cast_zero] at hk
          exact (mem_supp_iff.mp (hTsub hj)) hk
        have hk1q : (1 : Rat) <= (k : Rat) := by exact_mod_cast (show 1 <= k by omega)
        linarith
      . rw [charVec_of_notMem hj]; linarith [((mem_QPoly_iff A z).mp hz_Q).1 j]
    exact Exists.intro (charVec T)
      (And.intro (subset_convexHull Rat _ (Exists.intro T (And.intro hTmin rfl)))
        (Exists.intro (z - charVec T) (And.intro hdiff_nn (by ext j; simp))))

/-- Any point `v` in `convexHull Rat S` that is a vertex of `P` (`S <= P`) belongs to `S`. -/
theorem mem_of_isVertex_of_mem_convexHull {n : Nat} {P S : Set (Fin n -> Rat)}
    (hSP : Set.Subset S P) {v : Fin n -> Rat} (hv : IsVertex P v)
    (hvC : Membership.mem (convexHull Rat S) v) : Membership.mem S v := by
  rcases hv.2.2 with hemp | _h215
  . have hmem : Membership.mem ({v} : Set (Fin n -> Rat)) v := rfl
    rw [hemp] at hmem; exact absurd hmem (Set.notMem_empty v)
  . cases _h215 with | intro c _h216 =>
    cases _h216 with | intro delta _h217 => cases _h217 with | intro hval hEq =>
    have hcv : dotProduct c v = delta := by
      have hv_in : Membership.mem {x | Membership.mem P x /\ dotProduct c x = delta} v := by
        rw [<- hEq]; rfl
      exact hv_in.2
    by_contra hvnot
    have hlt_S : forall u, Membership.mem S u -> dotProduct c u < delta := fun u hu =>
      lt_of_le_of_ne (hval u (hSP hu)) fun heq => by
        have hu_mem : Membership.mem ({v} : Set (Fin n -> Rat)) u := by
          rw [hEq]; exact And.intro (hSP hu) heq
        have huv : u = v := hu_mem
        rw [huv] at hu; exact hvnot hu
    have hconv : Convex Rat {u | dotProduct c u < delta} := by
      intro x hx y hy a b ha hb hab
      show dotProduct c (HSMul.hSMul a x + HSMul.hSMul b y) < delta
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      by_cases ha0 : a = 0
      . have hb1 : b = 1 := by linarith
        rw [ha0, hb1, zero_mul, one_mul, zero_add]; exact hy
      . have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 : a * dotProduct c x < a * delta := mul_lt_mul_of_pos_left hx hap
        have h2 : b * dotProduct c y <= b * delta := mul_le_mul_of_nonneg_left (le_of_lt hy) hb
        calc a * dotProduct c x + b * dotProduct c y < a * delta + b * delta := by linarith
          _ = (a + b) * delta := by ring
          _ = delta := by rw [hab, one_mul]
    have hstrict : dotProduct c v < delta := convexHull_min hlt_S hconv hvC
    linarith

/-- The vertices of `QStarPoly A` are precisely the characteristic vectors of minimal
transversals of `A` (the blocker `b(A)`). -/
theorem isVertex_QStarPoly_iff {m n : Nat} (A : BinMat m n) (v : Fin n -> Rat) :
    IsVertex (QStarPoly A) v <->
      exists T : Finset (Fin n), IsMinimalTransversal A T /\ v = charVec T := by
  constructor
  . intro hv
    cases hv.1 with | intro y _h50 => cases _h50 with | intro hy _h51 => cases _h51 with | intro mu _h52 =>
    cases _h52 with | intro hmu _h53 =>
    subst _h53
    have hmu0 : mu = 0 := by
      by_contra hne
      have hy_in : Membership.mem (QStarPoly A) y :=
        Exists.intro y (And.intro hy (Exists.intro 0 (And.intro (fun _ => le_rfl) (add_zero y))))
      have hplus_in : Membership.mem (QStarPoly A) (y + HSMul.hSMul (2 : Rat) mu) :=
        Exists.intro y (And.intro hy (Exists.intro (HSMul.hSMul (2 : Rat) mu)
          (And.intro (fun j => by simp only [Pi.smul_apply, smul_eq_mul]; linarith [hmu j]) rfl)))
      cases isVertex_exists_supporting hv with | intro c hc => cases hc with | intro delta hd =>
      cases hd with | intro hval hd' => cases hd' with | intro hcv hEq =>
      have h1 := hval y hy_in
      have h2 := hval (y + HSMul.hSMul (2 : Rat) mu) hplus_in
      have hsum : dotProduct c y + dotProduct c (y + HSMul.hSMul (2 : Rat) mu) =
          2 * dotProduct c (y + mu) := by
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
      have hy_eq : y = y + mu := by
        have : Membership.mem ({y + mu} : Set (Fin n -> Rat)) y := by
          rw [<- hEq]; exact And.intro hy_in (by linarith)
        exact this
      apply hne; ext j; have h1 := congrFun hy_eq j
      simp only [Pi.add_apply] at h1; simp only [Pi.zero_apply]; linarith
    have hv' : IsVertex (QStarPoly A) y := by
      have heq : (fun x1 x2 => x1 + x2) y mu = y := by dsimp only; rw [hmu0, add_zero]
      rwa [heq] at hv
    have hsub : Set.Subset (blockerVerts A) (QStarPoly A) := fun u hu =>
      Exists.intro u (And.intro (subset_convexHull Rat _ hu)
        (Exists.intro 0 (And.intro (fun _ => le_rfl) (add_zero u))))
    have hgoal := mem_of_isVertex_of_mem_convexHull hsub hv' hy
    have heq : (fun x1 x2 => x1 + x2) y mu = y := by dsimp only; rw [hmu0, add_zero]
    rw [heq]; exact hgoal
  . intro _h54
    cases _h54 with | intro T _h55 => cases _h55 with | intro hT _h56 =>
    subst _h56
    have hvQ : IsVertex (QPoly A) (charVec T) := (isVertex_QPoly_charVec_iff A T).mpr hT
    have hvS : Membership.mem (QStarPoly A) (charVec T) :=
      Exists.intro (charVec T)
        (And.intro (subset_convexHull Rat _ (Exists.intro T (And.intro hT rfl)))
          (Exists.intro 0 (And.intro (fun _ => le_rfl) (add_zero _))))
    refine And.intro hvS (And.intro (Set.singleton_subset_iff.mpr hvS) ?_)
    cases isVertex_exists_supporting hvQ with | intro c hc => cases hc with | intro delta hd =>
    cases hd with | intro hval hd' => cases hd' with | intro hcv hEq =>
    refine Or.inr (Exists.intro c (Exists.intro delta
      (And.intro (fun x hx => hval x (QStarPoly_subset_QPoly A hx)) ?_)))
    ext x; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact Iff.intro (fun hx => by rw [hx]; exact And.intro hvS hcv)
      (fun hx => show Membership.mem ({charVec T} : Set _) x by
        rw [<- hEq]; exact And.intro (QStarPoly_subset_QPoly A hx.1) hx.2)

/-- Minkowski-Weyl vertex-and-orthant decomposition of `QPoly A` whenever it is nonempty. -/
theorem QPoly_eq_conv_vertices_add_nonnegOrthant {m n : Nat} (A : BinMat m n)
    (hne : (QPoly A).Nonempty) :
    QPoly A = convexHull Rat {v | IsVertex (QPoly A) v} + nonnegOrthant n := by
  have hmw : QPoly A = convexHull Rat {v | IsVertex (QPoly A) v} + recSet (QPoly A) :=
    pointed_polyhedron_eq_conv_vertices_add_rec (setCoverLinSys A) (setCoverLinSys_isPointed A) hne
  rw [QPoly_recSet_eq_nonnegOrthant hne] at hmw
  exact hmw

end SetCoveringPolyhedra

/-! ## Section 3: Farkas Infeasibility, Proposition 2.5, Proposition 2.6, and Strict Cuts -/

section UpMonotoneAndProp25

/-- Exact rational Farkas infeasibility lemma derived directly from `farkas_homogeneous_iff`:
`M *v x <= b` has no solution iff there exists `y >= 0` with `M^T *v y = 0` and `y . b < 0`. -/
theorem farkas_infeasible_iff {m d : Nat} (M : Matrix (Fin m) (Fin d) Rat) (b : Fin m -> Rat) :
    (Not (exists x : Fin d -> Rat, Matrix.mulVec M x <= b)) <->
      exists y : Fin m -> Rat, (forall i : Fin m, 0 <= y i) /\
        Matrix.mulVec (Matrix.transpose M) y = 0 /\ dotProduct y b < 0 := by
  constructor
  . intro hno
    let M' : Matrix (Fin (m + 1)) (Fin (d + 1)) Rat :=
      Matrix.of fun r c =>
        if hr : r.val < m then
          if hc : c.val < d then M (Fin.mk r.val hr) (Fin.mk c.val hc) else -(b (Fin.mk r.val hr))
        else
          if c.val < d then 0 else -1
    let c' : Fin (d + 1) -> Rat := fun c => if c.val < d then 0 else 1
    have himp : forall z : Fin (d + 1) -> Rat, Matrix.mulVec M' z <= 0 -> dotProduct c' z <= 0 := by
      intro z hz
      have hlast := hz (Fin.mk m (by omega))
      have hdot_last : Matrix.mulVec M' z (Fin.mk m (by omega)) = -z (Fin.mk d (by omega)) := by
        change dotProduct (M' (Fin.mk m (by omega))) z = -z (Fin.mk d (by omega))
        unfold dotProduct
        rw [Finset.sum_eq_single (Fin.mk d (by omega))]
        . simp [M']
        . intro k _ hkd
          have hklt : k.val < d := by
            have := k.isLt; have hne : Ne k.val d := fun h => hkd (Fin.ext h); omega
          simp [M', hklt]
        . intro hmem; exact absurd (Finset.mem_univ _) hmem
      have ht_nn : 0 <= z (Fin.mk d (by omega)) := by
        change Matrix.mulVec M' z (Fin.mk m (by omega)) <= 0 at hlast
        rw [hdot_last] at hlast; linarith
      have hcz : dotProduct c' z = z (Fin.mk d (by omega)) := by
        unfold dotProduct
        rw [Finset.sum_eq_single (Fin.mk d (by omega))]
        . simp [c']
        . intro k _ hkd
          have hklt : k.val < d := by
            have := k.isLt; have hne : Ne k.val d := fun h => hkd (Fin.ext h); omega
          simp [c', hklt]
        . intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hcz]
      by_contra hpos
      have ht_pos : 0 < z (Fin.mk d (by omega)) := lt_of_not_ge hpos
      let x : Fin d -> Rat := fun j => z (Fin.mk j.val (by omega)) / z (Fin.mk d (by omega))
      apply hno
      refine Exists.intro x fun i => ?_
      have hi := hz (Fin.mk i.val (by omega))
      change dotProduct (M' (Fin.mk i.val (by omega))) z <= 0 at hi
      have hrow_i : dotProduct (M' (Fin.mk i.val (by omega))) z =
          dotProduct (M i) (fun j => z (Fin.mk j.val (by omega))) - b i * z (Fin.mk d (by omega)) := by
        unfold dotProduct
        rw [Fin.sum_univ_castSucc]
        have h1 : Finset.sum Finset.univ
            (fun j : Fin d => M' (Fin.mk i.val (by omega)) j.castSucc * z j.castSucc) =
            Finset.sum Finset.univ (fun j : Fin d => M i j * z (Fin.mk j.val (by omega))) :=
          Finset.sum_congr rfl fun j _ => by
            dsimp only [M', Matrix.of_apply, Fin.val_castSucc]
            rw [dite_eq_left i.isLt, dite_eq_left j.isLt]; rfl
        have h2 : M' (Fin.mk i.val (by omega)) (Fin.last d) * z (Fin.last d) =
            -(b i) * z (Fin.mk d (by omega)) := by
          dsimp only [M', Matrix.of_apply, Fin.val_last]
          rw [dite_eq_left i.isLt, dite_eq_right (Nat.lt_irrefl d)]; rfl
        rw [h1, h2]; ring
      rw [hrow_i] at hi
      change dotProduct (M i) x <= b i
      have hdiv : dotProduct (M i) x =
          dotProduct (M i) (fun j => z (Fin.mk j.val (by omega))) / z (Fin.mk d (by omega)) := by
        unfold dotProduct x; rw [finset_sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hdiv, rat_div_le_iff ht_pos]; linarith
    cases (farkas_homogeneous_iff M' c').mp himp with | intro w _h58 => cases _h58 with | intro hw_nn hw_eq =>
    let y : Fin m -> Rat := fun i => w (Fin.mk i.val (by omega))
    refine Exists.intro y (And.intro (fun i => hw_nn _) (And.intro ?_ ?_))
    . ext j
      have hj := congrFun hw_eq (Fin.mk j.val (by omega))
      change dotProduct (Matrix.transpose M' (Fin.mk j.val (by omega))) w =
        c' (Fin.mk j.val (by omega)) at hj
      have hcj : c' (Fin.mk j.val (by omega)) = 0 := by simp [c', j.isLt]
      rw [hcj] at hj
      change dotProduct (Matrix.transpose M j) y = 0
      rw [<- hj]
      unfold dotProduct; rw [Fin.sum_univ_castSucc]
      have h1 : Finset.sum Finset.univ
          (fun i : Fin m => Matrix.transpose M' (Fin.mk j.val (by omega)) i.castSucc * w i.castSucc) =
          Finset.sum Finset.univ (fun i : Fin m => Matrix.transpose M j i * y i) :=
        Finset.sum_congr rfl fun i _ => by
          dsimp only [M', Matrix.transpose_apply, Matrix.of_apply, Fin.val_castSucc, y]
          rw [dite_eq_left i.isLt, dite_eq_left j.isLt]; rfl
      have h2 : Matrix.transpose M' (Fin.mk j.val (by omega)) (Fin.last m) * w (Fin.last m) = 0 := by
        simp [M', Matrix.transpose_apply, j.isLt]
      rw [h1, h2, add_zero]
    . have hd := congrFun hw_eq (Fin.mk d (by omega))
      change dotProduct (Matrix.transpose M' (Fin.mk d (by omega))) w =
        c' (Fin.mk d (by omega)) at hd
      have hcd : c' (Fin.mk d (by omega)) = 1 := by simp [c']
      rw [hcd] at hd
      unfold dotProduct at hd; unfold dotProduct
      rw [Fin.sum_univ_castSucc] at hd
      have h1 : Finset.sum Finset.univ
          (fun i : Fin m => Matrix.transpose M' (Fin.mk d (by omega)) i.castSucc * w i.castSucc) =
          -(Finset.sum Finset.univ (fun i : Fin m => y i * b i)) := by
        rw [<- Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hnot : Not (d < d) := by omega
        simp only [M', Matrix.transpose_apply, Matrix.of_apply, Fin.val_castSucc, i.isLt,
          dite_eq_left, hnot, dite_false, y]
        change -(b i) * w (Fin.mk i.val (by omega)) = -(w (Fin.mk i.val (by omega)) * b i)
        ring
      have h2 : Matrix.transpose M' (Fin.mk d (by omega)) (Fin.last m) * w (Fin.last m) =
          -w (Fin.last m) := by
        simp [M', Matrix.transpose_apply]
      rw [h1, h2] at hd
      linarith [hw_nn (Fin.last m)]
  . intro _h59 _h62
    cases _h59 with | intro y _h60 => cases _h60 with | intro hy_nn _h61 => cases _h61 with | intro hyM hyb =>
    cases _h62 with | intro x hx =>
    have h1 : dotProduct y (Matrix.mulVec M x) <= dotProduct y b :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hy_nn i)
    have h2 : dotProduct y (Matrix.mulVec M x) = 0 := by
      rw [<- transpose_mulVec_dotProduct, hyM, zero_dotProduct]
    linarith

/-- Package characterizing a finitely generated up-monotone polyhedron `R = conv(V) + Q_+^n`
whose vertices are precisely the finite family `V`. -/
structure IsUpMonotonePoly {n : Nat} (R : Set (Fin n -> Rat)) (V : Finset (Fin n -> Rat)) : Prop where
  -- `R` equals `conv(V) + Q_+^n`.
  eq_conv_add : R = convexHull Rat (V : Set (Fin n -> Rat)) + nonnegOrthant n
  -- Every vertex of `R` belongs to `V`, and every element of `V` is a vertex of `R`.
  vert_iff : forall v : Fin n -> Rat, IsVertex R v <-> Membership.mem V v

/-- Every `QPoly A` with nonempty feasible region is a finitely generated up-monotone polyhedron. -/
theorem exists_isUpMonotonePoly_QPoly {m n : Nat} (A : BinMat m n) (hne : (QPoly A).Nonempty) :
    exists V : Finset (Fin n -> Rat), IsUpMonotonePoly (QPoly A) V := by
  cases finite_vertices (setCoverLinSys A) with
  | intro V hV =>
    refine Exists.intro V { eq_conv_add := ?_, vert_iff := fun v => (hV v).symm }
    have hset : (V : Set (Fin n -> Rat)) = {v | IsVertex (QPoly A) v} := by ext v; exact hV v
    rw [hset]; exact QPoly_eq_conv_vertices_add_nonnegOrthant A hne

/-- Every `QStarPoly A` is a finitely generated up-monotone polyhedron with vertex family `b(A)`. -/
theorem exists_isUpMonotonePoly_QStarPoly {m n : Nat} (A : BinMat m n) :
    exists V : Finset (Fin n -> Rat), IsUpMonotonePoly (QStarPoly A) V := by
  classical
  let Tmin : Finset (Finset (Fin n)) := Finset.univ.filter (fun T => IsMinimalTransversal A T)
  let V : Finset (Fin n -> Rat) := Tmin.image charVec
  have hVset : (V : Set (Fin n -> Rat)) = blockerVerts A := by
    ext v
    simp only [V, Tmin, blockerVerts, Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    constructor
    . intro _h63
      cases _h63 with | intro T _h64 => cases _h64 with | intro hT _h65 =>
      subst _h65
      exact Exists.intro T (And.intro hT rfl)
    . intro _h66
      cases _h66 with | intro T _h67 => cases _h67 with | intro hT _h68 =>
      subst _h68
      exact Exists.intro T (And.intro hT rfl)
  refine Exists.intro V { eq_conv_add := ?_, vert_iff := fun v => ?_ }
  . rw [hVset]; rfl
  . rw [isVertex_QStarPoly_iff]
    change (exists T, IsMinimalTransversal A T /\ v = charVec T) <->
      Membership.mem (V : Set (Fin n -> Rat)) v
    rw [hVset]; rfl

/-- Any `IsUpMonotonePoly R V` is up-monotone. -/
theorem IsUpMonotonePoly.upMonotone {n : Nat} {R : Set (Fin n -> Rat)} {V : Finset (Fin n -> Rat)}
    (hR : IsUpMonotonePoly R V) {x y : Fin n -> Rat} (hx : Membership.mem R x)
    (hxy : forall j : Fin n, x j <= y j) : Membership.mem R y := by
  rw [hR.eq_conv_add] at hx; rw [hR.eq_conv_add]
  cases hx with | intro z _h69 => cases _h69 with | intro hz _h70 => cases _h70 with | intro mu _h71 =>
  cases _h71 with | intro hmu _h72 =>
  subst _h72
  refine Exists.intro z (And.intro hz (Exists.intro (mu + (y - (z + mu))) (And.intro (fun j => ?_) ?_)))
  . have hxyj := hxy j; dsimp only at hxyj
    simp only [Pi.add_apply] at hxyj; simp only [Pi.add_apply, Pi.sub_apply]; linarith [hmu j]
  . ext j; simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- Any `IsUpMonotonePoly R V` is convex over `Rat`. -/
theorem IsUpMonotonePoly.convex {n : Nat} {R : Set (Fin n -> Rat)} {V : Finset (Fin n -> Rat)}
    (hR : IsUpMonotonePoly R V) : Convex Rat R := by
  rw [hR.eq_conv_add]
  intro x1 hx1 x2 hx2 a b ha hb hab
  cases hx1 with | intro y1 _h73 => cases _h73 with | intro hy1 _h74 => cases _h74 with | intro m1 _h75 =>
  cases _h75 with | intro hm1 _h76 =>
  subst _h76
  cases hx2 with | intro y2 _h77 => cases _h77 with | intro hy2 _h78 => cases _h78 with | intro m2 _h79 =>
  cases _h79 with | intro hm2 _h80 =>
  subst _h80
  refine Exists.intro (HSMul.hSMul a y1 + HSMul.hSMul b y2)
    (And.intro ((convex_convexHull Rat _) hy1 hy2 ha hb hab)
      (Exists.intro (HSMul.hSMul a m1 + HSMul.hSMul b m2) (And.intro (fun j => ?_) ?_)))
  . simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hm1 j)) (mul_nonneg hb (hm2 j))
  . ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Membership in `convexHull Rat {u, v}` is equivalent to `t * u + (1 - t) * v` for `t in [0, 1]`. -/
theorem mem_segment_iff {n : Nat} {u v x : Fin n -> Rat} :
    Membership.mem (convexHull Rat ({u, v} : Set (Fin n -> Rat))) x <->
      exists t : Rat, 0 <= t /\ t <= 1 /\ x = HSMul.hSMul t u + HSMul.hSMul (1 - t) v := by
  constructor
  . intro hx
    have hconv : Convex Rat {z | exists t : Rat, 0 <= t /\ t <= 1 /\
        z = HSMul.hSMul t u + HSMul.hSMul (1 - t) v} := by
      intro x1 hx1 x2 hx2 a b ha hb hab
      cases hx1 with | intro t1 _h82 => cases _h82 with | intro ht1a _h83 => cases _h83 with | intro ht1b _h84 =>
      subst _h84
      cases hx2 with | intro t2 _h82b => cases _h82b with | intro ht2a _h83b => cases _h83b with | intro ht2b _h84b =>
      subst _h84b
      refine Exists.intro (a * t1 + b * t2) (And.intro (by nlinarith) (And.intro (by nlinarith) ?_))
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc a * (t1 * u j + (1 - t1) * v j) + b * (t2 * u j + (1 - t2) * v j)
          = (a * t1 + b * t2) * u j + ((a + b) - (a * t1 + b * t2)) * v j := by ring
        _ = (a * t1 + b * t2) * u j + (1 - (a * t1 + b * t2)) * v j := by rw [hab]
    refine convexHull_min ?_ hconv hx
    rintro z (rfl | rfl)
    . exact Exists.intro 1 (And.intro (by norm_num) (And.intro le_rfl (by ext j; simp)))
    . exact Exists.intro 0 (And.intro le_rfl (And.intro (by norm_num) (by ext j; simp)))
  . intro _h85
    cases _h85 with | intro t _h86 => cases _h86 with | intro ht0 _h87 => cases _h87 with | intro ht1 _h88 =>
    subst _h88
    exact (convex_convexHull Rat ({u, v} : Set (Fin n -> Rat)))
      (subset_convexHull Rat ({u, v} : Set (Fin n -> Rat)) (Or.inl rfl))
      (subset_convexHull Rat ({u, v} : Set (Fin n -> Rat)) (Or.inr rfl)) ht0 (by linarith) (by ring)

/-- Any element of `convexHull Rat (V : Set _)` for a finite family `V` is a finite
convex combination `Finset.sum V (fun u => HSMul.hSMul (lam u) u)`. -/
theorem mem_convexHull_finset_iff {n : Nat} (V : Finset (Fin n -> Rat)) (x : Fin n -> Rat) :
    Membership.mem (convexHull Rat (V : Set (Fin n -> Rat))) x <->
      exists lam : (Fin n -> Rat) -> Rat,
        (forall u, Membership.mem V u -> 0 <= lam u) /\
        Finset.sum V lam = 1 /\
        x = Finset.sum V (fun u => HSMul.hSMul (lam u) u) := by
  classical
  constructor
  . intro hx
    have hconv : Convex Rat {z | exists lam : (Fin n -> Rat) -> Rat,
        (forall u, Membership.mem V u -> 0 <= lam u) /\
        Finset.sum V lam = 1 /\
        z = Finset.sum V (fun u => HSMul.hSMul (lam u) u)} := by
      intro x1 hx1 x2 hx2 a b ha hb hab
      cases hx1 with | intro l1 _h90 => cases _h90 with | intro hl1 _h91 => cases _h91 with | intro hs1 _h92 =>
      subst _h92
      cases hx2 with | intro l2 _h90b => cases _h90b with | intro hl2 _h91b => cases _h91b with | intro hs2 _h92b =>
      subst _h92b
      refine Exists.intro (fun u => a * l1 u + b * l2 u)
        (And.intro (fun u hu => add_nonneg (mul_nonneg ha (hl1 u hu)) (mul_nonneg hb (hl2 u hu)))
          (And.intro ?_ ?_))
      . rw [Finset.sum_add_distrib, <- Finset.mul_sum, <- Finset.mul_sum, hs1, hs2]; linarith
      . ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
          Finset.mul_sum, <- Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => by ring
    refine convexHull_min ?_ hconv hx
    intro u hu
    refine Exists.intro (fun w => if w = u then 1 else 0) (And.intro (fun w _ => ?_) (And.intro ?_ ?_))
    . dsimp only
      by_cases hw : w = u
      . rw [ite_eq_left hw]; norm_num
      . rw [ite_eq_right hw]
    . rw [Finset.sum_eq_single u]
      . exact ite_eq_left rfl
      . intro w _ hwu; exact ite_eq_right hwu
      . intro hnot; exact absurd hu hnot
    . rw [Finset.sum_eq_single u]
      . dsimp only; rw [ite_eq_left rfl, one_smul]
      . intro w _ hwu; dsimp only; rw [ite_eq_right hwu, zero_smul]
      . intro hnot; exact absurd hu hnot
  . intro _h93
    cases _h93 with | intro lam _h94 => cases _h94 with | intro hlam _h95 => cases _h95 with | intro hsum _h96 =>
    subst _h96
    exact sum_smul_mem_convexHull V lam id hlam hsum (fun u hu => hu)

/-- Addendum Lemma 2.1(a): a vertex `xi` of an up-monotone polyhedron `R` is minimal in `R`. -/
theorem addendum_lemma21_a {n : Nat} {R : Set (Fin n -> Rat)} {V : Finset (Fin n -> Rat)}
    (hR : IsUpMonotonePoly R V) {xi x : Fin n -> Rat} (hxi : IsVertex R xi)
    (hx : Membership.mem R x) (hle : forall j : Fin n, x j <= xi j) : x = xi := by
  have hplus : Membership.mem R (xi + (xi - x)) := hR.upMonotone hxi.1 fun j => by
    simp only [Pi.add_apply, Pi.sub_apply]; linarith [hle j]
  cases isVertex_exists_supporting hxi with | intro c hc => cases hc with | intro delta hd =>
  cases hd with | intro hval hd' => cases hd' with | intro hcxi hEq =>
  have h1 := hval x hx
  have h2 := hval (xi + (xi - x)) hplus
  have hsum : dotProduct c x + dotProduct c (xi + (xi - x)) = 2 * dotProduct c xi := by
    have hlin : x + (xi + (xi - x)) = HSMul.hSMul (2 : Rat) xi := by
      ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [<- dotProduct_add, hlin, dotProduct_smul, smul_eq_mul]
  have hx_mem : Membership.mem ({xi} : Set (Fin n -> Rat)) x := by
    rw [<- hEq]; exact And.intro hx (by linarith)
  exact hx_mem

/-- Addendum Lemma 2.1(b): if `x` and `x + mu` (`mu >= 0`) both lie on `[xi, eta]`, then `mu = 0`. -/
theorem addendum_lemma21_b {n : Nat} {R : Set (Fin n -> Rat)} {V : Finset (Fin n -> Rat)}
    (hR : IsUpMonotonePoly R V) {xi eta x mu : Fin n -> Rat}
    (hxi : IsVertex R xi) (heta : IsVertex R eta) (hne : Ne xi eta)
    (hx : Membership.mem (convexHull Rat ({xi, eta} : Set (Fin n -> Rat))) x)
    (hmu : Membership.mem (nonnegOrthant n) mu)
    (hxm : Membership.mem (convexHull Rat ({xi, eta} : Set (Fin n -> Rat))) (x + mu)) : mu = 0 := by
  cases mem_segment_iff.mp hx with | intro t1 _h97 => cases _h97 with | intro _ _h98 =>
  cases _h98 with | intro _ _h99 =>
  subst _h99
  cases mem_segment_iff.mp hxm with | intro t2 _h100 => cases _h100 with | intro _ _h101 =>
  cases _h101 with | intro _ heq =>
  have hdiff : mu = HSMul.hSMul (t2 - t1) (xi - eta) := by
    ext j; have hj := congrFun heq j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
  by_cases ht : t2 = t1
  . rw [ht, sub_self, zero_smul] at hdiff; exact hdiff
  . exfalso
    rcases lt_or_gt_of_ne ht with hlt | hgt
    . have hle : forall j : Fin n, xi j <= eta j := fun j => by
        have hmj := hmu j; rw [hdiff] at hmj
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hmj; nlinarith
      exact hne (addendum_lemma21_a hR heta hxi.1 hle)
    . have hle : forall j : Fin n, eta j <= xi j := fun j => by
        have hmj := hmu j; rw [hdiff] at hmj
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hmj; nlinarith
      exact hne (addendum_lemma21_a hR hxi heta.1 hle).symm

/-- Helper for Farkas dual sign exclusion: a vertex `tgt` cannot dominate a convex combination
that puts strictly positive weight on another distinct vertex `src`. -/
private theorem neg_coeff_absurd_of_vertex {n k : Nat} {R : Set (Fin n -> Rat)}
    {V : Finset (Fin n -> Rat)} (hR : IsUpMonotonePoly R V)
    {src tgt : Fin n -> Rat} (hne : Ne src tgt) (hsrc : IsVertex R src) (htgt : IsVertex R tgt)
    (u : Fin k -> Fin n -> Rat) (huV : forall idx, Membership.mem V (u idx))
    (beta : Fin k -> Rat) (hbeta : forall idx, 0 <= beta idx)
    (a b : Rat) (ha_pos : 0 < a) (hb_pos : 0 < b)
    (hsum_eq : a + Finset.sum Finset.univ beta = b)
    (hdom : forall j : Fin n, a * src j + Finset.sum Finset.univ (fun idx => beta idx * u idx j) <= b * tgt j) :
    False := by
  have hb_ne : Ne b 0 := ne_of_gt hb_pos
  let p_vec : Fin n -> Rat :=
    HSMul.hSMul (a / b) src + Finset.sum Finset.univ (fun idx => HSMul.hSMul (beta idx / b) (u idx))
  have hp_conv : Membership.mem (convexHull Rat (V : Set (Fin n -> Rat))) p_vec := by
    let w : Fin (k + 1) -> Rat := fun idx =>
      if h : idx.val < k then beta (Fin.mk idx.val h) / b else a / b
    let pts : Fin (k + 1) -> Fin n -> Rat := fun idx =>
      if h : idx.val < k then u (Fin.mk idx.val h) else src
    have hw_nn : forall idx : Fin (k + 1), 0 <= w idx := fun idx => by
      by_cases h : idx.val < k
      . simp only [w, dite_eq_left h]; exact div_nonneg (hbeta _) (le_of_lt hb_pos)
      . simp only [w, dite_eq_right h]; exact div_nonneg (le_of_lt ha_pos) (le_of_lt hb_pos)
    have hw_sum : Finset.sum Finset.univ w = 1 := by
      rw [Fin.sum_univ_castSucc]
      have h1 : Finset.sum Finset.univ (fun idx : Fin k => w idx.castSucc) =
          Finset.sum Finset.univ (fun idx : Fin k => beta idx / b) :=
        Finset.sum_congr rfl fun idx _ => by simp [w, idx.isLt]
      have h2 : w (Fin.last k) = a / b := by simp [w]
      change Finset.sum Finset.univ (fun idx : Fin k => w idx.castSucc) + w (Fin.last k) = 1
      rw [h1, h2, <- finset_sum_div, <- add_div, add_comm, hsum_eq, div_self hb_ne]
    have hpts_V : forall idx : Fin (k + 1), Membership.mem (V : Set (Fin n -> Rat)) (pts idx) := fun idx => by
      by_cases h : idx.val < k
      . simp only [pts, dite_eq_left h]; exact huV _
      . simp only [pts, dite_eq_right h]; exact (hR.vert_iff src).mp hsrc
    have hp_eq : p_vec = Finset.sum Finset.univ (fun idx => HSMul.hSMul (w idx) (pts idx)) := by
      rw [Fin.sum_univ_castSucc]
      have h1 : Finset.sum Finset.univ (fun idx : Fin k => HSMul.hSMul (w idx.castSucc) (pts idx.castSucc)) =
          Finset.sum Finset.univ (fun idx : Fin k => HSMul.hSMul (beta idx / b) (u idx)) :=
        Finset.sum_congr rfl fun idx _ => by simp [w, pts, idx.isLt]
      have h2 : HSMul.hSMul (w (Fin.last k)) (pts (Fin.last k)) = HSMul.hSMul (a / b) src := by
        simp [w, pts]
      rw [h1, h2, add_comm]
    rw [hp_eq]
    exact sum_smul_mem_convexHull Finset.univ w pts (fun idx _ => hw_nn idx) hw_sum (fun idx _ => hpts_V idx)
  have hp_le : forall j : Fin n, p_vec j <= tgt j := fun j => by
    have hpj : p_vec j = (a * src j + Finset.sum Finset.univ (fun idx => beta idx * u idx j)) / b := by
      simp only [p_vec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      rw [add_div, finset_sum_div]
      congr 1
      . ring
      . exact Finset.sum_congr rfl fun idx _ => by ring
    rw [hpj, rat_div_le_iff hb_pos]; linarith [hdom j]
  have hp_R : Membership.mem R p_vec := by
    rw [hR.eq_conv_add]
    exact Exists.intro p_vec (And.intro hp_conv (Exists.intro 0 (And.intro (fun _ => le_rfl) (add_zero _))))
  have hp_eq_tgt : p_vec = tgt := addendum_lemma21_a hR htgt hp_R hp_le
  cases isVertex_exists_supporting htgt with | intro cf hcf => cases hcf with | intro df hdf =>
  cases hdf with | intro hvalf hdf' => cases hdf' with | intro hctgt hEqf =>
  have hcsrc_lt : dotProduct cf src < df :=
    lt_of_le_of_ne (hvalf src hsrc.1) fun heq =>
      hne (show Membership.mem ({tgt} : Set _) src by rw [<- hEqf]; exact And.intro hsrc.1 heq)
  have hcu_le : forall idx : Fin k, dotProduct cf (u idx) <= df := fun idx =>
    hvalf _ ((hR.vert_iff _).mpr (huV idx)).1
  have hdot_p : dotProduct cf p_vec =
      (a / b) * dotProduct cf src +
        Finset.sum Finset.univ (fun idx : Fin k => (beta idx / b) * dotProduct cf (u idx)) := by
    simp only [p_vec, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_sum_smul]
  have h1 : (a / b) * dotProduct cf src < (a / b) * df :=
    mul_lt_mul_of_pos_left hcsrc_lt (div_pos ha_pos hb_pos)
  have h2 : Finset.sum Finset.univ (fun idx : Fin k => (beta idx / b) * dotProduct cf (u idx)) <=
      Finset.sum Finset.univ (fun idx : Fin k => (beta idx / b) * df) :=
    Finset.sum_le_sum fun idx _ =>
      mul_le_mul_of_nonneg_left (hcu_le idx) (div_nonneg (hbeta idx) (le_of_lt hb_pos))
  have hsum_df : (a / b) * df +
      Finset.sum Finset.univ (fun idx : Fin k => (beta idx / b) * df) = df := by
    rw [<- Finset.sum_mul, <- finset_sum_div, <- add_mul, <- add_div, hsum_eq, div_self hb_ne, one_mul]
  rw [hp_eq_tgt, hctgt] at hdot_p; linarith

/-- Supporting functional with strictly positive weights `w > 0` exposing `[xi, eta]` in
`R = conv(V) + Q_+^n` from the midpoint dominance condition. -/
private theorem exists_strict_pos_supporting_of_midpoint {n : Nat} {R : Set (Fin n -> Rat)}
    {V : Finset (Fin n -> Rat)} (hR : IsUpMonotonePoly R V)
    {xi eta : Fin n -> Rat} (hne : Ne xi eta) (hxi : IsVertex R xi) (heta : IsVertex R eta)
    (hmid : forall lam : (Fin n -> Rat) -> Rat,
      (forall u, Membership.mem V u -> 0 <= lam u) -> Finset.sum V lam = 1 ->
      (forall j : Fin n, (Finset.sum V (fun u => HSMul.hSMul (lam u) u)) j <=
        (1 / 2 : Rat) * (xi j + eta j)) ->
      forall u, Membership.mem V u -> Ne u xi -> Ne u eta -> lam u = 0) :
    exists (w : Fin n -> Rat) (b : Rat),
      (forall j : Fin n, 0 < w j) /\
      (forall x, Membership.mem R x -> b <= dotProduct w x) /\
      (forall x, Membership.mem R x ->
        (dotProduct w x = b <-> Membership.mem (convexHull Rat ({xi, eta} : Set (Fin n -> Rat))) x)) := by
  classical
  let Vrest : Finset (Fin n -> Rat) := (V.erase xi).erase eta
  let k : Nat := Vrest.card
  let emb : Equiv (Fin k) Vrest := (Fintype.equivFinOfCardEq (Fintype.card_coe Vrest)).symm
  have hxiV : Membership.mem V xi := (hR.vert_iff xi).mp hxi
  have hetaV : Membership.mem V eta := (hR.vert_iff eta).mp heta
  have hV_split : V = insert eta (insert xi Vrest) := by
    ext u
    simp only [Vrest, Finset.mem_insert, Finset.mem_erase]
    constructor
    . intro hu
      by_cases h1 : u = eta
      . exact Or.inl h1
      . by_cases h2 : u = xi
        . exact Or.inr (Or.inl h2)
        . exact Or.inr (Or.inr (And.intro h1 (And.intro h2 hu)))
    . intro h
      rcases h with rfl | rfl | hrest
      . exact hetaV
      . exact hxiV
      . exact hrest.2.2
  have heta_not : Not (Membership.mem (insert xi Vrest) eta) := by
    simp only [Vrest, Finset.mem_insert, Finset.mem_erase]
    intro h
    rcases h with h1 | h2
    . exact hne h1.symm
    . exact h2.1 rfl
  have hxi_not : Not (Membership.mem Vrest xi) := by simp [Vrest]
  let M : Matrix (Fin (4 + n + k)) (Fin (n + 1)) Rat := Matrix.of fun r c =>
    if r.val = 0 then (if hc : c.val < n then xi (Fin.mk c.val hc) else -1)
    else if r.val = 1 then (if hc : c.val < n then -xi (Fin.mk c.val hc) else 1)
    else if r.val = 2 then (if hc : c.val < n then eta (Fin.mk c.val hc) else -1)
    else if r.val = 3 then (if hc : c.val < n then -eta (Fin.mk c.val hc) else 1)
    else if hr : r.val < 4 + n then (if c.val = r.val - 4 then -1 else 0)
    else
      let u : Fin n -> Rat := (emb (Fin.mk (r.val - (4 + n)) (by omega))).1
      if hc : c.val < n then -u (Fin.mk c.val hc) else 1
  let rhs : Fin (4 + n + k) -> Rat := fun r => if r.val < 4 then 0 else -1
  have hM_0 : forall c : Fin (n + 1), M (Fin.mk 0 (by omega)) c =
      if hc : c.val < n then xi (Fin.mk c.val hc) else -1 := fun _ => by simp [M]
  have hM_1 : forall c : Fin (n + 1), M (Fin.mk 1 (by omega)) c =
      if hc : c.val < n then -xi (Fin.mk c.val hc) else 1 := fun _ => by simp [M]
  have hM_2 : forall c : Fin (n + 1), M (Fin.mk 2 (by omega)) c =
      if hc : c.val < n then eta (Fin.mk c.val hc) else -1 := fun _ => by simp [M]
  have hM_3 : forall c : Fin (n + 1), M (Fin.mk 3 (by omega)) c =
      if hc : c.val < n then -eta (Fin.mk c.val hc) else 1 := fun _ => by simp [M]
  have hM_B : forall (l : Fin n) (c : Fin (n + 1)),
      M (Fin.mk (4 + l.val) (by omega)) c = if c.val = l.val then -1 else 0 := by
    intro l c
    have h0 : Not (4 + l.val = 0) := by omega
    have h1 : Not (4 + l.val = 1) := by omega
    have h2 : Not (4 + l.val = 2) := by omega
    have h3 : Not (4 + l.val = 3) := by omega
    have hlt : 4 + l.val < 4 + n := by omega
    have hsub : 4 + l.val - 4 = l.val := by omega
    dsimp only [M, Matrix.of_apply]
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, dite_eq_left hlt, hsub]
  have hM_C : forall (idx : Fin k) (c : Fin (n + 1)),
      M (Fin.mk (4 + n + idx.val) (by omega)) c =
        if hc : c.val < n then -(emb idx).1 (Fin.mk c.val hc) else 1 := by
    intro idx c
    have h0 : Not (4 + n + idx.val = 0) := by omega
    have h1 : Not (4 + n + idx.val = 1) := by omega
    have h2 : Not (4 + n + idx.val = 2) := by omega
    have h3 : Not (4 + n + idx.val = 3) := by omega
    have hlt : Not (4 + n + idx.val < 4 + n) := by omega
    have hsub : (Fin.mk (4 + n + idx.val - (4 + n)) (by omega) : Fin k) = idx := Fin.ext (by dsimp; omega)
    dsimp only [M, Matrix.of_apply]
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, dite_eq_right hlt, hsub]
  have hrhs_B : forall l : Fin n, rhs (Fin.mk (4 + l.val) (by omega)) = -1 := fun l =>
    ite_eq_right (show Not (4 + l.val < 4) by omega)
  have hrhs_C : forall idx : Fin k, rhs (Fin.mk (4 + n + idx.val) (by omega)) = -1 := fun idx =>
    ite_eq_right (show Not (4 + n + idx.val < 4) by omega)
  have hfeas : exists z : Fin (n + 1) -> Rat, Matrix.mulVec M z <= rhs := by
    by_contra hno
    cases (farkas_infeasible_iff M rhs).mp hno with | intro y _h102 => cases _h102 with | intro hy_nn _h103 =>
    cases _h103 with | intro hyM hyb =>
    let au : Rat := y (Fin.mk 0 (by omega)) - y (Fin.mk 1 (by omega))
    let av : Rat := y (Fin.mk 2 (by omega)) - y (Fin.mk 3 (by omega))
    let mu : Fin n -> Rat := fun j => y (Fin.mk (4 + j.val) (by omega))
    let beta : Fin k -> Rat := fun idx => y (Fin.mk (4 + n + idx.val) (by omega))
    have hmu_nn : Membership.mem (nonnegOrthant n) mu := fun j => hy_nn _
    have hbeta_nn : forall idx : Fin k, 0 <= beta idx := fun idx => hy_nn _
    have hsum_beta : Finset.sum Finset.univ beta = au + av := by
      have hlast := congrFun hyM (Fin.mk n (by omega))
      change dotProduct (Matrix.transpose M (Fin.mk n (by omega))) y = 0 at hlast
      unfold dotProduct at hlast; simp only [Matrix.transpose_apply] at hlast
      have hsplit : Finset.sum Finset.univ (fun r : Fin (4 + n + k) => M r (Fin.mk n (by omega)) * y r) =
          -au - av + Finset.sum Finset.univ beta := by
        rw [Fin.sum_univ_add, Fin.sum_univ_add]
        have hA : Finset.sum Finset.univ (fun r : Fin 4 =>
            M (Fin.castAdd k (Fin.castAdd n r)) (Fin.mk n (by omega)) *
              y (Fin.castAdd k (Fin.castAdd n r))) = -au - av := by
          rw [Fin.sum_univ_four]
          change M (Fin.mk 0 (by omega)) (Fin.mk n (by omega)) * y (Fin.mk 0 (by omega)) +
            M (Fin.mk 1 (by omega)) (Fin.mk n (by omega)) * y (Fin.mk 1 (by omega)) +
            M (Fin.mk 2 (by omega)) (Fin.mk n (by omega)) * y (Fin.mk 2 (by omega)) +
            M (Fin.mk 3 (by omega)) (Fin.mk n (by omega)) * y (Fin.mk 3 (by omega)) = -au - av
          simp only [hM_0, hM_1, hM_2, hM_3, dite_eq_right (Nat.lt_irrefl n)]
          dsimp only [au, av]; ring
        have hB : Finset.sum Finset.univ (fun l : Fin n =>
            M (Fin.castAdd k (Fin.natAdd 4 l)) (Fin.mk n (by omega)) *
              y (Fin.castAdd k (Fin.natAdd 4 l))) = 0 :=
          Finset.sum_eq_zero fun l _ => by
            change M (Fin.mk (4 + l.val) (by omega)) (Fin.mk n (by omega)) *
              y (Fin.mk (4 + l.val) (by omega)) = 0
            rw [hM_B, ite_eq_right (show Ne n l.val by omega), zero_mul]
        have hC : Finset.sum Finset.univ (fun idx : Fin k =>
            M (Fin.natAdd (4 + n) idx) (Fin.mk n (by omega)) * y (Fin.natAdd (4 + n) idx)) =
            Finset.sum Finset.univ beta :=
          Finset.sum_congr rfl fun idx _ => by
            change M (Fin.mk (4 + n + idx.val) (by omega)) (Fin.mk n (by omega)) * beta idx = beta idx
            rw [hM_C, dite_eq_right (Nat.lt_irrefl n), one_mul]
        rw [hA, hB, hC, add_zero]
      linarith
    have hvec_eq : forall j : Fin n,
        Finset.sum Finset.univ (fun idx : Fin k => beta idx * (emb idx).1 j) + mu j =
          au * xi j + av * eta j := by
      intro j
      have hj := congrFun hyM (Fin.mk j.val (by omega))
      change dotProduct (Matrix.transpose M (Fin.mk j.val (by omega))) y = 0 at hj
      unfold dotProduct at hj; simp only [Matrix.transpose_apply] at hj
      have hsplit : Finset.sum Finset.univ (fun r : Fin (4 + n + k) => M r (Fin.mk j.val (by omega)) * y r) =
          au * xi j + av * eta j - mu j -
            Finset.sum Finset.univ (fun idx : Fin k => beta idx * (emb idx).1 j) := by
        rw [Fin.sum_univ_add, Fin.sum_univ_add]
        have hA : Finset.sum Finset.univ (fun r : Fin 4 =>
            M (Fin.castAdd k (Fin.castAdd n r)) (Fin.mk j.val (by omega)) *
              y (Fin.castAdd k (Fin.castAdd n r))) = au * xi j + av * eta j := by
          rw [Fin.sum_univ_four]
          change M (Fin.mk 0 (by omega)) (Fin.mk j.val (by omega)) * y (Fin.mk 0 (by omega)) +
            M (Fin.mk 1 (by omega)) (Fin.mk j.val (by omega)) * y (Fin.mk 1 (by omega)) +
            M (Fin.mk 2 (by omega)) (Fin.mk j.val (by omega)) * y (Fin.mk 2 (by omega)) +
            M (Fin.mk 3 (by omega)) (Fin.mk j.val (by omega)) * y (Fin.mk 3 (by omega)) =
              au * xi j + av * eta j
          simp only [hM_0, hM_1, hM_2, hM_3, dite_eq_left j.isLt]
          dsimp only [au, av]; ring
        have hB : Finset.sum Finset.univ (fun l : Fin n =>
            M (Fin.castAdd k (Fin.natAdd 4 l)) (Fin.mk j.val (by omega)) *
              y (Fin.castAdd k (Fin.natAdd 4 l))) = -mu j := by
          rw [Finset.sum_eq_single j]
          . change M (Fin.mk (4 + j.val) (by omega)) (Fin.mk j.val (by omega)) * mu j = -mu j
            rw [hM_B, ite_eq_left rfl]; ring
          . intro l _ hlj
            change M (Fin.mk (4 + l.val) (by omega)) (Fin.mk j.val (by omega)) * mu l = 0
            rw [hM_B, ite_eq_right (fun h => hlj (Fin.ext h.symm)), zero_mul]
          . intro hmem; exact absurd (Finset.mem_univ j) hmem
        have hC : Finset.sum Finset.univ (fun idx : Fin k =>
            M (Fin.natAdd (4 + n) idx) (Fin.mk j.val (by omega)) * y (Fin.natAdd (4 + n) idx)) =
            -(Finset.sum Finset.univ (fun idx : Fin k => beta idx * (emb idx).1 j)) := by
          rw [<- Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun idx _ => ?_
          change M (Fin.mk (4 + n + idx.val) (by omega)) (Fin.mk j.val (by omega)) * beta idx =
            -(beta idx * (emb idx).1 j)
          rw [hM_C, dite_eq_left j.isLt]; ring
        rw [hA, hB, hC]; ring
      linarith
    have hpos_sum : 0 < Finset.sum Finset.univ mu + Finset.sum Finset.univ beta := by
      unfold dotProduct at hyb
      have hsplit : Finset.sum Finset.univ (fun r : Fin (4 + n + k) => y r * rhs r) =
          -(Finset.sum Finset.univ mu + Finset.sum Finset.univ beta) := by
        rw [Fin.sum_univ_add, Fin.sum_univ_add]
        have hA : Finset.sum Finset.univ (fun r : Fin 4 =>
            y (Fin.castAdd k (Fin.castAdd n r)) * rhs (Fin.castAdd k (Fin.castAdd n r))) = 0 :=
          Finset.sum_eq_zero fun r _ => by simp [rhs, r.isLt]
        have hB : Finset.sum Finset.univ (fun l : Fin n =>
            y (Fin.castAdd k (Fin.natAdd 4 l)) * rhs (Fin.castAdd k (Fin.natAdd 4 l))) =
            -(Finset.sum Finset.univ mu) := by
          rw [<- Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          change mu l * rhs (Fin.mk (4 + l.val) (by omega)) = -mu l
          rw [hrhs_B]; ring
        have hC : Finset.sum Finset.univ (fun idx : Fin k =>
            y (Fin.natAdd (4 + n) idx) * rhs (Fin.natAdd (4 + n) idx)) =
            -(Finset.sum Finset.univ beta) := by
          rw [<- Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun idx _ => ?_
          change beta idx * rhs (Fin.mk (4 + n + idx.val) (by omega)) = -beta idx
          rw [hrhs_C]; ring
        rw [hA, hB, hC]; ring
      linarith
    have hbeta_nonneg_sum : 0 <= Finset.sum Finset.univ beta :=
      Finset.sum_nonneg fun idx _ => hbeta_nn idx
    have hembV : forall idx : Fin k, Membership.mem V (emb idx).1 := fun idx =>
      (Finset.mem_erase.mp (Finset.mem_erase.mp (emb idx).2).2).2
    have hau_nn : 0 <= au := by
      by_contra hlt
      exact neg_coeff_absurd_of_vertex hR hne hxi heta (fun idx => (emb idx).1) hembV
        beta hbeta_nn (-au) av (by linarith) (by linarith) (by linarith) fun j => by
          linarith [hvec_eq j, hmu_nn j]
    have hav_nn : 0 <= av := by
      by_contra hlt
      exact neg_coeff_absurd_of_vertex hR (Ne.symm hne) heta hxi (fun idx => (emb idx).1) hembV
        beta hbeta_nn (-av) au (by linarith) (by linarith) (by linarith) fun j => by
          linarith [hvec_eq j, hmu_nn j]
    have hS_pos : 0 < Finset.sum Finset.univ beta := by
      by_contra hle
      have hS0 : Finset.sum Finset.univ beta = 0 := le_antisymm (le_of_not_gt hle) hbeta_nonneg_sum
      have hau0 : au = 0 := by linarith
      have hav0 : av = 0 := by linarith
      have hbeta0 : forall idx : Fin k, beta idx = 0 := fun idx =>
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hbeta_nn i).mp hS0 idx (Finset.mem_univ idx)
      have hsm0 : Finset.sum Finset.univ mu = 0 := Finset.sum_eq_zero fun j _ => by
        have hvj := hvec_eq j
        have hsb0 : Finset.sum Finset.univ (fun idx : Fin k => beta idx * (emb idx).1 j) = 0 :=
          Finset.sum_eq_zero fun idx _ => by rw [hbeta0 idx, zero_mul]
        rw [hsb0, hau0, hav0] at hvj; linarith
      linarith
    let denom : Rat := 2 * max au av
    have hmax_pos : 0 < max au av := by
      rcases le_total au av with h | h
      . rw [max_eq_right h]; linarith
      . rw [max_eq_left h]; linarith
    have hden_pos : 0 < denom := by simp only [denom]; linarith
    have hden_ne : Ne denom 0 := ne_of_gt hden_pos
    let lam : (Fin n -> Rat) -> Rat := fun u =>
      if u = xi then (max au av - au) / denom
      else if u = eta then (max au av - av) / denom
      else if hu : Membership.mem Vrest u then beta (emb.symm (Subtype.mk u hu)) / denom else 0
    have hlam_nn : forall u, Membership.mem V u -> 0 <= lam u := fun u _ => by
      dsimp only [lam]
      by_cases h1 : u = xi
      . rw [ite_eq_left h1]; exact div_nonneg (by linarith [le_max_left au av]) (le_of_lt hden_pos)
      . rw [ite_eq_right h1]
        by_cases h2 : u = eta
        . rw [ite_eq_left h2]; exact div_nonneg (by linarith [le_max_right au av]) (le_of_lt hden_pos)
        . rw [ite_eq_right h2]
          by_cases h3 : Membership.mem Vrest u
          . rw [dite_eq_left h3]; exact div_nonneg (hbeta_nn _) (le_of_lt hden_pos)
          . rw [dite_eq_right h3]
    have hlam_xi : lam xi = (max au av - au) / denom := by simp [lam]
    have hlam_eta : lam eta = (max au av - av) / denom := by simp [lam, Ne.symm hne]
    have hrest_sum : forall f : (Fin n -> Rat) -> Rat,
        Finset.sum Vrest (fun u => lam u * f u) =
          (Finset.sum Finset.univ (fun idx : Fin k => beta idx * f (emb idx).1)) / denom := by
      intro f
      have h1 : Finset.sum Vrest (fun u => lam u * f u) =
          Finset.sum Vrest.attach (fun u => (beta (emb.symm u) / denom) * f u.1) := by
        rw [<- Finset.sum_attach Vrest (fun u => lam u * f u)]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hne_eta : Ne u.1 eta := (Finset.mem_erase.mp u.2).1
        have hne_xi : Ne u.1 xi := (Finset.mem_erase.mp (Finset.mem_erase.mp u.2).2).1
        simp only [lam, ite_eq_right hne_xi, ite_eq_right hne_eta, dite_eq_left u.2]
      rw [h1]
      have h2 : Finset.sum Vrest.attach (fun u => (beta (emb.symm u) / denom) * f u.1) =
          Finset.sum Finset.univ (fun idx : Fin k => (beta idx / denom) * f (emb idx).1) := by
        symm
        exact Equiv.sum_comp emb (fun u : Vrest => (beta (emb.symm u) / denom) * f u.1) |>
          fun h => by simpa [Finset.univ_eq_attach] using h
      rw [h2, finset_sum_div]
      exact Finset.sum_congr rfl fun idx _ => by ring
    have hlam_sum : Finset.sum V lam = 1 := by
      have hr1 := hrest_sum (fun _ => 1)
      simp only [mul_one] at hr1
      rw [hV_split, Finset.sum_insert heta_not, Finset.sum_insert hxi_not]
      change lam eta + (lam xi + Finset.sum Vrest lam) = 1
      rw [hlam_eta, hlam_xi, hr1]
      simp only [denom]; field_simp [ne_of_gt hmax_pos]; linarith
    have hlam_le : forall j : Fin n,
        (Finset.sum V (fun u => HSMul.hSMul (lam u) u)) j <= (1 / 2 : Rat) * (xi j + eta j) := by
      intro j
      rw [Finset.sum_apply]
      have hterm : Finset.sum V (fun u => (HSMul.hSMul (lam u) u) j) =
          Finset.sum V (fun u => lam u * u j) :=
        Finset.sum_congr rfl fun u _ => by simp only [Pi.smul_apply, smul_eq_mul]
      rw [hterm, hV_split, Finset.sum_insert heta_not, Finset.sum_insert hxi_not,
        hlam_eta, hlam_xi, hrest_sum (fun u => u j)]
      have hnum : (max au av - av) * eta j + (max au av - au) * xi j +
          Finset.sum Finset.univ (fun idx : Fin k => beta idx * (emb idx).1 j) <=
          max au av * (xi j + eta j) := by linarith [hvec_eq j, hmu_nn j]
      calc (max au av - av) / denom * eta j + ((max au av - au) / denom * xi j +
            Finset.sum Finset.univ (fun idx : Fin k => beta idx * (emb idx).1 j) / denom)
          = ((max au av - av) * eta j + (max au av - au) * xi j +
              Finset.sum Finset.univ (fun idx : Fin k => beta idx * (emb idx).1 j)) / denom := by ring
        _ <= (max au av * (xi j + eta j)) / denom := div_le_div_of_nonneg_right hnum (le_of_lt hden_pos)
        _ = (1 / 2 : Rat) * (xi j + eta j) := by simp only [denom]; field_simp [ne_of_gt hmax_pos]
    have hzero := hmid lam hlam_nn hlam_sum hlam_le
    have hbeta0 : forall idx : Fin k, beta idx = 0 := fun idx => by
      let u : Fin n -> Rat := (emb idx).1
      have huVrest : Membership.mem Vrest u := (emb idx).2
      have hu_eta : Ne u eta := (Finset.mem_erase.mp huVrest).1
      have hu_xi : Ne u xi := (Finset.mem_erase.mp (Finset.mem_erase.mp huVrest).2).1
      have hlu := hzero u (hembV idx) hu_xi hu_eta
      simp only [lam, ite_eq_right hu_xi, ite_eq_right hu_eta, dite_eq_left huVrest] at hlu
      have hemb : emb.symm (Subtype.mk u huVrest) = idx := emb.symm_apply_apply idx
      rw [hemb] at hlu
      exact (div_eq_zero_iff.mp hlu).resolve_right hden_ne
    have hS0 : Finset.sum Finset.univ beta = 0 := Finset.sum_eq_zero fun idx _ => hbeta0 idx
    linarith
  cases hfeas with | intro z hz =>
  let w : Fin n -> Rat := fun j => z (Fin.mk j.val (by omega))
  let b : Rat := z (Fin.mk n (by omega))
  have hrow_lin : forall (row : Fin (4 + n + k)) (v : Fin n -> Rat) (s_last : Rat),
      (forall j : Fin n, M row j.castSucc = v j) -> M row (Fin.last n) = s_last ->
      Matrix.mulVec M z row = dotProduct w v + s_last * b := by
    intro row v s_last hrv hrl
    change dotProduct (M row) z = dotProduct w v + s_last * b
    unfold dotProduct; rw [Fin.sum_univ_castSucc]
    have hA : Finset.sum Finset.univ (fun j : Fin n => M row j.castSucc * z j.castSucc) =
        Finset.sum Finset.univ (fun j : Fin n => w j * v j) :=
      Finset.sum_congr rfl fun j _ => by rw [hrv j]; change v j * w j = w j * v j; ring
    have hB : M row (Fin.last n) * z (Fin.last n) = s_last * b := by rw [hrl]; rfl
    rw [hA, hB]
  have hwu : dotProduct w xi = b := by
    have h0 : Matrix.mulVec M z (Fin.mk 0 (by omega)) <= rhs (Fin.mk 0 (by omega)) := hz _
    have h1 : Matrix.mulVec M z (Fin.mk 1 (by omega)) <= rhs (Fin.mk 1 (by omega)) := hz _
    have hd0 := hrow_lin (Fin.mk 0 (by omega)) xi (-1)
      (fun j => by rw [hM_0, Fin.val_castSucc, dite_eq_left j.isLt])
      (by rw [hM_0, Fin.val_last, dite_eq_right (Nat.lt_irrefl n)])
    have hd1 := hrow_lin (Fin.mk 1 (by omega)) (-xi) 1
      (fun j => by rw [hM_1, Fin.val_castSucc, dite_eq_left j.isLt]; rfl)
      (by rw [hM_1, Fin.val_last, dite_eq_right (Nat.lt_irrefl n)])
    have hr0 : rhs (Fin.mk 0 (by omega)) = 0 := by simp [rhs]
    have hr1 : rhs (Fin.mk 1 (by omega)) = 0 := by simp [rhs]
    rw [dotProduct_neg] at hd1; linarith
  have hwv : dotProduct w eta = b := by
    have h2 : Matrix.mulVec M z (Fin.mk 2 (by omega)) <= rhs (Fin.mk 2 (by omega)) := hz _
    have h3 : Matrix.mulVec M z (Fin.mk 3 (by omega)) <= rhs (Fin.mk 3 (by omega)) := hz _
    have hd2 := hrow_lin (Fin.mk 2 (by omega)) eta (-1)
      (fun j => by rw [hM_2, Fin.val_castSucc, dite_eq_left j.isLt])
      (by rw [hM_2, Fin.val_last, dite_eq_right (Nat.lt_irrefl n)])
    have hd3 := hrow_lin (Fin.mk 3 (by omega)) (-eta) 1
      (fun j => by rw [hM_3, Fin.val_castSucc, dite_eq_left j.isLt]; rfl)
      (by rw [hM_3, Fin.val_last, dite_eq_right (Nat.lt_irrefl n)])
    have hr2 : rhs (Fin.mk 2 (by omega)) = 0 := by simp [rhs]
    have hr3 : rhs (Fin.mk 3 (by omega)) = 0 := by simp [rhs]
    rw [dotProduct_neg] at hd3; linarith
  have hw_pos : forall j : Fin n, 0 < w j := fun j => by
    have hj : Matrix.mulVec M z (Fin.mk (4 + j.val) (by omega)) <= rhs (Fin.mk (4 + j.val) (by omega)) := hz _
    have hd : Matrix.mulVec M z (Fin.mk (4 + j.val) (by omega)) = -w j := by
      change dotProduct (M (Fin.mk (4 + j.val) (by omega))) z = -w j
      unfold dotProduct; rw [Finset.sum_eq_single (Fin.mk j.val (by omega))]
      . rw [hM_B, ite_eq_left rfl]; change -1 * w j = -w j; ring
      . intro c _ hcj
        rw [hM_B, ite_eq_right (fun h => hcj (Fin.ext h)), zero_mul]
      . intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hd, hrhs_B] at hj; linarith
  have hw_rest : forall u, Membership.mem Vrest u -> b + 1 <= dotProduct w u := fun u hu => by
    let idx : Fin k := emb.symm (Subtype.mk u hu)
    have hi : Matrix.mulVec M z (Fin.mk (4 + n + idx.val) (by omega)) <=
        rhs (Fin.mk (4 + n + idx.val) (by omega)) := hz _
    have hemb : (emb idx).1 = u := congrArg Subtype.val (emb.apply_symm_apply (Subtype.mk u hu))
    have hd := hrow_lin (Fin.mk (4 + n + idx.val) (by omega)) (-u) 1
      (fun j => by rw [hM_C, Fin.val_castSucc, dite_eq_left j.isLt]; change -(emb idx).1 j = -u j; rw [hemb])
      (by rw [hM_C, Fin.val_last, dite_eq_right (Nat.lt_irrefl n)])
    rw [dotProduct_neg] at hd
    rw [hd, hrhs_C] at hi; linarith
  have hw_V : forall u, Membership.mem V u -> b <= dotProduct w u := fun u hu => by
    by_cases h1 : u = xi
    . rw [h1, hwu]
    . by_cases h2 : u = eta
      . rw [h2, hwv]
      . have hur : Membership.mem Vrest u :=
          Finset.mem_erase.mpr (And.intro h2 (Finset.mem_erase.mpr (And.intro h1 hu)))
        linarith [hw_rest u hur]
  refine Exists.intro w (Exists.intro b (And.intro hw_pos (And.intro ?_ ?_)))
  . intro x hx
    rw [hR.eq_conv_add] at hx
    cases hx with | intro y _h104 => cases _h104 with | intro hy _h105 => cases _h105 with | intro mu _h106 =>
    cases _h106 with | intro hmu _h107 =>
    subst _h107
    cases (mem_convexHull_finset_iff V y).mp hy with | intro lam _h108 => cases _h108 with | intro hlam _h109 =>
    cases _h109 with | intro hsum _h110 =>
    subst _h110
    have hdot_y : b <= dotProduct w (Finset.sum V (fun u => HSMul.hSMul (lam u) u)) := by
      rw [dotProduct_sum_smul]
      calc b = Finset.sum V (fun u => lam u * b) := by rw [<- Finset.sum_mul, hsum, one_mul]
        _ <= _ := Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hw_V u hu) (hlam u hu)
    have hdot_mu : 0 <= dotProduct w mu :=
      Finset.sum_nonneg fun j _ => mul_nonneg (le_of_lt (hw_pos j)) (hmu j)
    rw [dotProduct_add]; linarith
  . intro x hx
    constructor
    . intro hwx
      rw [hR.eq_conv_add] at hx
      cases hx with | intro y _h111 => cases _h111 with | intro hy _h112 => cases _h112 with | intro mu _h113 =>
      cases _h113 with | intro hmu _h114 =>
      subst _h114
      cases (mem_convexHull_finset_iff V y).mp hy with | intro lam _h115 => cases _h115 with | intro hlam _h116 =>
      cases _h116 with | intro hsum _h117 =>
      subst _h117
      have hdot_y : b <= Finset.sum V (fun u => lam u * dotProduct w u) := by
        calc b = Finset.sum V (fun u => lam u * b) := by rw [<- Finset.sum_mul, hsum, one_mul]
          _ <= _ := Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hw_V u hu) (hlam u hu)
      have hdot_mu : 0 <= dotProduct w mu :=
        Finset.sum_nonneg fun j _ => mul_nonneg (le_of_lt (hw_pos j)) (hmu j)
      rw [dotProduct_add, dotProduct_sum_smul] at hwx
      have hmu_dot0 : dotProduct w mu = 0 := by linarith
      have hmu0 : mu = 0 := by
        ext j
        have hmj := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ =>
          mul_nonneg (le_of_lt (hw_pos l)) (hmu l))).mp hmu_dot0 j (Finset.mem_univ j)
        exact (mul_eq_zero.mp hmj).resolve_left (ne_of_gt (hw_pos j))
      have hrest0 : forall u, Membership.mem Vrest u -> lam u = 0 := fun u hu => by
        by_contra hne0
        have huV : Membership.mem V u := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2
        have hpos : 0 < lam u := lt_of_le_of_ne (hlam u huV) (Ne.symm hne0)
        have hlt := Finset.sum_lt_sum
          (fun v hv => mul_le_mul_of_nonneg_left (hw_V v hv) (hlam v hv))
          (Exists.intro u (And.intro huV (mul_lt_mul_of_pos_left (by linarith [hw_rest u hu]) hpos)))
        rw [<- Finset.sum_mul, hsum, one_mul] at hlt
        linarith
      rw [hV_split, Finset.sum_insert heta_not, Finset.sum_insert hxi_not] at hsum
      have hrest_sum0 : Finset.sum Vrest lam = 0 := Finset.sum_eq_zero hrest0
      dsimp only; rw [hmu0, add_zero, hV_split, Finset.sum_insert heta_not, Finset.sum_insert hxi_not]
      have hrest_vec0 : Finset.sum Vrest (fun u => HSMul.hSMul (lam u) u) = 0 :=
        Finset.sum_eq_zero fun u hu => by rw [hrest0 u hu, zero_smul]
      rw [hrest_vec0, add_zero, mem_segment_iff]
      refine Exists.intro (lam xi) (And.intro (hlam xi hxiV) (And.intro (by linarith [hlam eta hetaV]) ?_))
      ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hle : lam eta = 1 - lam xi := by linarith
      rw [hle]; ring
    . intro hseg
      cases mem_segment_iff.mp hseg with | intro t _h118 => cases _h118 with | intro _ _h119 =>
      cases _h119 with | intro _ _h120 =>
      subst _h120
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hwu, hwv]; ring

/-- Proposition 2.5 (and Addendum Proposition 2.2) for any finitely generated up-monotone
polyhedron `R = conv(V) + Q_+^n`: equivalence of (a) vertex adjacency, (a') strictly positive
supporting functional `w > 0`, (b) segment-extremality for finite convex combinations in `R`,
and (c) midpoint-dominance vertex rigidity (`y <= (1/2)(xi + eta)`). -/
theorem prop25_and_addendum_prop22_equiv {n : Nat} {R : Set (Fin n -> Rat)}
    {V : Finset (Fin n -> Rat)} (hR : IsUpMonotonePoly R V)
    {xi eta : Fin n -> Rat} (hne : Ne xi eta) (hxi : IsVertex R xi) (heta : IsVertex R eta) :
    (IsAdjacent R xi eta <->
      exists (w : Fin n -> Rat) (b : Rat),
        (forall j : Fin n, 0 < w j) /\
        (forall x, Membership.mem R x -> b <= dotProduct w x) /\
        (forall x, Membership.mem R x ->
          (dotProduct w x = b <-> Membership.mem (convexHull Rat ({xi, eta} : Set (Fin n -> Rat))) x))) /\
    (IsAdjacent R xi eta <->
      forall (l : Nat) (lam : Fin l -> Rat) (xs : Fin l -> Fin n -> Rat),
        (forall i, 0 < lam i) -> Finset.sum Finset.univ lam = 1 ->
        (forall i, Membership.mem R (xs i)) ->
        Membership.mem (convexHull Rat ({xi, eta} : Set (Fin n -> Rat)))
          (Finset.sum Finset.univ (fun i => HSMul.hSMul (lam i) (xs i))) ->
        forall i, Membership.mem (convexHull Rat ({xi, eta} : Set (Fin n -> Rat))) (xs i)) /\
    (IsAdjacent R xi eta <->
      forall (l : Nat) (lam : Fin l -> Rat) (us : Fin l -> Fin n -> Rat),
        (forall i, 0 < lam i) -> Finset.sum Finset.univ lam = 1 ->
        (forall i, IsVertex R (us i)) ->
        (forall j : Fin n, (Finset.sum Finset.univ (fun i => HSMul.hSMul (lam i) (us i))) j <=
          (1 / 2 : Rat) * (xi j + eta j)) ->
        forall i, us i = xi \/ us i = eta) := by
  have h_a_to_b : IsAdjacent R xi eta ->
      forall (l : Nat) (lam : Fin l -> Rat) (xs : Fin l -> Fin n -> Rat),
        (forall i, 0 < lam i) -> Finset.sum Finset.univ lam = 1 ->
        (forall i, Membership.mem R (xs i)) ->
        Membership.mem (convexHull Rat ({xi, eta} : Set (Fin n -> Rat)))
          (Finset.sum Finset.univ (fun i => HSMul.hSMul (lam i) (xs i))) ->
        forall i, Membership.mem (convexHull Rat ({xi, eta} : Set (Fin n -> Rat))) (xs i) := by
    intro hadj l lam xs hpos hsum hxR hmem i
    rcases hadj.2.2.2.2 with hemp | _h230
    . rw [hemp] at hmem; exact absurd hmem (Set.notMem_empty _)
    . cases _h230 with | intro c _h231 =>
      cases _h231 with | intro delta _h232 => cases _h232 with | intro hval hEq =>
      have hcd : dotProduct c (Finset.sum Finset.univ (fun j => HSMul.hSMul (lam j) (xs j))) = delta := by
        have hm' : Membership.mem {x | Membership.mem R x /\ dotProduct c x = delta}
            (Finset.sum Finset.univ (fun j => HSMul.hSMul (lam j) (xs j))) := by rw [<- hEq]; exact hmem
        exact hm'.2
      rw [dotProduct_sum_smul] at hcd
      have hci : dotProduct c (xs i) = delta := by
        by_contra hne_i
        have hlt_i : dotProduct c (xs i) < delta := lt_of_le_of_ne (hval (xs i) (hxR i)) hne_i
        have hlt := Finset.sum_lt_sum
          (fun j _ => mul_le_mul_of_nonneg_left (hval (xs j) (hxR j)) (le_of_lt (hpos j)))
          (Exists.intro i (And.intro (Finset.mem_univ i) (mul_lt_mul_of_pos_left hlt_i (hpos i))))
        rw [<- Finset.sum_mul, hsum, one_mul] at hlt
        linarith
      rw [hEq]; exact And.intro (hxR i) hci
  have h_b_to_c :
      (forall (l : Nat) (lam : Fin l -> Rat) (xs : Fin l -> Fin n -> Rat),
        (forall i, 0 < lam i) -> Finset.sum Finset.univ lam = 1 ->
        (forall i, Membership.mem R (xs i)) ->
        Membership.mem (convexHull Rat ({xi, eta} : Set (Fin n -> Rat)))
          (Finset.sum Finset.univ (fun i => HSMul.hSMul (lam i) (xs i))) ->
        forall i, Membership.mem (convexHull Rat ({xi, eta} : Set (Fin n -> Rat))) (xs i)) ->
      forall (l : Nat) (lam : Fin l -> Rat) (us : Fin l -> Fin n -> Rat),
        (forall i, 0 < lam i) -> Finset.sum Finset.univ lam = 1 ->
        (forall i, IsVertex R (us i)) ->
        (forall j : Fin n, (Finset.sum Finset.univ (fun i => HSMul.hSMul (lam i) (us i))) j <=
          (1 / 2 : Rat) * (xi j + eta j)) ->
        forall i, us i = xi \/ us i = eta := by
    intro hb l lam us hpos hsum hus hle i
    let y : Fin n -> Rat := Finset.sum Finset.univ (fun j => HSMul.hSMul (lam j) (us j))
    let m : Fin n -> Rat := HSMul.hSMul (1 / 2 : Rat) xi + HSMul.hSMul (1 / 2 : Rat) eta
    let mu : Fin n -> Rat := m - y
    have hmu_nn : Membership.mem (nonnegOrthant n) mu := fun j => by
      simp only [mu, m, y, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hle j]
    have hy_R : Membership.mem R y := by
      have hconv : Membership.mem (convexHull Rat (V : Set (Fin n -> Rat))) y :=
        sum_smul_mem_convexHull Finset.univ lam us (fun j _ => le_of_lt (hpos j)) hsum
          (fun j _ => (hR.vert_iff (us j)).mp (hus j))
      rw [hR.eq_conv_add]
      exact Exists.intro y (And.intro hconv (Exists.intro 0 (And.intro (fun _ => le_rfl) (add_zero y))))
    have hm_seg : Membership.mem (convexHull Rat ({xi, eta} : Set (Fin n -> Rat))) m :=
      mem_segment_iff.mpr (Exists.intro (1 / 2) (And.intro (by norm_num) (And.intro (by norm_num)
        (by ext j; simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring))))
    have hy_seg : Membership.mem (convexHull Rat ({xi, eta} : Set (Fin n -> Rat))) y := by
      let lam2 : Fin 2 -> Rat := fun _ => 1 / 2
      let xs2 : Fin 2 -> Fin n -> Rat := fun j => if j.val = 0 then y else y + HSMul.hSMul (2 : Rat) mu
      have hsum2 : Finset.sum Finset.univ lam2 = 1 := by rw [Fin.sum_univ_two]; norm_num [lam2]
      have hxs2_R : forall j : Fin 2, Membership.mem R (xs2 j) := fun j => by
        by_cases hj : j.val = 0
        . simp only [xs2, ite_eq_left hj]; exact hy_R
        . simp only [xs2, ite_eq_right hj]
          exact hR.upMonotone hy_R fun c => by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hmu_nn c]
      have hmid2 : Finset.sum Finset.univ (fun j => HSMul.hSMul (lam2 j) (xs2 j)) = m := by
        rw [Fin.sum_univ_two]; ext j
        have h0 : xs2 0 = y := ite_eq_left rfl
        have h1 : xs2 1 = y + HSMul.hSMul (2 : Rat) mu := ite_eq_right (show Not ((1 : Fin 2).val = 0) by decide)
        rw [h0, h1]
        simp only [lam2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mu, Pi.sub_apply]; ring
      have h0 := hb 2 lam2 xs2 (fun _ => by norm_num [lam2]) hsum2 hxs2_R (by rw [hmid2]; exact hm_seg) 0
      simpa [xs2] using h0
    have hui_seg : Membership.mem (convexHull Rat ({xi, eta} : Set (Fin n -> Rat))) (us i) :=
      hb l lam us hpos hsum (fun j => (hus j).1) hy_seg i
    cases mem_segment_iff.mp hui_seg with | intro t _h121 => cases _h121 with | intro ht0 _h122 =>
    cases _h122 with | intro ht1 ht_eq =>
    by_cases ht_0 : t = 0
    . rw [ht_0, zero_smul, sub_zero, one_smul, zero_add] at ht_eq; exact Or.inr ht_eq
    . by_cases ht_1 : t = 1
      . rw [ht_1, one_smul, sub_self, zero_smul, add_zero] at ht_eq; exact Or.inl ht_eq
      . exfalso
        have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_0)
        have h1t_pos : 0 < 1 - t := by have : t < 1 := lt_of_le_of_ne ht1 ht_1; linarith
        rcases (hus i).2.2 with hemp | _h233
        . have : Membership.mem ({us i} : Set (Fin n -> Rat)) (us i) := rfl
          rw [hemp] at this; exact this
        . cases _h233 with | intro cf _h234 =>
          cases _h234 with | intro df _h235 => cases _h235 with | intro hvalf hEqf =>
          have hcu : dotProduct cf (us i) = df := by
            have hu_in : Membership.mem {z | Membership.mem R z /\ dotProduct cf z = df} (us i) := by
              rw [<- hEqf]; rfl
            exact hu_in.2
          rw [ht_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hcu
          have h1 := hvalf xi hxi.1
          have h2 := hvalf eta heta.1
          have hxi_eq : dotProduct cf xi = df := by nlinarith
          have heta_eq : dotProduct cf eta = df := by nlinarith
          have hxi_mem : xi = us i := by
            have : Membership.mem ({us i} : Set (Fin n -> Rat)) xi := by rw [hEqf]; exact And.intro hxi.1 hxi_eq
            exact this
          have heta_mem : eta = us i := by
            have : Membership.mem ({us i} : Set (Fin n -> Rat)) eta := by rw [hEqf]; exact And.intro heta.1 heta_eq
            exact this
          exact hne (hxi_mem.trans heta_mem.symm)
  have h_c_to_apos :
      (forall (l : Nat) (lam : Fin l -> Rat) (us : Fin l -> Fin n -> Rat),
        (forall i, 0 < lam i) -> Finset.sum Finset.univ lam = 1 ->
        (forall i, IsVertex R (us i)) ->
        (forall j : Fin n, (Finset.sum Finset.univ (fun i => HSMul.hSMul (lam i) (us i))) j <=
          (1 / 2 : Rat) * (xi j + eta j)) ->
        forall i, us i = xi \/ us i = eta) ->
      exists (w : Fin n -> Rat) (b : Rat),
        (forall j : Fin n, 0 < w j) /\
        (forall x, Membership.mem R x -> b <= dotProduct w x) /\
        (forall x, Membership.mem R x ->
          (dotProduct w x = b <-> Membership.mem (convexHull Rat ({xi, eta} : Set (Fin n -> Rat))) x)) := by
    classical
    intro hc
    refine exists_strict_pos_supporting_of_midpoint hR hne hxi heta ?_
    intro lam hlam hsum hle u hu huxi hueta
    by_contra hne0
    let S : Finset (Fin n -> Rat) := V.filter (fun v => 0 < lam v)
    let k : Nat := S.card
    let emb : Equiv (Fin k) S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let lam' : Fin k -> Rat := fun idx => lam (emb idx).1
    let us' : Fin k -> Fin n -> Rat := fun idx => (emb idx).1
    have hlam'_pos : forall idx : Fin k, 0 < lam' idx := fun idx => (Finset.mem_filter.mp (emb idx).2).2
    have hsum' : Finset.sum Finset.univ lam' = 1 := by
      have h1 : Finset.sum Finset.univ lam' = Finset.sum S lam := by
        have hcomp := Equiv.sum_comp emb (fun x : S => lam x.1)
        simpa [lam', Finset.univ_eq_attach, Finset.sum_attach] using hcomp
      rw [h1, <- hsum]
      refine Finset.sum_subset (Finset.filter_subset _ V) fun v hv hvnot => ?_
      exact le_antisymm (le_of_not_gt fun hpos => hvnot (Finset.mem_filter.mpr (And.intro hv hpos))) (hlam v hv)
    have hus'_vert : forall idx : Fin k, IsVertex R (us' idx) := fun idx =>
      (hR.vert_iff _).mpr (Finset.mem_filter.mp (emb idx).2).1
    have hle' : forall j : Fin n,
        (Finset.sum Finset.univ (fun idx => HSMul.hSMul (lam' idx) (us' idx))) j <=
          (1 / 2 : Rat) * (xi j + eta j) := fun j => by
      have heq : Finset.sum Finset.univ (fun idx => HSMul.hSMul (lam' idx) (us' idx)) =
          Finset.sum V (fun v => HSMul.hSMul (lam v) v) := by
        have h1 : Finset.sum Finset.univ (fun idx => HSMul.hSMul (lam' idx) (us' idx)) =
            Finset.sum S (fun v => HSMul.hSMul (lam v) v) := by
          have hcomp := Equiv.sum_comp emb (fun x : S => HSMul.hSMul (lam x.1) x.1)
          have hatt : Finset.sum S.attach (fun x : S => HSMul.hSMul (lam x.1) x.1) =
              Finset.sum S (fun v => HSMul.hSMul (lam v) v) :=
            Finset.sum_attach S (fun v => HSMul.hSMul (lam v) v)
          rw [<- hatt, <- Finset.univ_eq_attach]
          exact hcomp
        rw [h1]
        refine Finset.sum_subset (Finset.filter_subset _ V) fun v hv hvnot => ?_
        have hv0 : lam v = 0 :=
          le_antisymm (le_of_not_gt fun hpos => hvnot (Finset.mem_filter.mpr (And.intro hv hpos))) (hlam v hv)
        rw [hv0, zero_smul]
      rw [heq]; exact hle j
    have huS : Membership.mem S u :=
      Finset.mem_filter.mpr (And.intro hu (lt_of_le_of_ne (hlam u hu) (Ne.symm hne0)))
    let idx0 : Fin k := emb.symm (Subtype.mk u huS)
    have hres := hc k lam' us' hlam'_pos hsum' hus'_vert hle' idx0
    have hus0 : us' idx0 = u := congrArg Subtype.val (emb.apply_symm_apply (Subtype.mk u huS))
    rw [hus0] at hres
    rcases hres with h | h
    . exact huxi h
    . exact hueta h
  have h_apos_to_a :
      (exists (w : Fin n -> Rat) (b : Rat),
        (forall j : Fin n, 0 < w j) /\
        (forall x, Membership.mem R x -> b <= dotProduct w x) /\
        (forall x, Membership.mem R x ->
          (dotProduct w x = b <-> Membership.mem (convexHull Rat ({xi, eta} : Set (Fin n -> Rat))) x))) ->
      IsAdjacent R xi eta := by
    intro _h123
    cases _h123 with | intro w _h124 => cases _h124 with | intro b _h125 => cases _h125 with | intro _ _h126 =>
    cases _h126 with | intro hval hEq =>
    refine And.intro hne (And.intro hxi (And.intro heta (And.intro ?_ (Or.inr
      (Exists.intro (-w) (Exists.intro (-b) (And.intro ?_ ?_)))))))
    . exact convexHull_min (by rintro z (rfl | rfl); exact hxi.1; exact heta.1) hR.convex
    . intro x hx; rw [neg_dotProduct]; linarith [hval x hx]
    . ext x; simp only [Set.mem_ofPred_eq, neg_dotProduct]
      constructor
      . intro hx
        have hxR : Membership.mem R x :=
          convexHull_min (by rintro z (rfl | rfl); exact hxi.1; exact heta.1) hR.convex hx
        exact And.intro hxR (by linarith [(hEq x hxR).mpr hx])
      . intro _h127
        cases _h127 with | intro hxR hneg =>
        exact (hEq x hxR).mp (by linarith)
  exact And.intro
    (Iff.intro (fun ha => h_c_to_apos (h_b_to_c (h_a_to_b ha))) h_apos_to_a)
    (And.intro
      (Iff.intro h_a_to_b (fun hb => h_apos_to_a (h_c_to_apos (h_b_to_c hb))))
      (Iff.intro (fun ha => h_b_to_c (h_a_to_b ha)) (fun hc => h_apos_to_a (h_c_to_apos hc))))

/-- Proposition 2.5 specialized to `QPoly A`. -/
theorem prop25_QPoly {m n : Nat} (A : BinMat m n) {xi eta : Fin n -> Rat}
    (hne : Ne xi eta) (hxi : IsVertex (QPoly A) xi) (heta : IsVertex (QPoly A) eta) :
    IsAdjacent (QPoly A) xi eta <->
      forall (l : Nat) (lam : Fin l -> Rat) (us : Fin l -> Fin n -> Rat),
        (forall i, 0 < lam i) -> Finset.sum Finset.univ lam = 1 ->
        (forall i, IsVertex (QPoly A) (us i)) ->
        (forall j : Fin n, (Finset.sum Finset.univ (fun i => HSMul.hSMul (lam i) (us i))) j <=
          (1 / 2 : Rat) * (xi j + eta j)) ->
        forall i, us i = xi \/ us i = eta := by
  cases exists_isUpMonotonePoly_QPoly A (Exists.intro xi hxi.1) with | intro V hV =>
  exact (prop25_and_addendum_prop22_equiv hV hne hxi heta).2.2

/-- Proposition 2.5 specialized to `QStarPoly A`. -/
theorem prop25_QStarPoly {m n : Nat} (A : BinMat m n) {xi eta : Fin n -> Rat}
    (hne : Ne xi eta) (hxi : IsVertex (QStarPoly A) xi) (heta : IsVertex (QStarPoly A) eta) :
    IsAdjacent (QStarPoly A) xi eta <->
      forall (l : Nat) (lam : Fin l -> Rat) (us : Fin l -> Fin n -> Rat),
        (forall i, 0 < lam i) -> Finset.sum Finset.univ lam = 1 ->
        (forall i, IsVertex (QStarPoly A) (us i)) ->
        (forall j : Fin n, (Finset.sum Finset.univ (fun i => HSMul.hSMul (lam i) (us i))) j <=
          (1 / 2 : Rat) * (xi j + eta j)) ->
        forall i, us i = xi \/ us i = eta := by
  cases exists_isUpMonotonePoly_QStarPoly A with | intro V hV =>
  exact (prop25_and_addendum_prop22_equiv hV hne hxi heta).2.2

/-- A segment between two binary vectors contains no third binary vector. -/
theorem binary_mem_segment_eq_endpoints {n : Nat} {u v x : Fin n -> Rat}
    (hu : IsBinary u) (hv : IsBinary v) (hx : IsBinary x)
    (hseg : Membership.mem (convexHull Rat ({u, v} : Set (Fin n -> Rat))) x) : x = u \/ x = v := by
  cases mem_segment_iff.mp hseg with | intro t _h128 => cases _h128 with | intro ht0 _h129 =>
  cases _h129 with | intro ht1 _h130 =>
  subst _h130
  by_cases h0 : t = 0
  . rw [h0, zero_smul, sub_zero, one_smul, zero_add]; exact Or.inr rfl
  . by_cases h1 : t = 1
    . rw [h1, one_smul, sub_self, zero_smul, add_zero]; exact Or.inl rfl
    . have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
      have ht_lt : t < 1 := lt_of_le_of_ne ht1 h1
      left
      ext j
      have hxj := hx j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxj
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases hu j with hu0 | hu1 <;> rcases hv j with hv0 | hv1
      . rw [hu0, hv0]; ring
      . rw [hu0, hv1] at hxj; rw [hu0, hv1]; rcases hxj with h | h <;> linarith
      . rw [hu1, hv0] at hxj; rw [hu1, hv0]; rcases hxj with h | h <;> linarith
      . rw [hu1, hv1]; ring

/-- Proposition 2.6: swap non-adjacency criterion in `Q*(A)`. -/
theorem prop26_nonadjacent {m n : Nat} (A : BinMat m n) {v v' d d' : Fin n -> Rat}
    (hne : Ne v v') (hv : IsVertex (QStarPoly A) v) (hv' : IsVertex (QStarPoly A) v')
    (hd0 : forall j : Fin n, 0 <= d j) (hdv : forall j : Fin n, d j <= v j)
    (hd'0 : forall j : Fin n, 0 <= d' j) (hd'ne : Ne d' 0)
    (hvd' : dotProduct v d' = 0)
    (hx_mem : Membership.mem (QStarPoly A) (v - d + d'))
    (hx'_mem : Membership.mem (QStarPoly A) (v' - d' + d))
    (hx_bin : IsBinary (v - d + d')) (hx_ne_v' : Ne (v - d + d') v') :
    Not (IsAdjacent (QStarPoly A) v v') := by
  have hv_bin : IsBinary v := by
    cases (isVertex_QStarPoly_iff A v).mp hv with | intro T _h131 => cases _h131 with | intro _ _h132 =>
    subst _h132
    exact isBinary_charVec T
  have hv'_bin : IsBinary v' := by
    cases (isVertex_QStarPoly_iff A v').mp hv' with | intro T' _h133 => cases _h133 with | intro _ _h134 =>
    subst _h134
    exact isBinary_charVec T'
  have hsub_dot : dotProduct (v - d) d' = 0 := by
    have hge : 0 <= dotProduct (v - d) d' :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by simp only [Pi.sub_apply]; linarith [hdv j]) (hd'0 j)
    have hle : dotProduct (v - d) d' <= dotProduct v d' :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (by simp only [Pi.sub_apply]; linarith [hd0 j]) (hd'0 j)
    linarith
  have hx_ne_v : Ne (v - d + d') v := by
    intro heq
    have hd'sq : 0 < dotProduct d' d' := by
      have hex : exists j : Fin n, Ne (d' j) 0 := by
        by_contra hno
        apply hd'ne; ext j; by_contra hj; exact hno (Exists.intro j hj)
      cases hex with | intro j hj =>
      exact Finset.sum_pos' (fun k _ => mul_self_nonneg (d' k))
        (Exists.intro j (And.intro (Finset.mem_univ j) (mul_self_pos.mpr hj)))
    have h0 : dotProduct (v - d + d') d' = 0 := by rw [heq, hvd']
    rw [add_dotProduct, hsub_dot, zero_add] at h0
    linarith
  intro hadj
  cases exists_isUpMonotonePoly_QStarPoly A with | intro V hV =>
  have hb := (prop25_and_addendum_prop22_equiv hV hne hv hv').2.1.mp hadj
  let lam : Fin 2 -> Rat := fun _ => 1 / 2
  let xs : Fin 2 -> Fin n -> Rat := fun i => if i.val = 0 then v - d + d' else v' - d' + d
  have hsum : Finset.sum Finset.univ lam = 1 := by rw [Fin.sum_univ_two]; norm_num [lam]
  have hxs_R : forall i : Fin 2, Membership.mem (QStarPoly A) (xs i) := fun i => by
    by_cases hi : i.val = 0
    . simp only [xs, ite_eq_left hi]; exact hx_mem
    . simp only [xs, ite_eq_right hi]; exact hx'_mem
  have hmid : Membership.mem (convexHull Rat ({v, v'} : Set (Fin n -> Rat)))
      (Finset.sum Finset.univ (fun i => HSMul.hSMul (lam i) (xs i))) := by
    rw [mem_segment_iff]
    refine Exists.intro (1 / 2) (And.intro (by norm_num) (And.intro (by norm_num) ?_))
    rw [Fin.sum_univ_two]; ext j
    have h0 : xs 0 = v - d + d' := ite_eq_left rfl
    have h1 : xs 1 = v' - d' + d := ite_eq_right (show Not ((1 : Fin 2).val = 0) by decide)
    rw [h0, h1]
    simp only [lam, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hx_seg : Membership.mem (convexHull Rat ({v, v'} : Set (Fin n -> Rat))) (v - d + d') := by
    have h0 := hb 2 lam xs (fun _ => by norm_num [lam]) hsum hxs_R hmid 0
    simpa [xs] using h0
  rcases binary_mem_segment_eq_endpoints hv_bin hv'_bin hx_bin hx_seg with h | h
  . exact hx_ne_v h
  . exact hx_ne_v' h

/-- Addendum Lemma 3.1(a): if `S <= T` and `xi` is a vertex of `T` lying in `S`, then `xi` is a
vertex of `S`. -/
theorem addendum_lemma31_a {n : Nat} {S T : Set (Fin n -> Rat)} (hST : Set.Subset S T)
    {xi : Fin n -> Rat} (hxiT : IsVertex T xi) (hxiS : Membership.mem S xi) : IsVertex S xi := by
  cases isVertex_exists_supporting hxiT with | intro c hc => cases hc with | intro delta hd =>
  cases hd with | intro hval hd' => cases hd' with | intro hcv hEq =>
  refine And.intro hxiS (And.intro (Set.singleton_subset_iff.mpr hxiS)
    (Or.inr (Exists.intro c (Exists.intro delta (And.intro (fun x hx => hval x (hST hx)) ?_)))))
  ext x; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
  exact Iff.intro (fun hx => by rw [hx]; exact And.intro hxiS hcv)
    (fun hx => show Membership.mem ({xi} : Set _) x by rw [<- hEq]; exact And.intro (hST hx.1) hx.2)

/-- Addendum Lemma 3.1(b): if `S <= T` is convex and `xi, eta` in `S` are adjacent in `T`, then
they are adjacent in `S`. -/
theorem addendum_lemma31_b {n : Nat} {S T : Set (Fin n -> Rat)} (hST : Set.Subset S T)
    (hSconv : Convex Rat S) {xi eta : Fin n -> Rat}
    (hxiS : Membership.mem S xi) (hetaS : Membership.mem S eta) (hadj : IsAdjacent T xi eta) :
    IsAdjacent S xi eta := by
  refine And.intro hadj.1 (And.intro (addendum_lemma31_a hST hadj.2.1 hxiS)
    (And.intro (addendum_lemma31_a hST hadj.2.2.1 hetaS) (And.intro ?_ ?_)))
  . exact convexHull_min (by rintro z (rfl | rfl); exact hxiS; exact hetaS) hSconv
  . cases isAdjacent_exists_supporting hadj with | intro c hc => cases hc with | intro delta hd =>
    cases hd with | intro hval hEq =>
    refine Or.inr (Exists.intro c (Exists.intro delta (And.intro (fun x hx => hval x (hST hx)) ?_)))
    ext x; simp only [Set.mem_ofPred_eq]
    refine Iff.intro (fun hx => ?_) (fun hx => by rw [<- hEq]; exact And.intro (hST hx.1) hx.2)
    have hxS : Membership.mem S x :=
      convexHull_min (by rintro z (rfl | rfl); exact hxiS; exact hetaS) hSconv hx
    have hx_in : Membership.mem {z | Membership.mem T z /\ dotProduct c z = delta} x := by rw [hEq]; exact hx
    exact And.intro hxS hx_in.2

/-- Strict-cut adjacency invariance: cutting a rational polyhedron `S.poly` by one half-space
`a . x >= c0` leaves vertex adjacency between `v` and `v'` unchanged whenever `a . v > c0` is
strictly satisfied at one endpoint (used for both Lemma 6.7(a) and Lemma 6.13). -/
theorem isAdjacent_cut_iff_of_strict {p q n : Nat} (S : LinSys p q n)
    (a : Fin n -> Rat) (c0 : Rat) {v v' : Fin n -> Rat}
    (hv : IsVertex S.poly v) (hv' : IsVertex S.poly v')
    (hav : c0 < dotProduct a v) (hav' : c0 <= dotProduct a v') :
    IsAdjacent (Inter.inter S.poly {x | c0 <= dotProduct a x}) v v' <-> IsAdjacent S.poly v v' := by
  let P' : Set (Fin n -> Rat) := Inter.inter S.poly {x | c0 <= dotProduct a x}
  have hP'_sub : Set.Subset P' S.poly := Set.inter_subset_left
  have hP'_conv : Convex Rat P' := by
    intro x hx y hy r s hr hs hrs
    refine And.intro (S.poly_convex hx.1 hy.1 hr hs hrs) ?_
    show c0 <= dotProduct a (HSMul.hSMul r x + HSMul.hSMul s y)
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hx.2 hr
    have h2 := mul_le_mul_of_nonneg_left hy.2 hs
    calc c0 = (r + s) * c0 := by rw [hrs, one_mul]
      _ = r * c0 + s * c0 := by ring
      _ <= r * dotProduct a x + s * dotProduct a y := add_le_add h1 h2
  have hvP' : Membership.mem P' v := And.intro hv.1 (le_of_lt hav)
  have hv'P' : Membership.mem P' v' := And.intro hv'.1 hav'
  constructor
  . intro hadj'
    rcases hadj'.2.2.2.2 with hemp | _h242
    . have hmem : Membership.mem (convexHull Rat ({v, v'} : Set (Fin n -> Rat))) v :=
        subset_convexHull Rat _ (Or.inl rfl)
      rw [hemp] at hmem; exact absurd hmem (Set.notMem_empty _)
    . cases _h242 with | intro cf _h243 =>
      cases _h243 with | intro df _h244 => cases _h244 with | intro hvalf hEqf =>
      let S' : LinSys p (q + 1) n :=
        { A := S.A
          b := S.b
          B := Matrix.of fun r => if hr : r.val < q then S.B (Fin.mk r.val hr) else -a
          d := fun r => if hr : r.val < q then S.d (Fin.mk r.val hr) else -c0 }
      have hS'_poly : S'.poly = P' := by
        ext x
        simp only [P', S', LinSys.poly, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        . intro _h137
          cases _h137 with | intro hA hB =>
          refine And.intro (And.intro hA fun i => ?_) ?_
          . have hi := hB (Fin.mk i.val (by omega))
            change dotProduct (S'.B (Fin.mk i.val (by omega))) x <= S'.d (Fin.mk i.val (by omega)) at hi
            have h1 : S'.B (Fin.mk i.val (by omega)) = S.B i := by ext j; simp [S', i.isLt]
            have h2 : S'.d (Fin.mk i.val (by omega)) = S.d i := by simp [S', i.isLt]
            rw [h1, h2] at hi; exact hi
          . have hq := hB (Fin.mk q (by omega))
            change dotProduct (S'.B (Fin.mk q (by omega))) x <= S'.d (Fin.mk q (by omega)) at hq
            have h1 : S'.B (Fin.mk q (by omega)) = -a := by ext j; simp [S']
            have h2 : S'.d (Fin.mk q (by omega)) = -c0 := by simp [S']
            rw [h1, h2, neg_dotProduct] at hq; linarith
        . intro _h138
          cases _h138 with | intro _h139 hax => cases _h139 with | intro hA hB =>
          refine And.intro hA fun r => ?_
          change dotProduct (S'.B r) x <= S'.d r
          by_cases hr : r.val < q
          . have h1 : S'.B r = S.B (Fin.mk r.val hr) := by ext j; simp [S', hr]
            have h2 : S'.d r = S.d (Fin.mk r.val hr) := by simp [S', hr]
            rw [h1, h2]; exact hB (Fin.mk r.val hr)
          . have h1 : S'.B r = -a := by ext j; simp [S', hr]
            have h2 : S'.d r = -c0 := by simp [S', hr]
            rw [h1, h2, neg_dotProduct]; linarith
      have hval_S' : forall x, Membership.mem S'.poly x -> dotProduct cf x <= df := by rwa [hS'_poly]
      cases (linSys_farkas_affine_iff S' (by rw [hS'_poly]; exact Exists.intro v hvP') cf df).mp hval_S'
        with | intro u _h140 =>
      cases _h140 with | intro y _h141 => cases _h141 with | intro hy _h142 => cases _h142 with | intro hABcf hud =>
      let mu : Rat := y (Fin.mk q (by omega))
      have hmu_nn : 0 <= mu := hy _
      have hdual : forall x, Membership.mem S.poly x ->
          dotProduct cf x + mu * dotProduct a x <= df + mu * c0 := by
        intro x hx
        have htransA : dotProduct (Matrix.mulVec (Matrix.transpose S.A) u) x = dotProduct u S.b := by
          rw [transpose_mulVec_dotProduct, hx.1]
        have hcf_eq : dotProduct cf x = dotProduct (Matrix.mulVec (Matrix.transpose S.A) u) x +
            dotProduct (Matrix.mulVec (Matrix.transpose S'.B) y) x := by
          rw [<- hABcf, add_dotProduct]
        have hB_split : dotProduct (Matrix.mulVec (Matrix.transpose S'.B) y) x =
            Finset.sum Finset.univ (fun i : Fin q => y (Fin.mk i.val (by omega)) * Matrix.mulVec S.B x i) +
              mu * (-dotProduct a x) := by
          rw [transpose_mulVec_dotProduct, dotProduct, Fin.sum_univ_castSucc]
          congr 1
          . refine Finset.sum_congr rfl fun i _ => ?_
            have h1 : S'.B i.castSucc = S.B i := by ext j; simp [S', i.isLt]
            change y i.castSucc * dotProduct (S'.B i.castSucc) x = _
            rw [h1]; rfl
          . have h1 : S'.B (Fin.last q) = -a := by ext j; simp [S']
            change y (Fin.last q) * dotProduct (S'.B (Fin.last q)) x = _
            rw [h1, neg_dotProduct]; rfl
        have hd_split : dotProduct y S'.d =
            Finset.sum Finset.univ (fun i : Fin q => y (Fin.mk i.val (by omega)) * S.d i) + mu * (-c0) := by
          rw [dotProduct, Fin.sum_univ_castSucc]
          congr 1
          . refine Finset.sum_congr rfl fun i _ => ?_
            have h1 : S'.d i.castSucc = S.d i := by simp [S', i.isLt]
            rw [h1]; rfl
          . have h1 : S'.d (Fin.last q) = -c0 := by simp [S']
            rw [h1]; rfl
        have hy_le : Finset.sum Finset.univ (fun i : Fin q => y (Fin.mk i.val (by omega)) * Matrix.mulVec S.B x i) <=
            Finset.sum Finset.univ (fun i : Fin q => y (Fin.mk i.val (by omega)) * S.d i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx.2 i) (hy _)
        dsimp only [S'] at hud
        rw [hd_split] at hud
        rw [hcf_eq, htransA, hB_split]; linarith
      have hcfv : dotProduct cf v = df := by
        have hv_in : Membership.mem {x | Membership.mem P' x /\ dotProduct cf x = df} v := by
          rw [<- hEqf]; exact subset_convexHull Rat ({v, v'} : Set _) (Or.inl rfl)
        exact hv_in.2
      have hmu0 : mu = 0 := by nlinarith [hdual v hv.1]
      have hval_S : forall x, Membership.mem S.poly x -> dotProduct cf x <= df := fun x hx => by
        have := hdual x hx; rw [hmu0, zero_mul, zero_mul, add_zero, add_zero] at this; exact this
      refine And.intro hadj'.1 (And.intro hv (And.intro hv'
        (And.intro (convexHull_min (by rintro z (rfl | rfl); exact hv.1; exact hv'.1) S.poly_convex)
          (Or.inr (Exists.intro cf (Exists.intro df (And.intro hval_S ?_)))))))
      ext x; simp only [Set.mem_ofPred_eq]
      constructor
      . intro hx
        have hxP' : Membership.mem P' x :=
          convexHull_min (by rintro z (rfl | rfl); exact hvP'; exact hv'P') hP'_conv hx
        have hx_in : Membership.mem {z | Membership.mem P' z /\ dotProduct cf z = df} x := by
          rw [<- hEqf]; exact hx
        exact And.intro hxP'.1 hx_in.2
      . intro _h143
        cases _h143 with | intro hxS hcfx =>
        by_cases hax : c0 <= dotProduct a x
        . rw [hEqf]; exact And.intro (And.intro hxS hax) hcfx
        . exfalso
          have hax_lt : dotProduct a x < c0 := lt_of_not_ge hax
          let t : Rat := (dotProduct a v - c0) / (dotProduct a v - dotProduct a x)
          have hden_pos : 0 < dotProduct a v - dotProduct a x := by linarith
          have ht_pos : 0 < t := div_pos (by linarith) hden_pos
          have ht_lt1 : t < 1 := (div_lt_one hden_pos).mpr (by linarith)
          let z : Fin n -> Rat := HSMul.hSMul (1 - t) v + HSMul.hSMul t x
          have hzS : Membership.mem S.poly z := S.poly_convex hv.1 hxS (by linarith) (le_of_lt ht_pos) (by ring)
          have haz : dotProduct a z = c0 := by
            simp only [z, dotProduct_add, dotProduct_smul, smul_eq_mul, t]
            field_simp [ne_of_gt hden_pos]; ring
          have hcfz : dotProduct cf z = df := by
            simp only [z, dotProduct_add, dotProduct_smul, smul_eq_mul, hcfv, hcfx]; ring
          have hz_seg : Membership.mem (convexHull Rat ({v, v'} : Set (Fin n -> Rat))) z := by
            rw [hEqf]; exact And.intro (And.intro hzS (le_of_eq haz.symm)) hcfz
          cases mem_segment_iff.mp hz_seg with | intro s _h144 => cases _h144 with | intro hs0 _h145 =>
          cases _h145 with | intro hs1 hzeq =>
          have hs_lt1 : s < 1 := by
            by_contra hge
            have hs1' : s = 1 := le_antisymm hs1 (le_of_not_gt hge)
            rw [hs1', one_smul, sub_self, zero_smul, add_zero] at hzeq
            rw [hzeq] at haz; linarith
          have h1s_pos : 0 < 1 - s := by linarith
          have h1s_gt_t : t < 1 - s := by
            have haz_eq : dotProduct a z = s * dotProduct a v + (1 - s) * dotProduct a v' := by
              rw [hzeq, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
            have h1 : s * dotProduct a v + (1 - s) * dotProduct a v' = c0 := by linarith
            have hs0' : s = 0 := by nlinarith [mul_le_mul_of_nonneg_left hav' (le_of_lt h1s_pos)]
            rw [hs0']; linarith
          let alpha : Rat := t / (1 - s)
          have halpha_pos : 0 < alpha := div_pos ht_pos h1s_pos
          have halpha_lt1 : alpha < 1 := (div_lt_one h1s_pos).mpr h1s_gt_t
          have hv'_mid : v' = HSMul.hSMul (1 - alpha) v + HSMul.hSMul alpha x := by
            ext j
            have hj := congrFun hzeq j
            simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, alpha]
            field_simp [ne_of_gt h1s_pos] at hj; field_simp [ne_of_gt h1s_pos]; linarith
          cases isVertex_exists_supporting hv' with | intro c2 hc2 => cases hc2 with | intro d2 hd2 =>
          cases hd2 with | intro hval2 hd2' => cases hd2' with | intro hcv'2 hEq2 =>
          have hcv2_lt : dotProduct c2 v < d2 :=
            lt_of_le_of_ne (hval2 v hv.1) fun heq =>
              hadj'.1 (show Membership.mem ({v'} : Set _) v by rw [<- hEq2]; exact And.intro hv.1 heq)
          rw [hv'_mid, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hcv'2
          have h1 := mul_lt_mul_of_pos_left hcv2_lt (show 0 < 1 - alpha by linarith)
          have h2 := mul_le_mul_of_nonneg_left (hval2 x hxS) (le_of_lt halpha_pos)
          linarith
  . intro hadj
    exact addendum_lemma31_b hP'_sub hP'_conv hvP' hv'P' hadj

end UpMonotoneAndProp25

/-! ## Section 4: 2018 Addendum - Unit-Hypercube Truncation and Induced 1-Skeleton -/

section AddendumTruncation

/-- Coordinate-lifting map `phi(I, x)` from Addendum Eq. (3.2): replaces entries in `I` by `1`. -/
def liftPhi {n : Nat} (I : Finset (Fin n)) (x : Fin n -> Rat) : Fin n -> Rat :=
  fun j => if Membership.mem I j then 1 else x j

/-- `liftPhi` with empty `I` is the identity. -/
@[simp]
theorem liftPhi_empty {n : Nat} (x : Fin n -> Rat) :
    liftPhi (EmptyCollection.emptyCollection : Finset (Fin n)) x = x := by
  ext j; simp [liftPhi]

/-- For `x` in `unitCube n`, `x <= liftPhi I x`. -/
theorem le_liftPhi_of_unitCube {n : Nat} (I : Finset (Fin n)) {x : Fin n -> Rat}
    (hx : Membership.mem (unitCube n) x) (j : Fin n) : x j <= liftPhi I x j := by
  by_cases hj : Membership.mem I j
  . simp only [liftPhi, ite_eq_left hj]; exact (hx j).2
  . simp only [liftPhi, ite_eq_right hj]; exact le_rfl

/-- `liftPhi I` preserves membership in `unitCube n`. -/
theorem liftPhi_mem_unitCube {n : Nat} (I : Finset (Fin n)) {x : Fin n -> Rat}
    (hx : Membership.mem (unitCube n) x) : Membership.mem (unitCube n) (liftPhi I x) := by
  intro j
  by_cases hj : Membership.mem I j
  . simp only [liftPhi, ite_eq_left hj]; norm_num
  . simp only [liftPhi, ite_eq_right hj]; exact hx j

/-- Addendum Lemma 3.4(a): `liftPhi` preserves binary vectors. -/
theorem addendum_lemma34_a {n : Nat} (I : Finset (Fin n)) {x : Fin n -> Rat}
    (hx : IsBinary x) : IsBinary (liftPhi I x) := by
  intro j
  by_cases hj : Membership.mem I j
  . exact Or.inr (ite_eq_left hj)
  . rw [liftPhi, ite_eq_right hj]; exact hx j

/-- Addendum Lemma 3.4(b): any binary point in `P <= unitCube n` is a vertex of `P`. -/
theorem addendum_lemma34_b {n : Nat} {P : Set (Fin n -> Rat)} (hP : Set.Subset P (unitCube n))
    {x : Fin n -> Rat} (hxP : Membership.mem P x) (hxB : IsBinary x) : IsVertex P x := by
  refine And.intro hxP (And.intro (Set.singleton_subset_iff.mpr hxP) (Or.inr ?_))
  let c : Fin n -> Rat := fun j => if x j = 1 then 1 else -1
  let delta : Rat := dotProduct c x
  refine Exists.intro c (Exists.intro delta (And.intro (fun y hy => ?_) ?_))
  . unfold dotProduct delta
    refine Finset.sum_le_sum fun j _ => ?_
    rcases hxB j with h0 | h1
    . have hne : Ne (x j) 1 := by rw [h0]; norm_num
      simp only [c, ite_eq_right hne, h0]; linarith [(hP hy j).1]
    . simp only [c, ite_eq_left h1, h1]; linarith [(hP hy j).2]
  . ext y; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    . intro _h146
      subst _h146
      exact And.intro hxP rfl
    . intro _h147
      cases _h147 with | intro hyP hcy =>
      ext j
      by_contra hne
      have hterm_le : forall k : Fin n, c k * y k <= c k * x k := fun k => by
        rcases hxB k with h0 | h1
        . have hne1 : Ne (x k) 1 := by rw [h0]; norm_num
          simp only [c, ite_eq_right hne1, h0]; linarith [(hP hyP k).1]
        . simp only [c, ite_eq_left h1, h1]; linarith [(hP hyP k).2]
      have hterm_lt : c j * y j < c j * x j := by
        rcases hxB j with h0 | h1
        . have hne1 : Ne (x j) 1 := by rw [h0]; norm_num
          have hpos : 0 < y j := lt_of_le_of_ne (hP hyP j).1 (by rw [h0] at hne; exact Ne.symm hne)
          simp only [c, ite_eq_right hne1, h0]; linarith
        . have hlt1 : y j < 1 := lt_of_le_of_ne (hP hyP j).2 (by rw [h1] at hne; exact hne)
          simp only [c, ite_eq_left h1, h1]; linarith
      have hsum_lt : dotProduct c y < dotProduct c x :=
        Finset.sum_lt_sum (fun k _ => hterm_le k) (Exists.intro j (And.intro (Finset.mem_univ j) hterm_lt))
      linarith

/-- Addendum Lemma 3.4(c): for an up-monotone `R` and binary `x` in `R`, `liftPhi I x` is a
vertex of `R cap unitCube n`. -/
theorem addendum_lemma34_c {n : Nat} {R : Set (Fin n -> Rat)} {V : Finset (Fin n -> Rat)}
    (hR : IsUpMonotonePoly R V) (I : Finset (Fin n)) {x : Fin n -> Rat}
    (hxR : Membership.mem R x) (hxB : IsBinary x) :
    IsVertex (Inter.inter R (unitCube n)) (liftPhi I x) := by
  have hxCube : Membership.mem (unitCube n) x := fun j => by
    rcases hxB j with h0 | h1
    . rw [h0]; norm_num
    . rw [h1]; norm_num
  have hmem : Membership.mem (Inter.inter R (unitCube n)) (liftPhi I x) :=
    And.intro (hR.upMonotone hxR (le_liftPhi_of_unitCube I hxCube)) (liftPhi_mem_unitCube I hxCube)
  exact addendum_lemma34_b Set.inter_subset_right hmem (addendum_lemma34_a I hxB)

/-- Helper: every point in the coordinate box `prod_j [z j, 1]` lies in the convex hull of its
lifted corners `{liftPhi I z | I : Finset (Fin n)}`. -/
private theorem box_point_mem_convexHull_liftPhi {n : Nat} (z alpha : Fin n -> Rat)
    (ha : forall j : Fin n, 0 <= alpha j /\ alpha j <= 1) :
    Membership.mem (convexHull Rat {u | exists I : Finset (Fin n), u = liftPhi I z})
      (fun j => (1 - alpha j) * z j + alpha j) := by
  classical
  let G : Set (Fin n -> Rat) := {u | exists I : Finset (Fin n), u = liftPhi I z}
  suffices h : forall S : Finset (Fin n),
      Membership.mem (convexHull Rat G)
        (fun j => if Membership.mem S j then (1 - alpha j) * z j + alpha j else z j) by
    simpa using h Finset.univ
  intro S
  induction S using Finset.induction with
  | empty =>
    refine subset_convexHull Rat G (Exists.intro EmptyCollection.emptyCollection ?_)
    ext j; simp [liftPhi]
  | insert k S hk ih =>
    let v0 : Fin n -> Rat := fun j => if Membership.mem S j then (1 - alpha j) * z j + alpha j else z j
    let f : (Fin n -> Rat) -> (Fin n -> Rat) := fun w => liftPhi {k} w
    have hf_aff : forall (w1 w2 : Fin n -> Rat) (a b : Rat), a + b = 1 ->
        f (HSMul.hSMul a w1 + HSMul.hSMul b w2) = HSMul.hSMul a (f w1) + HSMul.hSMul b (f w2) := by
      intro w1 w2 a b hab; ext j
      by_cases hj : j = k
      . simp only [f, liftPhi, Finset.mem_singleton, ite_eq_left hj, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]; linarith
      . simp only [f, liftPhi, Finset.mem_singleton, ite_eq_right hj, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
    have hv1 : Membership.mem (convexHull Rat G) (f v0) := by
      have hconv : Convex Rat {w | Membership.mem (convexHull Rat G) (f w)} := by
        intro w1 hw1 w2 hw2 a b ha' hb' hab'
        show Membership.mem (convexHull Rat G) (f (HSMul.hSMul a w1 + HSMul.hSMul b w2))
        rw [hf_aff w1 w2 a b hab']
        exact (convex_convexHull Rat G) hw1 hw2 ha' hb' hab'
      refine convexHull_min ?_ hconv ih
      intro u _h148
      cases _h148 with | intro I _h149 =>
      subst _h149
      refine subset_convexHull Rat G (Exists.intro (insert k I) ?_)
      ext j
      by_cases hj : j = k
      . simp [f, liftPhi, hj]
      . simp [f, liftPhi, hj]
    have hstep : (fun j => if Membership.mem (insert k S) j then (1 - alpha j) * z j + alpha j else z j) =
        HSMul.hSMul (1 - alpha k) v0 + HSMul.hSMul (alpha k) (f v0) := by
      ext j
      by_cases hj : j = k
      . subst hj
        dsimp only [v0, f, liftPhi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [ite_eq_left (Finset.mem_insert_self j S), ite_eq_right hk, ite_eq_left (Finset.mem_singleton_self j)]
        ring
      . dsimp only [v0, f, liftPhi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hmem_iff : Membership.mem (insert k S) j <-> Membership.mem S j := by
          simp [Finset.mem_insert, hj]
        rw [ite_eq_right (show Not (Membership.mem ({k} : Finset (Fin n)) j) by simp [hj])]
        by_cases hjS : Membership.mem S j
        . rw [ite_eq_left (hmem_iff.mpr hjS), ite_eq_left hjS]; ring
        . rw [ite_eq_right (fun h => hjS (hmem_iff.mp h)), ite_eq_right hjS]; ring
    rw [hstep]
    exact (convex_convexHull Rat G) ih hv1 (by linarith [(ha k).2]) (ha k).1 (by ring)

/-- Exact convex-hull representation of `R cap [0, 1]^n` via lifted vertices `{liftPhi I z}`. -/
theorem truncation_eq_conv_liftPhi {n : Nat} {R : Set (Fin n -> Rat)} {V : Finset (Fin n -> Rat)}
    (hR : IsUpMonotonePoly R V) (hVcube : forall z, Membership.mem V z -> Membership.mem (unitCube n) z) :
    Inter.inter R (unitCube n) =
      convexHull Rat {u | exists (I : Finset (Fin n)) (z : Fin n -> Rat),
        Membership.mem V z /\ u = liftPhi I z} := by
  let L : Set (Fin n -> Rat) :=
    {u | exists (I : Finset (Fin n)) (z : Fin n -> Rat), Membership.mem V z /\ u = liftPhi I z}
  have hCube_conv : Convex Rat (unitCube n) := fun u hu v hv a b ha hb hab j => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine And.intro (add_nonneg (mul_nonneg ha (hu j).1) (mul_nonneg hb (hv j).1)) ?_
    linarith [mul_le_mul_of_nonneg_left (hu j).2 ha, mul_le_mul_of_nonneg_left (hv j).2 hb]
  apply Set.Subset.antisymm
  . intro x _h150
    cases _h150 with | intro hxR hxCube =>
    rw [hR.eq_conv_add] at hxR
    cases hxR with | intro y _h151 => cases _h151 with | intro hy _h152 => cases _h152 with | intro mu _h153 =>
    cases _h153 with | intro hmu _h154 =>
    subst _h154
    cases (mem_convexHull_finset_iff V y).mp hy with | intro lam _h155 => cases _h155 with | intro hlam _h156 =>
    cases _h156 with | intro hsum _h157 =>
    subst _h157
    let yv : Fin n -> Rat := Finset.sum V (fun z => HSMul.hSMul (lam z) z)
    have hyv_le : forall j : Fin n, yv j <= (yv + mu) j := fun j => by
      simp only [Pi.add_apply]; linarith [hmu j]
    have hyv_cube : Membership.mem (unitCube n) yv :=
      convexHull_min hVcube hCube_conv
        ((mem_convexHull_finset_iff V yv).mpr (Exists.intro lam (And.intro hlam (And.intro hsum rfl))))
    let alpha : Fin n -> Rat := fun j =>
      if yv j = 1 then 0 else ((yv + mu) j - yv j) / (1 - yv j)
    have halpha : forall j : Fin n, 0 <= alpha j /\ alpha j <= 1 := fun j => by
      by_cases h1 : yv j = 1
      . simp only [alpha, ite_eq_left h1]; norm_num
      . simp only [alpha, ite_eq_right h1]
        have hpos : 0 < 1 - yv j := by have := lt_of_le_of_ne (hyv_cube j).2 h1; linarith
        exact And.intro (div_nonneg (by linarith [hyv_le j]) (le_of_lt hpos))
          ((div_le_one hpos).mpr (by linarith [(hxCube j).2]))
    have halpha_eq : forall j : Fin n, (1 - alpha j) * yv j + alpha j = (yv + mu) j := fun j => by
      by_cases h1 : yv j = 1
      . simp only [alpha, ite_eq_left h1, h1]
        have hge1 := hyv_le j; rw [h1] at hge1; linarith [(hxCube j).2]
      . simp only [alpha, ite_eq_right h1]
        have hne : Ne (1 - yv j) 0 := fun h => h1 (by linarith)
        field_simp [hne]; ring
    let w : (Fin n -> Rat) -> (Fin n -> Rat) := fun z j => (1 - alpha j) * z j + alpha j
    have hw_mem : forall z, Membership.mem V z -> Membership.mem (convexHull Rat L) (w z) := fun z hz => by
      refine convexHull_mono ?_ (box_point_mem_convexHull_liftPhi z alpha halpha)
      intro u _h158
      cases _h158 with | intro I _h159 =>
      subst _h159
      exact Exists.intro I (Exists.intro z (And.intro hz rfl))
    have hx_eq : yv + mu = Finset.sum V (fun z => HSMul.hSMul (lam z) (w z)) := by
      ext j
      rw [<- halpha_eq j]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, yv]
      calc (1 - alpha j) * Finset.sum V (fun z => lam z * z j) + alpha j
          = Finset.sum V (fun z => (1 - alpha j) * (lam z * z j)) +
              Finset.sum V (fun z => lam z * alpha j) := by
            rw [Finset.mul_sum, <- Finset.sum_mul, hsum, one_mul]
        _ = Finset.sum V (fun z => lam z * ((1 - alpha j) * z j + alpha j)) := by
            rw [<- Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun z _ => by ring
    have hcm' : Membership.mem (convexHull Rat (convexHull Rat L))
        (Finset.sum V (fun z => HSMul.hSMul (lam z) (w z))) :=
      sum_smul_mem_convexHull V lam w hlam hsum hw_mem
    have hgoal : Membership.mem (convexHull Rat L) (yv + mu) := by
      rw [hx_eq]; exact convexHull_min (fun _ hu => hu) (convex_convexHull Rat L) hcm'
    exact hgoal
  . refine convexHull_min ?_ (Convex.inter hR.convex hCube_conv)
    intro u _h160
    cases _h160 with | intro I _h161 => cases _h161 with | intro z _h162 => cases _h162 with | intro hzV _h163 =>
    subst _h163
    have hzR : Membership.mem R z := ((hR.vert_iff z).mpr hzV).1
    exact And.intro (hR.upMonotone hzR (le_liftPhi_of_unitCube I (hVcube z hzV)))
      (liftPhi_mem_unitCube I (hVcube z hzV))

/-- Addendum Theorem 3.2: every vertex of `P = R cap [0, 1]^n` is of the form `liftPhi I z`
for some `I : Finset (Fin n)` and some vertex `z` of `R`. -/
theorem addendum_thm32 {n : Nat} {R : Set (Fin n -> Rat)} {V : Finset (Fin n -> Rat)}
    (hR : IsUpMonotonePoly R V) (hVcube : forall z, Membership.mem V z -> Membership.mem (unitCube n) z)
    {v : Fin n -> Rat} (hv : IsVertex (Inter.inter R (unitCube n)) v) :
    exists (I : Finset (Fin n)) (z : Fin n -> Rat), IsVertex R z /\ v = liftPhi I z := by
  let L : Set (Fin n -> Rat) :=
    {u | exists (I : Finset (Fin n)) (z : Fin n -> Rat), Membership.mem V z /\ u = liftPhi I z}
  have hEq := truncation_eq_conv_liftPhi hR hVcube
  have hLsub : Set.Subset L (Inter.inter R (unitCube n)) := by rw [hEq]; exact subset_convexHull Rat L
  have hvL : Membership.mem L v := mem_of_isVertex_of_mem_convexHull hLsub hv (by rw [<- hEq]; exact hv.1)
  cases hvL with | intro I _h164 => cases _h164 with | intro z _h165 => cases _h165 with | intro hzV _h166 =>
  subst _h166
  exact Exists.intro I (Exists.intro z (And.intro ((hR.vert_iff z).mpr hzV) rfl))

/-- Addendum Corollary 3.3: any convex `S` containing `{liftPhi I z | z in V}` contains `R cap [0, 1]^n`. -/
theorem addendum_cor33 {n : Nat} {R S : Set (Fin n -> Rat)} {V : Finset (Fin n -> Rat)}
    (hR : IsUpMonotonePoly R V) (hVcube : forall z, Membership.mem V z -> Membership.mem (unitCube n) z)
    (hSconv : Convex Rat S)
    (hLift : forall (I : Finset (Fin n)) (z : Fin n -> Rat), Membership.mem V z -> Membership.mem S (liftPhi I z)) :
    Set.Subset (Inter.inter R (unitCube n)) S := by
  rw [truncation_eq_conv_liftPhi hR hVcube]
  refine convexHull_min ?_ hSconv
  intro u _h167
  cases _h167 with | intro I _h168 => cases _h168 with | intro z _h169 => cases _h169 with | intro hzV _h170 =>
  subst _h170
  exact hLift I z hzV

/-- Addendum Corollary 3.5: when all vertices of `R` are binary, the vertices of `R cap [0, 1]^n`
are precisely `{liftPhi I z | I : Finset (Fin n), z in V(R)}`. -/
theorem addendum_cor35 {n : Nat} {R : Set (Fin n -> Rat)} {V : Finset (Fin n -> Rat)}
    (hR : IsUpMonotonePoly R V) (hVbin : forall z, Membership.mem V z -> IsBinary z) (v : Fin n -> Rat) :
    IsVertex (Inter.inter R (unitCube n)) v <->
      exists (I : Finset (Fin n)) (z : Fin n -> Rat), IsVertex R z /\ v = liftPhi I z := by
  have hVcube : forall z, Membership.mem V z -> Membership.mem (unitCube n) z := fun z hz j => by
    rcases hVbin z hz j with h0 | h1
    . rw [h0]; norm_num
    . rw [h1]; norm_num
  constructor
  . exact addendum_thm32 hR hVcube
  . intro _h171
    cases _h171 with | intro I _h172 => cases _h172 with | intro z _h173 => cases _h173 with | intro hz _h174 =>
    subst _h174
    exact addendum_lemma34_c hR I hz.1 (hVbin z ((hR.vert_iff z).mp hz))

/-- Addendum Corollary 3.6: when all vertices of `R` are binary, every vertex of `R cap [0, 1]^n`
is binary. -/
theorem addendum_cor36 {n : Nat} {R : Set (Fin n -> Rat)} {V : Finset (Fin n -> Rat)}
    (hR : IsUpMonotonePoly R V) (hVbin : forall z, Membership.mem V z -> IsBinary z)
    {v : Fin n -> Rat} (hv : IsVertex (Inter.inter R (unitCube n)) v) : IsBinary v := by
  cases (addendum_cor35 hR hVbin v).mp hv with | intro I _h175 => cases _h175 with | intro z _h176 =>
  cases _h176 with | intro hz _h177 =>
  subst _h177
  exact addendum_lemma34_a I (hVbin z ((hR.vert_iff z).mp hz))

/-- Addendum Theorem 3.7: when all vertices of an up-monotone polyhedron `R` are binary,
two distinct vertices of `R` are adjacent in `P = R cap [0, 1]^n` iff they are adjacent in `R`. -/
theorem addendum_thm37 {n : Nat} {R : Set (Fin n -> Rat)} {V : Finset (Fin n -> Rat)}
    (hR : IsUpMonotonePoly R V) (hVbin : forall z, Membership.mem V z -> IsBinary z)
    {xi eta : Fin n -> Rat} (hne : Ne xi eta) (hxi : IsVertex R xi) (heta : IsVertex R eta) :
    IsAdjacent (Inter.inter R (unitCube n)) xi eta <-> IsAdjacent R xi eta := by
  classical
  let P : Set (Fin n -> Rat) := Inter.inter R (unitCube n)
  have hVcube : forall z, Membership.mem V z -> Membership.mem (unitCube n) z := fun z hz j => by
    rcases hVbin z hz j with h0 | h1
    . rw [h0]; norm_num
    . rw [h1]; norm_num
  have hPconv : Convex Rat P :=
    Convex.inter hR.convex fun u hu v hv a b ha hb hab j => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine And.intro (add_nonneg (mul_nonneg ha (hu j).1) (mul_nonneg hb (hv j).1)) ?_
      linarith [mul_le_mul_of_nonneg_left (hu j).2 ha, mul_le_mul_of_nonneg_left (hv j).2 hb]
  have hxiP : Membership.mem P xi := And.intro hxi.1 (hVcube xi ((hR.vert_iff xi).mp hxi))
  have hetaP : Membership.mem P eta := And.intro heta.1 (hVcube eta ((hR.vert_iff eta).mp heta))
  constructor
  . intro hadjP
    rcases hadjP.2.2.2.2 with hemp | _h248
    . have hmem : Membership.mem (convexHull Rat ({xi, eta} : Set (Fin n -> Rat))) xi :=
        subset_convexHull Rat _ (Or.inl rfl)
      rw [hemp] at hmem; exact absurd hmem (Set.notMem_empty _)
    . cases _h248 with | intro cf _h249 =>
      cases _h249 with | intro df _h250 => cases _h250 with | intro hvalf hEqf =>
      let w : Fin n -> Rat := -cf
      let b : Rat := -df
      have hw_val : forall x, Membership.mem P x -> b <= dotProduct w x := fun x hx => by
        simp only [w, b, neg_dotProduct]; linarith [hvalf x hx]
      have hw_eq : forall x, Membership.mem P x ->
          (dotProduct w x = b <-> Membership.mem (convexHull Rat ({xi, eta} : Set (Fin n -> Rat))) x) := by
        intro x hx; simp only [w, b, neg_dotProduct]
        constructor
        . intro heq; rw [hEqf]; exact And.intro hx (by linarith)
        . intro hseg
          have hx_in : Membership.mem {z | Membership.mem P z /\ dotProduct cf z = df} x := by
            rw [<- hEqf]; exact hseg
          linarith [hx_in.2]
      let I : Finset (Fin n) := Finset.univ.filter fun j => w j <= 0
      have h38 : forall x, Membership.mem (convexHull Rat ({xi, eta} : Set (Fin n -> Rat))) x ->
          forall j, Membership.mem I j -> x j = 1 := by
        intro x hxSeg j hjI
        have hxP : Membership.mem P x :=
          convexHull_min (by rintro z (rfl | rfl); exact hxiP; exact hetaP) hPconv hxSeg
        have hliftP : Membership.mem P (liftPhi I x) :=
          And.intro (hR.upMonotone hxP.1 (le_liftPhi_of_unitCube I hxP.2)) (liftPhi_mem_unitCube I hxP.2)
        have hle_lift : dotProduct w (liftPhi I x) <= dotProduct w x := by
          unfold dotProduct
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hk : Membership.mem I k
          . have hwk : w k <= 0 := (Finset.mem_filter.mp hk).2
            simp only [liftPhi, ite_eq_left hk]; nlinarith [(hxP.2 k).2]
          . simp only [liftPhi, ite_eq_right hk]; exact le_rfl
        have hwx : dotProduct w x = b := (hw_eq x hxP).mpr hxSeg
        have hliftSeg : Membership.mem (convexHull Rat ({xi, eta} : Set (Fin n -> Rat))) (liftPhi I x) :=
          (hw_eq _ hliftP).mp (le_antisymm (by linarith) (hw_val _ hliftP))
        have hmu_eq : x + (liftPhi I x - x) = liftPhi I x := by ext k; simp
        have hmu0 : liftPhi I x - x = 0 :=
          addendum_lemma21_b hR hxi heta hne hxSeg
            (fun k => by simp only [Pi.sub_apply]; linarith [le_liftPhi_of_unitCube I hxP.2 k])
            (by rw [hmu_eq]; exact hliftSeg)
        have hkj := congrFun hmu0 j
        simp only [Pi.sub_apply, Pi.zero_apply, liftPhi, ite_eq_left hjI] at hkj
        linarith
      refine (prop25_and_addendum_prop22_equiv hR hne hxi heta).2.2.mpr ?_
      intro l lam us hpos hsum hus hle i
      let z : Fin n -> Rat := Finset.sum Finset.univ (fun k => HSMul.hSMul (lam k) (us k))
      let m : Fin n -> Rat := HSMul.hSMul (1 / 2 : Rat) xi + HSMul.hSMul (1 / 2 : Rat) eta
      let mu : Fin n -> Rat := m - z
      have hmu_nn : Membership.mem (nonnegOrthant n) mu := fun j => by
        simp only [mu, m, z, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hle j]
      have hm_seg : Membership.mem (convexHull Rat ({xi, eta} : Set (Fin n -> Rat))) m :=
        mem_segment_iff.mpr (Exists.intro (1 / 2) (And.intro (by norm_num) (And.intro (by norm_num)
          (by ext j; simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring))))
      let y : Fin n -> Rat := Finset.sum Finset.univ (fun k => HSMul.hSMul (lam k) (liftPhi I (us k)))
      let tau : Fin n -> Rat := fun j => if Membership.mem I j then 0 else mu j
      have hlift_P : forall k : Fin l, Membership.mem P (liftPhi I (us k)) := fun k => by
        have hukV : Membership.mem V (us k) := (hR.vert_iff (us k)).mp (hus k)
        exact And.intro (hR.upMonotone (hus k).1 (le_liftPhi_of_unitCube I (hVcube _ hukV)))
          (liftPhi_mem_unitCube I (hVcube _ hukV))
      have hy_P : Membership.mem P y :=
        convexHull_min (Set.Subset.refl P) hPconv
          (sum_smul_mem_convexHull Finset.univ lam (fun k => liftPhi I (us k))
            (fun k _ => le_of_lt (hpos k)) hsum (fun k _ => hlift_P k))
      have hytau_eq : y + tau = m := by
        ext j
        by_cases hj : Membership.mem I j
        . have hmj : m j = 1 := h38 m hm_seg j hj
          have hyj : y j = 1 := by
            simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, liftPhi, ite_eq_left hj, mul_one, hsum]
          simp only [Pi.add_apply, tau, ite_eq_left hj, hyj, hmj, add_zero]
        . have hyj : y j = z j := by
            simp only [y, z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, liftPhi, ite_eq_right hj]
          simp only [Pi.add_apply, tau, ite_eq_right hj, hyj, mu, Pi.sub_apply]; ring
      have htau_dot_nn : 0 <= dotProduct w tau := by
        unfold dotProduct
        refine Finset.sum_nonneg fun j _ => ?_
        by_cases hj : Membership.mem I j
        . simp only [tau, ite_eq_left hj, mul_zero]; exact le_rfl
        . have hwpos : 0 < w j :=
            lt_of_not_ge fun hle0 => hj (Finset.mem_filter.mpr (And.intro (Finset.mem_univ j) hle0))
          simp only [tau, ite_eq_right hj]
          exact mul_nonneg (le_of_lt hwpos) (hmu_nn j)
      have hmP : Membership.mem P m :=
        convexHull_min (by rintro q (rfl | rfl); exact hxiP; exact hetaP) hPconv hm_seg
      have hwm : dotProduct w m = b := (hw_eq m hmP).mpr hm_seg
      have hwy : dotProduct w y = b := by
        have h1 : dotProduct w y + dotProduct w tau = b := by rw [<- dotProduct_add, hytau_eq, hwm]
        linarith [hw_val y hy_P]
      have hw_ui : dotProduct w (liftPhi I (us i)) = b := by
        rw [dotProduct_sum_smul] at hwy
        by_contra hne_b
        have hgt : b < dotProduct w (liftPhi I (us i)) :=
          lt_of_le_of_ne (hw_val _ (hlift_P i)) (Ne.symm hne_b)
        have hlt := Finset.sum_lt_sum
          (fun k _ => mul_le_mul_of_nonneg_left (hw_val _ (hlift_P k)) (le_of_lt (hpos k)))
          (Exists.intro i (And.intro (Finset.mem_univ i) (mul_lt_mul_of_pos_left hgt (hpos i))))
        rw [<- Finset.sum_mul, hsum, one_mul] at hlt
        linarith
      have hlift_seg : Membership.mem (convexHull Rat ({xi, eta} : Set (Fin n -> Rat))) (liftPhi I (us i)) :=
        (hw_eq _ (hlift_P i)).mp hw_ui
      have huiV : Membership.mem V (us i) := (hR.vert_iff (us i)).mp (hus i)
      rcases binary_mem_segment_eq_endpoints (hVbin xi ((hR.vert_iff xi).mp hxi))
          (hVbin eta ((hR.vert_iff eta).mp heta))
          (addendum_lemma34_a I (hVbin (us i) huiV)) hlift_seg with h | h
      . exact Or.inl (addendum_lemma21_a hR hxi (hus i).1 fun j => by
          rw [<- h]; exact le_liftPhi_of_unitCube I (hVcube _ huiV) j)
      . exact Or.inr (addendum_lemma21_a hR heta (hus i).1 fun j => by
          rw [<- h]; exact le_liftPhi_of_unitCube I (hVcube _ huiV) j)
  . intro hadjR
    exact addendum_lemma31_b Set.inter_subset_left hPconv hxiP hetaP hadjR

/-- Addendum Corollary 3.8: any convex `S` with `V <= S <= R` and closed under `liftPhi`
induces the exact same vertex adjacency relation on `V(R)` as `R`. -/
theorem addendum_cor38 {n : Nat} {R S : Set (Fin n -> Rat)} {V : Finset (Fin n -> Rat)}
    (hR : IsUpMonotonePoly R V) (hVbin : forall z, Membership.mem V z -> IsBinary z)
    (hSconv : Convex Rat S) (hSR : Set.Subset S R)
    (hLift : forall (I : Finset (Fin n)) (z : Fin n -> Rat), Membership.mem V z -> Membership.mem S (liftPhi I z))
    {xi eta : Fin n -> Rat} (hne : Ne xi eta) (hxi : IsVertex R xi) (heta : IsVertex R eta) :
    IsAdjacent S xi eta <-> IsAdjacent R xi eta := by
  have hVcube : forall z, Membership.mem V z -> Membership.mem (unitCube n) z := fun z hz j => by
    rcases hVbin z hz j with h0 | h1
    . rw [h0]; norm_num
    . rw [h1]; norm_num
  have hxiS : Membership.mem S xi := by
    simpa [liftPhi_empty] using hLift EmptyCollection.emptyCollection xi ((hR.vert_iff xi).mp hxi)
  have hetaS : Membership.mem S eta := by
    simpa [liftPhi_empty] using hLift EmptyCollection.emptyCollection eta ((hR.vert_iff eta).mp heta)
  have hPsubS : Set.Subset (Inter.inter R (unitCube n)) S := addendum_cor33 hR hVcube hSconv hLift
  have hPconv : Convex Rat (Inter.inter R (unitCube n)) :=
    Convex.inter hR.convex fun u hu v hv a b ha hb hab j => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine And.intro (add_nonneg (mul_nonneg ha (hu j).1) (mul_nonneg hb (hv j).1)) ?_
      linarith [mul_le_mul_of_nonneg_left (hu j).2 ha, mul_le_mul_of_nonneg_left (hv j).2 hb]
  constructor
  . intro hadjS
    have hadjP : IsAdjacent (Inter.inter R (unitCube n)) xi eta :=
      addendum_lemma31_b hPsubS hPconv
        (And.intro hxi.1 (hVcube xi ((hR.vert_iff xi).mp hxi)))
        (And.intro heta.1 (hVcube eta ((hR.vert_iff eta).mp heta))) hadjS
    exact (addendum_thm37 hR hVbin hne hxi heta).mp hadjP
  . intro hadjR
    exact addendum_lemma31_b hSR hSconv hxiS hetaS hadjR

/-- Addendum Section 4: `Qbar*(A) = Q*(A) cap [0, 1]^n`. -/
theorem addendum_claim11_QStarBar_eq {m n : Nat} (A : BinMat m n) :
    QStarBarPoly A = Inter.inter (QStarPoly A) (unitCube n) := by
  cases exists_isUpMonotonePoly_QStarPoly A with | intro V hV =>
  have hVbin : forall z, Membership.mem V z -> IsBinary z := fun z hz => by
    cases (isVertex_QStarPoly_iff A z).mp ((hV.vert_iff z).mpr hz) with | intro T _h178 =>
    cases _h178 with | intro _ _h179 =>
    subst _h179
    exact isBinary_charVec T
  have hVcube : forall z, Membership.mem V z -> Membership.mem (unitCube n) z := fun z hz j => by
    rcases hVbin z hz j with h0 | h1
    . rw [h0]; norm_num
    . rw [h1]; norm_num
  apply Set.Subset.antisymm
  . refine convexHull_min ?_ (Convex.inter (QStarPoly_convex A) fun u hu v hv a b ha hb hab j => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine And.intro (add_nonneg (mul_nonneg ha (hu j).1) (mul_nonneg hb (hv j).1)) ?_
      linarith [mul_le_mul_of_nonneg_left (hu j).2 ha, mul_le_mul_of_nonneg_left (hv j).2 hb])
    intro x _h180
    cases _h180 with | intro hxB hxQ =>
    refine And.intro ?_ fun j => ?_
    . rw [QStarPoly_eq_conv_nonnegInt]
      exact subset_convexHull Rat _ (And.intro (isNonnegInt_of_isBinary hxB) hxQ)
    . rcases hxB j with h0 | h1
      . rw [h0]; norm_num
      . rw [h1]; norm_num
  . refine addendum_cor33 hV hVcube (convex_convexHull Rat _) fun I z hzV => ?_
    have hzQ : Membership.mem (QPoly A) z := QStarPoly_subset_QPoly A ((hV.vert_iff z).mpr hzV).1
    exact subset_convexHull Rat _ (And.intro (addendum_lemma34_a I (hVbin z hzV))
      (QPoly_upMonotone hzQ (le_liftPhi_of_unitCube I (hVcube z hzV))))

/-- Addendum Claim 1.1: for any binary matrix `A`, two vertices of `Q*(A)` are adjacent in
`Q*(A)` iff they are adjacent in the bounded Set-Covering polytope `Qbar*(A)`. -/
theorem addendum_claim11_adjacency_iff {m n : Nat} (A : BinMat m n) {u v : Fin n -> Rat}
    (hne : Ne u v) (hu : IsVertex (QStarPoly A) u) (hv : IsVertex (QStarPoly A) v) :
    IsAdjacent (QStarBarPoly A) u v <-> IsAdjacent (QStarPoly A) u v := by
  cases exists_isUpMonotonePoly_QStarPoly A with | intro V hV =>
  have hVbin : forall z, Membership.mem V z -> IsBinary z := fun z hz => by
    cases (isVertex_QStarPoly_iff A z).mp ((hV.vert_iff z).mpr hz) with | intro T _h181 =>
    cases _h181 with | intro _ _h182 =>
    subst _h182
    exact isBinary_charVec T
  rw [addendum_claim11_QStarBar_eq A]
  exact addendum_thm37 hV hVbin hne hu hv

end AddendumTruncation

/-! ## Section 5: Consecutive-Ones Circulants and Addendum Eq. (1.5) C_3^2 Separation -/

section CirculantAndC32Separation

/-- Consecutive-ones circulant matrix `C_n^k : BinMat n n`: row `t` has `1`s at
`(t + d) mod n` for `0 <= d < k` (0-indexed). -/
def circulantConsec (n k : Nat) : BinMat n n :=
  fun t j => decide ((j.val + n - t.val) % n < k)

/-- Explicit matrix `C_3^2` from Example 5.1 and Addendum Eq. (1.5). -/
def c32Mat : BinMat 3 3 := circulantConsec 3 2

/-- Vertex `xi = (1, 1, 0)` of `Q(C_3^2)`. -/
def c32_xi : Fin 3 -> Rat := ![1, 1, 0]

/-- Vertex `eta = (0, 1, 1)` of `Q(C_3^2)`. -/
def c32_eta : Fin 3 -> Rat := ![0, 1, 1]

/-- Unique fractional vertex `f* = (1/2, 1/2, 1/2)` of `Q(C_3^2)`. -/
def c32_fstar : Fin 3 -> Rat := fun _ => 1 / 2

/-- Membership helper for `QPoly c32Mat`. -/
theorem mem_QPoly_c32Mat_iff (x : Fin 3 -> Rat) :
    Membership.mem (QPoly c32Mat) x <->
      0 <= x 0 /\ 0 <= x 1 /\ 0 <= x 2 /\
      1 <= x 0 + x 1 /\ 1 <= x 1 + x 2 /\ 1 <= x 2 + x 0 := by
  rw [mem_QPoly_iff]
  have hr0 : rowSupp c32Mat 0 = {0, 1} := by decide
  have hr1 : rowSupp c32Mat 1 = {1, 2} := by decide
  have hr2 : rowSupp c32Mat 2 = {2, 0} := by decide
  constructor
  . intro _h183
    cases _h183 with | intro hx0 hxA =>
    have h0 := hxA 0; rw [hr0, Finset.sum_pair (by decide)] at h0
    have h1 := hxA 1; rw [hr1, Finset.sum_pair (by decide)] at h1
    have h2 := hxA 2; rw [hr2, Finset.sum_pair (by decide)] at h2
    exact And.intro (hx0 0) (And.intro (hx0 1) (And.intro (hx0 2) (And.intro h0 (And.intro h1 h2))))
  . intro _h184
    cases _h184 with | intro h0 _h185 => cases _h185 with | intro h1 _h186 => cases _h186 with | intro h2 _h187 =>
    cases _h187 with | intro hr0' _h188 => cases _h188 with | intro hr1' hr2' =>
    refine And.intro (fun j => ?_) (fun t => ?_)
    . match j with
      | Fin.mk 0 _ => exact h0
      | Fin.mk 1 _ => exact h1
      | Fin.mk 2 _ => exact h2
    . match t with
      | Fin.mk 0 _ =>
        change 1 <= Finset.sum (rowSupp c32Mat 0) _; rw [hr0, Finset.sum_pair (by decide)]; exact hr0'
      | Fin.mk 1 _ =>
        change 1 <= Finset.sum (rowSupp c32Mat 1) _; rw [hr1, Finset.sum_pair (by decide)]; exact hr1'
      | Fin.mk 2 _ =>
        change 1 <= Finset.sum (rowSupp c32Mat 2) _; rw [hr2, Finset.sum_pair (by decide)]; exact hr2'

/-- `c32_xi = (1, 1, 0)` is a vertex of `QPoly c32Mat` and of `QStarPoly c32Mat`. -/
theorem c32_xi_isVertex :
    IsVertex (QPoly c32Mat) c32_xi /\ IsVertex (QStarPoly c32Mat) c32_xi := by
  have heq : c32_xi = charVec ({0, 1} : Finset (Fin 3)) := by
    ext j; match j with
    | 0 => simp [c32_xi, charVec]
    | 1 => simp [c32_xi, charVec]
    | 2 => simp [c32_xi, charVec]
  have hmin : IsMinimalTransversal c32Mat ({0, 1} : Finset (Fin 3)) := by
    refine And.intro (fun t => ?_) (fun R hR hRtr => ?_)
    . match t with
      | 0 => exact Exists.intro 0 (by decide)
      | 1 => exact Exists.intro 1 (by decide)
      | 2 => exact Exists.intro 0 (by decide)
    . have h0 : Membership.mem R (0 : Fin 3) := by
        cases hRtr 2 with | intro q hq => cases Finset.mem_inter.mp hq with | intro hq2 hqR =>
        have hq01 := hR hqR
        have hq0 : q = 0 := by
          match q with | 0 => rfl | 1 => exact absurd hq2 (by decide) | 2 => exact absurd hq01 (by decide)
        rw [<- hq0]; exact hqR
      have h1 : Membership.mem R (1 : Fin 3) := by
        cases hRtr 1 with | intro q hq => cases Finset.mem_inter.mp hq with | intro hq1 hqR =>
        have hq01 := hR hqR
        have hq1' : q = 1 := by
          match q with | 1 => rfl | 0 => exact absurd hq1 (by decide) | 2 => exact absurd hq01 (by decide)
        rw [<- hq1']; exact hqR
      exact Finset.Subset.antisymm hR fun q hq => by
        rcases Finset.mem_insert.mp hq with rfl | hq'
        . exact h0
        . rw [Finset.mem_singleton.mp hq']; exact h1
  rw [heq]
  exact And.intro ((isVertex_QPoly_charVec_iff c32Mat _).mpr hmin)
    ((isVertex_QStarPoly_iff c32Mat _).mpr (Exists.intro {0, 1} (And.intro hmin rfl)))

/-- `c32_eta = (0, 1, 1)` is a vertex of `QPoly c32Mat` and of `QStarPoly c32Mat`. -/
theorem c32_eta_isVertex :
    IsVertex (QPoly c32Mat) c32_eta /\ IsVertex (QStarPoly c32Mat) c32_eta := by
  have heq : c32_eta = charVec ({1, 2} : Finset (Fin 3)) := by
    ext j; match j with
    | 0 => simp [c32_eta, charVec]
    | 1 => simp [c32_eta, charVec]
    | 2 => simp [c32_eta, charVec]
  have hmin : IsMinimalTransversal c32Mat ({1, 2} : Finset (Fin 3)) := by
    refine And.intro (fun t => ?_) (fun R hR hRtr => ?_)
    . match t with
      | 0 => exact Exists.intro 1 (by decide)
      | 1 => exact Exists.intro 1 (by decide)
      | 2 => exact Exists.intro 2 (by decide)
    . have h1 : Membership.mem R (1 : Fin 3) := by
        cases hRtr 0 with | intro q hq => cases Finset.mem_inter.mp hq with | intro hq0 hqR =>
        have hq12 := hR hqR
        have hq1 : q = 1 := by
          match q with | 1 => rfl | 0 => exact absurd hq12 (by decide) | 2 => exact absurd hq0 (by decide)
        rw [<- hq1]; exact hqR
      have h2 : Membership.mem R (2 : Fin 3) := by
        cases hRtr 2 with | intro q hq => cases Finset.mem_inter.mp hq with | intro hq2 hqR =>
        have hq12 := hR hqR
        have hq2' : q = 2 := by
          match q with | 2 => rfl | 0 => exact absurd hq12 (by decide) | 1 => exact absurd hq2 (by decide)
        rw [<- hq2']; exact hqR
      exact Finset.Subset.antisymm hR fun q hq => by
        rcases Finset.mem_insert.mp hq with rfl | hq'
        . exact h1
        . rw [Finset.mem_singleton.mp hq']; exact h2
  rw [heq]
  exact And.intro ((isVertex_QPoly_charVec_iff c32Mat _).mpr hmin)
    ((isVertex_QStarPoly_iff c32Mat _).mpr (Exists.intro {1, 2} (And.intro hmin rfl)))

/-- Addendum Eq. (1.5) Separation Certificate: for `C_3^2`, `xi = (1, 1, 0)` and `eta = (0, 1, 1)`
are adjacent in `Qbar(C_3^2)` (exposed by `(-1, 1, -1) . x <= 0`, matching `(1, -1, 1) . x >= 0`)
and in `Q*(C_3^2)`, yet NOT adjacent in unbounded `Q(C_3^2)`. -/
theorem addendum_eq15_c32_separation :
    IsAdjacent (QBarPoly c32Mat) c32_xi c32_eta /\
    Not (IsAdjacent (QPoly c32Mat) c32_xi c32_eta) /\
    IsAdjacent (QStarPoly c32Mat) c32_xi c32_eta := by
  have hne : Ne c32_xi c32_eta := by
    intro h; have := congrFun h 0; norm_num [c32_xi, c32_eta] at this
  have hxiQ : Membership.mem (QBarPoly c32Mat) c32_xi := by
    rw [QBarPoly_eq_QPoly_inter_unitCube]
    refine And.intro c32_xi_isVertex.1.1 fun j => ?_
    match j with | 0 => norm_num [c32_xi] | 1 => norm_num [c32_xi] | 2 => norm_num [c32_xi]
  have hetaQ : Membership.mem (QBarPoly c32Mat) c32_eta := by
    rw [QBarPoly_eq_QPoly_inter_unitCube]
    refine And.intro c32_eta_isVertex.1.1 fun j => ?_
    match j with | 0 => norm_num [c32_eta] | 1 => norm_num [c32_eta] | 2 => norm_num [c32_eta]
  have hxiB : IsVertex (QBarPoly c32Mat) c32_xi :=
    addendum_lemma31_a (by rw [QBarPoly_eq_QPoly_inter_unitCube]; exact Set.inter_subset_left)
      c32_xi_isVertex.1 hxiQ
  have hetaB : IsVertex (QBarPoly c32Mat) c32_eta :=
    addendum_lemma31_a (by rw [QBarPoly_eq_QPoly_inter_unitCube]; exact Set.inter_subset_left)
      c32_eta_isVertex.1 hetaQ
  have hadj_bar : IsAdjacent (QBarPoly c32Mat) c32_xi c32_eta := by
    let c : Fin 3 -> Rat := ![-1, 1, -1]
    have hdot : forall x : Fin 3 -> Rat, dotProduct c x = -x 0 + x 1 - x 2 := fun x => by
      simp [dotProduct, Fin.sum_univ_three, c]; ring
    refine And.intro hne (And.intro hxiB (And.intro hetaB
      (And.intro (convexHull_min (by rintro z (rfl | rfl); exact hxiQ; exact hetaQ)
        (setCoverBoundedLinSys c32Mat).poly_convex)
        (Or.inr (Exists.intro c (Exists.intro 0 (And.intro ?_ ?_)))))))
    . intro x hx
      rw [QBarPoly_eq_QPoly_inter_unitCube] at hx
      have hQ := (mem_QPoly_c32Mat_iff x).mp hx.1
      rw [hdot]; linarith [(hx.2 1).2, hQ.2.2.2.2.2]
    . ext x; simp only [Set.mem_ofPred_eq, mem_segment_iff]
      constructor
      . intro hseg; cases hseg with | intro t ht => cases ht with | intro ht0 ht' =>
        cases ht' with | intro ht1 heq =>
        subst heq
        refine And.intro ((setCoverBoundedLinSys c32Mat).poly_convex hxiQ hetaQ ht0 (by linarith) (by ring)) ?_
        rw [hdot]; simp [c32_xi, c32_eta]; ring
      . intro hxpair; cases hxpair with | intro hx hcx =>
        rw [QBarPoly_eq_QPoly_inter_unitCube] at hx
        have hQ := (mem_QPoly_c32Mat_iff x).mp hx.1
        rw [hdot] at hcx
        have hx1 : x 1 = 1 := by linarith [(hx.2 1).2, hQ.2.2.2.2.2]
        have hx02 : x 0 + x 2 = 1 := by linarith [(hx.2 1).2, hQ.2.2.2.2.2]
        refine Exists.intro (x 0) (And.intro (hx.2 0).1 (And.intro (hx.2 0).2 ?_))
        ext j; match j with
        | 0 => simp [c32_xi, c32_eta]
        | 1 => simp [c32_xi, c32_eta, hx1]
        | 2 => simp [c32_xi, c32_eta]; linarith
  have hnot_Q : Not (IsAdjacent (QPoly c32Mat) c32_xi c32_eta) := by
    intro hadjQ
    let p1 : Fin 3 -> Rat := ![1 / 2, 1 / 2, 1 / 2]
    let p2 : Fin 3 -> Rat := ![1 / 2, 3 / 2, 1 / 2]
    have hp1 : Membership.mem (QPoly c32Mat) p1 := by rw [mem_QPoly_c32Mat_iff]; norm_num [p1]
    have hp2 : Membership.mem (QPoly c32Mat) p2 := by rw [mem_QPoly_c32Mat_iff]; norm_num [p2]
    cases isAdjacent_exists_supporting hadjQ with | intro c hc => cases hc with | intro delta hd =>
    cases hd with | intro hval hEq =>
    have hmid : Membership.mem (convexHull Rat ({c32_xi, c32_eta} : Set (Fin 3 -> Rat)))
        (HSMul.hSMul (1 / 2 : Rat) p1 + HSMul.hSMul (1 / 2 : Rat) p2) := by
      rw [mem_segment_iff]
      refine Exists.intro (1 / 2) (And.intro (by norm_num) (And.intro (by norm_num) ?_))
      ext j; match j with
      | 0 => norm_num [p1, p2, c32_xi, c32_eta]
      | 1 => norm_num [p1, p2, c32_xi, c32_eta]
      | 2 => norm_num [p1, p2, c32_xi, c32_eta]
    have hcmid : dotProduct c (HSMul.hSMul (1 / 2 : Rat) p1 + HSMul.hSMul (1 / 2 : Rat) p2) = delta := by
      have hm_in : Membership.mem {z | Membership.mem (QPoly c32Mat) z /\ dotProduct c z = delta}
          (HSMul.hSMul (1 / 2 : Rat) p1 + HSMul.hSMul (1 / 2 : Rat) p2) := by rw [hEq]; exact hmid
      exact hm_in.2
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hcmid
    have hp1_seg : Membership.mem (convexHull Rat ({c32_xi, c32_eta} : Set (Fin 3 -> Rat))) p1 := by
      rw [<- hEq]; exact And.intro hp1 (by linarith [hval p1 hp1, hval p2 hp2])
    cases mem_segment_iff.mp hp1_seg with | intro t ht => cases ht with | intro _ ht' =>
    cases ht' with | intro _ ht_eq =>
    have h1 := congrFun ht_eq 1
    simp [p1, c32_xi, c32_eta] at h1
  have hadj_star : IsAdjacent (QStarPoly c32Mat) c32_xi c32_eta := by
    let c : Fin 3 -> Rat := ![-2, -1, -2]
    have hdot : forall x : Fin 3 -> Rat, dotProduct c x = -(2 * x 0 + x 1 + 2 * x 2) := fun x => by
      simp [dotProduct, Fin.sum_univ_three, c]; ring
    have hsum_ge2 : forall x, Membership.mem (QStarPoly c32Mat) x -> 2 <= x 0 + x 1 + x 2 := by
      intro x hx
      cases hx with | intro y hy' => cases hy' with | intro hy hmu' =>
      cases hmu' with | intro mu hmu'' => cases hmu'' with | intro hmu heq =>
      subst heq
      have hconv : Convex Rat {z : Fin 3 -> Rat | 2 <= z 0 + z 1 + z 2} := by
        intro u hu v hv a b ha hb hab
        show 2 <= (HSMul.hSMul a u + HSMul.hSMul b v) 0 + (HSMul.hSMul a u + HSMul.hSMul b v) 1 +
          (HSMul.hSMul a u + HSMul.hSMul b v) 2
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb]
      have hy2 : 2 <= y 0 + y 1 + y 2 := by
        refine convexHull_min ?_ hconv hy
        intro u hu; cases hu with | intro T hT' => cases hT' with | intro hT hequ =>
        subst hequ
        have hmem := (mem_QPoly_c32Mat_iff (charVec T)).mp ((charVec_mem_QPoly_iff c32Mat T).mpr hT.1)
        have hsumT : charVec T 0 + charVec T 1 + charVec T 2 = (T.card : Rat) := by
          have := dotProduct_onesVec_charVec T; rw [dotProduct_onesVec, Fin.sum_univ_three] at this; exact this
        have hcard : 2 <= T.card := by
          by_contra hlt
          have hle1 : (T.card : Rat) <= 1 := by exact_mod_cast (show T.card <= 1 by omega)
          linarith [hsumT, hmem.2.2.2.1, hmem.2.2.2.2.1, hmem.2.2.2.2.2]
        have hge2 : (2 : Rat) <= (T.card : Rat) := by exact_mod_cast hcard
        show 2 <= charVec T 0 + charVec T 1 + charVec T 2
        linarith [hsumT]
      change 2 <= (y + mu) 0 + (y + mu) 1 + (y + mu) 2
      simp only [Pi.add_apply]; linarith [hmu 0, hmu 1, hmu 2]
    have hval : forall x, Membership.mem (QStarPoly c32Mat) x -> dotProduct c x <= -3 := fun x hx => by
      have hxQ := (mem_QPoly_c32Mat_iff x).mp (QStarPoly_subset_QPoly c32Mat hx)
      rw [hdot]; linarith [hsum_ge2 x hx, hxQ.2.2.2.2.2]
    refine And.intro hne (And.intro c32_xi_isVertex.2 (And.intro c32_eta_isVertex.2
      (And.intro (convexHull_min (by rintro z (rfl | rfl); exact c32_xi_isVertex.2.1; exact c32_eta_isVertex.2.1)
        (QStarPoly_convex c32Mat)) (Or.inr (Exists.intro c (Exists.intro (-3) (And.intro hval ?_)))))))
    ext x; simp only [Set.mem_ofPred_eq, mem_segment_iff]
    constructor
    . intro hseg; cases hseg with | intro t ht => cases ht with | intro ht0 ht' =>
      cases ht' with | intro ht1 heq =>
      subst heq
      refine And.intro (QStarPoly_convex c32Mat c32_xi_isVertex.2.1 c32_eta_isVertex.2.1 ht0 (by linarith) (by ring)) ?_
      rw [hdot]; simp [c32_xi, c32_eta]; ring
    . intro hxpair; cases hxpair with | intro hx hcx =>
      have hxQ := (mem_QPoly_c32Mat_iff x).mp (QStarPoly_subset_QPoly c32Mat hx)
      rw [hdot] at hcx
      have hx02 : x 0 + x 2 = 1 := by linarith [hsum_ge2 x hx, hxQ.2.2.2.2.2]
      have hx1 : x 1 = 1 := by linarith [hsum_ge2 x hx, hxQ.2.2.2.2.2]
      refine Exists.intro (x 0) (And.intro hxQ.1 (And.intro (by linarith [hxQ.2.2.1]) ?_))
      ext j; match j with
      | 0 => simp [c32_xi, c32_eta]
      | 1 => simp [c32_xi, c32_eta, hx1]
      | 2 => simp [c32_xi, c32_eta]; linarith
  exact And.intro hadj_bar (And.intro hnot_Q hadj_star)

end CirculantAndC32Separation

end PNP.AguileraKT17SetCoverPolyhedronCore
