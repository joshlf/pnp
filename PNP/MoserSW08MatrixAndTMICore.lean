/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Huet80AbstractRewritingCore
import PNP.SaitoHirokawa24TermsAndSemLabCore

/-!
# Triangular Matrix Interpretations and Polynomial Derivational Complexity

This module formalizes Sections 2 and 3 of Georg Moser, Andreas Schnabl, and Johannes Waldmann,
*"Complexity Analysis of Term Rewriting Based on Matrix and Context Dependent Interpretations"*,
FSTTCS 2008, LIPIcs Vol. 2, pp. 304-315 (`doi:10.4230/LIPIcs.FSTTCS.2008.1762`), building
directly on `PNP.Huet80AbstractRewritingCore` and `PNP.SaitoHirokawa24TermsAndSemLabCore` with
zero external library dependencies.

## Contents

1. **Finite Sums, Vectors, and Matrices over `Nat` (Section 3):**
   - Pure-core finite summation `finSum` over `Fin n`, Kronecker delta `kron`, column vectors
     `Vec d` (`0 < d`, explicitly containing the zero vector `vecZero d`), matrices `Mat d`,
     matrix-vector and matrix-matrix multiplication, matrix powers `matPow`, and heterogeneous
     products `matProd`.
   - The well-founded strict vector order `vecGt` (`x_0 > y_0` and `x_i >= y_i` for all `i`),
     packaged into `OrderPair (Vec d)` (`matOrderPair`) with well-foundedness
     `matOrderPair_wellFounded`.
2. **Matrix Interpretations and Lemma 2 (Section 3):**
   - Linear matrix interpretations `MatrixInterp F ar d hd` with positive top-left entry
     `(F_i)_{0,0} >= 1`, ordered-algebra bridge `MatrixInterp.toOrderedAlgebra`, strict
     context monotonicity, and compatibility with a term rewrite system (`MatrixCompat`).
   - Exact linear normal form `(linMat, linConst)` for arbitrary terms and **Lemma 2**
     (`lemma2_compat_iff`): `l >_A r` holds iff `l_vec > r_vec` and `L_x >= R_x` for every
     variable `x`.
   - Formal negative control `lemma2_pos_carrier_failure` demonstrating that excluding the
     zero vector from the carrier breaks the forward direction of Lemma 2.
3. **Derivational Complexity, Triangular Matrices, Lemma 5, and Theorem 6 (Sections 2-3):**
   - Exact `k`-step reduction `RedN`, derivational complexity upper and lower bounds
     (`DerivCompLe`, `DerivCompLower`), and upper-triangular matrices `IsUpperTriangular`
     (`M_{i,j} = 0` for `i > j` and `M_{i,i} <= 1`, Definition 3).
   - **Lemma 5** for both heterogeneous upper-triangular products (`lemma5_prod_entry_bound`)
     and powers (`lemma5_pow_entry_bound`): `(M^n)_{i,j} <= (j - i)! * (a * n)^(j - i)`.
   - **Theorem 6** (`theorem6_tmi_poly_derivational_complexity`): every bounded `d`-dimensional
     triangular matrix interpretation induces a degree-`d` polynomial derivational complexity
     bound `C * n^d`, together with a self-contained exponential bound
     (`general_matrix_exp_derivational_complexity`) `2^(K * n)` for general matrix
     interpretations and finite-signature bound extraction (`boundedMatrixInterp_of_finiteSig`).
4. **Concrete Verified TMI Certificates (Examples 4, 7, and 8):**
   - Machine-checked triangular matrix interpretations and derivational complexity corollaries
     for Example 4 (associativity, dim 2, quadratic), Example 7 (3-rule unary TRS, dim 3,
     cubic), and Example 8 (6-rule Steinbach-Kuehler TRS, dim 4, quartic).
-/

namespace PNP.MoserSW08MatrixAndTMICore

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore

/-! ## Section 1: Finite Sums, Natural-Number Vectors, and Matrices -/

/-- Sum of `f : Fin n -> Nat` over all indices `0, ..., n - 1`. -/
def finSum : {n : Nat} -> (Fin n -> Nat) -> Nat
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f (Fin.mk n (Nat.lt_succ_self n))

/-- Summation of the constantly zero function equals zero. -/
theorem finSum_zero : {n : Nat} -> finSum (fun _ : Fin n => 0) = 0
  | 0 => rfl
  | n + 1 => by simp [finSum, finSum_zero (n := n)]

/-- Extensionality for `finSum`. -/
theorem finSum_congr : {n : Nat} -> {f g : Fin n -> Nat} ->
    (forall i, f i = g i) -> finSum f = finSum g
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by
    simp only [finSum]
    rw [finSum_congr (fun i => h i.castSucc), h (Fin.mk n (Nat.lt_succ_self n))]

/-- Pointwise monotonicity of `finSum`. -/
theorem finSum_le_finSum : {n : Nat} -> {f g : Fin n -> Nat} ->
    (forall i, f i <= g i) -> finSum f <= finSum g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, _, _, h =>
    Nat.add_le_add (finSum_le_finSum (fun i => h i.castSucc)) (h (Fin.mk n (Nat.lt_succ_self n)))

/-- Additivity of `finSum`. -/
theorem finSum_add : {n : Nat} -> (f g : Fin n -> Nat) ->
    finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [finSum]
    rw [finSum_add (fun i : Fin n => f i.castSucc) (fun i : Fin n => g i.castSucc)]; omega

/-- Left scalar distributivity for `finSum`. -/
theorem finSum_mul_left : {n : Nat} -> (c : Nat) -> (f : Fin n -> Nat) ->
    finSum (fun i => c * f i) = c * finSum f
  | 0, _, _ => by simp [finSum]
  | n + 1, c, f => by
    simp only [finSum]; rw [finSum_mul_left c (fun i : Fin n => f i.castSucc), Nat.mul_add]

/-- Right scalar distributivity for `finSum`. -/
theorem finSum_mul_right : {n : Nat} -> (f : Fin n -> Nat) -> (c : Nat) ->
    finSum (fun i => f i * c) = finSum f * c
  | 0, _, _ => by simp [finSum]
  | n + 1, f, c => by
    simp only [finSum]; rw [finSum_mul_right (fun i : Fin n => f i.castSucc) c, Nat.add_mul]

/-- Fubini swap of two nested `finSum` sums. -/
theorem finSum_comm : {m n : Nat} -> (f : Fin m -> Fin n -> Nat) ->
    finSum (fun i : Fin m => finSum (fun j : Fin n => f i j)) =
      finSum (fun j : Fin n => finSum (fun i : Fin m => f i j))
  | 0, _, _ => by simp [finSum, finSum_zero]
  | m + 1, n, f => by
    simp only [finSum]
    rw [finSum_comm (fun (i : Fin m) (j : Fin n) => f i.castSucc j), <- finSum_add]

/-- Pointwise bound plus strict increase at one index yields strict increase of `finSum`. -/
theorem finSum_lt_finSum : {n : Nat} -> {f g : Fin n -> Nat} ->
    (forall i, f i <= g i) -> (k : Fin n) -> f k < g k -> finSum f < finSum g
  | 0, _, _, _, k, _ => absurd k.isLt (Nat.not_lt_zero k.val)
  | n + 1, f, g, hle, k, hlt => by
    simp only [finSum]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with
    | inl hklt =>
      have hk : k = (Fin.mk k.val hklt).castSucc := Fin.ext rfl
      rw [hk] at hlt
      have h1 := finSum_lt_finSum (fun i : Fin n => hle i.castSucc) (Fin.mk k.val hklt) hlt
      have h2 := hle (Fin.mk n (Nat.lt_succ_self n)); omega
    | inr hkeq =>
      have hk : k = Fin.mk n (Nat.lt_succ_self n) := Fin.ext hkeq
      rw [hk] at hlt
      have h1 := finSum_le_finSum (fun i : Fin n => hle i.castSucc); omega

/-- Summing a function vanishing everywhere except possibly at `k` yields `f k`. -/
theorem finSum_single : {n : Nat} -> (k : Fin n) -> (f : Fin n -> Nat) ->
    (forall i : Fin n, Not (i = k) -> f i = 0) -> finSum f = f k
  | 0, k, _, _ => absurd k.isLt (Nat.not_lt_zero k.val)
  | n + 1, k, f, hz => by
    simp only [finSum]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with
    | inl hklt =>
      have hk : k = (Fin.mk k.val hklt).castSucc := Fin.ext rfl
      have hlast : f (Fin.mk n (Nat.lt_succ_self n)) = 0 :=
        hz _ (fun heq => by have hv := congrArg Fin.val heq; simp only at hv; omega)
      rw [hlast, Nat.add_zero, hk]
      refine finSum_single (Fin.mk k.val hklt) (fun i : Fin n => f i.castSucc) (fun i hne => ?_)
      apply hz; intro heq; apply hne; apply Fin.ext
      have hv := congrArg Fin.val heq
      simp only [Fin.val_castSucc] at hv
      exact hv
    | inr hkeq =>
      have hk : k = Fin.mk n (Nat.lt_succ_self n) := Fin.ext hkeq
      have hrest : finSum (fun i : Fin n => f i.castSucc) = 0 := by
        rw [<- finSum_zero (n := n)]
        refine finSum_congr (fun i => hz _ (fun heq => ?_))
        have hv := congrArg Fin.val heq
        have hilt := i.isLt
        simp only [Fin.val_castSucc] at hv; omega
      rw [hrest, Nat.zero_add, hk]

/-- Separating index `k` out of a `finSum` sum: `finSum f = f k + sum_{i != k} f i`. -/
theorem finSum_split_at : {n : Nat} -> (k : Fin n) -> (f : Fin n -> Nat) ->
    finSum f =
      f k + finSum (fun i : Fin n => match decEq i k with | isTrue _ => 0 | isFalse _ => f i)
  | 0, k, _ => absurd k.isLt (Nat.not_lt_zero k.val)
  | n + 1, k, f => by
    have hsplit : forall i : Fin (n + 1),
        f i = (match decEq i k with | isTrue _ => f i | isFalse _ => 0) +
              (match decEq i k with | isTrue _ => 0 | isFalse _ => f i) := by
      intro i; cases decEq i k <;> simp
    rw [finSum_congr hsplit, finSum_add]
    have hsingle : finSum (fun i : Fin (n + 1) =>
        match decEq i k with | isTrue _ => f i | isFalse _ => 0) = f k := by
      rw [finSum_single k]
      . cases decEq k k with | isTrue _ => rfl | isFalse hne => exact absurd rfl hne
      . intro i hne; cases decEq i k with | isTrue heq => exact absurd heq hne | isFalse _ => rfl
    rw [hsingle]
    exact congrArg (Nat.add (f k)) (finSum_congr (fun i => by cases decEq i k <;> rfl))

/-- Uniform pointwise upper bound `f i <= B` implies `finSum f <= n * B`. -/
theorem finSum_le_mul : {n : Nat} -> (B : Nat) -> {f : Fin n -> Nat} ->
    (forall i, f i <= B) -> finSum f <= n * B
  | 0, _, _, _ => by simp [finSum]
  | n + 1, B, f, h => by
    simp only [finSum]; rw [Nat.succ_mul]
    exact Nat.add_le_add (finSum_le_mul B (fun i : Fin n => h i.castSucc))
      (h (Fin.mk n (Nat.lt_succ_self n)))

/-- Counting bound: if `f i <= B` when `lo < i.val <= hi` and `f i = 0` otherwise,
then `finSum f <= (hi - lo) * B`. -/
theorem finSum_le_window_bound : {n : Nat} -> (lo hi B : Nat) -> {f : Fin n -> Nat} ->
    (forall i : Fin n, (lo < i.val /\ i.val <= hi -> f i <= B) /\
      (i.val <= lo \/ hi < i.val -> f i = 0)) ->
    finSum f <= (hi - lo) * B
  | 0, _, _, _, _, _ => Nat.zero_le _
  | n + 1, lo, hi, B, f, h => by
    simp only [finSum]
    cases Nat.lt_or_ge lo n with
    | inl hlon =>
      cases Nat.lt_or_ge hi n with
      | inl hhilt =>
        have hlast : f (Fin.mk n (Nat.lt_succ_self n)) = 0 :=
          (h (Fin.mk n (Nat.lt_succ_self n))).2 (Or.inr hhilt)
        rw [hlast, Nat.add_zero]
        exact finSum_le_window_bound (n := n) lo hi B
          (f := fun i : Fin n => f i.castSucc) (fun i => h i.castSucc)
      | inr hnhi =>
        have ih := finSum_le_window_bound (n := n) lo (n - 1) B
          (f := fun i : Fin n => f i.castSucc) (fun i => And.intro
            (fun hwin => (h i.castSucc).1 (And.intro hwin.1 (by omega)))
            (fun hout => match hout with
              | Or.inl h1 => (h i.castSucc).2 (Or.inl h1)
              | Or.inr h2 => by have hilt := i.isLt; omega))
        have hlast : f (Fin.mk n (Nat.lt_succ_self n)) <= B :=
          (h (Fin.mk n (Nat.lt_succ_self n))).1 (And.intro hlon hnhi)
        have hstep : (n - 1 - lo) * B + B <= (hi - lo) * B := by
          have h1 : (n - 1 - lo + 1) * B <= (hi - lo) * B :=
            Nat.mul_le_mul_right B (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
        exact Nat.le_trans (Nat.add_le_add ih hlast) hstep
    | inr hnlo =>
      have hlast : f (Fin.mk n (Nat.lt_succ_self n)) = 0 :=
        (h (Fin.mk n (Nat.lt_succ_self n))).2 (Or.inl hnlo)
      rw [hlast, Nat.add_zero]
      exact finSum_le_window_bound (n := n) lo hi B
        (f := fun i : Fin n => f i.castSucc) (fun i => h i.castSucc)

/-- Kronecker delta `1` if `i = j` else `0`. -/
def kron {n : Nat} (i j : Fin n) : Nat :=
  match decEq i j with | isTrue _ => 1 | isFalse _ => 0

/-- Simplification of `kron i i`. -/
theorem kron_self {n : Nat} (i : Fin n) : kron i i = 1 := by
  unfold kron; cases decEq i i with | isTrue _ => rfl | isFalse h => exact absurd rfl h

/-- Simplification of `kron i j` when `Not (i = j)`. -/
theorem kron_ne {n : Nat} {i j : Fin n} (h : Not (i = j)) : kron i j = 0 := by
  unfold kron; cases decEq i j with | isTrue heq => exact absurd heq h | isFalse _ => rfl

/-- Column vectors of dimension `d` over `Nat`. -/
abbrev Vec (d : Nat) : Type := Fin d -> Nat

/-- Square `d x d` matrices over `Nat`. -/
abbrev Mat (d : Nat) : Type := Fin d -> Fin d -> Nat

/-- Zero vector in `Nat^d` (explicitly witnessing `0 in Nat^d`). -/
def vecZero (d : Nat) : Vec d := fun _ => 0

/-- Standard basis vector `e_j` in `Nat^d`. -/
def vecUnit (d : Nat) (j : Fin d) : Vec d := fun i => kron i j

/-- Scalar multiplication of a vector by `c : Nat`. -/
def vecScale {d : Nat} (c : Nat) (v : Vec d) : Vec d := fun i => c * v i

/-- Coordinatewise addition of vectors in `Nat^d`. -/
def vecAdd {d : Nat} (u v : Vec d) : Vec d := fun i => u i + v i

/-- Zero matrix in `Nat^(d x d)`. -/
def matZero (d : Nat) : Mat d := fun _ _ => 0

/-- Identity matrix in `Nat^(d x d)`. -/
def matId (d : Nat) : Mat d := fun i j => kron i j

/-- Entrywise addition of matrices in `Nat^(d x d)`. -/
def matAdd {d : Nat} (A B : Mat d) : Mat d := fun i j => A i j + B i j

/-- Matrix-vector product `M * v` in `Nat^d`. -/
def matVec {d : Nat} (M : Mat d) (v : Vec d) : Vec d :=
  fun i => finSum (fun j => M i j * v j)

/-- Matrix-matrix product `A * B` in `Nat^(d x d)`. -/
def matMul {d : Nat} (A B : Mat d) : Mat d :=
  fun i j => finSum (fun k => A i k * B k j)

/-- Non-negative integer power `M^n` of a matrix. -/
def matPow {d : Nat} (M : Mat d) : Nat -> Mat d
  | 0 => matId d
  | n + 1 => matMul (matPow M n) M

/-- Product `M_1 * ... * M_n` of a list of `d x d` matrices. -/
def matProd (d : Nat) : List (Mat d) -> Mat d
  | [] => matId d
  | M :: ms => matMul M (matProd d ms)

/-- Vector addition is associative. -/
theorem vecAdd_assoc {d : Nat} (u v w : Vec d) :
    vecAdd (vecAdd u v) w = vecAdd u (vecAdd v w) := by
  funext i; exact Nat.add_assoc (u i) (v i) (w i)

/-- Right identity for `vecAdd`. -/
theorem vecAdd_zero {d : Nat} (u : Vec d) : vecAdd u (vecZero d) = u := by
  funext i; exact Nat.add_zero (u i)

/-- Left identity for `vecAdd`. -/
theorem zero_vecAdd {d : Nat} (u : Vec d) : vecAdd (vecZero d) u = u := by
  funext i; exact Nat.zero_add (u i)

/-- Matrix-vector product with the zero vector is zero. -/
theorem matVec_zero {d : Nat} (M : Mat d) : matVec M (vecZero d) = vecZero d := by
  funext i; simp only [matVec, vecZero, Nat.mul_zero, finSum_zero]

/-- Zero matrix annihilates every vector. -/
theorem matZero_vec {d : Nat} (v : Vec d) : matVec (matZero d) v = vecZero d := by
  funext i; simp only [matVec, matZero, vecZero, Nat.zero_mul, finSum_zero]

/-- Matrix-vector product distributes over vector addition. -/
theorem matVec_add {d : Nat} (M : Mat d) (u v : Vec d) :
    matVec M (vecAdd u v) = vecAdd (matVec M u) (matVec M v) := by
  funext i; simp only [matVec, vecAdd]; rw [<- finSum_add]
  exact finSum_congr (fun j => Nat.mul_add (M i j) (u j) (v j))

/-- Matrix-vector product distributes over matrix addition. -/
theorem matAdd_vec {d : Nat} (A B : Mat d) (v : Vec d) :
    matVec (matAdd A B) v = vecAdd (matVec A v) (matVec B v) := by
  funext i; simp only [matVec, matAdd, vecAdd]; rw [<- finSum_add]
  exact finSum_congr (fun j => Nat.add_mul (A i j) (B i j) (v j))

/-- Identity matrix acts as identity on vectors. -/
theorem matVec_id {d : Nat} (v : Vec d) : matVec (matId d) v = v := by
  funext i; simp only [matVec, matId]
  rw [finSum_single i]
  . rw [kron_self, Nat.one_mul]
  . intro j hne; rw [kron_ne (fun h => hne h.symm), Nat.zero_mul]

/-- Associativity of matrix multiplication with vector application. -/
theorem matVec_matMul {d : Nat} (A B : Mat d) (v : Vec d) :
    matVec (matMul A B) v = matVec A (matVec B v) := by
  funext i; simp only [matVec, matMul]
  have h1 : finSum (fun j => finSum (fun k => A i k * B k j) * v j) =
      finSum (fun j => finSum (fun k => A i k * (B k j * v j))) := by
    refine finSum_congr (fun j => ?_)
    rw [<- finSum_mul_right]; exact finSum_congr (fun k => Nat.mul_assoc (A i k) (B k j) (v j))
  rw [h1, finSum_comm]
  exact finSum_congr (fun k => finSum_mul_left (A i k) _)

/-- Evaluating a matrix on a scaled standard basis vector extracts a scaled column. -/
theorem matVec_scale_unit {d : Nat} (M : Mat d) (c : Nat) (j i : Fin d) :
    matVec M (vecScale c (vecUnit d j)) i = c * M i j := by
  simp only [matVec, vecScale, vecUnit]
  rw [finSum_single j]
  . rw [kron_self, Nat.mul_one, Nat.mul_comm]
  . intro k hne; rw [kron_ne hne, Nat.mul_zero, Nat.mul_zero]

/-- Left identity for `matMul`. -/
theorem matMul_id_left {d : Nat} (M : Mat d) : matMul (matId d) M = M := by
  funext i j; simp only [matMul, matId]
  rw [finSum_single i]
  . rw [kron_self, Nat.one_mul]
  . intro k hne; rw [kron_ne (fun h => hne h.symm), Nat.zero_mul]

/-- Right identity for `matMul`. -/
theorem matMul_id_right {d : Nat} (M : Mat d) : matMul M (matId d) = M := by
  funext i j; simp only [matMul, matId]
  rw [finSum_single j]
  . rw [kron_self, Nat.mul_one]
  . intro k hne; rw [kron_ne hne, Nat.mul_zero]

/-- Associativity of `matMul`. -/
theorem matMul_assoc {d : Nat} (A B C : Mat d) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j; simp only [matMul]
  have h1 : finSum (fun k => finSum (fun r => A i r * B r k) * C k j) =
      finSum (fun k => finSum (fun r => A i r * (B r k * C k j))) := by
    refine finSum_congr (fun k => ?_)
    rw [<- finSum_mul_right]; exact finSum_congr (fun r => Nat.mul_assoc (A i r) (B r k) (C k j))
  rw [h1, finSum_comm]
  exact finSum_congr (fun r => finSum_mul_left (A i r) _)

/-- `matProd` distributes over list append. -/
theorem matProd_append {d : Nat} (ms ns : List (Mat d)) :
    matProd d (ms ++ ns) = matMul (matProd d ms) (matProd d ns) := by
  induction ms with
  | nil => simp [matProd, matMul_id_left]
  | cons m ms ih => simp [matProd, ih, matMul_assoc]

/-- `matPow M n` equals `matProd d (List.replicate n M)`. -/
theorem matPow_eq_matProd_replicate {d : Nat} (M : Mat d) :
    forall n : Nat, matPow M n = matProd d (List.replicate n M)
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ', matProd_append]
    simp only [matPow, matProd, matMul_id_right]
    rw [matPow_eq_matProd_replicate M n]

/-! ### Vector and Matrix Orders (`d >= 1`) -/

/-- Pointwise weak order `u >= v` on `Vec d`. -/
def vecGe {d : Nat} (u v : Vec d) : Prop := forall i : Fin d, v i <= u i

/-- Strict vector order `u > v` on `Vec d` (`d >= 1`): `u_0 > v_0` and `u >= v` coordinatewise. -/
def vecGt {d : Nat} (hd : 0 < d) (u v : Vec d) : Prop :=
  v (Fin.mk 0 hd) < u (Fin.mk 0 hd) /\ vecGe u v

/-- Equivalent formulation of `vecGt` matching Section 3: top entry strictly larger, all
remaining entries weakly larger. -/
theorem vecGt_iff_top_gt_rest_ge {d : Nat} (hd : 0 < d) (u v : Vec d) :
    vecGt hd u v <->
      (v (Fin.mk 0 hd) < u (Fin.mk 0 hd) /\ forall i : Fin d, 0 < i.val -> v i <= u i) := by
  constructor
  . intro h; exact And.intro h.1 (fun i _ => h.2 i)
  . intro h; refine And.intro h.1 (fun i => ?_)
    cases Nat.eq_zero_or_pos i.val with
    | inl hz => rw [show i = Fin.mk 0 hd from Fin.ext hz]; exact Nat.le_of_lt h.1
    | inr hpos => exact h.2 i hpos

/-- Entrywise weak order `A >= B` on `Mat d`. -/
def matGe {d : Nat} (A B : Mat d) : Prop := forall i j : Fin d, B i j <= A i j

/-- Reflexivity of `vecGe`. -/
theorem vecGe_refl {d : Nat} (u : Vec d) : vecGe u u := fun _ => Nat.le_refl _

/-- Transitivity of `vecGe`. -/
theorem vecGe_trans {d : Nat} {u v w : Vec d} (h1 : vecGe u v) (h2 : vecGe v w) : vecGe u w :=
  fun i => Nat.le_trans (h2 i) (h1 i)

/-- Monotonicity of `vecAdd` with respect to `vecGe`. -/
theorem vecGe_add {d : Nat} {u1 u2 v1 v2 : Vec d}
    (h1 : vecGe u1 v1) (h2 : vecGe u2 v2) : vecGe (vecAdd u1 u2) (vecAdd v1 v2) :=
  fun i => Nat.add_le_add (h1 i) (h2 i)

/-- Strict left monotonicity of `vecAdd` with respect to `vecGt` and `vecGe`. -/
theorem vecGt_add_left {d : Nat} {hd : 0 < d} {u1 u2 v1 v2 : Vec d}
    (h1 : vecGt hd u1 v1) (h2 : vecGe u2 v2) : vecGt hd (vecAdd u1 u2) (vecAdd v1 v2) :=
  And.intro (Nat.add_lt_add_of_lt_of_le h1.1 (h2 (Fin.mk 0 hd))) (vecGe_add h1.2 h2)

/-- Strict right monotonicity of `vecAdd` with respect to `vecGe` and `vecGt`. -/
theorem vecGt_add_right {d : Nat} {hd : 0 < d} {u1 u2 v1 v2 : Vec d}
    (h1 : vecGe u1 v1) (h2 : vecGt hd u2 v2) : vecGt hd (vecAdd u1 u2) (vecAdd v1 v2) :=
  And.intro (Nat.add_lt_add_of_le_of_lt (h1 (Fin.mk 0 hd)) h2.1) (vecGe_add h1 h2.2)

/-- Weak monotonicity of matrix-vector multiplication. -/
theorem matVec_mono_ge {d : Nat} {A B : Mat d} {u v : Vec d}
    (hM : matGe A B) (hv : vecGe u v) : vecGe (matVec A u) (matVec B v) :=
  fun i => finSum_le_finSum (fun j => Nat.mul_le_mul (hM i j) (hv j))

/-- Strict monotonicity of matrix-vector multiplication when the top-left entry is positive. -/
theorem matVec_mono_gt {d : Nat} {hd : 0 < d} {M : Mat d}
    (hpos : 1 <= M (Fin.mk 0 hd) (Fin.mk 0 hd)) {u v : Vec d}
    (huv : vecGt hd u v) : vecGt hd (matVec M u) (matVec M v) :=
  And.intro
    (finSum_lt_finSum (fun j => Nat.mul_le_mul_left (M (Fin.mk 0 hd) j) (huv.2 j))
      (Fin.mk 0 hd) (Nat.mul_lt_mul_of_pos_left huv.1 hpos))
    (matVec_mono_ge (fun _ _ => Nat.le_refl _) huv.2)

/-- Order pair `(vecGe, vecGt hd)` on `Vec d` (`d >= 1`). -/
def matOrderPair {d : Nat} (hd : 0 < d) : OrderPair (Vec d) where
  ge := vecGe
  gt := vecGt hd
  ge_refl := vecGe_refl
  ge_trans := vecGe_trans
  gt_irrefl := fun _ h => Nat.lt_irrefl _ h.1
  gt_trans := fun h1 h2 => And.intro (Nat.lt_trans h2.1 h1.1) (vecGe_trans h1.2 h2.2)
  ge_gt_trans := fun h1 h2 =>
    And.intro (Nat.lt_of_lt_of_le h2.1 (h1 (Fin.mk 0 hd))) (vecGe_trans h1 h2.2)
  gt_ge_trans := fun h1 h2 =>
    And.intro (Nat.lt_of_le_of_lt (h2 (Fin.mk 0 hd)) h1.1) (vecGe_trans h1.2 h2)

/-- Well-foundedness of `matOrderPair hd` via projection onto the top coordinate. -/
theorem matOrderPair_wellFounded {d : Nat} (hd : 0 < d) : (matOrderPair hd).WellFounded :=
  Subrelation.wf (r := InvImage (fun a b => a < b) (fun v : Vec d => v (Fin.mk 0 hd)))
    (fun hxy => hxy.1) (InvImage.wf (fun v : Vec d => v (Fin.mk 0 hd)) Nat.lt_wfRel.wf)

/-! ## Section 2: Matrix Interpretations and Lemma 2 -/

/-- A `d`-dimensional monotone matrix interpretation (`d >= 1`) over signature `(F, ar)`:
each `n`-ary symbol `f` is interpreted by `F_1 v_1 + ... + F_n v_n + f_vec` with
`(F_i)_{0,0} >= 1`. -/
structure MatrixInterp (F : Type) (ar : F -> Nat) (d : Nat) (hd : 0 < d) where
  -- Matrix coefficients `F_i` (`0 <= i < ar f`) for each function symbol `f`.
  mat : (f : F) -> Fin (ar f) -> Mat d
  -- Constant column vector `f_vec` in `Nat^d` for each function symbol `f`.
  const : F -> Vec d
  -- Positive top-left entry condition ensuring strict monotonicity.
  topLeft_pos : forall (f : F) (i : Fin (ar f)), 1 <= mat f i (Fin.mk 0 hd) (Fin.mk 0 hd)

/-- Linear combination `M_1 v_1 + ... + M_n v_n` over parallel lists of matrices and vectors. -/
def evalMatList {d : Nat} : List (Mat d) -> List (Vec d) -> Vec d
  | M :: ms, v :: vs => vecAdd (matVec M v) (evalMatList ms vs)
  | _, _ => vecZero d

/-- Ordered list of coefficient matrices `[F_0, ..., F_{n-1}]` for symbol `f`. -/
def MatrixInterp.matList {F : Type} {ar : F -> Nat} {d : Nat} {hd : 0 < d}
    (A : MatrixInterp F ar d hd) (f : F) : List (Mat d) :=
  (List.finRange (ar f)).map (A.mat f)

/-- Interpretation function `f_A(v_1, ..., v_n) = F_1 v_1 + ... + F_n v_n + f_vec`. -/
def MatrixInterp.interp {F : Type} {ar : F -> Nat} {d : Nat} {hd : 0 < d}
    (A : MatrixInterp F ar d hd) (f : F) (vs : List (Vec d)) : Vec d :=
  vecAdd (evalMatList (A.matList f) vs) (A.const f)

/-- Weak monotonicity of `evalMatList` under pointwise `vecGe`. -/
theorem evalMatList_mono_ge {d : Nat} :
    forall (ms : List (Mat d)) {xs ys : List (Vec d)},
      ListRel vecGe xs ys -> vecGe (evalMatList ms xs) (evalMatList ms ys)
  | [], _, _, _ => vecGe_refl _
  | _ :: _, [], [], .nil => vecGe_refl _
  | _ :: ms, _ :: _, _ :: _, .cons hxy hrest =>
    vecGe_add (matVec_mono_ge (fun _ _ => Nat.le_refl _) hxy) (evalMatList_mono_ge ms hrest)

/-- Strict monotonicity of `evalMatList` when one argument strictly decreases and every
matrix in `ms` has positive top-left entry. -/
theorem evalMatList_mono_gt {d : Nat} {hd : 0 < d} :
    forall (ms : List (Mat d)) (l r : List (Vec d)) (a b : Vec d),
      l.length + 1 + r.length = ms.length ->
      (forall M, Membership.mem ms M -> 1 <= M (Fin.mk 0 hd) (Fin.mk 0 hd)) ->
      vecGt hd a b ->
      vecGt hd (evalMatList ms (l ++ a :: r)) (evalMatList ms (l ++ b :: r))
  | [], _, _, _, _, hlen, _, _ => by simp at hlen
  | M :: _, [], _, a, b, _, hpos, hab => by
    simp only [List.nil_append, evalMatList]
    exact vecGt_add_left (matVec_mono_gt (hpos M (by simp)) hab) (vecGe_refl _)
  | _ :: ms, _ :: l, r, a, b, hlen, hpos, hab => by
    simp only [List.cons_append, evalMatList]
    have hlen' : l.length + 1 + r.length = ms.length := by
      simp only [List.length_cons] at hlen; omega
    exact vecGt_add_right (vecGe_refl _)
      (evalMatList_mono_gt ms l r a b hlen' (fun N hN => hpos N (by simp [hN])) hab)

/-- Every `MatrixInterp` forms a weakly monotone well-founded `OrderedAlgebra F (Vec d)`. -/
def MatrixInterp.toOrderedAlgebra {F : Type} {ar : F -> Nat} {d : Nat} {hd : 0 < d}
    (A : MatrixInterp F ar d hd) : OrderedAlgebra F (Vec d) where
  default := vecZero d
  interp := A.interp
  ord := matOrderPair hd
  weakMono := fun f _ _ hrel =>
    vecGe_add (evalMatList_mono_ge (A.matList f) hrel) (vecGe_refl _)

/-- Evaluation equation for `MatrixInterp` on a function application without unfolding
`toOrderedAlgebra`. -/
theorem MatrixInterp.eval_app_eq {F V : Type} {ar : F -> Nat} {d : Nat} {hd : 0 < d}
    (A : MatrixInterp F ar d hd) (asgn : V -> Vec d) (f : F) (ts : List (Term F V)) :
    eval A.toOrderedAlgebra asgn (.app f ts) =
      vecAdd (evalMatList (A.matList f) (ts.map (eval A.toOrderedAlgebra asgn))) (A.const f) :=
  eval_app A.toOrderedAlgebra asgn f ts

/-- Strict monotonicity of `MatrixInterp` evaluation across well-arity contexts. -/
theorem MatrixInterp.eval_ctx_gt {F V : Type} {ar : F -> Nat} {d : Nat} {hd : 0 < d}
    (A : MatrixInterp F ar d hd) (asgn : V -> Vec d) {c : Ctx F V}
    (hc : c.WellArity ar) {s t : Term F V}
    (hst : vecGt hd (eval A.toOrderedAlgebra asgn s) (eval A.toOrderedAlgebra asgn t)) :
    vecGt hd (eval A.toOrderedAlgebra asgn (c.fill s)) (eval A.toOrderedAlgebra asgn (c.fill t)) := by
  induction hc with
  | hole => exact hst
  | @app f l r c' hlen _ _ _ ih =>
    simp only [Ctx.fill, MatrixInterp.eval_app_eq, List.map_append, List.map_cons]
    refine vecGt_add_left ?_ (vecGe_refl _)
    refine evalMatList_mono_gt (A.matList f) (l.map (eval A.toOrderedAlgebra asgn))
      (r.map (eval A.toOrderedAlgebra asgn)) _ _ ?_ ?_ ih
    . simp only [MatrixInterp.matList, List.length_map, List.length_finRange]; exact hlen
    . intro M hM
      simp only [MatrixInterp.matList, List.mem_map] at hM
      cases hM with | intro i hi => rw [<- hi.2]; exact A.topLeft_pos f i

/-- Compatibility of a matrix interpretation `A` with a TRS `R`: every rule `l -> r` in `R`
satisfies `l >_A r` under all assignments `asgn : V -> Vec d`. -/
def MatrixCompat {F V : Type} {ar : F -> Nat} {d : Nat} {hd : 0 < d}
    (A : MatrixInterp F ar d hd) (R : TRS F V) : Prop :=
  TRSOrients R (algGt A.toOrderedAlgebra)

/-- Every well-arity rewrite step `s ->_R t` under a compatible matrix interpretation
strictly decreases the algebra evaluation. -/
theorem MatrixCompat.step_gt {F V : Type} {ar : F -> Nat} {d : Nat} {hd : 0 < d}
    {A : MatrixInterp F ar d hd} {R : TRS F V} (hcomp : MatrixCompat A R)
    (asgn : V -> Vec d) {s t : Term F V} (hstep : StepWF ar R s t) :
    vecGt hd (eval A.toOrderedAlgebra asgn s) (eval A.toOrderedAlgebra asgn t) := by
  cases hstep with
  | intro hs_wf hraw =>
    cases hraw with
    | intro rl h1 =>
      cases h1 with
      | intro c h2 =>
        cases h2 with
        | intro subst h3 =>
          cases h3 with
          | intro hrl h4 =>
            cases h4 with
            | intro hs ht =>
              subst hs; subst ht
              apply A.eval_ctx_gt asgn (Ctx.wellArity_of_fill hs_wf).1
              rw [eval_subst, eval_subst]; exact hcomp rl hrl _

/-- Every matrix interpretation compatible with `R` certifies well-arity termination of `R`. -/
theorem MatrixCompat.terminatingWF {F V : Type} {ar : F -> Nat} {d : Nat} {hd : 0 < d}
    {A : MatrixInterp F ar d hd} {R : TRS F V} (hcomp : MatrixCompat A R) :
    TerminatingWF ar R :=
  noetherian_of_measure (fun t => eval A.toOrderedAlgebra (fun _ => vecZero d) t (Fin.mk 0 hd))
    (fun _ _ hstep => (hcomp.step_gt (fun _ => vecZero d) hstep).1)

/-! ### Linear Normal Form and Lemma 2 -/

/-- Decidable list membership predicate. -/
def decListMem {A : Type} [DecidableEq A] (x : A) : (xs : List A) -> Decidable (Membership.mem xs x)
  | [] => isFalse (by simp)
  | y :: ys =>
    match decEq x y with
    | isTrue h => isTrue (by simp [h])
    | isFalse hne =>
      match decListMem x ys with
      | isTrue hm => isTrue (by simp [hm])
      | isFalse hnm => isFalse (by simp [hne, hnm])

/-- Inductive duplicate-free predicate on lists. -/
inductive NoDups {A : Type} : List A -> Prop where
  | nil : NoDups []
  | cons {x : A} {xs : List A} : Not (Membership.mem xs x) -> NoDups xs -> NoDups (x :: xs)

/-- Pure-core deduplication of a list with decidable equality. -/
def dedupList {A : Type} [DecidableEq A] : List A -> List A
  | [] => []
  | x :: xs =>
    let rest := dedupList xs
    match decListMem x rest with
    | isTrue _ => rest
    | isFalse _ => x :: rest

/-- Every element of `xs` occurs in `dedupList xs`. -/
theorem mem_dedupList {A : Type} [DecidableEq A] {x : A} :
    forall (xs : List A), Membership.mem xs x -> Membership.mem (dedupList xs) x
  | [], h => by simp at h
  | y :: ys, h => by
    simp only [dedupList]
    cases decListMem y (dedupList ys) with
    | isTrue hm =>
      simp only [List.mem_cons] at h
      cases h with
      | inl heq => rw [heq]; exact hm
      | inr hmem => exact mem_dedupList ys hmem
    | isFalse _ =>
      simp only [List.mem_cons] at h
      simp only [List.mem_cons]
      cases h with
      | inl heq => exact Or.inl heq
      | inr hmem => exact Or.inr (mem_dedupList ys hmem)

/-- `dedupList xs` is duplicate-free (`NoDups`). -/
theorem dedupList_noDups {A : Type} [DecidableEq A] : forall (xs : List A), NoDups (dedupList xs)
  | [] => NoDups.nil
  | x :: xs => by
    simp only [dedupList]
    cases decListMem x (dedupList xs) with
    | isTrue _ => exact dedupList_noDups xs
    | isFalse hnm => exact NoDups.cons hnm (dedupList_noDups xs)

/-- Sum of a list of vectors in `Nat^d`. -/
def listVecSum {d : Nat} : List (Vec d) -> Vec d
  | [] => vecZero d
  | v :: vs => vecAdd v (listVecSum vs)

/-- Additivity of `listVecSum` across pointwise vector addition. -/
theorem listVecSum_map_add {A : Type} {d : Nat} (xs : List A) (f g : A -> Vec d) :
    listVecSum (xs.map (fun x => vecAdd (f x) (g x))) =
      vecAdd (listVecSum (xs.map f)) (listVecSum (xs.map g)) := by
  induction xs with
  | nil => simp [listVecSum, vecAdd_zero]
  | cons x xs ih =>
    simp only [List.map_cons, listVecSum, ih]; funext i; simp only [vecAdd]; omega

/-- Matrix-vector multiplication distributes over `listVecSum`. -/
theorem matVec_listVecSum {d : Nat} (M : Mat d) (vs : List (Vec d)) :
    matVec M (listVecSum vs) = listVecSum (vs.map (matVec M)) := by
  induction vs with
  | nil => simp [listVecSum, matVec_zero]
  | cons v vs ih => simp [listVecSum, matVec_add, ih]

/-- `listVecSum` of zero vectors is zero. -/
theorem listVecSum_map_zero {A : Type} {d : Nat} (xs : List A) (f : A -> Vec d)
    (h : forall x, Membership.mem xs x -> f x = vecZero d) :
    listVecSum (xs.map f) = vecZero d := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listVecSum]
    rw [h x (by simp), zero_vecAdd, ih (fun y hy => h y (by simp [hy]))]

/-- `listVecSum` over a duplicate-free list where only `x` is nonzero yields `f x`. -/
theorem listVecSum_single_noDups {A : Type} {d : Nat} {xs : List A} (hnd : NoDups xs)
    {x : A} (hx : Membership.mem xs x) (f : A -> Vec d)
    (hz : forall y, Membership.mem xs y -> Not (y = x) -> f y = vecZero d) :
    listVecSum (xs.map f) = f x := by
  induction hnd with
  | nil => simp at hx
  | @cons y ys hny _ ih =>
    simp only [List.map_cons, listVecSum]
    simp only [List.mem_cons] at hx
    cases hx with
    | inl heq =>
      rw [<- heq]
      rw [listVecSum_map_zero ys f (fun z hzy =>
        hz z (by simp [hzy]) (fun hze => hny (by rw [<- heq, <- hze]; exact hzy))), vecAdd_zero]
    | inr hmem =>
      have hyx : Not (y = x) := fun h => hny (by rw [h]; exact hmem)
      rw [hz y (by simp) hyx, zero_vecAdd]
      exact ih hmem (fun z hzy hzx => hz z (by simp [hzy]) hzx)

/-- Linear variable-coefficient matrix `L_x(t)` of term `t` under matrix interpretation `A`. -/
def linMat {F V : Type} [DecidableEq V] {ar : F -> Nat} {d : Nat} {hd : 0 < d}
    (A : MatrixInterp F ar d hd) : Term F V -> V -> Mat d
  | .var y, x => match decEq x y with | isTrue _ => matId d | isFalse _ => matZero d
  | .app f ts, x => linMatList A (A.matList f) ts x
where
  linMatList (A : MatrixInterp F ar d hd) : List (Mat d) -> List (Term F V) -> V -> Mat d
    | M :: ms, t :: ts, x => matAdd (matMul M (linMat A t x)) (linMatList A ms ts x)
    | _, _, _ => matZero d

/-- Constant vector `c(t)` of term `t` under matrix interpretation `A`. -/
def linConst {F V : Type} {ar : F -> Nat} {d : Nat} {hd : 0 < d}
    (A : MatrixInterp F ar d hd) : Term F V -> Vec d
  | .var _ => vecZero d
  | .app f ts => vecAdd (linConstList A (A.matList f) ts) (A.const f)
where
  linConstList (A : MatrixInterp F ar d hd) : List (Mat d) -> List (Term F V) -> Vec d
    | M :: ms, t :: ts => vecAdd (matVec M (linConst A t)) (linConstList A ms ts)
    | _, _ => vecZero d

/-- Variables not occurring in `t` have zero coefficient matrix in `linMat A t`. -/
theorem linMat_eq_zero_of_not_hasVar {F V : Type} [DecidableEq V] {ar : F -> Nat}
    {d : Nat} {hd : 0 < d} (A : MatrixInterp F ar d hd) :
    forall (t : Term F V) (x : V), Not (t.hasVar x) -> linMat A t x = matZero d := by
  intro t
  induction t using Term.ind with
  | hvar y =>
    intro x hx
    simp only [Term.hasVar, Term.varList_var, List.mem_singleton] at hx
    simp only [linMat]
    cases decEq x y with | isTrue hxy => exact absurd hxy hx | isFalse _ => rfl
  | happ f ts ih =>
    intro x hx; simp only [linMat]
    have hts : forall u, Membership.mem ts u -> Not (u.hasVar x) := fun u hu hux =>
      hx (by simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]; exact Exists.intro u (And.intro hu hux))
    have haux : forall (ms : List (Mat d)) (us : List (Term F V)),
        (forall u, Membership.mem us u -> linMat A u x = matZero d) ->
        linMat.linMatList A ms us x = matZero d := by
      intro ms us; induction ms generalizing us with
      | nil => intro _; cases us <;> rfl
      | cons M ms ihm =>
        cases us with
        | nil => intro _; rfl
        | cons u us =>
          intro hu
          simp only [linMat.linMatList, hu u (by simp), ihm us (fun v hv => hu v (by simp [hv]))]
          funext i j; simp only [matAdd, matMul, matZero, Nat.mul_zero, finSum_zero, Nat.add_zero]
    exact haux (A.matList f) ts (fun u hu => ih u hu x (hts u hu))

/-- **Lemma 2 (Part 1, Linear Form; Moser-Schnabl-Waldmann 2008, Section 3):**
For any duplicate-free list `xs` containing all variables of `t` and any assignment `asgn`,
`[asgn]_A(t) = sum_{x in xs} L_x(t) * asgn(x) + c(t)`. -/
theorem lemma2_linear_form {F V : Type} [DecidableEq V] {ar : F -> Nat}
    {d : Nat} {hd : 0 < d} (A : MatrixInterp F ar d hd) (asgn : V -> Vec d)
    {xs : List V} (hnd : NoDups xs) :
    forall (t : Term F V), (forall x, t.hasVar x -> Membership.mem xs x) ->
      eval A.toOrderedAlgebra asgn t =
        vecAdd (listVecSum (xs.map (fun x => matVec (linMat A t x) (asgn x)))) (linConst A t) := by
  intro t
  induction t using Term.ind with
  | hvar y =>
    intro hvars; simp only [eval_var, linConst, vecAdd_zero]
    have hy : Membership.mem xs y := hvars y (by simp [Term.hasVar])
    symm; rw [listVecSum_single_noDups hnd hy]
    . simp only [linMat]
      cases decEq y y with | isTrue _ => exact matVec_id (asgn y) | isFalse h => exact absurd rfl h
    . intro z _ hzy; simp only [linMat]
      cases decEq z y with | isTrue heq => exact absurd heq hzy | isFalse _ => exact matZero_vec (asgn z)
  | happ f ts ih =>
    intro hvars; rw [MatrixInterp.eval_app_eq]; simp only [linMat, linConst]
    have haux : forall (ms : List (Mat d)) (us : List (Term F V)),
        (forall u, Membership.mem us u ->
          eval A.toOrderedAlgebra asgn u =
            vecAdd (listVecSum (xs.map (fun x => matVec (linMat A u x) (asgn x))))
              (linConst A u)) ->
        evalMatList ms (us.map (eval A.toOrderedAlgebra asgn)) =
          vecAdd (listVecSum (xs.map (fun x => matVec (linMat.linMatList A ms us x) (asgn x))))
            (linConst.linConstList A ms us) := by
      intro ms us; induction ms generalizing us with
      | nil =>
        intro _; cases us with
        | nil =>
          simp only [evalMatList, linMat.linMatList, linConst.linConstList,
            matZero_vec, vecAdd_zero]
          exact (listVecSum_map_zero xs _ (fun _ _ => rfl)).symm
        | cons u us =>
          simp only [evalMatList, linMat.linMatList, linConst.linConstList,
            matZero_vec, vecAdd_zero]
          exact (listVecSum_map_zero xs _ (fun _ _ => rfl)).symm
      | cons M ms ihm =>
        cases us with
        | nil =>
          intro _
          simp only [List.map_nil, evalMatList, linMat.linMatList, linConst.linConstList,
            matZero_vec, vecAdd_zero]
          exact (listVecSum_map_zero xs _ (fun _ _ => rfl)).symm
        | cons u us =>
          intro hu
          simp only [List.map_cons, evalMatList, linMat.linMatList, linConst.linConstList]
          rw [hu u (by simp), ihm us (fun v hv => hu v (by simp [hv]))]
          rw [matVec_add, matVec_listVecSum, List.map_map]
          have hmap1 : xs.map (fun x => matVec (matAdd (matMul M (linMat A u x))
              (linMat.linMatList A ms us x)) (asgn x)) =
              xs.map (fun x => vecAdd (matVec (matMul M (linMat A u x)) (asgn x))
                (matVec (linMat.linMatList A ms us x) (asgn x))) :=
            List.map_congr_left (fun x _ => matAdd_vec _ _ (asgn x))
          rw [hmap1, listVecSum_map_add]
          have hmap2 : xs.map (Function.comp (matVec M)
              (fun x => matVec (linMat A u x) (asgn x))) =
              xs.map (fun x => matVec (matMul M (linMat A u x)) (asgn x)) :=
            List.map_congr_left (fun x _ => (matVec_matMul M (linMat A u x) (asgn x)).symm)
          rw [hmap2]; funext i; simp only [vecAdd]; omega
    rw [haux (A.matList f) ts (fun u hu => ih u hu (fun x hx => hvars x (by
      simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]
      exact Exists.intro u (And.intro hu hx))))]
    exact vecAdd_assoc _ _ _

/-- Evaluating any term at the all-zero assignment recovers `linConst A t`. -/
theorem eval_zero_eq_linConst {F V : Type} [DecidableEq V] {ar : F -> Nat}
    {d : Nat} {hd : 0 < d} (A : MatrixInterp F ar d hd) (t : Term F V) :
    eval A.toOrderedAlgebra (fun _ => vecZero d) t = linConst A t := by
  have h := lemma2_linear_form A (fun _ => vecZero d) (xs := dedupList t.varList)
    (dedupList_noDups t.varList) t (fun _ hx => mem_dedupList t.varList hx)
  rw [h, listVecSum_map_zero _ _ (fun _ _ => matVec_zero _), zero_vecAdd]

/-- **Lemma 2 (Part 2, Compatibility Characterization; Moser-Schnabl-Waldmann 2008, Section 3):**
For any `d`-dimensional matrix interpretation `A` (`d >= 1`, carrier `Nat^d` containing `0`),
`l >_A r` holds if and only if `linConst A l > linConst A r` and
`linMat A l x >= linMat A r x` for every variable `x`. -/
theorem lemma2_compat_iff {F V : Type} [DecidableEq V] {ar : F -> Nat}
    {d : Nat} {hd : 0 < d} (A : MatrixInterp F ar d hd) (l r : Term F V) :
    algGt A.toOrderedAlgebra l r <->
      (vecGt hd (linConst A l) (linConst A r) /\
        forall x : V, matGe (linMat A l x) (linMat A r x)) := by
  let xs : List V := dedupList (l.varList ++ r.varList)
  have hnd : NoDups xs := dedupList_noDups _
  have hl_vars : forall x, l.hasVar x -> Membership.mem xs x := fun _ hx =>
    mem_dedupList _ (List.mem_append_left r.varList hx)
  have hr_vars : forall x, r.hasVar x -> Membership.mem xs x := fun _ hx =>
    mem_dedupList _ (List.mem_append_right l.varList hx)
  constructor
  . intro hgt
    refine And.intro ?_ ?_
    . have h0 := hgt (fun _ => vecZero d)
      rw [eval_zero_eq_linConst, eval_zero_eq_linConst] at h0; exact h0
    . intro x i j
      cases decListMem x xs with
      | isTrue hx =>
        let K : Nat := linConst A l i + 1
        let asgn : V -> Vec d := fun y =>
          match decEq y x with | isTrue _ => vecScale K (vecUnit d j) | isFalse _ => vecZero d
        have hstep := (hgt asgn).2 i
        rw [lemma2_linear_form A asgn hnd l hl_vars,
          lemma2_linear_form A asgn hnd r hr_vars] at hstep
        have hsum_single : forall t : Term F V,
            listVecSum (xs.map (fun y => matVec (linMat A t y) (asgn y))) =
              matVec (linMat A t x) (vecScale K (vecUnit d j)) := by
          intro t; rw [listVecSum_single_noDups hnd hx]
          . simp only [asgn]; cases decEq x x with | isTrue _ => rfl | isFalse hne => exact absurd rfl hne
          . intro y _ hyx; simp only [asgn]
            cases decEq y x with | isTrue heq => exact absurd heq hyx | isFalse _ => exact matVec_zero _
        rw [hsum_single l, hsum_single r] at hstep
        simp only [vecAdd, matVec_scale_unit] at hstep
        cases Nat.lt_or_ge (linMat A l x i j) (linMat A r x i j) with
        | inl hlt =>
          have h1 : linMat A l x i j + 1 <= linMat A r x i j := hlt
          have h2 := Nat.mul_le_mul_left K h1
          rw [Nat.mul_add, Nat.mul_one] at h2; omega
        | inr hge => exact hge
      | isFalse hnx =>
        rw [linMat_eq_zero_of_not_hasVar A l x (fun h => hnx (hl_vars x h)),
          linMat_eq_zero_of_not_hasVar A r x (fun h => hnx (hr_vars x h))]
        exact Nat.le_refl 0
  . intro hpair asgn
    cases hpair with
    | intro hc hmat =>
      rw [lemma2_linear_form A asgn hnd l hl_vars, lemma2_linear_form A asgn hnd r hr_vars]
      refine vecGt_add_right ?_ hc
      have hsum : forall (ys : List V),
          vecGe (listVecSum (ys.map (fun x => matVec (linMat A l x) (asgn x))))
                (listVecSum (ys.map (fun x => matVec (linMat A r x) (asgn x)))) := by
        intro ys; induction ys with
        | nil => exact vecGe_refl _
        | cons y ys ih =>
          simp only [List.map_cons, listVecSum]
          exact vecGe_add (matVec_mono_ge (hmat y) (vecGe_refl _)) ih
      exact hsum xs

/-- Negative control for Lemma 2: on carrier `Nat \ {0}` (excluding `0`), strict orientation
`2 * x > 1 * x` holds for every positive `x >= 1`, yet the constant vectors `0` and `0` fail
strict inequality `0 > 0`. -/
theorem lemma2_pos_carrier_failure :
    (forall x : Nat, 1 <= x -> 1 * x + 0 < 2 * x + 0) /\ Not (0 < 0) :=
  And.intro (fun _ hx => by omega) (Nat.lt_irrefl 0)

/-! ## Section 3: Derivational Complexity, Triangular Matrices, Lemma 5, and Theorem 6 -/

/-- Exact `n`-step derivation `s ->^n t` in an abstract reduction system. -/
inductive RedN {A : Type} (R : ARS A) : Nat -> A -> A -> Prop where
  | zero (x : A) : RedN R 0 x x
  | succ {n : Nat} {x y z : A} : R x y -> RedN R n y z -> RedN R (n + 1) x z

/-- Composition of exact-length derivations: `s ->^m t` and `t ->^n u` yields `s ->^(m+n) u`. -/
theorem RedN.trans {A : Type} {R : ARS A} {m n : Nat} {x y z : A}
    (h1 : RedN R m x y) (h2 : RedN R n y z) : RedN R (m + n) x z := by
  induction h1 with
  | zero _ => rw [Nat.zero_add]; exact h2
  | succ hstep _ ih => rw [Nat.succ_add]; exact RedN.succ hstep (ih h2)

/-- Context closure of `RedN (StepWF ar R)`. -/
theorem RedN.stepWF_ctx {F V : Type} {ar : F -> Nat} {R : TRS F V} {c : Ctx F V}
    (hc : c.WellArity ar) {n : Nat} {s t : Term F V}
    (h : RedN (StepWF ar R) n s t) : RedN (StepWF ar R) n (c.fill s) (c.fill t) := by
  induction h with
  | zero _ => exact RedN.zero _
  | succ hstep _ ih => exact RedN.succ (StepWF.ctx hc hstep) ih

/-- Every `k`-step derivation under a compatible matrix interpretation drops the top
coordinate by at least `k`. -/
theorem MatrixCompat.redN_top_bound {F V : Type} {ar : F -> Nat} {d : Nat} {hd : 0 < d}
    {A : MatrixInterp F ar d hd} {R : TRS F V} (hcomp : MatrixCompat A R)
    (asgn : V -> Vec d) {k : Nat} {s t : Term F V} (hred : RedN (StepWF ar R) k s t) :
    k + eval A.toOrderedAlgebra asgn t (Fin.mk 0 hd) <=
      eval A.toOrderedAlgebra asgn s (Fin.mk 0 hd) := by
  induction hred with
  | zero _ => simp
  | succ hstep _ ih => have h1 := (hcomp.step_gt asgn hstep).1; omega

/-- Upper bound `dc_R(n) <= f(n)` on the derivational complexity of a well-arity TRS `R`. -/
def DerivCompLe {F V : Type} (ar : F -> Nat) (R : TRS F V) (f : Nat -> Nat) : Prop :=
  forall (n : Nat) (s : Term F V), s.WellArity ar -> s.size <= n ->
    forall (k : Nat) (t : Term F V), RedN (StepWF ar R) k s t -> k <= f n

/-- Lower bound `dc_R(n) >= g(n)` witnessing a well-arity derivation of length `g(n)` from
a term of size at most `n`. -/
def DerivCompLower {F V : Type} (ar : F -> Nat) (R : TRS F V) (n0 : Nat) (g : Nat -> Nat) :
    Prop :=
  forall n : Nat, n0 <= n ->
    exists s t : Term F V, s.WellArity ar /\ s.size <= n /\ RedN (StepWF ar R) (g n) s t

/-- Definition 3 (Moser-Schnabl-Waldmann 2008): an upper triangular matrix has zeros below
the main diagonal and entries at most `1` on the main diagonal. -/
def IsUpperTriangular {d : Nat} (M : Mat d) : Prop :=
  (forall i j : Fin d, j.val < i.val -> M i j = 0) /\
  (forall i : Fin d, M i i <= 1)

/-- A matrix interpretation is a triangular matrix interpretation (TMI) if every matrix
employed in it is upper triangular (Definition 3). -/
def MatrixInterp.IsTMI {F : Type} {ar : F -> Nat} {d : Nat} {hd : 0 < d}
    (A : MatrixInterp F ar d hd) : Prop :=
  forall (f : F) (i : Fin (ar f)), IsUpperTriangular (A.mat f i)

/-- Uniform upper bounds on all matrix entries and constant-vector entries of `A`. -/
structure BoundedMatrixInterp {F : Type} {ar : F -> Nat} {d : Nat} {hd : 0 < d}
    (A : MatrixInterp F ar d hd) where
  -- Uniform bound on matrix entries.
  matBound : Nat
  -- Uniform bound on constant vector entries.
  constBound : Nat
  -- Every matrix entry is at most `matBound`.
  mat_le : forall (f : F) (i : Fin (ar f)) (r c : Fin d), A.mat f i r c <= matBound
  -- Every constant vector entry is at most `constBound`.
  const_le : forall (f : F) (r : Fin d), A.const f r <= constBound

/-- Maximum of `f : A -> Nat` over a finite list `xs`. -/
def listMax {A : Type} (f : A -> Nat) : List A -> Nat
  | [] => 0
  | x :: xs => Nat.max (f x) (listMax f xs)

/-- Every element in `xs` has `f x <= listMax f xs`. -/
theorem le_listMax {A : Type} (f : A -> Nat) :
    forall {xs : List A} {x : A}, Membership.mem xs x -> f x <= listMax f xs
  | [], _, h => by simp at h
  | y :: ys, x, h => by
    simp only [listMax]; simp only [List.mem_cons] at h
    cases h with
    | inl heq => rw [heq]; exact Nat.le_max_left _ _
    | inr hm => exact Nat.le_trans (le_listMax f hm) (Nat.le_max_right _ _)

/-- Every matrix interpretation over a finite signature `syms : List F` is uniformly bounded. -/
def boundedMatrixInterp_of_finiteSig {F : Type} {ar : F -> Nat} {d : Nat} {hd : 0 < d}
    (A : MatrixInterp F ar d hd) (syms : List F) (hfin : forall f : F, Membership.mem syms f) :
    BoundedMatrixInterp A where
  matBound := listMax (fun f =>
    listMax (fun i =>
      listMax (fun r => listMax (fun c => A.mat f i r c) (List.finRange d)) (List.finRange d))
      (List.finRange (ar f))) syms
  constBound := listMax (fun f => listMax (fun r => A.const f r) (List.finRange d)) syms
  mat_le := fun f i r c =>
    Nat.le_trans (le_listMax (fun c' => A.mat f i r c') (List.mem_finRange c))
      (Nat.le_trans (le_listMax (fun r' => listMax (fun c' => A.mat f i r' c') (List.finRange d))
          (List.mem_finRange r))
        (Nat.le_trans (le_listMax (fun i' => listMax (fun r' =>
            listMax (fun c' => A.mat f i' r' c') (List.finRange d)) (List.finRange d))
            (List.mem_finRange i))
          (le_listMax (fun f' => listMax (fun i' => listMax (fun r' =>
            listMax (fun c' => A.mat f' i' r' c') (List.finRange d)) (List.finRange d))
            (List.finRange (ar f'))) (hfin f))))
  const_le := fun f r =>
    Nat.le_trans (le_listMax (fun r' => A.const f r') (List.mem_finRange r))
      (le_listMax (fun f' => listMax (fun r' => A.const f' r') (List.finRange d)) (hfin f))

/-- Natural-number factorial `n!`. -/
def natFact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

/-- Every factorial is at least `1`. -/
theorem natFact_pos : forall n : Nat, 1 <= natFact n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.le_trans (natFact_pos n) (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))

/-- Monotonicity of `natFact`. -/
theorem natFact_mono {m n : Nat} (h : m <= n) : natFact m <= natFact n := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih => exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))

/-- Elementary power inequality `n^(k+1) + n^k <= (n+1)^(k+1)` for all `n, k : Nat`. -/
theorem pow_succ_add_pow_le (n : Nat) : forall k : Nat, n ^ (k + 1) + n ^ k <= (n + 1) ^ (k + 1)
  | 0 => by simp [Nat.pow_succ]
  | k + 1 => by
    have hmul := Nat.mul_le_mul (pow_succ_add_pow_le n k) (Nat.le_succ n)
    rw [Nat.add_mul] at hmul; simpa [Nat.pow_succ] using hmul

/-- The identity matrix is upper triangular. -/
theorem isUpperTriangular_id (d : Nat) : IsUpperTriangular (matId d) :=
  And.intro
    (fun _ _ hji => kron_ne (fun h => by have := congrArg Fin.val h; omega))
    (fun i => by simp only [matId, kron_self]; exact Nat.le_refl 1)

/-- Closure of upper-triangular matrices (with diagonal `<= 1`) under matrix multiplication. -/
theorem isUpperTriangular_mul {d : Nat} {A B : Mat d}
    (hA : IsUpperTriangular A) (hB : IsUpperTriangular B) :
    IsUpperTriangular (matMul A B) := by
  refine And.intro ?_ ?_
  . intro i j hji; simp only [matMul]; rw [<- finSum_zero (n := d)]
    refine finSum_congr (fun k => ?_)
    cases Nat.lt_or_ge k.val i.val with
    | inl hki => rw [hA.1 i k hki, Nat.zero_mul]
    | inr hik => rw [hB.1 k j (Nat.lt_of_lt_of_le hji hik), Nat.mul_zero]
  . intro i; simp only [matMul]; rw [finSum_single i]
    . exact Nat.le_trans (Nat.mul_le_mul (hA.2 i) (hB.2 i)) (Nat.le_refl 1)
    . intro k hne
      cases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with
      | inl hki => rw [hA.1 i k hki, Nat.zero_mul]
      | inr hik => rw [hB.1 k i hik, Nat.mul_zero]

/-- Closure of upper-triangular matrices under list product `matProd`. -/
theorem isUpperTriangular_prod {d : Nat} (ms : List (Mat d))
    (h : forall M, Membership.mem ms M -> IsUpperTriangular M) :
    IsUpperTriangular (matProd d ms) := by
  induction ms with
  | nil => exact isUpperTriangular_id d
  | cons M ms ih =>
    exact isUpperTriangular_mul (h M (by simp)) (ih (fun N hN => h N (by simp [hN])))

/-- **Lemma 5 (Heterogeneous Product Form; Moser-Schnabl-Waldmann 2008, Section 3):**
For any list `ms` of `n = ms.length` upper-triangular matrices in `Nat^(d x d)` with all
entries at most `a`, `(matProd d ms) i j <= (j - i)! * (a * n)^(j - i)` whenever `i <= j`. -/
theorem lemma5_prod_entry_bound {d : Nat} (a : Nat) :
    forall (k : Nat) (ms : List (Mat d)),
      (forall M, Membership.mem ms M -> IsUpperTriangular M) ->
      (forall M, Membership.mem ms M -> forall r c : Fin d, M r c <= a) ->
      forall i j : Fin d, i.val <= j.val -> j.val - i.val = k ->
        matProd d ms i j <= natFact k * (a * ms.length) ^ k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
    intro ms htri hbd
    induction ms with
    | nil =>
      intro i j hij hk; simp only [matProd, matId, List.length_nil]
      cases k with
      | zero => rw [show i = j from Fin.ext (by omega), kron_self]; simp [natFact]
      | succ _ =>
        rw [kron_ne (fun h => by have := congrArg Fin.val h; omega)]; exact Nat.zero_le _
    | cons M ms ihms =>
      intro i j hij hk
      have hMtri : IsUpperTriangular M := htri M (by simp)
      have hPtri : IsUpperTriangular (matProd d ms) :=
        isUpperTriangular_prod ms (fun N hN => htri N (by simp [hN]))
      have hMbd : forall r c : Fin d, M r c <= a := hbd M (by simp)
      have hms_tri : forall N, Membership.mem ms N -> IsUpperTriangular N :=
        fun N hN => htri N (by simp [hN])
      have hms_bd : forall N, Membership.mem ms N -> forall r c : Fin d, N r c <= a :=
        fun N hN => hbd N (by simp [hN])
      cases k with
      | zero =>
        rw [show i = j from Fin.ext (by omega)]
        simpa [natFact, matProd] using (isUpperTriangular_mul hMtri hPtri).2 j
      | succ k' =>
        cases Nat.eq_zero_or_pos a with
        | inl ha0 =>
          have hzero : matProd d (M :: ms) i j = 0 := by
            simp only [matProd, matMul]; rw [<- finSum_zero (n := d)]
            refine finSum_congr (fun r => ?_)
            cases Nat.lt_or_ge r.val i.val with
            | inl hri => rw [hMtri.1 i r hri, Nat.zero_mul]
            | inr hir =>
              cases Nat.eq_or_lt_of_le hir with
              | inl heq =>
                rw [show r = i from Fin.ext heq.symm]
                have hprev := ihms hms_tri hms_bd i j hij hk
                rw [ha0, Nat.zero_mul, Nat.zero_pow (Nat.succ_pos k'), Nat.mul_zero] at hprev
                rw [Nat.eq_zero_of_le_zero hprev, Nat.mul_zero]
              | inr _ =>
                have hMr : M i r <= 0 := by rw [<- ha0]; exact hMbd i r
                rw [Nat.eq_zero_of_le_zero hMr, Nat.zero_mul]
          rw [hzero]; exact Nat.zero_le _
        | inr hapos =>
          cases ms with
          | nil =>
            simp only [matProd, matMul_id_right, List.length_singleton, Nat.mul_one]
            have h2 : a <= a ^ (k' + 1) := by
              calc a = a * 1 := (Nat.mul_one a).symm
                _ <= a * a ^ k' := Nat.mul_le_mul_left a (Nat.one_le_pow k' a hapos)
                _ = a ^ (k' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
            exact Nat.le_trans (hMbd i j)
              (Nat.le_trans h2 (Nat.le_mul_of_pos_left _ (natFact_pos (k' + 1))))
          | cons N ns =>
            let ms' := N :: ns
            have han_pos : 1 <= a * ms'.length := Nat.mul_pos hapos (by simp [ms'])
            simp only [matProd, matMul]; rw [finSum_split_at i]
            have hhead : M i i * matProd d ms' i j <=
                natFact (k' + 1) * (a * ms'.length) ^ (k' + 1) :=
              Nat.le_trans (Nat.mul_le_mul_right _ (hMtri.2 i))
                (by rw [Nat.one_mul]; exact ihms hms_tri hms_bd i j hij hk)
            have htail : finSum (fun r : Fin d =>
                match decEq r i with | isTrue _ => 0 | isFalse _ => M i r * matProd d ms' r j) <=
                (k' + 1) * (a * (natFact k' * (a * ms'.length) ^ k')) := by
              have hwin := finSum_le_window_bound i.val j.val
                (a * (natFact k' * (a * ms'.length) ^ k'))
                (f := fun r : Fin d =>
                  match decEq r i with | isTrue _ => 0 | isFalse _ => M i r * matProd d ms' r j)
                (fun r => And.intro
                  (fun hwin => by
                    cases decEq r i with
                    | isTrue _ => exact Nat.zero_le _
                    | isFalse _ =>
                      have hP_rj := ihk (j.val - r.val) (by omega) ms' hms_tri hms_bd r j hwin.2 rfl
                      exact Nat.mul_le_mul (hMbd i r) (Nat.le_trans hP_rj
                        (Nat.mul_le_mul (natFact_mono (by omega))
                          (Nat.pow_le_pow_right han_pos (by omega)))))
                  (fun hout => by
                    cases decEq r i with
                    | isTrue _ => rfl
                    | isFalse hne =>
                      cases hout with
                      | inl hle =>
                        rw [hMtri.1 i r (Nat.lt_of_le_of_ne hle (fun heq => hne (Fin.ext heq))),
                          Nat.zero_mul]
                      | inr hgt => rw [hPtri.1 r j hgt, Nat.mul_zero]))
              rw [hk] at hwin; exact hwin
            have hcomb :
                natFact (k' + 1) * (a * ms'.length) ^ (k' + 1) +
                  (k' + 1) * (a * (natFact k' * (a * ms'.length) ^ k')) <=
                natFact (k' + 1) * (a * (ms'.length + 1)) ^ (k' + 1) := by
              have hfact_eq :
                  (k' + 1) * (a * (natFact k' * (a * ms'.length) ^ k')) =
                    natFact (k' + 1) * (a ^ (k' + 1) * ms'.length ^ k') := by
                rw [Nat.mul_pow]; simp only [natFact]
                calc (k' + 1) * (a * (natFact k' * (a ^ k' * ms'.length ^ k')))
                    = (k' + 1) * natFact k' * ((a * a ^ k') * ms'.length ^ k') := by
                        simp only [Nat.mul_assoc, Nat.mul_left_comm]
                  _ = (k' + 1) * natFact k' * (a ^ (k' + 1) * ms'.length ^ k') := by
                        rw [Nat.pow_succ, Nat.mul_comm (a ^ k') a]
              rw [hfact_eq, Nat.mul_pow a ms'.length (k' + 1),
                Nat.mul_pow a (ms'.length + 1) (k' + 1), <- Nat.mul_add, <- Nat.mul_add]
              exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                (pow_succ_add_pow_le ms'.length k'))
            have hlen_eq : (M :: ms').length = ms'.length + 1 := rfl
            rw [hlen_eq]; exact Nat.le_trans (Nat.add_le_add hhead htail) hcomb

/-- **Lemma 5 (Power Form; Moser-Schnabl-Waldmann 2008, Section 3):**
For an upper-triangular matrix `M` in `Nat^(d x d)` with all entries bounded by `a`,
`(M^n)_{i,j} = 0` for `i > j`, and `(M^n)_{i,j} <= (j - i)! * (a * n)^(j - i)` for `i <= j`. -/
theorem lemma5_pow_entry_bound {d : Nat} (M : Mat d) (a : Nat)
    (htri : IsUpperTriangular M) (hbd : forall r c : Fin d, M r c <= a) (n : Nat) :
    (forall i j : Fin d, j.val < i.val -> matPow M n i j = 0) /\
    (forall i j : Fin d, i.val <= j.val ->
      matPow M n i j <= natFact (j.val - i.val) * (a * n) ^ (j.val - i.val)) := by
  rw [matPow_eq_matProd_replicate M n]
  refine And.intro ?_ ?_
  . intro i j hji
    exact (isUpperTriangular_prod (List.replicate n M)
      (fun N hN => by rw [List.eq_of_mem_replicate hN]; exact htri)).1 i j hji
  . intro i j hij
    have h := lemma5_prod_entry_bound a (j.val - i.val) (List.replicate n M)
      (fun N hN => by rw [List.eq_of_mem_replicate hN]; exact htri)
      (fun N hN => by rw [List.eq_of_mem_replicate hN]; exact hbd) i j hij rfl
    simpa [List.length_replicate] using h

/-- Uniform degree-`d` evaluation bound on `matVec (matProd d ms) (eval A a_0 t)` for a
bounded TMI `A` and any upper-triangular prefix product `ms`. -/
theorem tmi_eval_prefix_bound {F V : Type} {ar : F -> Nat} {d : Nat} {hd : 0 < d}
    (A : MatrixInterp F ar d hd) (htmi : A.IsTMI) (B : BoundedMatrixInterp A) :
    let a' := Nat.max B.matBound 1
    forall (t : Term F V), t.WellArity ar ->
      forall (ms : List (Mat d)),
        (forall M, Membership.mem ms M -> IsUpperTriangular M) ->
        (forall M, Membership.mem ms M -> forall r c : Fin d, M r c <= a') ->
        forall i : Fin d,
          matVec (matProd d ms) (eval A.toOrderedAlgebra (fun _ => vecZero d) t) i <=
            t.size * (d * B.constBound * natFact (d - 1) *
              (a' * (ms.length + t.size)) ^ (d - 1)) := by
  intro a' t
  have ha'_pos : 1 <= a' := Nat.le_max_right B.matBound 1
  induction t using Term.ind with
  | hvar _ => intro _ ms _ _ i; simp only [eval_var, matVec_zero, vecZero]; exact Nat.zero_le _
  | happ f ts ih =>
    intro hwf ms htri hbd i
    cases hwf with
    | app _ hts_wf =>
      rw [MatrixInterp.eval_app_eq, matVec_add]
      let S : Nat := ms.length + (Term.app f ts).size
      have hS_pos : 1 <= S := by simp only [S, Term.size]; omega
      let K : Nat := d * B.constBound * natFact (d - 1) * (a' * S) ^ (d - 1)
      have hconst : matVec (matProd d ms) (A.const f) i <= K := by
        have hPtri := isUpperTriangular_prod ms htri
        have hentry : forall j : Fin d,
            matProd d ms i j * A.const f j <=
              B.constBound * natFact (d - 1) * (a' * S) ^ (d - 1) := by
          intro j
          cases Nat.lt_or_ge j.val i.val with
          | inl hji => rw [hPtri.1 i j hji, Nat.zero_mul]; exact Nat.zero_le _
          | inr hij =>
            have h1 := lemma5_prod_entry_bound a' (j.val - i.val) ms htri hbd i j hij rfl
            have h2 : natFact (j.val - i.val) <= natFact (d - 1) :=
              natFact_mono (by have := j.isLt; omega)
            have h3 : (a' * ms.length) ^ (j.val - i.val) <= (a' * S) ^ (d - 1) := by
              have hle_m : ms.length <= S := Nat.le_add_right ms.length (Term.app f ts).size
              have hstep1 : (a' * ms.length) ^ (j.val - i.val) <= (a' * S) ^ (j.val - i.val) :=
                Nat.pow_le_pow_left (Nat.mul_le_mul_left a' hle_m) (j.val - i.val)
              have hstep2 : (a' * S) ^ (j.val - i.val) <= (a' * S) ^ (d - 1) :=
                Nat.pow_le_pow_right (Nat.mul_pos ha'_pos hS_pos) (by have := j.isLt; omega)
              exact Nat.le_trans hstep1 hstep2
            have hM : matProd d ms i j <= natFact (d - 1) * (a' * S) ^ (d - 1) :=
              Nat.le_trans h1 (Nat.mul_le_mul h2 h3)
            calc matProd d ms i j * A.const f j
                <= (natFact (d - 1) * (a' * S) ^ (d - 1)) * B.constBound :=
                  Nat.mul_le_mul hM (B.const_le f j)
              _ = B.constBound * natFact (d - 1) * (a' * S) ^ (d - 1) := by
                  simp only [Nat.mul_assoc, Nat.mul_comm]
        simp only [matVec]
        simpa [K, Nat.mul_assoc] using
          finSum_le_mul (B.constBound * natFact (d - 1) * (a' * S) ^ (d - 1)) hentry
      have hargs : forall (fs : List (Mat d)) (us : List (Term F V)),
          (forall M, Membership.mem fs M -> IsUpperTriangular M) ->
          (forall M, Membership.mem fs M -> forall r c : Fin d, M r c <= a') ->
          (forall u, Membership.mem us u -> Membership.mem ts u) ->
          matVec (matProd d ms)
            (evalMatList fs (us.map (eval A.toOrderedAlgebra (fun _ => vecZero d)))) i <=
            (us.map Term.size).sum * K := by
        intro fs us; induction fs generalizing us with
        | nil => intro _ _ _; cases us <;> simp [evalMatList, matVec_zero, vecZero]
        | cons M fs ihf =>
          intro hfs_tri hfs_bd hus_sub
          cases us with
          | nil => simp [evalMatList, matVec_zero, vecZero]
          | cons u us =>
            simp only [List.map_cons, evalMatList, matVec_add, vecAdd, List.sum_cons, Nat.add_mul]
            have hu_mem : Membership.mem ts u := hus_sub u (by simp)
            have hM_tri : IsUpperTriangular M := hfs_tri M (by simp)
            have hM_bd : forall r c : Fin d, M r c <= a' := hfs_bd M (by simp)
            have hmul_eq : matVec (matProd d ms)
                (matVec M (eval A.toOrderedAlgebra (fun _ => vecZero d) u)) i =
                matVec (matProd d (ms ++ [M]))
                  (eval A.toOrderedAlgebra (fun _ => vecZero d) u) i := by
              rw [matProd_append]; simp only [matProd, matMul_id_right]
              exact (congrFun (matVec_matMul (matProd d ms) M _) i).symm
            rw [hmul_eq]
            have hhead := ih u hu_mem (hts_wf u hu_mem) (ms ++ [M])
              (fun N hN => by
                rw [List.mem_append, List.mem_singleton] at hN
                cases hN with | inl hm => exact htri N hm | inr heq => rw [heq]; exact hM_tri)
              (fun N hN => by
                rw [List.mem_append, List.mem_singleton] at hN
                cases hN with | inl hm => exact hbd N hm | inr heq => rw [heq]; exact hM_bd)
              i
            have hsz_lt : u.size < (Term.app f ts).size := Term.size_lt_app hu_mem
            have hlen_le : (ms ++ [M]).length + u.size <= S := by
              simp only [List.length_append, List.length_singleton, S]; omega
            have hK_le : d * B.constBound * natFact (d - 1) *
                (a' * ((ms ++ [M]).length + u.size)) ^ (d - 1) <= K :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left a' hlen_le) (d - 1))
            exact Nat.add_le_add (Nat.le_trans hhead (Nat.mul_le_mul_left u.size hK_le))
              (ihf us (fun N hN => hfs_tri N (by simp [hN]))
                (fun N hN => hfs_bd N (by simp [hN])) (fun v hv => hus_sub v (by simp [hv])))
      have hargs_ts := hargs (A.matList f) ts
        (fun M hM => by
          simp only [MatrixInterp.matList, List.mem_map] at hM
          cases hM with | intro k hk => rw [<- hk.2]; exact htmi f k)
        (fun M hM r c => by
          simp only [MatrixInterp.matList, List.mem_map] at hM
          cases hM with
          | intro k hk =>
            rw [<- hk.2]; exact Nat.le_trans (B.mat_le f k r c) (Nat.le_max_left B.matBound 1))
        (fun _ hu => hu)
      simp only [vecAdd]
      have htot : (ts.map Term.size).sum * K + K = (Term.app f ts).size * K := by
        simp only [Term.size]; rw [Nat.add_comm 1, Nat.add_mul, Nat.one_mul]
      rw [<- htot]; exact Nat.add_le_add hargs_ts hconst

/-- **Theorem 6 (Moser-Schnabl-Waldmann 2008, Section 3):**
If a well-arity TRS `R` admits a uniformly bounded `d`-dimensional triangular matrix
interpretation `A` (`d >= 1`), then `R` is terminating and its derivational complexity
`dc_R(n)` is bounded by a polynomial of degree `d` (`C * n^d`). -/
theorem theorem6_tmi_poly_derivational_complexity {F V : Type} {ar : F -> Nat}
    {d : Nat} {hd : 0 < d} (A : MatrixInterp F ar d hd) (htmi : A.IsTMI)
    (B : BoundedMatrixInterp A) {R : TRS F V} (hcomp : MatrixCompat A R) :
    TerminatingWF ar R /\
      exists C : Nat, DerivCompLe ar R (fun n => C * n ^ d) := by
  let a' := Nat.max B.matBound 1
  let C : Nat := d * B.constBound * natFact (d - 1) * a' ^ (d - 1)
  refine And.intro hcomp.terminatingWF (Exists.intro C ?_)
  intro n s hs hsz k t hred
  have hdrop := hcomp.redN_top_bound (fun _ => vecZero d) hred
  have hval := tmi_eval_prefix_bound A htmi B s hs [] (fun _ h => by simp at h)
    (fun _ h => by simp at h) (Fin.mk 0 hd)
  simp only [matProd, matVec_id, List.length_nil, Nat.zero_add] at hval
  have hpow : s.size * (d * B.constBound * natFact (d - 1) * (a' * s.size) ^ (d - 1)) =
      C * s.size ^ d := by
    rw [Nat.mul_pow a' s.size (d - 1)]
    have hd_eq : (d - 1) + 1 = d := by omega
    calc s.size * (d * B.constBound * natFact (d - 1) * (a' ^ (d - 1) * s.size ^ (d - 1)))
        = (d * B.constBound * natFact (d - 1) * a' ^ (d - 1)) * (s.size ^ (d - 1) * s.size) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = C * s.size ^ ((d - 1) + 1) := by rw [Nat.pow_succ]
      _ = C * s.size ^ d := by rw [hd_eq]
  have hval' : eval A.toOrderedAlgebra (fun _ => vecZero d) s (Fin.mk 0 hd) <= C * s.size ^ d := by
    rw [<- hpow]; exact hval
  exact Nat.le_trans (Nat.le_add_right k _)
    (Nat.le_trans hdrop (Nat.le_trans hval' (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hsz d))))

/-- Auxiliary sum-of-powers inequality for base `B >= 2`: summing `B^(s_i)` over positive
`s_i` is at most `B^(sum s_i)`. -/
theorem sum_pow_le_pow_sum (B : Nat) (hB : 2 <= B) :
    forall (ns : List Nat), (forall m, Membership.mem ns m -> 1 <= m) ->
      (ns.map (fun m => B ^ m)).sum <= B ^ ns.sum
  | [], _ => by simp
  | m :: ms, hpos => by
    simp only [List.map_cons, List.sum_cons]
    cases ms with
    | nil => simp
    | cons m' ms' =>
      have ih := sum_pow_le_pow_sum B hB (m' :: ms') (fun x hx => hpos x (by simp [hx]))
      have hm1 : 1 <= m := hpos m (by simp)
      have hrest1 : 1 <= (m' :: ms').sum := by
        have hm' : 1 <= m' := hpos m' (by simp); simp only [List.sum_cons]; omega
      let s := (m' :: ms').sum
      have hadd : B ^ m + B ^ s <= B ^ (m + s) := by
        cases Nat.lt_or_ge m s with
        | inl hms =>
          have h1 : B ^ m <= B ^ s := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hms)
          have h3 : 2 * B ^ s <= B * B ^ s := Nat.mul_le_mul_right _ hB
          have h4 : B * B ^ s = B ^ (s + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          have h5 : B ^ (s + 1) <= B ^ (m + s) := Nat.pow_le_pow_right (by omega) (by omega)
          rw [<- h4] at h5; exact Nat.le_trans (by omega) (Nat.le_trans h3 h5)
        | inr hsm =>
          have h1 : B ^ s <= B ^ m := Nat.pow_le_pow_right (by omega) hsm
          have h3 : 2 * B ^ m <= B * B ^ m := Nat.mul_le_mul_right _ hB
          have h4 : B * B ^ m = B ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          have h5 : B ^ (m + 1) <= B ^ (m + s) := Nat.pow_le_pow_right (by omega) (by omega)
          rw [<- h4] at h5; exact Nat.le_trans (by omega) (Nat.le_trans h3 h5)
      exact Nat.le_trans (Nat.add_le_add_left ih (B ^ m)) hadd

/-- Elementary inequality `n <= 2^n` for all `n : Nat`. -/
theorem le_two_pow : forall n : Nat, n <= 2 ^ n
  | 0 => Nat.zero_le 1
  | n + 1 => by
    have ih := le_two_pow n; have hpos := Nat.one_le_pow n 2 (by omega)
    rw [Nat.pow_succ]; omega

/-- Self-contained exponential evaluation bound for general (non-triangular) bounded matrix
interpretations of arbitrary dimension `d >= 1`. -/
theorem general_matrix_eval_exp_bound {F V : Type} {ar : F -> Nat} {d : Nat} {hd : 0 < d}
    (A : MatrixInterp F ar d hd) (B : BoundedMatrixInterp A) :
    let base := d * Nat.max B.matBound 1 + 1
    forall (t : Term F V), t.WellArity ar ->
      forall i : Fin d,
        eval A.toOrderedAlgebra (fun _ => vecZero d) t i <= B.constBound * base ^ t.size := by
  intro base t
  have hbase_ge2 : 2 <= base := by
    have hmul : 1 <= d * Nat.max B.matBound 1 := Nat.mul_pos hd (Nat.le_max_right B.matBound 1)
    omega
  induction t using Term.ind with
  | hvar _ => intro _ i; simp only [eval_var, vecZero]; exact Nat.zero_le _
  | happ f ts ih =>
    intro hwf i
    cases hwf with
    | app _ hts_wf =>
      rw [MatrixInterp.eval_app_eq]; simp only [vecAdd]
      have hargs : forall (fs : List (Mat d)) (us : List (Term F V)),
          (forall M, Membership.mem fs M -> forall r c : Fin d, M r c <= Nat.max B.matBound 1) ->
          (forall u, Membership.mem us u -> Membership.mem ts u) ->
          evalMatList fs (us.map (eval A.toOrderedAlgebra (fun _ => vecZero d))) i <=
            d * Nat.max B.matBound 1 * B.constBound *
              ((us.map Term.size).map (fun m => base ^ m)).sum := by
        intro fs us; induction fs generalizing us with
        | nil => intro _ _; cases us <;> simp [evalMatList, vecZero]
        | cons M fs ihf =>
          intro hbd hus_sub; cases us with
          | nil => simp [evalMatList, vecZero]
          | cons u us =>
            simp only [List.map_cons, evalMatList, vecAdd, List.sum_cons, Nat.mul_add]
            have hu_mem : Membership.mem ts u := hus_sub u (by simp)
            have hhead : matVec M (eval A.toOrderedAlgebra (fun _ => vecZero d) u) i <=
                d * (Nat.max B.matBound 1 * (B.constBound * base ^ u.size)) :=
              finSum_le_mul _ (fun j =>
                Nat.mul_le_mul (hbd M (by simp) i j) (ih u hu_mem (hts_wf u hu_mem) j))
            have hhead' : matVec M (eval A.toOrderedAlgebra (fun _ => vecZero d) u) i <=
                d * Nat.max B.matBound 1 * B.constBound * base ^ u.size := by
              simpa [Nat.mul_assoc] using hhead
            exact Nat.add_le_add hhead' (ihf us (fun N hN => hbd N (by simp [hN]))
              (fun v hv => hus_sub v (by simp [hv])))
      have h1 := hargs (A.matList f) ts
        (fun M hM r c => by
          simp only [MatrixInterp.matList, List.mem_map] at hM
          cases hM with
          | intro k hk =>
            rw [<- hk.2]; exact Nat.le_trans (B.mat_le f k r c) (Nat.le_max_left B.matBound 1))
        (fun _ hu => hu)
      have h2 := sum_pow_le_pow_sum base hbase_ge2 (ts.map Term.size) (fun m hm => by
        rw [List.mem_map] at hm
        cases hm with | intro u hu => rw [<- hu.2]; exact Term.size_pos u)
      have h3 := Nat.le_trans h1 (Nat.mul_le_mul_left _ h2)
      have h4 : A.const f i <= B.constBound * base ^ (ts.map Term.size).sum := by
        have hp : 1 <= base ^ (ts.map Term.size).sum := Nat.one_le_pow _ base (by omega)
        calc A.const f i <= B.constBound := B.const_le f i
          _ = B.constBound * 1 := (Nat.mul_one _).symm
          _ <= B.constBound * base ^ (ts.map Term.size).sum := Nat.mul_le_mul_left _ hp
      have hcomb : d * Nat.max B.matBound 1 * B.constBound * base ^ (ts.map Term.size).sum +
          B.constBound * base ^ (ts.map Term.size).sum =
          B.constBound * base ^ (Term.app f ts).size := by
        simp only [Term.size]; rw [Nat.add_comm 1, Nat.pow_succ]
        calc d * Nat.max B.matBound 1 * B.constBound * base ^ (ts.map Term.size).sum +
              B.constBound * base ^ (ts.map Term.size).sum
            = B.constBound * base ^ (ts.map Term.size).sum * (d * Nat.max B.matBound 1 + 1) := by
                rw [Nat.mul_add, Nat.mul_one]
                simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = B.constBound * (base ^ (ts.map Term.size).sum * base) := by rw [Nat.mul_assoc]
      rw [<- hcomb]; exact Nat.add_le_add h3 h4

/-- **General Matrix Interpretation Exponential Derivational Complexity Bound (`2^(K * n)`):**
Proved completely inline without external citations, supporting Corollary 17 for arbitrary
`d`-dimensional bounded matrix interpretations (`d >= 1`). -/
theorem general_matrix_exp_derivational_complexity {F V : Type} {ar : F -> Nat}
    {d : Nat} {hd : 0 < d} (A : MatrixInterp F ar d hd) (B : BoundedMatrixInterp A)
    {R : TRS F V} (hcomp : MatrixCompat A R) :
    TerminatingWF ar R /\
      exists K : Nat, DerivCompLe ar R (fun n => 2 ^ (K * n)) := by
  let base := d * Nat.max B.matBound 1 + 1
  let K : Nat := B.constBound + base
  refine And.intro hcomp.terminatingWF (Exists.intro K ?_)
  intro n s hs hsz k t hred
  have hn_pos : 1 <= n := Nat.le_trans (Term.size_pos s) hsz
  have hdrop := hcomp.redN_top_bound (fun _ => vecZero d) hred
  have hval : eval A.toOrderedAlgebra (fun _ => vecZero d) s (Fin.mk 0 hd) <=
      B.constBound * base ^ s.size := general_matrix_eval_exp_bound A B s hs (Fin.mk 0 hd)
  have hmono : B.constBound * base ^ s.size <= B.constBound * base ^ n :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hsz)
  have hc : B.constBound <= 2 ^ (B.constBound * n) :=
    Nat.le_trans (le_two_pow B.constBound)
      (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ hn_pos))
  have hb : base ^ n <= 2 ^ (base * n) := by
    rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (le_two_pow base) n
  have hexp : B.constBound * base ^ n <= 2 ^ (K * n) := by
    have hmul := Nat.mul_le_mul hc hb; rw [<- Nat.pow_add, <- Nat.add_mul] at hmul; exact hmul
  exact Nat.le_trans (Nat.le_add_right k _)
    (Nat.le_trans hdrop (Nat.le_trans hval (Nat.le_trans hmono hexp)))

/-! ## Section 4: Concrete Verified TMI Certificates (Examples 4, 7, and 8) -/

/-- Helper constructor for 2D vectors. -/
def vec2 (x0 x1 : Nat) : Vec 2 := fun i => match i.val with | 0 => x0 | _ => x1

/-- Helper constructor for 2x2 matrices. -/
def mat2 (a00 a01 a10 a11 : Nat) : Mat 2 :=
  fun i j => match i.val, j.val with | 0, 0 => a00 | 0, _ => a01 | _, 0 => a10 | _, _ => a11

/-- Helper constructor for 3D vectors. -/
def vec3 (x0 x1 x2 : Nat) : Vec 3 := fun i => match i.val with | 0 => x0 | 1 => x1 | _ => x2

/-- Helper constructor for 3x3 matrices. -/
def mat3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Nat) : Mat 3 :=
  fun i j => match i.val, j.val with
    | 0, 0 => a00 | 0, 1 => a01 | 0, _ => a02
    | 1, 0 => a10 | 1, 1 => a11 | 1, _ => a12
    | _, 0 => a20 | _, 1 => a21 | _, _ => a22

/-- Helper constructor for 4D vectors. -/
def vec4 (x0 x1 x2 x3 : Nat) : Vec 4 :=
  fun i => match i.val with | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3

/-- Helper constructor for 4x4 matrices. -/
def mat4
    (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : Nat) : Mat 4 :=
  fun i j => match i.val, j.val with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02 | 0, _ => a03
    | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12 | 1, _ => a13
    | 2, 0 => a20 | 2, 1 => a21 | 2, 2 => a22 | 2, _ => a23
    | _, 0 => a30 | _, 1 => a31 | _, 2 => a32 | _, _ => a33

/-- Helper verifying `IsUpperTriangular` for a 2x2 matrix from entry conditions. -/
theorem isUpperTriangular_mat2 {a00 a01 a10 a11 : Nat}
    (h10 : a10 = 0) (h00 : a00 <= 1) (h11 : a11 <= 1) :
    IsUpperTriangular (mat2 a00 a01 a10 a11) := by
  refine And.intro ?_ ?_
  . intro i j hji; cases i with | mk iv hi => cases j with | mk jv hj =>
      change jv < iv at hji
      match iv, jv with | 0, _ => omega | 1, 0 => exact h10 | 1, 1 => omega
  . intro i; cases i with | mk iv hi => match iv with | 0 => exact h00 | 1 => exact h11

/-- Helper verifying `IsUpperTriangular` for a 3x3 matrix from entry conditions. -/
theorem isUpperTriangular_mat3 {a00 a01 a02 a10 a11 a12 a20 a21 a22 : Nat}
    (h10 : a10 = 0) (h20 : a20 = 0) (h21 : a21 = 0)
    (h00 : a00 <= 1) (h11 : a11 <= 1) (h22 : a22 <= 1) :
    IsUpperTriangular (mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22) := by
  refine And.intro ?_ ?_
  . intro i j hji; cases i with | mk iv hi => cases j with | mk jv hj =>
      change jv < iv at hji
      match iv, jv with
      | 0, _ => omega | 1, 0 => exact h10 | 1, 1 | 1, 2 => omega
      | 2, 0 => exact h20 | 2, 1 => exact h21 | 2, 2 => omega
  . intro i; cases i with | mk iv hi =>
      match iv with | 0 => exact h00 | 1 => exact h11 | 2 => exact h22

/-- Helper verifying `IsUpperTriangular` for a 4x4 matrix from entry conditions. -/
theorem isUpperTriangular_mat4
    {a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : Nat}
    (h10 : a10 = 0) (h20 : a20 = 0) (h21 : a21 = 0)
    (h30 : a30 = 0) (h31 : a31 = 0) (h32 : a32 = 0)
    (h00 : a00 <= 1) (h11 : a11 <= 1) (h22 : a22 <= 1) (h33 : a33 <= 1) :
    IsUpperTriangular (mat4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33) := by
  refine And.intro ?_ ?_
  . intro i j hji; cases i with | mk iv hi => cases j with | mk jv hj =>
      change jv < iv at hji
      match iv, jv with
      | 0, _ => omega | 1, 0 => exact h10 | 1, 1 | 1, 2 | 1, 3 => omega
      | 2, 0 => exact h20 | 2, 1 => exact h21 | 2, 2 | 2, 3 => omega
      | 3, 0 => exact h30 | 3, 1 => exact h31 | 3, 2 => exact h32 | 3, 3 => omega
  . intro i; cases i with | mk iv hi =>
      match iv with | 0 => exact h00 | 1 => exact h11 | 2 => exact h22 | 3 => exact h33

/-- Explicit 2-term expansion of `finSum`. -/
theorem finSum_two (f : Fin 2 -> Nat) :
    finSum f = f (Fin.mk 0 (by omega)) + f (Fin.mk 1 (by omega)) := by simp [finSum]

/-- Explicit 3-term expansion of `finSum`. -/
theorem finSum_three (f : Fin 3 -> Nat) :
    finSum f =
      f (Fin.mk 0 (by omega)) + f (Fin.mk 1 (by omega)) + f (Fin.mk 2 (by omega)) := by
  simp [finSum]

/-- Explicit 4-term expansion of `finSum`. -/
theorem finSum_four (f : Fin 4 -> Nat) :
    finSum f =
      f (Fin.mk 0 (by omega)) + f (Fin.mk 1 (by omega)) +
      f (Fin.mk 2 (by omega)) + f (Fin.mk 3 (by omega)) := by simp [finSum]

/-! ### Example 1 and Example 4: Associativity (Dimension 2, Quadratic) -/

/-- Function signature `{op, c}` for Examples 1, 4, 11, 15, 18, and 20. -/
inductive Ex4Sym : Type where
  | op : Ex4Sym
  | c : Ex4Sym
  deriving DecidableEq

/-- Arity map for `Ex4Sym` (`op` binary, `c` constant). -/
def ex4Ar : Ex4Sym -> Nat | .op => 2 | .c => 0

/-- Associativity rewrite rule `(x o y) o z -> x o (y o z)` (Example 1). -/
def ex4Rule : Rule Ex4Sym Nat :=
  { lhs := .app .op [.app .op [.var 0, .var 1], .var 2]
    rhs := .app .op [.var 0, .app .op [.var 1, .var 2]] }

/-- Singleton associativity TRS `R` of Examples 1 and 4. -/
def ex4TRS : TRS Ex4Sym Nat := fun rl => rl = ex4Rule

/-- Two-dimensional triangular matrix interpretation of Example 4 (p. 307):
`op_A(x, y) = [[1, 1], [0, 1]] x + [[1, 0], [0, 1]] y + [0, 1]^T`, `c_A = [0, 0]^T`. -/
def ex4TMI : MatrixInterp Ex4Sym ex4Ar 2 (by omega) where
  mat := fun f i => match f, i.val with
    | .op, 0 => mat2 1 1 0 1 | .op, _ => mat2 1 0 0 1 | .c, _ => mat2 1 0 0 1
  const := fun f => match f with | .op => vec2 0 1 | .c => vec2 0 0
  topLeft_pos := fun f i => by
    cases f with
    | op => cases i with | mk v hv => match v with | 0 => exact Nat.le_refl 1 | 1 => exact Nat.le_refl 1
    | c => exact absurd i.isLt (Nat.not_lt_zero _)

/-- `ex4TMI` is upper triangular (Definition 3). -/
theorem ex4TMI_isTMI : ex4TMI.IsTMI := by
  intro f i; cases f with
  | op => cases i with | mk v hv =>
      match v with
      | 0 => exact isUpperTriangular_mat2 rfl (Nat.le_refl 1) (Nat.le_refl 1)
      | 1 => exact isUpperTriangular_mat2 rfl (Nat.le_refl 1) (Nat.le_refl 1)
  | c => exact absurd i.isLt (Nat.not_lt_zero _)

/-- Uniform coefficient bound for `ex4TMI`. -/
def ex4Bounded : BoundedMatrixInterp ex4TMI :=
  boundedMatrixInterp_of_finiteSig ex4TMI [.op, .c] (fun f => by cases f <;> simp)

/-- Closed-form evaluation of `op` under `ex4TMI`. -/
theorem ex4TMI_eval_op (asgn : Nat -> Vec 2) (s t : Term Ex4Sym Nat) :
    eval ex4TMI.toOrderedAlgebra asgn (.app .op [s, t]) =
      vec2 (eval ex4TMI.toOrderedAlgebra asgn s (Fin.mk 0 (by omega)) +
            eval ex4TMI.toOrderedAlgebra asgn s (Fin.mk 1 (by omega)) +
            eval ex4TMI.toOrderedAlgebra asgn t (Fin.mk 0 (by omega)))
           (eval ex4TMI.toOrderedAlgebra asgn s (Fin.mk 1 (by omega)) +
            eval ex4TMI.toOrderedAlgebra asgn t (Fin.mk 1 (by omega)) + 1) := by
  rw [MatrixInterp.eval_app_eq]
  have hml : ex4TMI.matList .op = [mat2 1 1 0 1, mat2 1 0 0 1] := rfl
  rw [hml]; funext i; cases i with | mk iv hi =>
    match iv with
    | 0 | 1 =>
      simp only [List.map_cons, List.map_nil, evalMatList, vecAdd, vecZero, matVec,
        finSum_two, mat2, vec2, ex4TMI]; omega

/-- **Example 4 Compatibility:** `ex4TMI` strictly orients `(x o y) o z -> x o (y o z)`. -/
theorem ex4_tmi_compat : MatrixCompat ex4TMI ex4TRS := by
  intro rl hrl; subst hrl; intro asgn
  simp only [ex4Rule, ex4TMI_eval_op, eval_var]
  refine And.intro (by simp [vec2]; omega) ?_
  intro i; cases i with | mk iv hi => match iv with | 0 | 1 => simp [vec2]; omega

/-- **Example 4 Derivational Complexity:** associativity is terminating with quadratic
derivational complexity `O(n^2)`. -/
theorem ex4_dc_quadratic :
    TerminatingWF ex4Ar ex4TRS /\ exists C : Nat, DerivCompLe ex4Ar ex4TRS (fun n => C * n ^ 2) :=
  theorem6_tmi_poly_derivational_complexity ex4TMI ex4TMI_isTMI ex4Bounded ex4_tmi_compat

/-! ### Example 7: Three-Rule Unary TRS (Dimension 3, Cubic) -/

/-- Unary signature `{a, b, c}` for Example 7 (p. 308). -/
inductive Ex7Sym : Type where | a : Ex7Sym | b : Ex7Sym | c : Ex7Sym deriving DecidableEq

/-- All symbols in Example 7 are unary. -/
def ex7Ar : Ex7Sym -> Nat := fun _ => 1

/-- Example 7 TRS: `{ a(b(x)) -> b(a(x)), c(a(x)) -> b(c(x)), c(b(x)) -> a(c(x)) }`. -/
def ex7TRS : TRS Ex7Sym Nat := fun rl =>
  rl = { lhs := .app .a [.app .b [.var 0]], rhs := .app .b [.app .a [.var 0]] } \/
  rl = { lhs := .app .c [.app .a [.var 0]], rhs := .app .b [.app .c [.var 0]] } \/
  rl = { lhs := .app .c [.app .b [.var 0]], rhs := .app .a [.app .c [.var 0]] }

/-- Three-dimensional triangular matrix interpretation of Example 7 (p. 308). -/
def ex7TMI : MatrixInterp Ex7Sym ex7Ar 3 (by omega) where
  mat := fun f _ => match f with
    | .a => mat3 1 0 1 0 1 1 0 0 1
    | .b => mat3 1 0 0 0 1 1 0 0 1
    | .c => mat3 1 1 3 0 1 0 0 0 1
  const := fun f => match f with | .a => vec3 0 0 1 | .b => vec3 0 0 1 | .c => vec3 1 0 0
  topLeft_pos := fun f _ => by cases f <;> exact Nat.le_refl 1

/-- `ex7TMI` is upper triangular (Definition 3). -/
theorem ex7TMI_isTMI : ex7TMI.IsTMI := by
  intro f _
  cases f <;>
    exact isUpperTriangular_mat3 rfl rfl rfl (Nat.le_refl 1) (Nat.le_refl 1) (Nat.le_refl 1)

/-- Uniform coefficient bound for `ex7TMI`. -/
def ex7Bounded : BoundedMatrixInterp ex7TMI :=
  boundedMatrixInterp_of_finiteSig ex7TMI [.a, .b, .c] (fun f => by cases f <;> simp)

/-- Closed-form evaluation of `a`, `b`, and `c` under `ex7TMI`. -/
theorem ex7TMI_eval_sym (asgn : Nat -> Vec 3) (t : Term Ex7Sym Nat) :
    let v := eval ex7TMI.toOrderedAlgebra asgn t
    let v0 := v (Fin.mk 0 (by omega))
    let v1 := v (Fin.mk 1 (by omega))
    let v2 := v (Fin.mk 2 (by omega))
    (eval ex7TMI.toOrderedAlgebra asgn (.app .a [t]) = vec3 (v0 + v2) (v1 + v2) (v2 + 1)) /\
    (eval ex7TMI.toOrderedAlgebra asgn (.app .b [t]) = vec3 v0 (v1 + v2) (v2 + 1)) /\
    (eval ex7TMI.toOrderedAlgebra asgn (.app .c [t]) = vec3 (v0 + v1 + 3 * v2 + 1) v1 v2) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . rw [MatrixInterp.eval_app_eq]
    have hml : ex7TMI.matList .a = [mat3 1 0 1 0 1 1 0 0 1] := rfl
    rw [hml]; funext i; cases i with | mk iv hi =>
      match iv with
      | 0 | 1 | 2 =>
        simp only [List.map_cons, List.map_nil, evalMatList, vecAdd, vecZero, matVec,
          finSum_three, mat3, vec3, ex7TMI]; omega
  . rw [MatrixInterp.eval_app_eq]
    have hml : ex7TMI.matList .b = [mat3 1 0 0 0 1 1 0 0 1] := rfl
    rw [hml]; funext i; cases i with | mk iv hi =>
      match iv with
      | 0 | 1 | 2 =>
        simp only [List.map_cons, List.map_nil, evalMatList, vecAdd, vecZero, matVec,
          finSum_three, mat3, vec3, ex7TMI]; omega
  . rw [MatrixInterp.eval_app_eq]
    have hml : ex7TMI.matList .c = [mat3 1 1 3 0 1 0 0 0 1] := rfl
    rw [hml]; funext i; cases i with | mk iv hi =>
      match iv with
      | 0 | 1 | 2 =>
        simp only [List.map_cons, List.map_nil, evalMatList, vecAdd, vecZero, matVec,
          finSum_three, mat3, vec3, ex7TMI]; omega

/-- **Example 7 Compatibility:** `ex7TMI` strictly orients all three rules of `R_1`. -/
theorem ex7_tmi_compat : MatrixCompat ex7TMI ex7TRS := by
  intro rl hrl; rcases hrl with rfl | rfl | rfl
  . intro asgn
    rw [(ex7TMI_eval_sym asgn _).1, (ex7TMI_eval_sym asgn _).2.1,
      (ex7TMI_eval_sym asgn _).2.1, (ex7TMI_eval_sym asgn _).1]
    refine And.intro (by simp [vec3]) ?_
    intro i; cases i with | mk iv hi => match iv with | 0 | 1 | 2 => simp [vec3]
  . intro asgn
    rw [(ex7TMI_eval_sym asgn _).2.2, (ex7TMI_eval_sym asgn _).1,
      (ex7TMI_eval_sym asgn _).2.1, (ex7TMI_eval_sym asgn _).2.2]
    refine And.intro (by simp [vec3]; omega) ?_
    intro i; cases i with | mk iv hi => match iv with | 0 | 1 | 2 => simp [vec3]; try omega
  . intro asgn
    rw [(ex7TMI_eval_sym asgn _).2.2, (ex7TMI_eval_sym asgn _).2.1,
      (ex7TMI_eval_sym asgn _).1, (ex7TMI_eval_sym asgn _).2.2]
    refine And.intro (by simp [vec3]; omega) ?_
    intro i; cases i with | mk iv hi => match iv with | 0 | 1 | 2 => simp [vec3]; try omega

/-- **Example 7 Derivational Complexity:** `R_1` is terminating with cubic derivational
complexity `O(n^3)`. -/
theorem ex7_dc_cubic :
    TerminatingWF ex7Ar ex7TRS /\ exists C : Nat, DerivCompLe ex7Ar ex7TRS (fun n => C * n ^ 3) :=
  theorem6_tmi_poly_derivational_complexity ex7TMI ex7TMI_isTMI ex7Bounded ex7_tmi_compat

/-! ### Example 8: Six-Rule Steinbach-Kuehler TRS (Dimension 4, Quartic) -/

/-- Signature `{op, nil, f, g}` for Example 8 (p. 309). -/
inductive Ex8Sym : Type where | op | nil | f | g deriving DecidableEq

/-- Arity map for `Ex8Sym` (`op` binary, `nil` constant, `f` and `g` unary). -/
def ex8Ar : Ex8Sym -> Nat | .op => 2 | .nil => 0 | .f => 1 | .g => 1

/-- Six-rule TRS `R_4` of Example 8 (p. 309; Steinbach-Kuehler Example 4.30). -/
def ex8TRS : TRS Ex8Sym Nat := fun rl =>
  rl = { lhs := .app .f [.app .nil []], rhs := .app .nil [] } \/
  rl = { lhs := .app .f [.app .op [.app .nil [], .var 1]],
         rhs := .app .op [.app .nil [], .app .f [.var 1]] } \/
  rl = { lhs := .app .f [.app .op [.app .op [.var 0, .var 1], .var 2]],
         rhs := .app .f [.app .op [.var 0, .app .op [.var 1, .var 2]]] } \/
  rl = { lhs := .app .g [.app .nil []], rhs := .app .nil [] } \/
  rl = { lhs := .app .g [.app .op [.var 0, .app .nil []]],
         rhs := .app .op [.app .g [.var 0], .app .nil []] } \/
  rl = { lhs := .app .g [.app .op [.var 0, .app .op [.var 1, .var 2]]],
         rhs := .app .g [.app .op [.app .op [.var 0, .var 1], .var 2]] }

/-- Four-dimensional triangular matrix interpretation of Example 8 (p. 309). -/
def ex8TMI : MatrixInterp Ex8Sym ex8Ar 4 (by omega) where
  mat := fun sym i => match sym, i.val with
    | .op, 0 => mat4 1 0 0 0 0 1 0 0 0 0 0 1 0 0 0 1
    | .op, _ => mat4 1 0 0 0 0 0 0 1 0 0 1 0 0 0 0 1
    | .f, _  => mat4 1 0 1 0 0 0 0 1 0 0 1 0 0 0 0 1
    | .g, _  => mat4 1 1 0 0 0 0 0 1 0 0 0 1 0 0 0 1
    | .nil, _ => mat4 1 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1
  const := fun sym => match sym with
    | .op => vec4 0 0 0 1 | .nil => vec4 0 1 1 1 | .f => vec4 0 1 0 0 | .g => vec4 1 0 1 0
  topLeft_pos := fun sym i => by
    cases sym with
    | op => cases i with | mk v hv => match v with | 0 => exact Nat.le_refl 1 | 1 => exact Nat.le_refl 1
    | f => exact Nat.le_refl 1
    | g => exact Nat.le_refl 1
    | nil => exact absurd i.isLt (Nat.not_lt_zero _)

/-- `ex8TMI` is upper triangular (Definition 3). -/
theorem ex8TMI_isTMI : ex8TMI.IsTMI := by
  intro sym i
  cases sym with
  | op =>
    cases i with | mk v hv =>
      match v with
      | 0 =>
        exact isUpperTriangular_mat4 rfl rfl rfl rfl rfl rfl
          (Nat.le_refl 1) (Nat.le_refl 1) (Nat.zero_le 1) (Nat.le_refl 1)
      | 1 =>
        exact isUpperTriangular_mat4 rfl rfl rfl rfl rfl rfl
          (Nat.le_refl 1) (Nat.zero_le 1) (Nat.le_refl 1) (Nat.le_refl 1)
  | f =>
    exact isUpperTriangular_mat4 rfl rfl rfl rfl rfl rfl
      (Nat.le_refl 1) (Nat.zero_le 1) (Nat.le_refl 1) (Nat.le_refl 1)
  | g =>
    exact isUpperTriangular_mat4 rfl rfl rfl rfl rfl rfl
      (Nat.le_refl 1) (Nat.zero_le 1) (Nat.zero_le 1) (Nat.le_refl 1)
  | nil => exact absurd i.isLt (Nat.not_lt_zero _)

/-- Uniform coefficient bound for `ex8TMI`. -/
def ex8Bounded : BoundedMatrixInterp ex8TMI :=
  boundedMatrixInterp_of_finiteSig ex8TMI [.op, .nil, .f, .g] (fun s => by cases s <;> simp)

/-- Closed-form evaluation of `nil` under `ex8TMI`. -/
theorem ex8TMI_eval_nil (asgn : Nat -> Vec 4) :
    eval ex8TMI.toOrderedAlgebra asgn (.app .nil []) = vec4 0 1 1 1 := by
  rw [MatrixInterp.eval_app_eq]
  have hml : ex8TMI.matList .nil = [] := rfl
  rw [hml]; funext i; cases i with | mk iv hi =>
    match iv with
    | 0 | 1 | 2 | 3 => simp [evalMatList, vecAdd, vecZero, ex8TMI, vec4]

/-- Closed-form evaluation of `op` under `ex8TMI`. -/
theorem ex8TMI_eval_op (asgn : Nat -> Vec 4) (s t : Term Ex8Sym Nat) :
    let u := eval ex8TMI.toOrderedAlgebra asgn s
    let v := eval ex8TMI.toOrderedAlgebra asgn t
    eval ex8TMI.toOrderedAlgebra asgn (.app .op [s, t]) =
      vec4 (u (Fin.mk 0 (by omega)) + v (Fin.mk 0 (by omega)))
           (u (Fin.mk 1 (by omega)) + v (Fin.mk 3 (by omega)))
           (u (Fin.mk 3 (by omega)) + v (Fin.mk 2 (by omega)))
           (u (Fin.mk 3 (by omega)) + v (Fin.mk 3 (by omega)) + 1) := by
  rw [MatrixInterp.eval_app_eq]
  have hml : ex8TMI.matList .op =
      [mat4 1 0 0 0 0 1 0 0 0 0 0 1 0 0 0 1, mat4 1 0 0 0 0 0 0 1 0 0 1 0 0 0 0 1] := rfl
  rw [hml]; funext i; cases i with | mk iv hi =>
    match iv with
    | 0 | 1 | 2 | 3 =>
      simp only [List.map_cons, List.map_nil, evalMatList, vecAdd, vecZero, matVec,
        finSum_four, mat4, vec4, ex8TMI]; omega

/-- Closed-form evaluation of `f` under `ex8TMI`. -/
theorem ex8TMI_eval_f (asgn : Nat -> Vec 4) (t : Term Ex8Sym Nat) :
    let u := eval ex8TMI.toOrderedAlgebra asgn t
    eval ex8TMI.toOrderedAlgebra asgn (.app .f [t]) =
      vec4 (u (Fin.mk 0 (by omega)) + u (Fin.mk 2 (by omega)))
           (u (Fin.mk 3 (by omega)) + 1)
           (u (Fin.mk 2 (by omega)))
           (u (Fin.mk 3 (by omega))) := by
  rw [MatrixInterp.eval_app_eq]
  have hml : ex8TMI.matList .f = [mat4 1 0 1 0 0 0 0 1 0 0 1 0 0 0 0 1] := rfl
  rw [hml]; funext i; cases i with | mk iv hi =>
    match iv with
    | 0 | 1 | 2 | 3 =>
      simp only [List.map_cons, List.map_nil, evalMatList, vecAdd, vecZero, matVec,
        finSum_four, mat4, vec4, ex8TMI]; omega

/-- Closed-form evaluation of `g` under `ex8TMI`. -/
theorem ex8TMI_eval_g (asgn : Nat -> Vec 4) (t : Term Ex8Sym Nat) :
    let u := eval ex8TMI.toOrderedAlgebra asgn t
    eval ex8TMI.toOrderedAlgebra asgn (.app .g [t]) =
      vec4 (u (Fin.mk 0 (by omega)) + u (Fin.mk 1 (by omega)) + 1)
           (u (Fin.mk 3 (by omega)))
           (u (Fin.mk 3 (by omega)) + 1)
           (u (Fin.mk 3 (by omega))) := by
  rw [MatrixInterp.eval_app_eq]
  have hml : ex8TMI.matList .g = [mat4 1 1 0 0 0 0 0 1 0 0 0 1 0 0 0 1] := rfl
  rw [hml]; funext i; cases i with | mk iv hi =>
    match iv with
    | 0 | 1 | 2 | 3 =>
      simp only [List.map_cons, List.map_nil, evalMatList, vecAdd, vecZero, matVec,
        finSum_four, mat4, vec4, ex8TMI]; omega

/-- **Example 8 Compatibility:** `ex8TMI` strictly orients all six rules of `R_4`. -/
theorem ex8_tmi_compat : MatrixCompat ex8TMI ex8TRS := by
  intro rl hrl; rcases hrl with rfl | rfl | rfl | rfl | rfl | rfl
  . intro asgn; simp only [ex8TMI_eval_f, ex8TMI_eval_nil]
    refine And.intro (by simp [vec4]) ?_
    intro i; cases i with | mk iv hi => match iv with | 0 | 1 | 2 | 3 => simp [vec4]
  . intro asgn; simp only [ex8TMI_eval_f, ex8TMI_eval_op, ex8TMI_eval_nil, eval_var]
    refine And.intro (by simp [vec4]; try omega) ?_
    intro i; cases i with | mk iv hi => match iv with | 0 | 1 | 2 | 3 => simp [vec4]; try omega
  . intro asgn; simp only [ex8TMI_eval_f, ex8TMI_eval_op, eval_var]
    refine And.intro (by simp [vec4]; try omega) ?_
    intro i; cases i with | mk iv hi => match iv with | 0 | 1 | 2 | 3 => simp [vec4]; try omega
  . intro asgn; simp only [ex8TMI_eval_g, ex8TMI_eval_nil]
    refine And.intro (by simp [vec4]) ?_
    intro i; cases i with | mk iv hi => match iv with | 0 | 1 | 2 | 3 => simp [vec4]
  . intro asgn; simp only [ex8TMI_eval_g, ex8TMI_eval_op, ex8TMI_eval_nil, eval_var]
    refine And.intro (by simp [vec4]; try omega) ?_
    intro i; cases i with | mk iv hi => match iv with | 0 | 1 | 2 | 3 => simp [vec4]; try omega
  . intro asgn; simp only [ex8TMI_eval_g, ex8TMI_eval_op, eval_var]
    refine And.intro (by simp [vec4]; try omega) ?_
    intro i; cases i with | mk iv hi => match iv with | 0 | 1 | 2 | 3 => simp [vec4]; try omega

/-- **Example 8 Derivational Complexity:** `R_4` is terminating with quartic derivational
complexity `O(n^4)`. -/
theorem ex8_dc_quartic :
    TerminatingWF ex8Ar ex8TRS /\ exists C : Nat, DerivCompLe ex8Ar ex8TRS (fun n => C * n ^ 4) :=
  theorem6_tmi_poly_derivational_complexity ex8TMI ex8TMI_isTMI ex8Bounded ex8_tmi_compat

end PNP.MoserSW08MatrixAndTMICore
