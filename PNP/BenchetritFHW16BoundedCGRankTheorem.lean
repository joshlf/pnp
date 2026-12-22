/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BenchetritFHW16NotchGapAndProp7Core

/-!
# Bounded Zero-One Chvatal-Gomory Rank: Hadamard, Lemma 9, Theorems 1 & 12, and Corollaries

This module completes the core upper-bound and classification theorems of
Yohann Benchetrit, Samuel Fiorini, Tony Huynh, and Stefan Weltge, *"Characterizing Polytopes in
the 0/1-Cube with Bounded Chvatal-Gomory Rank"* (*Mathematics of Operations Research*
43(3):718-725, 2018, `doi:10.1287/moor.2017.0880`; `arXiv:1611.06593v3`), importing only
`PNP.BenchetritFHW16NotchGapAndProp7Core` (zero direct Mathlib imports, zero `Real`).

## Main Components

1. **Pure-`Rat` Hadamard Inequality and Lemma 9 (`Section 1`):**
   - Column Gram-Schmidt orthogonalization over `Rat`, `hadamard_det_sq_le_prod_col_sq`, pure-`Nat`
     bound `det_natAbs_le_sqrt_pow_of_neg_one_zero_one`, hypercube clique subdivisions
     `HasCubeSubdivision`, and `lemma9_notch_and_gap_of_no_subdivision`.
2. **Theorem 1, Corollary 2, Unconditional Proposition 3 & Corollary 8, and Corollary 11 (`Section 2`):**
   - Inductive signed-inequality validity `theorem1_signed_ineq_valid` with explicit rational
     scaling `eps = 1 / (k * delta)`, full-cube case (`chvatalRank R = 0`), proper-subset
     `theorem1_bounded_cg_rank` (`chvatalRank R <= notch S + gap S - 1`), `cor2_no_subdivision_cg_rank_bound`,
     unconditional `prop3_rank_ge_notch_sub_one`, unconditional `cor8_rank_lower_bound`, and
     `cor11_approx_integer_hull`.
3. **Repaired Theorem 12 (`S.Nonempty`) and Corollary 13 (`Section 3`):**
   - `0/1`-spanned coefficient clamp `w i <= 1` plus clamping dominance, direct `v_gamma`
     perturbation proof of the notch-`<= 3` classification `(5)-(9)` (with sharpened multiplicity
     thresholds `|I_2| >= 2` in `(8)` and `|I_3| >= 3` plus `|I_2| >= 4 \/ |I_4| >= 1` in `(9)`),
     `gap S <= 6`, `cor13_notch3_cg_rank_le_eight`, Cornuejols-Lee `cor13_no_k4_cg_rank_le_four`,
     `theorem12_form9_min_dim_seven`, and strict generalization witness `suppGe3Set`.
-/

set_option autoImplicit false

namespace PNP.BenchetritFHW16

open PNP.RationalPolyhedronBitSizeCore
open PNP.FMP18TwoLevelConfigAndSimplicialCore
open scoped Pointwise

/-! ## Section 1: Pure-Rat Hadamard Inequality and Lemma 9 (K_(t+2)-Subdivision Bound) -/

section HadamardAndLemma9

/-- Dot product of a rational vector with itself is nonnegative. -/
theorem dotProduct_self_nonneg {k : Nat} (v : Fin k -> Rat) : 0 <= dotProduct v v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- A rational vector with `dotProduct v v = 0` is identically zero. -/
theorem eq_zero_of_dotProduct_self_eq_zero {k : Nat} {v : Fin k -> Rat} (h : dotProduct v v = 0) :
    v = 0 := by
  funext i
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun j : Fin k => v j * v j) (fun j _ => mul_self_nonneg (v j))).mp h i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hterm

/-- Projection coefficient `dotProduct u col / dotProduct u u` (or `0` when `dotProduct u u = 0`). -/
def projCoeff {k : Nat} (u col : Fin k -> Rat) : Rat :=
  if dotProduct u u = 0 then 0 else dotProduct u col / dotProduct u u

/-- Structurally recursive Gram-Schmidt column basis for a `k x k` rational matrix `M`. -/
def gsBasis {k : Nat} (M : Matrix (Fin k) (Fin k) Rat) : Nat -> Nat -> Fin k -> Rat
  | 0 => fun _ _ => 0
  | m + 1 =>
    let prev := gsBasis M m
    fun r =>
      if r < m then prev r
      else if r = m then
        if hm : m < k then
          let col : Fin k -> Rat := fun i => M i (Fin.mk m hm)
          fun i => col i - Finset.sum (Finset.range m) (fun s => projCoeff (prev s) col * prev s i)
        else 0
      else 0

/-- The `j`-th Gram-Schmidt orthogonalized column of `M`. -/
def gsCol {k : Nat} (M : Matrix (Fin k) (Fin k) Rat) (j : Nat) : Fin k -> Rat :=
  gsBasis M (j + 1) j

/-- Stability of `gsBasis M m r` for `r < m`. -/
theorem gsBasis_eq_gsCol {k : Nat} (M : Matrix (Fin k) (Fin k) Rat) :
    forall (m r : Nat), r < m -> gsBasis M m r = gsCol M r := by
  intro m; induction m with
  | zero => intro r hr; omega
  | succ m ih =>
    intro r hr
    by_cases hrm : r < m
    . have h1 : gsBasis M (m + 1) r = gsBasis M m r := by
        show (if r < m then gsBasis M m r else _) = gsBasis M m r
        simp [hrm]
      rw [h1, ih r hrm]
    . have hreq : r = m := by omega
      subst hreq; rfl

/-- Explicit recurrence equation for `gsCol M j` when `j < k`. -/
theorem gsCol_eq {k : Nat} (M : Matrix (Fin k) (Fin k) Rat) {j : Nat} (hj : j < k) (i : Fin k) :
    gsCol M j i = M i (Fin.mk j hj) -
      Finset.sum (Finset.range j) (fun s => projCoeff (gsCol M s) (fun t => M t (Fin.mk j hj)) * gsCol M s i) := by
  have h1 : gsCol M j i = M i (Fin.mk j hj) -
      Finset.sum (Finset.range j)
        (fun s => projCoeff (gsBasis M j s) (fun t => M t (Fin.mk j hj)) * gsBasis M j s i) := by
    show (if j < j then gsBasis M j j else if j = j then if h : j < k then _ else 0 else 0) i = _
    simp [hj]
  rw [h1]; congr 1
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [gsBasis_eq_gsCol M j s (Finset.mem_range.mp hs)]

/-- Pairwise orthogonality of Gram-Schmidt columns `gsCol M r` and `gsCol M j` for `r < j < k`. -/
theorem gsCol_orth {k : Nat} (M : Matrix (Fin k) (Fin k) Rat) :
    forall (j : Nat), j < k -> forall (r : Nat), r < j -> dotProduct (gsCol M r) (gsCol M j) = 0 := by
  intro j; induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj r hrj
    let col : Fin k -> Rat := fun i => M i (Fin.mk j hj)
    have hdot_expand : dotProduct (gsCol M r) (gsCol M j) =
        dotProduct (gsCol M r) col -
        Finset.sum (Finset.range j) (fun s => projCoeff (gsCol M s) col * dotProduct (gsCol M r) (gsCol M s)) := by
      unfold dotProduct
      have h1 : Finset.sum Finset.univ (fun i : Fin k => gsCol M r i * gsCol M j i) =
          Finset.sum Finset.univ (fun i : Fin k => gsCol M r i * col i -
            Finset.sum (Finset.range j) (fun s => projCoeff (gsCol M s) col * (gsCol M r i * gsCol M s i))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [gsCol_eq M hj i, mul_sub, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun s _ => by ring
      rw [h1, Finset.sum_sub_distrib, Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun s _ => by rw [<- Finset.mul_sum]
    rw [hdot_expand]
    have hsum_single : Finset.sum (Finset.range j)
        (fun s => projCoeff (gsCol M s) col * dotProduct (gsCol M r) (gsCol M s)) =
        projCoeff (gsCol M r) col * dotProduct (gsCol M r) (gsCol M r) := by
      rw [Finset.sum_eq_single r]
      . intro s hs hne
        have hsj : s < j := Finset.mem_range.mp hs
        have horth : dotProduct (gsCol M r) (gsCol M s) = 0 := by
          rcases lt_or_gt_of_ne hne with hsr | hrs
          . rw [dotProduct_comm]; exact ih r (by omega) (by omega) s hsr
          . exact ih s hsj (by omega) r hrs
        rw [horth, mul_zero]
      . intro hnot; exact absurd (Finset.mem_range.mpr hrj) hnot
    rw [hsum_single]
    unfold projCoeff
    by_cases hnr : dotProduct (gsCol M r) (gsCol M r) = 0
    . have hz := eq_zero_of_dotProduct_self_eq_zero hnr
      rw [hz, zero_dotProduct]; simp
    . simp only [hnr, ite_false]; field_simp [hnr]; ring

/-- Every Gram-Schmidt column has squared Euclidean norm at most that of the original column. -/
theorem gsCol_norm_le {k : Nat} (M : Matrix (Fin k) (Fin k) Rat) {j : Nat} (hj : j < k) :
    dotProduct (gsCol M j) (gsCol M j) <=
      dotProduct (fun i => M i (Fin.mk j hj)) (fun i => M i (Fin.mk j hj)) := by
  let col : Fin k -> Rat := fun i => M i (Fin.mk j hj)
  let proj : Fin k -> Rat := fun i => Finset.sum (Finset.range j) (fun s => projCoeff (gsCol M s) col * gsCol M s i)
  have hcol : col = gsCol M j + proj := funext fun i => by
    show col i = gsCol M j i + proj i; rw [gsCol_eq M hj i]; dsimp only [col, proj]; ring
  have horth_jp : dotProduct (gsCol M j) proj = 0 := by
    unfold dotProduct; dsimp only [proj]
    have h1 : Finset.sum Finset.univ (fun i : Fin k => gsCol M j i *
        Finset.sum (Finset.range j) (fun s => projCoeff (gsCol M s) col * gsCol M s i)) =
        Finset.sum (Finset.range j) (fun s => projCoeff (gsCol M s) col * dotProduct (gsCol M s) (gsCol M j)) := by
      have h2 : forall i : Fin k, gsCol M j i *
          Finset.sum (Finset.range j) (fun s => projCoeff (gsCol M s) col * gsCol M s i) =
          Finset.sum (Finset.range j) (fun s => projCoeff (gsCol M s) col * (gsCol M s i * gsCol M j i)) :=
        fun i => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      simp_rw [h2]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => by rw [<- Finset.mul_sum]; rfl
    rw [h1]; exact Finset.sum_eq_zero fun s hs => by rw [gsCol_orth M j hj s (Finset.mem_range.mp hs), mul_zero]
  have hexp : dotProduct col col = dotProduct (gsCol M j) (gsCol M j) + dotProduct proj proj := by
    conv_lhs => rw [hcol]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, horth_jp, dotProduct_comm proj (gsCol M j), horth_jp]
    ring
  linarith [dotProduct_self_nonneg proj]

/-- Product monotonicity for nonnegative rational functions over a finite index collection. -/
theorem finset_prod_le_prod_nonneg {iota : Type} [DecidableEq iota] (s : Finset iota)
    (f g : iota -> Rat) (hf : forall i, Membership.mem s i -> 0 <= f i)
    (hfg : forall i, Membership.mem s i -> f i <= g i) :
    Finset.prod s f <= Finset.prod s g := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hpnn : 0 <= Finset.prod s f :=
      Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hih := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj => hfg j (Finset.mem_insert_of_mem hj))
    exact mul_le_mul hfga hih hpnn (le_trans hfa hfga)

/-- Pure-`Rat` Hadamard inequality: `(M.det)^2 <= prod_j ||M_{.,j}||_2^2`. -/
theorem hadamard_det_sq_le_prod_col_sq {k : Nat} (M : Matrix (Fin k) (Fin k) Rat) :
    M.det * M.det <= Finset.prod Finset.univ (fun j : Fin k => dotProduct (fun i => M i j) (fun i => M i j)) := by
  let U : Matrix (Fin k) (Fin k) Rat := Matrix.of fun i j => gsCol M j.1 i
  let R : Matrix (Fin k) (Fin k) Rat := Matrix.of fun r j =>
    if r = j then 1 else if r.1 < j.1 then projCoeff (gsCol M r.1) (fun t => M t j) else 0
  have hMUR : M = U * R := by
    ext i j; simp only [Matrix.mul_apply, U, R, Matrix.of_apply]
    have hsplit : Finset.sum Finset.univ (fun r : Fin k =>
        gsCol M r.1 i * (if r = j then 1 else if r.1 < j.1 then projCoeff (gsCol M r.1) (fun t => M t j) else 0)) =
        gsCol M j.1 i + Finset.sum (Finset.univ.filter fun r : Fin k => r.1 < j.1)
          (fun r => gsCol M r.1 i * projCoeff (gsCol M r.1) (fun t => M t j)) := by
      have hsub : Finset.sum (insert j (Finset.univ.filter fun r : Fin k => r.1 < j.1))
          (fun r : Fin k => gsCol M r.1 i *
            (if r = j then 1 else if r.1 < j.1 then projCoeff (gsCol M r.1) (fun t => M t j) else 0)) =
          Finset.sum Finset.univ (fun r : Fin k => gsCol M r.1 i *
            (if r = j then 1 else if r.1 < j.1 then projCoeff (gsCol M r.1) (fun t => M t j) else 0)) := by
        apply Finset.sum_subset (Finset.subset_univ _); intro r _ hnot
        have h1 : Not (r = j) := fun h => hnot (by rw [h]; exact Finset.mem_insert_self j _)
        have h2 : Not (r.1 < j.1) := fun h =>
          hnot (Finset.mem_insert_of_mem (Finset.mem_filter.mpr (And.intro (Finset.mem_univ r) h)))
        simp [h1, h2]
      rw [<- hsub, Finset.sum_insert (by simp)]
      simp only [ite_true, mul_one]; congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      have hlt : r.1 < j.1 := (Finset.mem_filter.mp hr).2
      have hne : Ne r j := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
      simp [hne, hlt]
    rw [hsplit]
    have hsum_range : Finset.sum (Finset.univ.filter fun r : Fin k => r.1 < j.1)
        (fun r => gsCol M r.1 i * projCoeff (gsCol M r.1) (fun t => M t j)) =
        Finset.sum (Finset.range j.1)
          (fun s => projCoeff (gsCol M s) (fun t => M t j) * gsCol M s i) := by
      refine Finset.sum_bij (fun r _ => r.1) (fun r hr => Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
        (fun a _ b _ h => Fin.ext h)
        (fun s hs => Exists.intro (Fin.mk s (lt_trans (Finset.mem_range.mp hs) j.2))
          (Exists.intro (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (Finset.mem_range.mp hs))) rfl))
        (fun r _ => mul_comm _ _)
    rw [hsum_range, gsCol_eq M j.2 i]; ring
  have hR_tri : R.IsUpperTriangular := by
    intro r j hlt; dsimp only [R]; simp only [Matrix.of_apply]
    have h1 : Not (r = j) := ne_of_gt hlt
    have h2 : Not (r.1 < j.1) := not_lt_of_ge (le_of_lt hlt)
    simp [h1, h2]
  have hR_det : R.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hR_tri]
    exact Finset.prod_eq_one fun j _ => by dsimp only [R]; simp
  have hUtU : Matrix.transpose U * U = Matrix.diagonal (fun j : Fin k => dotProduct (gsCol M j.1) (gsCol M j.1)) := by
    ext r j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, U, Matrix.of_apply]
    by_cases hrj : r = j
    . subst hrj; simp [dotProduct]
    . simp only [hrj, ite_false]
      rcases lt_or_gt_of_ne (fun h => hrj (Fin.ext h)) with hlt | hgt
      . exact gsCol_orth M j.1 j.2 r.1 hlt
      . rw [show Finset.sum Finset.univ (fun i : Fin k => gsCol M r.1 i * gsCol M j.1 i) =
            dotProduct (gsCol M j.1) (gsCol M r.1) from by
              unfold dotProduct; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _]
        exact gsCol_orth M r.1 r.2 j.1 hgt
  have hdet_sq : M.det * M.det = Finset.prod Finset.univ (fun j : Fin k => dotProduct (gsCol M j.1) (gsCol M j.1)) := by
    have hdetU : M.det = U.det := by rw [hMUR, Matrix.det_mul, hR_det, mul_one]
    rw [hdetU]
    calc U.det * U.det = U.transpose.det * U.det := by rw [Matrix.det_transpose]
      _ = (U.transpose * U).det := (Matrix.det_mul U.transpose U).symm
      _ = Finset.prod Finset.univ (fun j : Fin k => dotProduct (gsCol M j.1) (gsCol M j.1)) := by
        rw [hUtU, Matrix.det_diagonal]
  rw [hdet_sq]
  exact finset_prod_le_prod_nonneg Finset.univ _ _
    (fun j _ => dotProduct_self_nonneg (gsCol M j.1)) (fun j _ => gsCol_norm_le M j.2)

/-- Pure-`Nat` Hadamard bound for `{-1, 0, 1}` integer matrices: if `r <= t` and every entry of
`E : Matrix (Fin r) (Fin r) Int` has `natAbs <= 1`, then `E.det.natAbs <= Nat.sqrt (t ^ t)`. -/
theorem det_natAbs_le_sqrt_pow_of_neg_one_zero_one {r t : Nat} (hrt : r <= t)
    (E : Matrix (Fin r) (Fin r) Int) (hE : forall i j : Fin r, (E i j).natAbs <= 1) :
    E.det.natAbs <= Nat.sqrt (t ^ t) := by
  rw [Nat.le_sqrt]
  have hQ := hadamard_det_sq_le_prod_col_sq (intMatrixToRat E)
  rw [det_intMatrixToRat] at hQ
  have hcol_le : forall j : Fin r,
      dotProduct (fun i => intMatrixToRat E i j) (fun i => intMatrixToRat E i j) <= (t : Rat) := by
    intro j; unfold dotProduct intMatrixToRat; simp only [Matrix.map_apply]
    have h1 : Finset.sum Finset.univ (fun i : Fin r => (E i j : Rat) * (E i j : Rat)) <=
        Finset.sum Finset.univ (fun _ : Fin r => (1 : Rat)) := Finset.sum_le_sum fun i _ => by
      have habs : (E i j).natAbs <= 1 := hE i j
      have hbd : -1 <= E i j /\ E i j <= 1 := by omega
      have hsq : E i j * E i j <= 1 := by nlinarith
      exact_mod_cast hsq
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    have hrtQ : (r : Rat) <= (t : Rat) := by exact_mod_cast hrt
    linarith
  have hprod_le : Finset.prod Finset.univ
      (fun j : Fin r => dotProduct (fun i => intMatrixToRat E i j) (fun i => intMatrixToRat E i j)) <=
      ((t ^ r : Nat) : Rat) := by
    have h1 := finset_prod_le_prod_nonneg Finset.univ _ (fun _ => (t : Rat))
      (fun j _ => dotProduct_self_nonneg _) (fun j _ => hcol_le j)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    exact_mod_cast h1
  have hsqZ : E.det * E.det <= (t ^ r : Int) := by exact_mod_cast le_trans hQ hprod_le
  have hsqN : E.det.natAbs * E.det.natAbs <= t ^ r := by
    have h1 : ((E.det.natAbs * E.det.natAbs : Nat) : Int) = E.det * E.det := by
      rw [Nat.cast_mul, Int.natAbs_mul_self']
    have hsqZ' : ((E.det.natAbs * E.det.natAbs : Nat) : Int) <= ((t ^ r : Nat) : Int) := by
      rw [h1]; exact hsqZ
    exact_mod_cast hsqZ'
  by_cases ht0 : t = 0
  . subst ht0; have hr0 : r = 0 := by omega
    subst hr0; exact hsqN
  . exact le_trans hsqN (Nat.pow_le_pow_right (by omega) hrt)

/-- Hypercube adjacency on Boolean vectors: `u` and `v` differ in exactly one coordinate. -/
def cubeAdj {n : Nat} (u v : Fin n -> Bool) : Prop := hammingDist u v = 1

/-- `H[S_bar]` contains a subdivision of the complete graph `K_m`: `m` distinct branch vertices
outside `S` joined pairwise by internally vertex-disjoint `cubeAdj`-paths outside `S`. -/
def HasCubeSubdivision {n : Nat} (S : Set (Fin n -> Rat)) (m : Nat) : Prop :=
  exists (branch : Fin m -> Fin n -> Bool) (intern : Fin m -> Fin m -> List (Fin n -> Bool)),
    Function.Injective branch /\
    (forall a : Fin m, Not (Membership.mem S (boolToRat (branch a)))) /\
    (forall a b : Fin m, a < b ->
      List.IsChain cubeAdj (branch a :: intern a b ++ [branch b]) /\
      (intern a b).Nodup /\
      (forall v, Membership.mem (intern a b) v ->
        Not (Membership.mem S (boolToRat v)) /\ forall c : Fin m, Ne v (branch c))) /\
    (forall a1 b1 a2 b2 : Fin m, a1 < b1 -> a2 < b2 -> Ne (a1, b1) (a2, b2) ->
      List.Disjoint (intern a1 b1) (intern a2 b2))

/-- Coordinate-flip involution on Boolean vectors (matching `flipVec K`). -/
def flipBool {n : Nat} (K : Finset (Fin n)) (u : Fin n -> Bool) : Fin n -> Bool :=
  fun i => if Membership.mem K i then !(u i) else u i

/-- `boolToRat (flipBool K u) = flipVec K (boolToRat u)`. -/
theorem boolToRat_flipBool {n : Nat} (K : Finset (Fin n)) (u : Fin n -> Bool) :
    boolToRat (flipBool K u) = flipVec K (boolToRat u) := by
  funext i; unfold boolToRat flipBool flipVec
  by_cases hK : Membership.mem K i
  . cases hu : u i <;> simp [hK, hu]
  . cases hu : u i <;> simp [hK, hu]

/-- `flipBool K` preserves `hammingDist` and hence `cubeAdj`. -/
theorem hammingDist_flipBool {n : Nat} (K : Finset (Fin n)) (u v : Fin n -> Bool) :
    hammingDist (flipBool K u) (flipBool K v) = hammingDist u v := by
  unfold hammingDist; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold flipBool; by_cases hK : Membership.mem K i
  . simp only [hK, ite_true]; cases u i <;> cases v i <;> simp
  . simp [hK]

/-- `HasCubeSubdivision` is invariant under coordinate flips `flipVec K`. -/
theorem hasCubeSubdivision_flipVec_imp {n m : Nat} (K : Finset (Fin n)) {S : Set (Fin n -> Rat)}
    (h : HasCubeSubdivision S m) : HasCubeSubdivision (flipVec K '' S) m := by
  cases h with | intro br hbr => cases hbr with | intro intern hint =>
    have hflip_inj : Function.Injective (flipBool K) := fun u v huv => funext fun i => by
      have hi := congrFun huv i; unfold flipBool at hi
      by_cases hK : Membership.mem K i
      . simp only [hK, ite_true] at hi; exact Bool.not_inj hi
      . simp only [hK, ite_false] at hi; exact hi
    have hnot_img : forall u : Fin n -> Bool, Not (Membership.mem S (boolToRat u)) ->
        Not (Membership.mem (flipVec K '' S) (boolToRat (flipBool K u))) := fun u hu hm => by
      cases hm with | intro y hy =>
        rw [boolToRat_flipBool] at hy
        have hyeq : y = boolToRat u := (flipVec_bijective K).1 hy.2
        rw [hyeq] at hy; exact hu hy.1
    refine Exists.intro (fun a => flipBool K (br a))
      (Exists.intro (fun a b => (intern a b).map (flipBool K))
        (And.intro (fun a b hab => hint.1 (hflip_inj hab))
          (And.intro (fun a => hnot_img _ (hint.2.1 a)) (And.intro ?_ ?_))))
    . intro a b hab
      have h1 := hint.2.2.1 a b hab
      refine And.intro ?_ (And.intro (h1.2.1.map hflip_inj) ?_)
      . have hmap : (flipBool K (br a) :: (intern a b).map (flipBool K) ++ [flipBool K (br b)]) =
            (br a :: intern a b ++ [br b]).map (flipBool K) := by simp
        rw [hmap]
        have hch_map : forall l : List (Fin n -> Bool), List.IsChain cubeAdj l ->
            List.IsChain cubeAdj (l.map (flipBool K)) := by
          intro l; induction l with
          | nil => intro _; exact List.IsChain.nil
          | cons hd tl ih =>
            cases tl with
            | nil => intro _; exact List.isChain_singleton _
            | cons hd2 tl2 =>
              intro hch; rw [List.isChain_cons_cons] at hch
              simp only [List.map_cons, List.isChain_cons_cons]
              refine And.intro ?_ (ih hch.2)
              unfold cubeAdj; rw [hammingDist_flipBool]; exact hch.1
        exact hch_map _ h1.1
      . intro v hv
        cases List.mem_map.mp hv with | intro w hw =>
          rw [<- hw.2]
          exact And.intro (hnot_img w (h1.2.2 w hw.1).1) (fun c heq => (h1.2.2 w hw.1).2 c (hflip_inj heq))
    . intro a1 b1 a2 b2 h1 h2 hne v hv1 hv2
      cases List.mem_map.mp hv1 with | intro w1 hw1 =>
        cases List.mem_map.mp hv2 with | intro w2 hw2 =>
          have hw : w1 = w2 := hflip_inj (hw1.2.trans hw2.2.symm)
          rw [<- hw] at hw2; exact hint.2.2.2 a1 b1 a2 b2 h1 h2 hne hw1.1 hw2.1

/-- `HasCubeSubdivision (flipVec K '' S) m <-> HasCubeSubdivision S m`. -/
theorem hasCubeSubdivision_flipVec {n m : Nat} (K : Finset (Fin n)) (S : Set (Fin n -> Rat)) :
    HasCubeSubdivision (flipVec K '' S) m <-> HasCubeSubdivision S m :=
  Iff.intro (fun h => by have h2 := hasCubeSubdivision_flipVec_imp K h; rw [flipVec_image_involutive] at h2; exact h2)
    (hasCubeSubdivision_flipVec_imp K)

/-- Reusable star-subdivision builder: if `base`, every 1-flip `flip1 a`, and every 2-flip
`flip2 a b` (`a < b`) along `r` distinct coordinates `idx : Fin r -> Fin n` lie outside `S`, then
`H[S_bar]` contains a subdivision of `K_(r + 1)`. -/
theorem hasCubeSubdivision_of_star_subset {n r : Nat} {S : Set (Fin n -> Rat)}
    (base : Fin n -> Bool) (idx : Fin r -> Fin n) (hinj : Function.Injective idx)
    (h0 : Not (Membership.mem S (boolToRat base)))
    (h1 : forall a : Fin r, Not (Membership.mem S (boolToRat (flipOptBit (some (idx a)) base))))
    (h2 : forall a b : Fin r, a < b ->
      Not (Membership.mem S (boolToRat (flipOptBit (some (idx b)) (flipOptBit (some (idx a)) base))))) :
    HasCubeSubdivision S (r + 1) := by
  let f1 : Fin r -> Fin n -> Bool := fun a => flipOptBit (some (idx a)) base
  let f2 : Fin r -> Fin r -> Fin n -> Bool := fun a b => flipOptBit (some (idx b)) (f1 a)
  have hhd_flip : forall (u : Fin n -> Bool) (k : Fin n), hammingDist u (flipOptBit (some k) u) = 1 := fun u k => by
    unfold hammingDist flipOptBit
    have hfilt : (Finset.univ.filter fun i : Fin n => Ne (u i) (if i = k then !(u i) else u i)) = {k} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hik : i = k
      . subst hik; cases u i <;> simp
      . simp [hik]
    rw [hfilt, Finset.card_singleton]
  have hhd_f2_base : forall (a b : Fin r), Ne a b -> hammingDist base (f2 a b) = 2 := fun a b hab => by
    unfold hammingDist f2 f1 flipOptBit
    have hne : Ne (idx a) (idx b) := fun h => hab (hinj h)
    have hfilt : (Finset.univ.filter fun i : Fin n =>
        Ne (base i) (if i = idx b then !(if i = idx a then !(base i) else base i)
          else if i = idx a then !(base i) else base i)) = {idx a, idx b} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      by_cases hib : i = idx b
      . subst hib; simp only [ite_true, Ne.symm hne, ite_false]; cases base (idx b) <;> simp
      . by_cases hia : i = idx a
        . subst hia; simp only [hib, ite_false, ite_true]; cases base (idx a) <;> simp
        . simp [hib, hia]
    rw [hfilt, Finset.card_pair hne]
  have hf2_comm : forall a b : Fin r, f2 a b = f2 b a := fun a b => funext fun i => by
    unfold f2 f1 flipOptBit
    by_cases h1 : i = idx a
    . subst h1; by_cases h2 : idx a = idx b <;> simp [h2]
    . by_cases h2 : i = idx b
      . subst h2; simp [h1]
      . simp [h1, h2]
  let br : Fin (r + 1) -> Fin n -> Bool := fun k =>
    if hk : k.1 = 0 then base else f1 (Fin.mk (k.1 - 1) (by have := k.2; omega))
  let intern : Fin (r + 1) -> Fin (r + 1) -> List (Fin n -> Bool) := fun a b =>
    if ha : a.1 = 0 then []
    else if hb : b.1 = 0 then []
    else [f2 (Fin.mk (a.1 - 1) (by have := a.2; omega)) (Fin.mk (b.1 - 1) (by have := b.2; omega))]
  have hbr_hd : forall k : Fin (r + 1), hammingDist base (br k) = if k.1 = 0 then 0 else 1 := fun k => by
    dsimp only [br]; by_cases hk : k.1 = 0
    . simp [hk, hammingDist]
    . simp only [hk, dite_false, ite_false]; exact hhd_flip base _
  have hbr_inj : Function.Injective br := by
    intro a b hab
    have hda := hbr_hd a; have hdb := hbr_hd b; rw [hab] at hda
    by_cases ha : a.1 = 0
    . by_cases hb : b.1 = 0
      . exact Fin.ext (by omega)
      . simp [ha, hb] at hda hdb; omega
    . by_cases hb : b.1 = 0
      . simp [ha, hb] at hda hdb; omega
      . dsimp only [br] at hab; simp only [ha, hb, dite_false] at hab
        have heq_idx : idx (Fin.mk (a.1 - 1) (by have := a.2; omega)) =
            idx (Fin.mk (b.1 - 1) (by have := b.2; omega)) := by
          by_contra hne
          have hval := congrFun hab (idx (Fin.mk (a.1 - 1) (by have := a.2; omega)))
          unfold f1 flipOptBit at hval; simp only [ite_true, hne, ite_false] at hval
          cases h : base (idx (Fin.mk (a.1 - 1) (by have := a.2; omega))) <;> simp [h] at hval
        have hfin := hinj heq_idx
        have hv := congrArg Fin.val hfin; dsimp at hv; exact Fin.ext (by omega)
  refine Exists.intro br (Exists.intro intern (And.intro hbr_inj (And.intro ?_ (And.intro ?_ ?_))))
  . intro a; dsimp only [br]; by_cases ha : a.1 = 0
    . simp only [ha, dite_true]; exact h0
    . simp only [ha, dite_false]; exact h1 _
  . intro a b hab
    have hbne : Ne b.1 0 := by have : a.1 < b.1 := hab; omega
    dsimp only [intern]; by_cases ha : a.1 = 0
    . simp only [ha, dite_true]
      refine And.intro ?_ (And.intro List.nodup_nil (fun _ hm => False.elim (List.not_mem_nil hm)))
      change List.IsChain cubeAdj [br a, br b]
      rw [List.isChain_cons_cons]
      refine And.intro ?_ (List.isChain_singleton _)
      dsimp only [br]; simp only [ha, hbne, dite_true, dite_false]; exact hhd_flip base _
    . simp only [ha, hbne, dite_false, List.cons_append, List.nil_append]
      let a' : Fin r := Fin.mk (a.1 - 1) (by have := a.2; omega)
      let b' : Fin r := Fin.mk (b.1 - 1) (by have := b.2; omega)
      have hab' : a' < b' := by change a.1 - 1 < b.1 - 1; have : a.1 < b.1 := hab; omega
      refine And.intro ?_ (And.intro (List.nodup_singleton _) ?_)
      . rw [List.isChain_cons_cons, List.isChain_cons_cons]
        dsimp only [br]; simp only [ha, hbne, dite_false]
        refine And.intro (hhd_flip (f1 a') (idx b')) (And.intro ?_ (List.isChain_singleton _))
        rw [hf2_comm a' b']; unfold cubeAdj; rw [hammingDist_comm]; exact hhd_flip (f1 b') (idx a')
      . intro v hv; rw [List.mem_singleton] at hv; rw [hv]
        refine And.intro (h2 a' b' hab') fun c heq => ?_
        have hd1 : hammingDist base (f2 a' b') = 2 := hhd_f2_base a' b' (ne_of_lt hab')
        have hd2 := hbr_hd c; rw [<- heq] at hd2
        change hammingDist base (f2 a' b') = if c.1 = 0 then 0 else 1 at hd2
        rw [hd1] at hd2
        by_cases hc : c.1 = 0 <;> simp [hc] at hd2
  . intro a1 b1 a2 b2 h1lt h2lt hne v hv1 hv2
    dsimp only [intern] at hv1 hv2
    have hb1 : Ne b1.1 0 := by have : a1.1 < b1.1 := h1lt; omega
    have hb2 : Ne b2.1 0 := by have : a2.1 < b2.1 := h2lt; omega
    by_cases ha1 : a1.1 = 0
    . simp [ha1] at hv1
    . by_cases ha2 : a2.1 = 0
      . simp [ha2] at hv2
      . simp only [ha1, hb1, ha2, hb2, dite_false, List.mem_singleton] at hv1 hv2
        have heq := hv1.symm.trans hv2
        let p1 : Fin r := Fin.mk (a1.1 - 1) (by have := a1.2; omega)
        let q1 : Fin r := Fin.mk (b1.1 - 1) (by have := b1.2; omega)
        let p2 : Fin r := Fin.mk (a2.1 - 1) (by have := a2.2; omega)
        let q2 : Fin r := Fin.mk (b2.1 - 1) (by have := b2.2; omega)
        have hpq1 : p1 < q1 := by change a1.1 - 1 < b1.1 - 1; have : a1.1 < b1.1 := h1lt; omega
        have hpq2 : p2 < q2 := by change a2.1 - 1 < b2.1 - 1; have : a2.1 < b2.1 := h2lt; omega
        have hdiff_set : ({idx p1, idx q1} : Finset (Fin n)) = {idx p2, idx q2} := by
          ext i
          have hiff : forall (p q : Fin r), Ne p q ->
              (Ne (base i) (f2 p q i) <-> Membership.mem ({idx p, idx q} : Finset (Fin n)) i) := fun p q hpq => by
            unfold f2 f1 flipOptBit; simp only [Finset.mem_insert, Finset.mem_singleton]
            have hni : Ne (idx p) (idx q) := fun h => hpq (hinj h)
            by_cases hiq : i = idx q
            . subst hiq; simp only [ite_true, Ne.symm hni, ite_false, or_true, iff_true]; cases base (idx q) <;> simp
            . by_cases hip : i = idx p
              . subst hip; simp only [hiq, ite_false, ite_true, true_or, iff_true]; cases base (idx p) <;> simp
              . simp [hiq, hip]
          rw [<- hiff p1 q1 (ne_of_lt hpq1), <- hiff p2 q2 (ne_of_lt hpq2), heq]
        have hp1_in : Membership.mem ({idx p2, idx q2} : Finset (Fin n)) (idx p1) := by
          rw [<- hdiff_set]; exact Finset.mem_insert_self _ _
        have hq1_in : Membership.mem ({idx p2, idx q2} : Finset (Fin n)) (idx q1) := by
          rw [<- hdiff_set]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rcases Finset.mem_insert.mp hp1_in with hpp | hpq
        . have hp_eq : p1 = p2 := hinj hpp
          rcases Finset.mem_insert.mp hq1_in with hqp | hqq
          . have := hinj hqp; rw [hp_eq] at hpq1; rw [this] at hpq1; exact lt_irrefl _ hpq1
          . have hq_eq : q1 = q2 := hinj (Finset.mem_singleton.mp hqq)
            have ha_eq : a1 = a2 := Fin.ext (by have := congrArg Fin.val hp_eq; dsimp [p1, p2] at this; omega)
            have hb_eq : b1 = b2 := Fin.ext (by have := congrArg Fin.val hq_eq; dsimp [q1, q2] at this; omega)
            exact hne (by rw [ha_eq, hb_eq])
        . have hpq_eq : p1 = q2 := hinj (Finset.mem_singleton.mp hpq)
          rcases Finset.mem_insert.mp hq1_in with hqp | hqq
          . have hqp_eq : q1 = p2 := hinj hqp
            have : q2 < p2 := by rw [<- hpq_eq, <- hqp_eq]; exact hpq1
            exact lt_asymm hpq2 this
          . have hqq_eq : q1 = q2 := hinj (Finset.mem_singleton.mp hqq)
            rw [hpq_eq, hqq_eq] at hpq1; exact lt_irrefl _ hpq1

/-- Lemma 9 (Part 1): if `H[S_bar]` avoids a `K_(t+2)`-subdivision, then `notch S <= t + 1`. -/
theorem lemma9_notch_le_of_no_subdivision {n t : Nat} {S : Set (Fin n -> Rat)}
    (hno : Not (HasCubeSubdivision S (t + 2))) : notch S <= t + 1 := by
  classical
  by_contra hgt
  have hnot_hn : Not (HasNotchLe S (t + 1)) := fun h => hgt (notch_le_of_hasNotchLe h)
  have hex : exists I J : Finset (Fin n), Disjoint I J /\ n - (I.card + J.card) = t + 1 /\
      Inter.inter (cubeFace I J) S = EmptyCollection.emptyCollection := by
    by_contra hall; apply hnot_hn; intro I J hdisj hdim; by_contra hemp
    apply hall; refine Exists.intro I (Exists.intro J (And.intro hdisj (And.intro hdim ?_)))
    ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx; exact hemp (Exists.intro x hx)
  cases hex with | intro I hI => cases hI with | intro J hJ =>
    let Free := Finset.univ \ (Union.union I J)
    have hFc : Free.card = t + 1 := by
      dsimp only [Free]; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_union_of_disjoint hJ.1]; exact hJ.2.1
    let e : Equiv (Fin (t + 1)) {k : Fin n // Membership.mem Free k} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hFc])).symm
    let base : Fin n -> Bool := fun k => decide (Membership.mem J k)
    have hnot_in : forall u : Fin n -> Bool,
        (forall i, Membership.mem I i -> u i = false) ->
        (forall j, Membership.mem J j -> u j = true) ->
        Not (Membership.mem S (boolToRat u)) := fun u huI huJ huS => by
      have hf : Membership.mem (cubeFace I J) (boolToRat u) :=
        And.intro (cubeVertices_subset_unitCube n (boolToRat_mem_cubeVertices u))
          (And.intro (fun i hi => by unfold boolToRat; simp [huI i hi])
            (fun j hj => by unfold boolToRat; simp [huJ j hj]))
      have hm : Membership.mem (Inter.inter (cubeFace I J) S) (boolToRat u) := And.intro hf huS
      rw [hJ.2.2] at hm; exact hm
    have hfree_notI : forall a : Fin (t + 1), Not (Membership.mem I (e a).1) := fun a hi =>
      (Finset.mem_sdiff.mp (e a).2).2 (Finset.mem_union_left J hi)
    have hfree_notJ : forall a : Fin (t + 1), Not (Membership.mem J (e a).1) := fun a hj =>
      (Finset.mem_sdiff.mp (e a).2).2 (Finset.mem_union_right I hj)
    apply hno
    refine hasCubeSubdivision_of_star_subset base (fun a => (e a).1)
      (fun a b h => e.injective (Subtype.ext h)) ?_ ?_ ?_
    . exact hnot_in base (fun i hi => by dsimp only [base]; simp [Finset.disjoint_left.mp hJ.1 hi])
        (fun j hj => by dsimp only [base]; simp [hj])
    . intro a; exact hnot_in _
        (fun i hi => by
          unfold flipOptBit; dsimp only [base]
          have hne : Ne i (e a).1 := fun h => hfree_notI a (by rw [<- h]; exact hi)
          simp [hne, Finset.disjoint_left.mp hJ.1 hi])
        (fun j hj => by
          unfold flipOptBit; dsimp only [base]
          have hne : Ne j (e a).1 := fun h => hfree_notJ a (by rw [<- h]; exact hj)
          simp [hne, hj])
    . intro a b _; exact hnot_in _
        (fun i hi => by
          unfold flipOptBit; dsimp only [base]
          have h1 : Ne i (e a).1 := fun h => hfree_notI a (by rw [<- h]; exact hi)
          have h2 : Ne i (e b).1 := fun h => hfree_notI b (by rw [<- h]; exact hi)
          simp [h1, h2, Finset.disjoint_left.mp hJ.1 hi])
        (fun j hj => by
          unfold flipOptBit; dsimp only [base]
          have h1 : Ne j (e a).1 := fun h => hfree_notJ a (by rw [<- h]; exact hj)
          have h2 : Ne j (e b).1 := fun h => hfree_notJ b (by rw [<- h]; exact hj)
          simp [h1, h2, hj])

/-- Lemma 9 (Row-denominator bound): for any nonnegative rational vector `w` with `w . x >= 1` on
`S'` (where `H[S'_bar]` avoids `K_(t+2)`-subdivisions) whose tight `0/1` points uniquely determine
`w`, there exists `1 <= K <= 2 * Nat.sqrt (t ^ t)` such that `K * w i` is a `Nat` for every `i`. -/
theorem lemma9_row_denom_bound {n t : Nat} {S' : Set (Fin n -> Rat)}
    (hno : Not (HasCubeSubdivision S' (t + 2)))
    (w : Fin n -> Rat) (hw_nn : forall i, 0 <= w i)
    (hvalid : forall x, Membership.mem S' x -> (1 : Rat) <= dotProduct w x)
    (huniq : forall u : Fin n -> Rat,
      (forall x, Membership.mem (cubeVertices n) x -> dotProduct w x = 1 -> dotProduct u x = 0) -> u = 0) :
    exists K : Nat, 1 <= K /\ K <= 2 * Nat.sqrt (t ^ t) /\
      forall i : Fin n, exists m : Nat, (m : Rat) = (K : Rat) * w i := by
  classical
  let Ilt := Finset.univ.filter fun i : Fin n => w i < 1 / 2
  let Ieq := Finset.univ.filter fun i : Fin n => w i = 1 / 2
  let Igt := Finset.univ.filter fun i : Fin n => 1 / 2 < w i
  -- Step 1: `Ilt.card <= t`.
  have hIlt_le : Ilt.card <= t := by
    by_contra hgt
    cases Finset.exists_subset_card_eq (by omega : t + 1 <= Ilt.card) with | intro L hL =>
      let eL : Equiv (Fin (t + 1)) {i : Fin n // Membership.mem L i} :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hL.2])).symm
      let z0 : Fin n -> Bool := fun _ => false
      have hnot_lt : forall u : Fin n -> Bool, dotProduct w (boolToRat u) < 1 ->
          Not (Membership.mem S' (boolToRat u)) := fun u hlt hm => by linarith [hvalid _ hm]
      apply hno
      refine hasCubeSubdivision_of_star_subset z0 (fun a => (eL a).1)
        (fun a b h => eL.injective (Subtype.ext h)) ?_ ?_ ?_
      . apply hnot_lt; have h0 : boolToRat z0 = 0 := funext fun _ => rfl; rw [h0, dotProduct_zero]; norm_num
      . intro a; apply hnot_lt
        have hwa : w (eL a).1 < 1 / 2 := (Finset.mem_filter.mp (hL.1 (eL a).2)).2
        have hdot : dotProduct w (boolToRat (flipOptBit (some (eL a).1) z0)) = w (eL a).1 := by
          unfold dotProduct boolToRat flipOptBit; dsimp only [z0]
          rw [Finset.sum_eq_single (eL a).1]
          . simp
          . intro i _ hne; simp [hne]
          . intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hdot]; linarith
      . intro a b hab; apply hnot_lt
        have hwa : w (eL a).1 < 1 / 2 := (Finset.mem_filter.mp (hL.1 (eL a).2)).2
        have hwb : w (eL b).1 < 1 / 2 := (Finset.mem_filter.mp (hL.1 (eL b).2)).2
        have hne : Ne (eL a).1 (eL b).1 := fun h => ne_of_lt hab (eL.injective (Subtype.ext h))
        have hdot : dotProduct w (boolToRat (flipOptBit (some (eL b).1) (flipOptBit (some (eL a).1) z0))) =
            w (eL a).1 + w (eL b).1 := by
          have heq : boolToRat (flipOptBit (some (eL b).1) (flipOptBit (some (eL a).1) z0)) =
              finsetInd {(eL a).1, (eL b).1} := by
            funext i; unfold boolToRat flipOptBit finsetInd; dsimp only [z0]
            by_cases hib : i = (eL b).1
            . subst hib; simp [Ne.symm hne]
            . by_cases hia : i = (eL a).1 <;> simp [hib, hia, ne_of_lt hab]
          rw [heq, dotProduct_finsetInd, Finset.sum_pair hne]
        rw [hdot]; linarith
  -- Step 2: Every `p in Igt` has a tight `0/1` pivot `piv p` with `piv p p = true`.
  have hex_piv : forall p : Fin n, Membership.mem Igt p ->
      exists a : Fin n -> Bool, dotProduct w (boolToRat a) = 1 /\ a p = true := by
    intro p _; by_contra hno_p
    let ep : Fin n -> Rat := fun i => if i = p then 1 else 0
    have hep0 : ep = 0 := huniq ep fun x hx hwx => by
      cases exists_boolToRat_of_mem_cubeVertices hx with | intro a ha =>
        have hap : a p = false := by
          cases h : a p
          . rfl
          . exfalso; exact hno_p (Exists.intro a (And.intro (by rw [ha]; exact hwx) h))
        rw [<- ha]; unfold dotProduct; dsimp only [ep]
        rw [Finset.sum_eq_single p]
        . unfold boolToRat; simp [hap]
        . intro i _ hne; simp [hne]
        . intro hm; exact absurd (Finset.mem_univ p) hm
    have h1 := congrFun hep0 p; dsimp only [ep] at h1; simp at h1
  let piv : Fin n -> Fin n -> Bool := fun p =>
    if hp : Membership.mem Igt p then Classical.choose (hex_piv p hp) else fun _ => false
  have hpiv_spec : forall p, Membership.mem Igt p ->
      dotProduct w (boolToRat (piv p)) = 1 /\ piv p p = true := fun p hp => by
    dsimp only [piv]; simp only [hp, dite_true]; exact Classical.choose_spec (hex_piv p hp)
  -- For any tight `a` (`dotProduct w (boolToRat a) = 1`), characterize `a` on `Igt` and `Ieq`!
  have htight_struct : forall (a : Fin n -> Bool), dotProduct w (boolToRat a) = 1 ->
      (forall p1 p2, Membership.mem Igt p1 -> Membership.mem Igt p2 -> a p1 = true -> a p2 = true -> p1 = p2) /\
      (forall p q, Membership.mem Igt p -> Membership.mem Ieq q -> a p = true -> a q = false) := by
    intro a ha
    have hdot_le : forall (i j : Fin n), Ne i j -> a i = true -> a j = true -> w i + w j <= 1 := fun i j hij hi hj => by
      have hsub : LE.le ({i, j} : Finset (Fin n)) Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r : Fin n => w r * boolToRat a r)
        hsub (fun r _ _ => mul_nonneg (hw_nn r) (cubeVertices_subset_unitCube n (boolToRat_mem_cubeVertices a) r).1)
      rw [Finset.sum_pair hij] at hle
      have h1 : boolToRat a i = 1 := by unfold boolToRat; simp [hi]
      have h2 : boolToRat a j = 1 := by unfold boolToRat; simp [hj]
      rw [h1, h2, mul_one, mul_one] at hle; unfold dotProduct at ha; linarith
    refine And.intro (fun p1 p2 hp1 hp2 ha1 ha2 => by
      by_contra hne
      have h1 := (Finset.mem_filter.mp hp1).2; have h2 := (Finset.mem_filter.mp hp2).2
      linarith [hdot_le p1 p2 hne ha1 ha2]) (fun p q hp hq hap => by
      cases haq : a q
      . rfl
      . have h1 := (Finset.mem_filter.mp hp).2; have h2 := (Finset.mem_filter.mp hq).2
        have hne : Ne p q := fun h => by rw [h] at h1; linarith
        linarith [hdot_le p q hne hap haq])
  -- Helper: split `dotProduct u (boolToRat a)` over `Ilt`, `Ieq`, `Igt`.
  have hdot_parts : forall (u : Fin n -> Rat) (a : Fin n -> Bool),
      dotProduct u (boolToRat a) =
        Finset.sum Ilt (fun i => u i * boolToRat a i) +
        Finset.sum Ieq (fun i => u i * boolToRat a i) +
        Finset.sum Igt (fun i => u i * boolToRat a i) := by
    intro u a
    have hd1 : Disjoint Ilt Ieq := Finset.disjoint_left.mpr fun i h1 h2 => by
      have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2; linarith
    have hd2 : Disjoint (Union.union Ilt Ieq) Igt := Finset.disjoint_left.mpr fun i h1 h2 => by
      have a2 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h1a | h1b
      . linarith [(Finset.mem_filter.mp h1a).2]
      . linarith [(Finset.mem_filter.mp h1b).2]
    have hu : Union.union (Union.union Ilt Ieq) Igt = Finset.univ := by
      ext i; simp only [Ilt, Ieq, Igt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy (w i) (1 / 2) with h | h | h
      . exact Or.inl (Or.inl h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    unfold dotProduct; rw [<- hu, Finset.sum_union hd2, Finset.sum_union hd1]
  -- For every `p in Igt`, `w p = 1 - sum_{i in Ilt} (piv p i) * w i`.
  have hw_piv : forall p, Membership.mem Igt p ->
      w p = 1 - Finset.sum Ilt (fun i => w i * boolToRat (piv p) i) := by
    intro p hp
    have hsp := hpiv_spec p hp
    have hst := htight_struct (piv p) hsp.1
    have hpart := hdot_parts w (piv p)
    have hEq0 : Finset.sum Ieq (fun i => w i * boolToRat (piv p) i) = 0 :=
      Finset.sum_eq_zero fun q hq => by unfold boolToRat; simp [hst.2 p q hp hq hsp.2]
    have hGt1 : Finset.sum Igt (fun i => w i * boolToRat (piv p) i) = w p := by
      rw [Finset.sum_eq_single p]
      . unfold boolToRat; simp [hsp.2]
      . intro q hq hne
        have haq : piv p q = false := by
          cases h : piv p q
          . rfl
          . exact False.elim (hne (hst.1 q p hq hp h hsp.2))
        unfold boolToRat; simp [haq]
      . intro hm; exact absurd hp hm
    rw [hEq0, hGt1] at hpart; linarith [hsp.1]
  -- Step 3: Build the `{-1, 0, 1}` integer system `E_all * (2 * w|_{Ilt}) = b_all` over all `a : Fin n -> Bool`.
  let k : Nat := Ilt.card
  let eI : Equiv (Fin k) {i : Fin n // Membership.mem Ilt i} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Ilt)).symm
  let M : Nat := Fintype.card (Fin n -> Bool)
  let eB : Equiv (Fin M) (Fin n -> Bool) := (Fintype.equivFin (Fin n -> Bool)).symm
  let boolInt : Bool -> Int := fun b => if b then 1 else 0
  let rowE : Fin M -> Fin k -> Int := fun r j =>
    let a := eB r
    if dotProduct w (boolToRat a) = 1 then
      if hex : exists p, Membership.mem Igt p /\ a p = true then
        let p := Classical.choose hex
        boolInt (a (eI j).1) - boolInt (piv p (eI j).1)
      else boolInt (a (eI j).1)
    else 0
  let rowB : Fin M -> Int := fun r =>
    let a := eB r
    if dotProduct w (boolToRat a) = 1 then
      if exists p, Membership.mem Igt p /\ a p = true then 0
      else 2 - ((Ieq.filter fun q => a q = true).card : Int)
    else 0
  let Eall : Matrix (Fin M) (Fin k) Int := Matrix.of rowE
  have hE_entries : forall r j, (Eall r j).natAbs <= 1 := fun r j => by
    change (rowE r j).natAbs <= 1; dsimp only [rowE]
    by_cases ht : dotProduct w (boolToRat (eB r)) = 1
    . simp only [ht, ite_true]
      by_cases hex : exists p, Membership.mem Igt p /\ eB r p = true
      . simp only [hex, dite_true]; unfold boolInt
        cases eB r (eI j).1 <;> cases piv (Classical.choose hex) (eI j).1 <;> decide
      . simp only [hex, dite_false]; unfold boolInt; cases eB r (eI j).1 <;> decide
    . simp [ht]
  -- Verify `intMatrixToRat Eall *v (fun j => 2 * w (eI j).1) = intVecToRat rowB`!
  let w2 : Fin k -> Rat := fun j => 2 * w (eI j).1
  have hsol : Matrix.mulVec (intMatrixToRat Eall) w2 = intVecToRat rowB := by
    ext r; simp only [Matrix.mulVec, dotProduct, intMatrixToRat, intVecToRat, Matrix.map_apply, Eall, Matrix.of_apply]
    dsimp only [rowE, rowB, w2]
    by_cases ht : dotProduct w (boolToRat (eB r)) = 1
    . simp only [ht, ite_true]
      have hbi : forall (b : Bool), ((boolInt b : Int) : Rat) = if b then 1 else 0 := fun b => by
        cases b <;> simp [boolInt]
      have hsum_Ilt : forall (a : Fin n -> Bool),
          Finset.sum Finset.univ (fun j : Fin k => ((boolInt (a (eI j).1) : Int) : Rat) * (2 * w (eI j).1)) =
          2 * Finset.sum Ilt (fun i => w i * boolToRat a i) := fun a => by
        rw [Finset.mul_sum]
        have h1 : Finset.sum (Finset.univ.image fun j : Fin k => (eI j).1) (fun i => 2 * (w i * boolToRat a i)) =
            Finset.sum Ilt (fun i => 2 * (w i * boolToRat a i)) := by
          congr 1; ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]; constructor
          . intro hm; cases hm with | intro j hj => rw [<- hj]; exact (eI j).2
          . intro hi; exact Exists.intro (eI.symm (Subtype.mk i hi)) (by rw [Equiv.apply_symm_apply])
        rw [<- h1, Finset.sum_image (fun j1 _ j2 _ h => eI.injective (Subtype.ext h))]
        refine Finset.sum_congr rfl fun j _ => by rw [hbi]; unfold boolToRat; ring
      by_cases hex : exists p, Membership.mem Igt p /\ eB r p = true
      . simp only [hex, dite_true, ite_true, Int.cast_zero]
        let p := Classical.choose hex
        have hp_spec : Membership.mem Igt p /\ eB r p = true := Classical.choose_spec hex
        have hst := htight_struct (eB r) ht
        have hpart := hdot_parts w (eB r)
        have hEq0 : Finset.sum Ieq (fun i => w i * boolToRat (eB r) i) = 0 :=
          Finset.sum_eq_zero fun q hq => by unfold boolToRat; simp [hst.2 p q hp_spec.1 hq hp_spec.2]
        have hGt1 : Finset.sum Igt (fun i => w i * boolToRat (eB r) i) = w p := by
          rw [Finset.sum_eq_single p]
          . unfold boolToRat; simp [hp_spec.2]
          . intro q hq hne
            have haq : eB r q = false := by
              cases h : eB r q
              . rfl
              . exact False.elim (hne (hst.1 q p hq hp_spec.1 h hp_spec.2))
            unfold boolToRat; simp [haq]
          . intro hm; exact absurd hp_spec.1 hm
        have hsum_sub : Finset.sum Finset.univ (fun j : Fin k =>
            (((boolInt (eB r (eI j).1) - boolInt (piv p (eI j).1) : Int) : Rat) * (2 * w (eI j).1))) =
            2 * Finset.sum Ilt (fun i => w i * boolToRat (eB r) i) -
            2 * Finset.sum Ilt (fun i => w i * boolToRat (piv p) i) := by
          rw [<- hsum_Ilt (eB r), <- hsum_Ilt (piv p), <- Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by push_cast; ring
        rw [hsum_sub]; have hwp := hw_piv p hp_spec.1; rw [hEq0, hGt1] at hpart; linarith
      . simp only [hex, dite_false, ite_false]
        rw [hsum_Ilt (eB r)]
        have hpart := hdot_parts w (eB r)
        have hGt0 : Finset.sum Igt (fun i => w i * boolToRat (eB r) i) = 0 :=
          Finset.sum_eq_zero fun p hp => by
            have hap : eB r p = false := by
              cases h : eB r p
              . rfl
              . exact False.elim (hex (Exists.intro p (And.intro hp h)))
            unfold boolToRat; simp [hap]
        have hEq_val : 2 * Finset.sum Ieq (fun i => w i * boolToRat (eB r) i) =
            ((Ieq.filter fun q => eB r q = true).card : Rat) := by
          rw [Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun q hq => ?_
          have hwq := (Finset.mem_filter.mp hq).2
          unfold boolToRat; cases eB r q <;> simp [hwq]
        rw [hGt0] at hpart; push_cast; linarith
    . simp [ht]
  -- Step 4: `ker (intMatrixToRat Eall) = {0}`!
  have hker0 : forall z : Fin k -> Rat, Matrix.mulVec (intMatrixToRat Eall) z = 0 -> z = 0 := by
    intro z hz
    let u : Fin n -> Rat := fun i =>
      if hi : Membership.mem Ilt i then z (eI.symm (Subtype.mk i hi))
      else if Membership.mem Igt i then
        -Finset.sum Finset.univ (fun j : Fin k => ((boolInt (piv i (eI j).1) : Int) : Rat) * z j)
      else 0
    have hsum_uIlt : forall a : Fin n -> Bool,
        Finset.sum Ilt (fun i => u i * boolToRat a i) =
        Finset.sum Finset.univ (fun j : Fin k => ((boolInt (a (eI j).1) : Int) : Rat) * z j) := fun a => by
      have h1 : Finset.sum (Finset.univ.image fun j : Fin k => (eI j).1) (fun i => u i * boolToRat a i) =
          Finset.sum Ilt (fun i => u i * boolToRat a i) := by
        congr 1; ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]; constructor
        . intro hm; cases hm with | intro j hj => rw [<- hj]; exact (eI j).2
        . intro hi; exact Exists.intro (eI.symm (Subtype.mk i hi)) (by rw [Equiv.apply_symm_apply])
      rw [<- h1, Finset.sum_image (fun j1 _ j2 _ h => eI.injective (Subtype.ext h))]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [u]; simp only [(eI j).2, dite_true]
      have hsym : eI.symm (Subtype.mk (eI j).1 (eI j).2) = j := by
        rw [show Subtype.mk (eI j).1 (eI j).2 = eI j from Subtype.ext rfl, Equiv.symm_apply_apply]
      rw [hsym]; unfold boolToRat boolInt; cases a (eI j).1 <;> simp
    have hu0 : u = 0 := huniq u fun x hx hwx => by
      cases exists_boolToRat_of_mem_cubeVertices hx with | intro a ha =>
        rw [<- ha] at hwx; rw [<- ha]
        let r : Fin M := eB.symm a
        have her : eB r = a := Equiv.apply_symm_apply eB a
        have hzr := congrFun hz r
        simp only [Matrix.mulVec, dotProduct, intMatrixToRat, Matrix.map_apply, Eall, Matrix.of_apply,
          Pi.zero_apply] at hzr
        dsimp only [rowE] at hzr; rw [her] at hzr; simp only [hwx, ite_true] at hzr
        rw [hdot_parts u a, hsum_uIlt a]
        have hEq0 : Finset.sum Ieq (fun i => u i * boolToRat a i) = 0 :=
          Finset.sum_eq_zero fun q hq => by
            have hnotlt : Not (Membership.mem Ilt q) := fun h => by
              linarith [(Finset.mem_filter.mp h).2, (Finset.mem_filter.mp hq).2]
            have hnotgt : Not (Membership.mem Igt q) := fun h => by
              linarith [(Finset.mem_filter.mp h).2, (Finset.mem_filter.mp hq).2]
            dsimp only [u]; simp [hnotlt, hnotgt]
        rw [hEq0, add_zero]
        by_cases hex : exists p, Membership.mem Igt p /\ a p = true
        . simp only [hex, dite_true] at hzr
          let p := Classical.choose hex
          have hp_spec : Membership.mem Igt p /\ a p = true := Classical.choose_spec hex
          have hst := htight_struct a hwx
          have hGt1 : Finset.sum Igt (fun i => u i * boolToRat a i) = u p := by
            rw [Finset.sum_eq_single p]
            . unfold boolToRat; simp [hp_spec.2]
            . intro q hq hne
              have haq : a q = false := by
                cases h : a q
                . rfl
                . exact False.elim (hne (hst.1 q p hq hp_spec.1 h hp_spec.2))
              unfold boolToRat; simp [haq]
            . intro hm; exact absurd hp_spec.1 hm
          rw [hGt1]
          have hnotlt : Not (Membership.mem Ilt p) := fun h => by
            linarith [(Finset.mem_filter.mp h).2, (Finset.mem_filter.mp hp_spec.1).2]
          have hup : u p =
              -Finset.sum Finset.univ (fun j : Fin k => ((boolInt (piv p (eI j).1) : Int) : Rat) * z j) := by
            dsimp only [u]; simp [hnotlt, hp_spec.1]
          rw [hup]
          have hdiff : Finset.sum Finset.univ (fun j : Fin k => ((boolInt (a (eI j).1) : Int) : Rat) * z j) -
              Finset.sum Finset.univ (fun j : Fin k => ((boolInt (piv p (eI j).1) : Int) : Rat) * z j) = 0 := by
            rw [<- Finset.sum_sub_distrib]
            have heq : Finset.sum Finset.univ (fun j : Fin k =>
                ((boolInt (a (eI j).1) : Int) : Rat) * z j - ((boolInt (piv p (eI j).1) : Int) : Rat) * z j) =
                Finset.sum Finset.univ (fun j : Fin k =>
                  (((boolInt (a (eI j).1) - boolInt (piv p (eI j).1) : Int) : Rat) * z j)) :=
              Finset.sum_congr rfl fun j _ => by push_cast; ring
            rw [heq]; exact hzr
          linarith
        . simp only [hex, dite_false] at hzr
          have hGt0 : Finset.sum Igt (fun i => u i * boolToRat a i) = 0 :=
            Finset.sum_eq_zero fun p hp => by
              have hap : a p = false := by
                cases h : a p
                . rfl
                . exact False.elim (hex (Exists.intro p (And.intro hp h)))
              unfold boolToRat; simp [hap]
          rw [hGt0, add_zero]; exact hzr
    funext j
    have hj := congrFun hu0 (eI j).1; dsimp only [u] at hj; simp only [(eI j).2, dite_true] at hj
    have hsym : eI.symm (Subtype.mk (eI j).1 (eI j).2) = j := by
      rw [show Subtype.mk (eI j).1 (eI j).2 = eI j from Subtype.ext rfl, Equiv.symm_apply_apply]
    rw [hsym] at hj; exact hj
  -- Step 5: Extract a `k x k` nonsingular `{-1, 0, 1}` submatrix via `exists_nonsingular_rank_submatrix`!
  cases exists_nonsingular_rank_submatrix (intMatrixToRat Eall) with
  | intro r hr => cases hr with | intro rows hrows => cases hrows with | intro cols hcols =>
    have hker_bot : LinearMap.ker (intMatrixToRat Eall).mulVecLin = Bot.bot :=
      le_antisymm (fun z hz => hker0 z hz) bot_le
    have hrk : r = k := by
      have h1 := hcols.2.2.2; rw [hker_bot, finrank_bot, zero_add] at h1; exact h1
    subst hrk
    let colsE : Equiv (Fin k) (Fin k) := Equiv.ofBijective cols (Finite.injective_iff_bijective.mp cols.injective)
    let Esub : Matrix (Fin k) (Fin k) Int := Eall.submatrix rows cols
    have hEsub_det_ne : Ne Esub.det 0 := by
      intro h0
      have hQ : (intMatrixToRat Esub).det = 0 := by rw [det_intMatrixToRat, h0]; simp
      exact hcols.2.1 hQ
    let K : Nat := 2 * Esub.det.natAbs
    have hK_ge1 : 1 <= K := by
      dsimp only [K]; have := Int.natAbs_pos.mpr hEsub_det_ne; omega
    have hK_le : K <= 2 * Nat.sqrt (t ^ t) := Nat.mul_le_mul_left 2
      (det_natAbs_le_sqrt_pow_of_neg_one_zero_one hIlt_le Esub fun i j => hE_entries (rows i) (cols j))
    -- Solve `Esub * (w2 o cols) = rowB o rows` via `Matrix.adjugate_mul`!
    let w2c : Fin k -> Rat := fun j => w2 (cols j)
    let bsub : Fin k -> Int := fun i => rowB (rows i)
    have hsub_eq : Matrix.mulVec (intMatrixToRat Esub) w2c = intVecToRat bsub := by
      ext i; have hri := congrFun hsol (rows i)
      simp only [Matrix.mulVec, dotProduct, intMatrixToRat, intVecToRat, Matrix.map_apply] at hri
      simp only [Matrix.mulVec, dotProduct, intMatrixToRat, intVecToRat, Matrix.map_apply, Esub,
        Matrix.submatrix_apply, w2c, bsub]
      have hbij : Finset.sum Finset.univ (fun j : Fin k => (Eall (rows i) (cols j) : Rat) * w2 (cols j)) =
          Finset.sum Finset.univ (fun j : Fin k => (Eall (rows i) j : Rat) * w2 j) :=
        Fintype.sum_equiv colsE _ _ (fun _ => rfl)
      rw [hbij]; exact hri
    have hadj : HSMul.hSMul (Esub.det : Rat) w2c = intVecToRat (Matrix.mulVec Esub.adjugate bsub) := by
      have h1 := congrArg (Matrix.mulVec (intMatrixToRat Esub).adjugate) hsub_eq
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, det_intMatrixToRat] at h1
      have hadj_cast : (intMatrixToRat Esub).adjugate = intMatrixToRat Esub.adjugate := by
        unfold intMatrixToRat; exact ((Int.castRingHom Rat).map_adjugate Esub).symm
      rw [hadj_cast] at h1
      have hmv_cast : Matrix.mulVec (intMatrixToRat Esub.adjugate) (intVecToRat bsub) =
          intVecToRat (Matrix.mulVec Esub.adjugate bsub) := by
        ext i; unfold Matrix.mulVec dotProduct intMatrixToRat intVecToRat; push_cast; rfl
      rw [hmv_cast] at h1; exact h1
    -- Show `K * w i` is a `Nat` for `i in Ilt`, `i in Ieq`, and `i in Igt`!
    have hK_Ilt : forall i : Fin n, Membership.mem Ilt i -> exists m : Nat, (m : Rat) = (K : Rat) * w i := by
      intro i hi
      let j0 : Fin k := colsE.symm (eI.symm (Subtype.mk i hi))
      have hj0 : cols j0 = eI.symm (Subtype.mk i hi) := Equiv.apply_symm_apply colsE _
      have heq_j0 := congrFun hadj j0
      change (Esub.det : Rat) * (2 * w (eI (cols j0)).1) = ((Matrix.mulVec Esub.adjugate bsub j0 : Int) : Rat) at heq_j0
      rw [hj0, Equiv.apply_symm_apply] at heq_j0
      let z : Int := if 0 <= Esub.det then Matrix.mulVec Esub.adjugate bsub j0 else -Matrix.mulVec Esub.adjugate bsub j0
      have hzQ : (z : Rat) = (K : Rat) * w i := by
        dsimp only [z, K]; push_cast
        by_cases hpos : 0 <= Esub.det
        . simp only [hpos, ite_true]
          have habs : (Esub.det.natAbs : Rat) = (Esub.det : Rat) := by
            rw [<- Int.cast_natCast, Int.natAbs_of_nonneg hpos]
          rw [habs]; linarith
        . simp only [hpos, ite_false]
          have habs : (Esub.det.natAbs : Rat) = -(Esub.det : Rat) := by
            have hZ : (Esub.det.natAbs : Int) = -Esub.det := by omega
            rw [<- Int.cast_natCast, hZ, Int.cast_neg]
          rw [habs]; linarith
      have hz_nn : 0 <= z := by
        have hQ : (0 : Rat) <= (z : Rat) := by rw [hzQ]; exact mul_nonneg (Nat.cast_nonneg _) (hw_nn i)
        exact_mod_cast hQ
      refine Exists.intro z.toNat ?_
      rw [<- hzQ]; exact_mod_cast Int.toNat_of_nonneg hz_nn
    refine Exists.intro K (And.intro hK_ge1 (And.intro hK_le fun i => ?_))
    by_cases hlt : Membership.mem Ilt i
    . exact hK_Ilt i hlt
    . by_cases heq : Membership.mem Ieq i
      . refine Exists.intro Esub.det.natAbs ?_
        have hwi := (Finset.mem_filter.mp heq).2; dsimp only [K]; rw [hwi]; push_cast; ring
      . have hgt : Membership.mem Igt i := by
          have h1 : Not (w i < 1 / 2) := fun h => hlt (Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) h))
          have h2 : Not (w i = 1 / 2) := fun h => heq (Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) h))
          exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) (lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2)))
        -- `K * w i = K - sum_{j in Ilt} (piv i j) * (K * w j)` is a `Nat`!
        let mIlt : Fin n -> Nat := fun j => if hj : Membership.mem Ilt j then Classical.choose (hK_Ilt j hj) else 0
        have hmIlt : forall j, Membership.mem Ilt j -> (mIlt j : Rat) = (K : Rat) * w j := fun j hj => by
          dsimp only [mIlt]; simp only [hj, dite_true]; exact Classical.choose_spec (hK_Ilt j hj)
        let S_sum : Nat := Finset.sum (Ilt.filter fun j => piv i j = true) mIlt
        have hS_eq : (S_sum : Rat) = (K : Rat) * Finset.sum Ilt (fun j => w j * boolToRat (piv i) j) := by
          dsimp only [S_sum]; rw [Nat.cast_sum, Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          unfold boolToRat; cases piv i j
          . simp
          . simp only [ite_true, mul_one]; exact hmIlt j hj
        have hKw_eq : (K : Rat) * w i = (K : Rat) - (S_sum : Rat) := by
          rw [hw_piv i hgt, mul_sub, mul_one, hS_eq]
        have hS_le : S_sum <= K := by
          have hQ : (S_sum : Rat) <= (K : Rat) := by
            have hnn := mul_nonneg (Nat.cast_nonneg K : (0 : Rat) <= (K : Rat)) (hw_nn i)
            linarith
          exact_mod_cast hQ
        refine Exists.intro (K - S_sum) ?_
        rw [Nat.cast_sub hS_le, hKw_eq]

/-- Lemma 9 (Part 2): if `H[S_bar]` avoids a `K_(t+2)`-subdivision, then
`gap S <= 2 * Nat.sqrt (t ^ t)`. -/
theorem lemma9_gap_le_of_no_subdivision {n t : Nat} {S : Set (Fin n -> Rat)}
    (hS : Set.Subset S (cubeVertices n)) (hno : Not (HasCubeSubdivision S (t + 2))) :
    gap S <= 2 * Nat.sqrt (t ^ t) := by
  classical
  cases hasGapLe_gap hS with | intro m hm => cases hm with | intro c hc => cases hc with | intro I hI =>
    cases hI with | intro J hJ => cases hJ with | intro delta hd =>
      -- Replace each row `k` by an equivalent `0/1`-spanned row with RHS `<= 2 * Nat.sqrt (t ^ t)`.
      have hrow : forall k : Fin m,
          exists (c' : Fin n -> Nat) (I' J' : Finset (Fin n)) (d' : Nat),
            Disjoint I' J' /\ d' <= 2 * Nat.sqrt (t ^ t) /\ IsZeroOneSpanned c' I' J' d' /\
            forall x : Fin n -> Rat, ((delta k : Rat) <= signedNatForm (c k) (I k) (J k) x <->
              (d' : Rat) <= signedNatForm c' I' J' x) := by
        intro k
        have hdisj := (hd.1 k).1
        have hsp := (hd.1 k).2.2
        have hsqrt_pos : 1 <= Nat.sqrt (t ^ t) := by
          rw [Nat.le_sqrt, one_mul]
          by_cases ht0 : t = 0
          . subst ht0; simp
          . exact Nat.one_le_pow t t (by omega)
        by_cases hd0 : delta k = 0
        . exact Exists.intro (c k) (Exists.intro (I k) (Exists.intro (J k) (Exists.intro 0
            (And.intro hdisj (And.intro (Nat.zero_le _) (And.intro (by rw [<- hd0]; exact hsp)
              (fun _ => by rw [hd0])))))))
        . rcases hsp with hmain | hzero
          . -- Flip coordinates `J k` and apply `lemma9_row_denom_bound`!
            have hd_pos : (0 : Rat) < (delta k : Rat) := Nat.cast_pos.mpr (by omega)
            let S' : Set (Fin n -> Rat) := flipVec (J k) '' S
            have hno' : Not (HasCubeSubdivision S' (t + 2)) := fun h =>
              hno ((hasCubeSubdivision_flipVec (J k) S).mp h)
            let U : Finset (Fin n) := Union.union (I k) (J k)
            let w : Fin n -> Rat := fun i => if Membership.mem U i then (c k i : Rat) / (delta k : Rat) else 0
            have hw_nn : forall i, 0 <= w i := fun i => by
              dsimp only [w]; by_cases hi : Membership.mem U i
              . simp only [hi, ite_true]; exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hd_pos)
              . simp [hi]
            have hdot_w : forall y : Fin n -> Rat,
                dotProduct w y = signedNatForm (c k) (I k) (J k) (flipVec (J k) y) / (delta k : Rat) := fun y => by
              rw [signedNatForm, signedForm_flipVec _ hdisj, signedForm, Finset.sum_empty, add_zero]
              rw [flipVec_involutive]
              unfold dotProduct; dsimp only [w, U]
              have hdiv : (Finset.sum (Union.union (I k) (J k)) (fun i => (c k i : Rat) * y i)) / (delta k : Rat) =
                  Finset.sum (Union.union (I k) (J k)) (fun i => (c k i : Rat) / (delta k : Rat) * y i) := by
                rw [div_eq_iff (ne_of_gt hd_pos), Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => by field_simp [ne_of_gt hd_pos]
              rw [hdiv]
              have hsub : Finset.sum (Union.union (I k) (J k))
                  (fun i => (if Membership.mem (Union.union (I k) (J k)) i then
                    (c k i : Rat) / (delta k : Rat) else 0) * y i) =
                  Finset.sum Finset.univ
                    (fun i => (if Membership.mem (Union.union (I k) (J k)) i then
                      (c k i : Rat) / (delta k : Rat) else 0) * y i) :=
                Finset.sum_subset (Finset.subset_univ _) fun i _ hnot => by simp [hnot]
              rw [<- hsub]; refine Finset.sum_congr rfl fun i hi => by simp only [hi, ite_true]
            have hvalid' : forall y, Membership.mem S' y -> (1 : Rat) <= dotProduct w y := by
              intro y hy; cases hy with | intro x hx =>
                rw [<- hx.2, hdot_w, flipVec_involutive]
                have hxk : (delta k : Rat) <= signedNatForm (c k) (I k) (J k) x := by
                  have hm := subset_convexHull Rat S hx.1; rw [hd.2] at hm; exact hm k
                exact (one_le_div hd_pos).mpr hxk
            have huniq' : forall u : Fin n -> Rat,
                (forall y, Membership.mem (cubeVertices n) y -> dotProduct w y = 1 -> dotProduct u y = 0) -> u = 0 := by
              intro u hu
              let u' : Fin n -> Rat := fun i => if Membership.mem (J k) i then -u i else u i
              let v' : Rat := -Finset.sum (J k) u
              have huv' : forall x, Membership.mem (cubeVertices n) x ->
                  dotProduct (signedNormal (fun i => (c k i : Rat)) (I k) (J k)) x =
                    signedRhs (fun i => (c k i : Rat)) (J k) (delta k : Rat) ->
                  dotProduct u' x = v' := by
                intro x hx hax
                have hfy := (signedForm_eq_iff (fun i => (c k i : Rat)) hdisj (delta k : Rat) x).mpr hax
                have hwy : dotProduct w (flipVec (J k) x) = 1 := by
                  rw [hdot_w, flipVec_involutive]; unfold signedNatForm; rw [hfy, div_self (ne_of_gt hd_pos)]
                have huy := hu (flipVec (J k) x) ((flipVec_mem_cubeVertices_iff (J k) x).mpr hx) hwy
                rw [dotProduct_flipVec] at huy; dsimp only [u', v']; linarith
              cases hmain.2 u' v' huv' with | intro s hs =>
                -- `s * delta k = 0` with `delta k > 0` forces `s = 0`.
                have hsb : s * (delta k : Rat) = 0 := by
                  have h1 : Finset.sum (J k) u = s * Finset.sum (J k) (fun i => (c k i : Rat)) := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
                    have h := congrFun hs.1 j
                    change u' j = s * signedNormal (fun i => (c k i : Rat)) (I k) (J k) j at h
                    dsimp only [u'] at h; unfold signedNormal at h
                    simp only [hj, Finset.disjoint_right.mp hdisj hj, ite_false, ite_true] at h; linarith
                  have h2 := hs.2; dsimp only [v'] at h2; unfold signedRhs at h2; linarith
                have hs0 : s = 0 := (mul_eq_zero.mp hsb).resolve_right (ne_of_gt hd_pos)
                funext i; show u i = 0
                have hi := congrFun hs.1 i; change u' i = s * _ at hi
                rw [hs0, zero_mul] at hi; dsimp only [u'] at hi
                by_cases hj : Membership.mem (J k) i
                . simp only [hj, ite_true] at hi; linarith
                . simp only [hj, ite_false] at hi; exact hi
            cases lemma9_row_denom_bound hno' w hw_nn hvalid' huniq' with | intro K hK =>
              let c' : Fin n -> Nat := fun i => Classical.choose (hK.2.2 i)
              have hc'_eq : forall i, (c' i : Rat) = (K : Rat) * w i := fun i => Classical.choose_spec (hK.2.2 i)
              have hK_pos : (0 : Rat) < (K : Rat) := Nat.cast_pos.mpr (by omega)
              have hscale_a : signedNormal (fun i => (c' i : Rat)) (I k) (J k) =
                  HSMul.hSMul ((K : Rat) / (delta k : Rat)) (signedNormal (fun i => (c k i : Rat)) (I k) (J k)) := by
                funext i; show signedNormal (fun r => (c' r : Rat)) (I k) (J k) i =
                  ((K : Rat) / (delta k : Rat)) * signedNormal (fun r => (c k r : Rat)) (I k) (J k) i
                unfold signedNormal
                by_cases hIk : Membership.mem (I k) i
                . have hU : Membership.mem U i := Finset.mem_union_left (J k) hIk
                  simp only [hIk, ite_true, hc'_eq i]; dsimp only [w]; simp only [hU, ite_true]; ring
                . by_cases hJk : Membership.mem (J k) i
                  . have hU : Membership.mem U i := Finset.mem_union_right (I k) hJk
                    simp only [hIk, hJk, ite_false, ite_true, hc'_eq i]; dsimp only [w]; simp only [hU, ite_true]; ring
                  . simp [hIk, hJk]
              have hscale_b : signedRhs (fun i => (c' i : Rat)) (J k) (K : Rat) =
                  ((K : Rat) / (delta k : Rat)) * signedRhs (fun i => (c k i : Rat)) (J k) (delta k : Rat) := by
                unfold signedRhs
                have hsumJ : Finset.sum (J k) (fun i => (c' i : Rat)) =
                    ((K : Rat) / (delta k : Rat)) * Finset.sum (J k) (fun i => (c k i : Rat)) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
                  have hU : Membership.mem U j := Finset.mem_union_right (I k) hj
                  rw [hc'_eq j]; dsimp only [w]; simp only [hU, ite_true]; ring
                rw [hsumJ]; have hne := ne_of_gt hd_pos; field_simp [hne]
              have hsp' : IsZeroOneSpanned c' (I k) (J k) K :=
                isZeroOneSpanned_of_pos_scale (Or.inl hmain) hmain.1 (div_pos hK_pos hd_pos) hscale_a hscale_b
              refine Exists.intro c' (Exists.intro (I k) (Exists.intro (J k) (Exists.intro K
                (And.intro hdisj (And.intro hK.2.1 (And.intro hsp' fun x => ?_))))))
              rw [signedNatForm, signedForm_ge_iff _ hdisj, signedNatForm, signedForm_ge_iff _ hdisj,
                  hscale_a, hscale_b, smul_dotProduct, smul_eq_mul]
              have hs_pos : (0 : Rat) < (K : Rat) / (delta k : Rat) := div_pos hK_pos hd_pos
              exact Iff.intro (fun h => mul_le_mul_of_nonneg_left h (le_of_lt hs_pos))
                (fun h => le_of_mul_le_mul_left h hs_pos)
          . exact Exists.intro (c k) (Exists.intro (I k) (Exists.intro (J k) (Exists.intro (delta k)
              (And.intro hdisj (And.intro (by omega) (And.intro (Or.inr hzero) (fun _ => Iff.rfl)))))))
      -- Assemble all rescaled rows into a `HasGapLe S (2 * Nat.sqrt (t ^ t))` witness!
      let c' : Fin m -> Fin n -> Nat := fun k => Classical.choose (hrow k)
      let I' : Fin m -> Finset (Fin n) := fun k => Classical.choose (Classical.choose_spec (hrow k))
      let J' : Fin m -> Finset (Fin n) := fun k =>
        Classical.choose (Classical.choose_spec (Classical.choose_spec (hrow k)))
      let d' : Fin m -> Nat := fun k =>
        Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hrow k))))
      have hspec : forall k, Disjoint (I' k) (J' k) /\ d' k <= 2 * Nat.sqrt (t ^ t) /\
          IsZeroOneSpanned (c' k) (I' k) (J' k) (d' k) /\
          forall x, ((delta k : Rat) <= signedNatForm (c k) (I k) (J k) x <->
            (d' k : Rat) <= signedNatForm (c' k) (I' k) (J' k) x) := fun k =>
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hrow k))))
      apply gap_le_of_hasGapLe
      refine Exists.intro m (Exists.intro c' (Exists.intro I' (Exists.intro J' (Exists.intro d'
        (And.intro (fun k => And.intro (hspec k).1 (And.intro (hspec k).2.1 (hspec k).2.2.1)) ?_)))))
      rw [hd.2]; ext x; simp only [Set.mem_ofPred_eq]
      exact forall_congr' fun k => (hspec k).2.2.2 x

/-- Lemma 9 (Combined): avoiding a `K_(t+2)`-subdivision in `H[S_bar]` implies both
`notch S <= t + 1` and `gap S <= 2 * Nat.sqrt (t ^ t)`. -/
theorem lemma9_notch_and_gap_of_no_subdivision {n t : Nat} {S : Set (Fin n -> Rat)}
    (hS : Set.Subset S (cubeVertices n)) (hno : Not (HasCubeSubdivision S (t + 2))) :
    notch S <= t + 1 /\ gap S <= 2 * Nat.sqrt (t ^ t) :=
  And.intro (lemma9_notch_le_of_no_subdivision hno) (lemma9_gap_le_of_no_subdivision hS hno)

end HadamardAndLemma9

/-! ## Section 2: Theorem 1, Corollary 2, Unconditional Prop. 3 & Cor. 8, and Corollary 11 -/

section Theorem1AndCorollaries

/-- Nonnegativity of `signedNatForm c I J x` on the unit hypercube `[0, 1]^n`. -/
theorem signedNatForm_nonneg_of_mem_unitCube {n : Nat} (c : Fin n -> Nat) (I J : Finset (Fin n))
    {x : Fin n -> Rat} (hx : Membership.mem (unitCube n) x) :
    0 <= signedNatForm c I J x := by
  unfold signedNatForm signedForm
  refine add_nonneg (Finset.sum_nonneg fun i _ => ?_) (Finset.sum_nonneg fun j _ => ?_)
  . exact mul_nonneg (Nat.cast_nonneg _) (hx i).1
  . exact mul_nonneg (Nat.cast_nonneg _) (by linarith [(hx j).2])

/-- Clamping coefficients `c i` to `min (c i) delta` decreases `signedNatForm` on `[0, 1]^n`. -/
theorem signedNatForm_clamp_le_on_unitCube {n : Nat} (c : Fin n -> Nat) (I J : Finset (Fin n))
    (delta : Nat) {x : Fin n -> Rat} (hx : Membership.mem (unitCube n) x) :
    signedNatForm (fun i => min (c i) delta) I J x <= signedNatForm c I J x := by
  unfold signedNatForm signedForm
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum fun j _ => ?_)
  . exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.min_le_left _ _)) (hx i).1
  . exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.min_le_left _ _)) (by linarith [(hx j).2])

/-- Clamping coefficients `c i` to `min (c i) delta` preserves validity of `signedNatForm >= delta`
on every `0/1` vertex `x in cubeVertices n`. -/
theorem signedNatForm_clamp_valid_on_cubeVertices {n : Nat} (c : Fin n -> Nat)
    (I J : Finset (Fin n)) (delta : Nat) {x : Fin n -> Rat}
    (hx : Membership.mem (cubeVertices n) x)
    (hvalid : (delta : Rat) <= signedNatForm c I J x) :
    (delta : Rat) <= signedNatForm (fun i => min (c i) delta) I J x := by
  have hxU : Membership.mem (unitCube n) x := cubeVertices_subset_unitCube n hx
  by_cases hI : exists i, Membership.mem I i /\ x i = 1 /\ delta <= c i
  . cases hI with | intro i0 hi0 =>
      have hterm : (delta : Rat) <= ((min (c i0) delta : Nat) : Rat) * x i0 := by
        rw [hi0.2.1, mul_one, Nat.min_eq_right hi0.2.2]
      have hsumI : ((min (c i0) delta : Nat) : Rat) * x i0 <=
          Finset.sum I (fun i => ((min (c i) delta : Nat) : Rat) * x i) :=
        Finset.single_le_sum (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hxU i).1) hi0.1
      have hsumJ : 0 <= Finset.sum J (fun j => ((min (c j) delta : Nat) : Rat) * (1 - x j)) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (by linarith [(hxU j).2])
      unfold signedNatForm signedForm; linarith
  . by_cases hJ : exists j, Membership.mem J j /\ x j = 0 /\ delta <= c j
    . cases hJ with | intro j0 hj0 =>
        have hterm : (delta : Rat) <= ((min (c j0) delta : Nat) : Rat) * (1 - x j0) := by
          rw [hj0.2.1, sub_zero, mul_one, Nat.min_eq_right hj0.2.2]
        have hsumJ : ((min (c j0) delta : Nat) : Rat) * (1 - x j0) <=
            Finset.sum J (fun j => ((min (c j) delta : Nat) : Rat) * (1 - x j)) :=
          Finset.single_le_sum (f := fun j => ((min (c j) delta : Nat) : Rat) * (1 - x j))
            (fun j _ => mul_nonneg (Nat.cast_nonneg _) (by linarith [(hxU j).2])) hj0.1
        have hsumI : 0 <= Finset.sum I (fun i => ((min (c i) delta : Nat) : Rat) * x i) :=
          Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hxU i).1
        unfold signedNatForm signedForm; linarith
    . have heq : signedNatForm (fun i => min (c i) delta) I J x = signedNatForm c I J x := by
        unfold signedNatForm signedForm; congr 1
        . refine Finset.sum_congr rfl fun i hi => ?_
          dsimp only
          rcases hx i with h0 | h1
          . rw [h0, mul_zero, mul_zero]
          . have hlt : c i < delta := by
              by_contra hge; exact hI (Exists.intro i (And.intro hi (And.intro h1 (by omega))))
            rw [Nat.min_eq_left (le_of_lt hlt)]
        . refine Finset.sum_congr rfl fun j hj => ?_
          dsimp only
          rcases hx j with h0 | h1
          . have hlt : c j < delta := by
              by_contra hge; exact hJ (Exists.intro j (And.intro hj (And.intro h0 (by omega))))
            rw [Nat.min_eq_left (le_of_lt hlt)]
          . rw [h1, sub_self, mul_zero, mul_zero]
      rw [heq]; exact hvalid

/-- Dropping zero-coefficient indices from `I` and `J` leaves `signedNatForm` unchanged. -/
theorem signedNatForm_filter_pos {n : Nat} (c : Fin n -> Nat) (I J : Finset (Fin n))
    (x : Fin n -> Rat) :
    signedNatForm c (I.filter fun i => 0 < c i) (J.filter fun j => 0 < c j) x =
      signedNatForm c I J x := by
  unfold signedNatForm signedForm; congr 1
  . exact Finset.sum_subset (Finset.filter_subset _ I) fun i hi hnot => by
      have h0 : c i = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr (And.intro hi (by omega)))
      simp [h0]
  . exact Finset.sum_subset (Finset.filter_subset _ J) fun j hj hnot => by
      have h0 : c j = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr (And.intro hj (by omega)))
      simp [h0]

/-- Inductive core of **Theorem 1 (`BenchetritFHW16`, Section 3)**: if `R` is a rational
polyhedron in `[0, 1]^n` whose `0/1` vertices `S` have `HasNotchLe S p`, then every valid signed
nonnegative-integer inequality `signedNatForm c I J x >= d + 1` on `S` holds on `R^(p + d)`. -/
theorem theorem1_signed_ineq_valid {n p : Nat} {R : Set (Fin n -> Rat)}
    (hR : IsRationalPolyhedron R) (hRsub : Set.Subset R (unitCube n))
    (hp : HasNotchLe (Inter.inter R (cubeVertices n)) p) :
    forall (d : Nat) (c : Fin n -> Nat) (I J : Finset (Fin n)),
      Disjoint I J ->
      (forall x, Membership.mem (Inter.inter R (cubeVertices n)) x ->
        ((d + 1 : Nat) : Rat) <= signedNatForm c I J x) ->
      forall x, Membership.mem (gcClosureIter (p + d) R) x ->
        ((d + 1 : Nat) : Rat) <= signedNatForm c I J x := by
  intro d
  induction d with
  | zero =>
    intro c I J hdisj hvalid x hx
    let c' : Fin n -> Nat := fun i => min (c i) 1
    let I' : Finset (Fin n) := I.filter fun i => 0 < c' i
    let J' : Finset (Fin n) := J.filter fun j => 0 < c' j
    have hdisj' : Disjoint I' J' := Disjoint.mono (Finset.filter_subset _ I) (Finset.filter_subset _ J) hdisj
    have hunit : forall y : Fin n -> Rat, signedNatForm c' I' J' y = signedForm (fun _ => 1) I' J' y := fun y => by
      unfold signedNatForm signedForm; congr 1
      . refine Finset.sum_congr rfl fun i hi => ?_
        dsimp only
        have hpos : 0 < c' i := (Finset.mem_filter.mp hi).2
        have hle : c' i <= 1 := Nat.min_le_right _ _
        have h1 : c' i = 1 := by omega
        rw [h1]; simp
      . refine Finset.sum_congr rfl fun j hj => ?_
        dsimp only
        have hpos : 0 < c' j := (Finset.mem_filter.mp hj).2
        have hle : c' j <= 1 := Nat.min_le_right _ _
        have h1 : c' j = 1 := by omega
        rw [h1]; simp
    have hvalid' : forall y, Membership.mem (Inter.inter R (cubeVertices n)) y ->
        (1 : Rat) <= signedForm (fun _ => 1) I' J' y := by
      intro y hy
      rw [<- hunit y, signedNatForm_filter_pos]
      exact_mod_cast signedNatForm_clamp_valid_on_cubeVertices c I J 1 hy.2 (by exact_mod_cast hvalid y hy)
    have hle_n : I'.card + J'.card <= n := by
      rw [<- Finset.card_union_of_disjoint hdisj']; simpa using Finset.card_le_univ (Union.union I' J')
    have ht_le_p : n + 1 - (I'.card + J'.card) <= p := by
      by_contra hgt
      have hdim_ge : p <= n - (I'.card + J'.card) := by omega
      have hne := hasNotchLe_mono hp hdim_ge I' J' hdisj' rfl
      cases hne with | intro y hy =>
        have hge1 := hvalid' y hy.2
        have h0 : signedForm (fun _ => (1 : Rat)) I' J' y = 0 := by
          unfold signedForm
          have s1 : Finset.sum I' (fun i => (1 : Rat) * y i) = 0 :=
            Finset.sum_eq_zero fun i hi => by rw [hy.1.2.1 i hi, mul_zero]
          have s2 : Finset.sum J' (fun j => (1 : Rat) * (1 - y j)) = 0 :=
            Finset.sum_eq_zero fun j hj => by rw [hy.1.2.2 j hj]; ring
          rw [s1, s2, add_zero]
        linarith
    have hx_t : Membership.mem (gcClosureIter (n + 1 - (I'.card + J'.card)) R) x :=
      gcClosureIter_antitone_of_isRationalPolyhedron hR (by omega : n + 1 - (I'.card + J'.card) <= p + 0) hx
    have h1 := lemma10_unit_signed_ineq hR hRsub hdisj' hvalid' x hx_t
    have hxU : Membership.mem (unitCube n) x :=
      hRsub (gcClosureIter_antitone_of_isRationalPolyhedron hR (Nat.zero_le _) hx)
    have hclamp := signedNatForm_clamp_le_on_unitCube c I J 1 hxU
    rw [<- hunit x, signedNatForm_filter_pos] at h1
    exact le_trans (by exact_mod_cast h1) hclamp
  | succ d ih =>
    intro c I J hdisj hvalid x hx
    let c' : Fin n -> Nat := fun i => min (c i) (d + 2)
    let I' : Finset (Fin n) := I.filter fun i => 0 < c' i
    let J' : Finset (Fin n) := J.filter fun j => 0 < c' j
    have hdisj' : Disjoint I' J' := Disjoint.mono (Finset.filter_subset _ I) (Finset.filter_subset _ J) hdisj
    have hxU : Membership.mem (unitCube n) x :=
      hRsub (gcClosureIter_antitone_of_isRationalPolyhedron hR (Nat.zero_le _) hx)
    have hclamp : signedNatForm c' I' J' x <= signedNatForm c I J x := by
      rw [signedNatForm_filter_pos]; exact signedNatForm_clamp_le_on_unitCube c I J (d + 2) hxU
    suffices hgoal : ((d + 2 : Nat) : Rat) <= signedNatForm c' I' J' x by exact le_trans hgoal hclamp
    have hvalid' : forall y, Membership.mem (Inter.inter R (cubeVertices n)) y ->
        ((d + 2 : Nat) : Rat) <= signedNatForm c' I' J' y := by
      intro y hy; rw [signedNatForm_filter_pos]
      exact signedNatForm_clamp_valid_on_cubeVertices c I J (d + 2) hy.2 (hvalid y hy)
    let k : Nat := I'.card + J'.card
    by_cases hk0 : k = 0
    . have hI0 : I' = EmptyCollection.emptyCollection := Finset.card_eq_zero.mp (by omega)
      have hJ0 : J' = EmptyCollection.emptyCollection := Finset.card_eq_zero.mp (by omega)
      have hform0 : forall y : Fin n -> Rat, signedNatForm c' I' J' y = 0 := fun y => by
        rw [hI0, hJ0]; unfold signedNatForm signedForm; simp
      have hvalid_prev : forall y, Membership.mem (Inter.inter R (cubeVertices n)) y ->
          ((d + 1 : Nat) : Rat) <= signedNatForm c' I' J' y := by
        intro y hy; have := hvalid' y hy; rw [hform0 y] at this
        have hpos : (0 : Rat) < ((d + 2 : Nat) : Rat) := by positivity
        linarith
      have hprev_emp : gcClosureIter (p + d) R = EmptyCollection.emptyCollection := by
        ext y; simp only [Set.mem_empty_iff_false, iff_false]; intro hy
        have h1 := ih c' I' J' hdisj' hvalid_prev y hy
        rw [hform0 y] at h1
        have hpos : (0 : Rat) < ((d + 1 : Nat) : Rat) := by positivity
        linarith
      have hx_emp : Membership.mem (EmptyCollection.emptyCollection : Set (Fin n -> Rat)) x := by
        have hstep : gcClosureIter (p + (d + 1)) R = gcClosure (gcClosureIter (p + d) R) := by
          rw [show p + (d + 1) = (p + d) + 1 by omega, gcClosureIter_succ]
        rw [hstep, hprev_emp, gcClosure_empty] at hx; exact hx
      exact False.elim hx_emp
    . have hk_pos : (0 : Rat) < (k : Rat) := Nat.cast_pos.mpr (by omega)
      have hd2_pos : (0 : Rat) < ((d + 2 : Nat) : Rat) := by positivity
      let Q : Set (Fin n -> Rat) := gcClosureIter (p + d) R
      have hQsub : Set.Subset Q (unitCube n) :=
        Set.Subset.trans (gcClosureIter_antitone_of_isRationalPolyhedron hR (Nat.zero_le _)) hRsub
      -- Decrement each active coordinate `i0 in I'` or `j0 in J'` by 1 and apply the IH.
      have hI_dec : forall i0, Membership.mem I' i0 -> forall y, Membership.mem Q y ->
          ((d + 1 : Nat) : Rat) <= signedNatForm c' I' J' y - y i0 := by
        intro i0 hi0
        have hc_ge1 : 1 <= c' i0 := (Finset.mem_filter.mp hi0).2
        let cDec : Fin n -> Nat := fun i => if i = i0 then c' i - 1 else c' i
        have hdec_eq : forall y : Fin n -> Rat, signedNatForm cDec I' J' y = signedNatForm c' I' J' y - y i0 := by
          intro y; unfold signedNatForm signedForm
          have hnotJ : Not (Membership.mem J' i0) := Finset.disjoint_left.mp hdisj' hi0
          have hJeq : Finset.sum J' (fun j => (cDec j : Rat) * (1 - y j)) =
              Finset.sum J' (fun j => (c' j : Rat) * (1 - y j)) :=
            Finset.sum_congr rfl fun j hj => by
              have hne : Ne j i0 := fun h => hnotJ (by rw [<- h]; exact hj)
              dsimp only [cDec]; simp [hne]
          have hIeq : Finset.sum I' (fun i => (cDec i : Rat) * y i) =
              Finset.sum I' (fun i => (c' i : Rat) * y i) - y i0 := by
            rw [<- Finset.add_sum_erase I' (fun i => (cDec i : Rat) * y i) hi0,
                <- Finset.add_sum_erase I' (fun i => (c' i : Rat) * y i) hi0]
            have her : Finset.sum (I'.erase i0) (fun i => (cDec i : Rat) * y i) =
                Finset.sum (I'.erase i0) (fun i => (c' i : Rat) * y i) :=
              Finset.sum_congr rfl fun i hi => by
                dsimp only [cDec]; simp [(Finset.mem_erase.mp hi).1]
            rw [her]; dsimp only [cDec]; simp only [ite_true]
            rw [Nat.cast_sub hc_ge1, Nat.cast_one]; ring
          rw [hIeq, hJeq]; ring
        intro y hy
        rw [<- hdec_eq y]
        exact ih cDec I' J' hdisj' (fun z hz => by
          rw [hdec_eq z]
          have hz1 := hvalid' z hz
          have hzu := (cubeVertices_subset_unitCube n hz.2 i0).2
          push_cast at hz1; push_cast; linarith) y hy
      have hJ_dec : forall j0, Membership.mem J' j0 -> forall y, Membership.mem Q y ->
          ((d + 1 : Nat) : Rat) <= signedNatForm c' I' J' y - (1 - y j0) := by
        intro j0 hj0
        have hc_ge1 : 1 <= c' j0 := (Finset.mem_filter.mp hj0).2
        let cDec : Fin n -> Nat := fun i => if i = j0 then c' i - 1 else c' i
        have hdec_eq : forall y : Fin n -> Rat,
            signedNatForm cDec I' J' y = signedNatForm c' I' J' y - (1 - y j0) := by
          intro y; unfold signedNatForm signedForm
          have hnotI : Not (Membership.mem I' j0) := Finset.disjoint_right.mp hdisj' hj0
          have hIeq : Finset.sum I' (fun i => (cDec i : Rat) * y i) =
              Finset.sum I' (fun i => (c' i : Rat) * y i) :=
            Finset.sum_congr rfl fun i hi => by
              have hne : Ne i j0 := fun h => hnotI (by rw [<- h]; exact hi)
              dsimp only [cDec]; simp [hne]
          have hJeq : Finset.sum J' (fun j => (cDec j : Rat) * (1 - y j)) =
              Finset.sum J' (fun j => (c' j : Rat) * (1 - y j)) - (1 - y j0) := by
            rw [<- Finset.add_sum_erase J' (fun j => (cDec j : Rat) * (1 - y j)) hj0,
                <- Finset.add_sum_erase J' (fun j => (c' j : Rat) * (1 - y j)) hj0]
            have her : Finset.sum (J'.erase j0) (fun j => (cDec j : Rat) * (1 - y j)) =
                Finset.sum (J'.erase j0) (fun j => (c' j : Rat) * (1 - y j)) :=
              Finset.sum_congr rfl fun j hj => by
                dsimp only [cDec]; simp [(Finset.mem_erase.mp hj).1]
            rw [her]; dsimp only [cDec]; simp only [ite_true]
            rw [Nat.cast_sub hc_ge1, Nat.cast_one]; ring
          rw [hIeq, hJeq]; ring
        intro y hy
        rw [<- hdec_eq y]
        exact ih cDec I' J' hdisj' (fun z hz => by
          rw [hdec_eq z]
          have hz1 := hvalid' z hz
          have hzu := (cubeVertices_subset_unitCube n hz.2 j0).1
          push_cast at hz1; push_cast; linarith) y hy
      -- Average the `k = |I'| + |J'|` inequalities and scale by `1 + eps` with `eps = 1 / (k * (d + 2))`.
      let eps : Rat := 1 / ((k : Rat) * ((d + 2 : Nat) : Rat))
      have heps_pos : 0 < eps := div_pos zero_lt_one (mul_pos hk_pos hd2_pos)
      have hstrict_Q : forall y, Membership.mem Q y ->
          (1 + eps) * ((d + 1 : Nat) : Rat) <= signedNatForm c' I' J' y := by
        intro y hy
        have hsI := Finset.sum_le_sum fun i0 hi0 => hI_dec i0 hi0 y hy
        have hsJ := Finset.sum_le_sum fun j0 hj0 => hJ_dec j0 hj0 y hy
        rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsI
        rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsJ
        have hsum_k : (k : Rat) * ((d + 1 : Nat) : Rat) <=
            (k : Rat) * signedNatForm c' I' J' y - signedForm (fun _ => 1) I' J' y := by
          have hkcast : (k : Rat) = (I'.card : Rat) + (J'.card : Rat) := by dsimp only [k]; push_cast; rfl
          have hunit_eq : signedForm (fun _ => (1 : Rat)) I' J' y =
              Finset.sum I' (fun i => y i) + Finset.sum J' (fun j => 1 - y j) := by
            unfold signedForm; simp
          rw [hkcast, hunit_eq]; linarith
        have havg : ((d + 1 : Nat) : Rat) <=
            signedNatForm c' I' J' y - (1 / (k : Rat)) * signedForm (fun _ => 1) I' J' y := by
          have h1 : (k : Rat) * ((d + 1 : Nat) : Rat) <=
              (k : Rat) * (signedNatForm c' I' J' y - (1 / (k : Rat)) * signedForm (fun _ => 1) I' J' y) := by
            have hk_ne : Ne (k : Rat) 0 := ne_of_gt hk_pos
            have hmul : (k : Rat) * (1 / (k : Rat)) = 1 := by field_simp [hk_ne]
            calc (k : Rat) * ((d + 1 : Nat) : Rat)
                <= (k : Rat) * signedNatForm c' I' J' y - signedForm (fun _ => 1) I' J' y := hsum_k
              _ = (k : Rat) * (signedNatForm c' I' J' y - (1 / (k : Rat)) * signedForm (fun _ => 1) I' J' y) := by
                  rw [mul_sub, <- mul_assoc, hmul, one_mul]
          exact le_of_mul_le_mul_left h1 hk_pos
        have hscale_le : (1 + eps) *
            (signedNatForm c' I' J' y - (1 / (k : Rat)) * signedForm (fun _ => 1) I' J' y) <=
            signedNatForm c' I' J' y := by
          have hdiff_nn : 0 <=
              (1 + eps) * (1 / (k : Rat)) * signedForm (fun _ => 1) I' J' y -
              eps * signedNatForm c' I' J' y := by
            have hcoeff : forall r : Fin n, eps * (c' r : Rat) <= (1 + eps) * (1 / (k : Rat)) := fun r => by
              have hle : (c' r : Rat) <= ((d + 2 : Nat) : Rat) := Nat.cast_le.mpr (Nat.min_le_right _ _)
              have h1 : eps * (c' r : Rat) <= eps * ((d + 2 : Nat) : Rat) :=
                mul_le_mul_of_nonneg_left hle (le_of_lt heps_pos)
              have h2 : eps * ((d + 2 : Nat) : Rat) = 1 / (k : Rat) := by
                dsimp only [eps]; field_simp [ne_of_gt hk_pos, ne_of_gt hd2_pos]
              have h3 : 1 / (k : Rat) <= (1 + eps) * (1 / (k : Rat)) := by
                have h1k : 0 <= 1 / (k : Rat) := div_nonneg zero_le_one (le_of_lt hk_pos)
                nlinarith
              linarith
            have hyU := hQsub hy
            have hI_nn : 0 <= Finset.sum I' (fun i => ((1 + eps) * (1 / (k : Rat)) - eps * (c' i : Rat)) * y i) :=
              Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [hcoeff i]) (hyU i).1
            have hJ_nn : 0 <= Finset.sum J' (fun j => ((1 + eps) * (1 / (k : Rat)) - eps * (c' j : Rat)) * (1 - y j)) :=
              Finset.sum_nonneg fun j _ => mul_nonneg (by linarith [hcoeff j]) (by linarith [(hyU j).2])
            have hexp : (1 + eps) * (1 / (k : Rat)) * signedForm (fun _ => 1) I' J' y -
                eps * signedNatForm c' I' J' y =
                Finset.sum I' (fun i => ((1 + eps) * (1 / (k : Rat)) - eps * (c' i : Rat)) * y i) +
                Finset.sum J' (fun j => ((1 + eps) * (1 / (k : Rat)) - eps * (c' j : Rat)) * (1 - y j)) := by
              unfold signedNatForm signedForm
              rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              have s1 : Finset.sum I' (fun i => (1 + eps) * (1 / (k : Rat)) * (1 * y i)) -
                  Finset.sum I' (fun i => eps * ((c' i : Rat) * y i)) =
                  Finset.sum I' (fun i => ((1 + eps) * (1 / (k : Rat)) - eps * (c' i : Rat)) * y i) := by
                rw [<- Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
              have s2 : Finset.sum J' (fun j => (1 + eps) * (1 / (k : Rat)) * (1 * (1 - y j))) -
                  Finset.sum J' (fun j => eps * ((c' j : Rat) * (1 - y j))) =
                  Finset.sum J' (fun j => ((1 + eps) * (1 / (k : Rat)) - eps * (c' j : Rat)) * (1 - y j)) := by
                rw [<- Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
              linarith
            rw [hexp]; linarith
          linarith
        have hmul := mul_le_mul_of_nonneg_left havg (by linarith : 0 <= 1 + eps)
        linarith
      -- Apply one CG-cut directly to `Q = gcClosureIter (p + d) R`!
      let dLow : Rat := (signedRhsInt c' J' (d + 1) : Rat) + eps * ((d + 1 : Nat) : Rat)
      have hQ_bound : forall y, Membership.mem Q y ->
          dLow <= dotProduct (intVecToRat (signedNormalInt c' I' J')) y := by
        intro y hy
        have h1 := hstrict_Q y hy
        have hform := signedForm_eq_dotProduct_add (fun i => (c' i : Rat)) hdisj' y
        rw [<- intVecToRat_signedNormalInt] at hform
        have hrhs : (signedRhsInt c' J' (d + 1) : Rat) =
            ((d + 1 : Nat) : Rat) - Finset.sum J' (fun j => (c' j : Rat)) := by
          unfold signedRhsInt; push_cast; rfl
        unfold signedNatForm at h1; dsimp only [dLow]; linarith
      have hx_gc : Membership.mem (gcClosure Q) x := by
        have hstep : gcClosureIter (p + (d + 1)) R = gcClosure Q := by
          dsimp only [Q]; rw [show p + (d + 1) = (p + d) + 1 by omega, gcClosureIter_succ]
        rw [<- hstep]; exact hx
      have hcut := hx_gc (signedNormalInt c' I' J') dLow hQ_bound
      have hlt_low : (signedRhsInt c' J' (d + 1) : Rat) < dLow := by
        dsimp only [dLow]; have hd1_pos : (0 : Rat) < ((d + 1 : Nat) : Rat) := by positivity
        linarith [mul_pos heps_pos hd1_pos]
      have hceil_ge : signedRhsInt c' J' (d + 2) <= Int.ceil dLow := by
        have hlt : signedRhsInt c' J' (d + 1) < Int.ceil dLow := Int.lt_ceil.mpr hlt_low
        have hstep : signedRhsInt c' J' (d + 2) = signedRhsInt c' J' (d + 1) + 1 := by
          unfold signedRhsInt; omega
        omega
      have hceil_geQ : (signedRhsInt c' J' (d + 2) : Rat) <= (Int.ceil dLow : Rat) := Int.cast_le.mpr hceil_ge
      have hdot_ge : (signedRhsInt c' J' (d + 2) : Rat) <= dotProduct (intVecToRat (signedNormalInt c' I' J')) x :=
        le_trans hceil_geQ hcut
      rw [intVecToRat_signedNormalInt] at hdot_ge
      have hrhs2 : (signedRhsInt c' J' (d + 2) : Rat) =
          signedRhs (fun i => (c' i : Rat)) J' ((d + 2 : Nat) : Rat) := by
        unfold signedRhsInt signedRhs; push_cast; rfl
      rw [hrhs2] at hdot_ge
      exact (signedForm_ge_iff (fun i => (c' i : Rat)) hdisj' ((d + 2 : Nat) : Rat) x).mpr hdot_ge

/-- Full-cube boundary case (`[BFHW16-E4]`): if `R subseteq unitCube n` is a rational polyhedron
with `R cap cubeVertices n = cubeVertices n`, then `R = integerHull R` and `chvatalRank R = 0`. -/
theorem theorem1_full_cube {n : Nat} {R : Set (Fin n -> Rat)}
    (hR : IsRationalPolyhedron R) (hRsub : Set.Subset R (unitCube n))
    (hfull : Inter.inter R (cubeVertices n) = cubeVertices n) :
    gcClosureIter 0 R = integerHull R /\ chvatalRank R = 0 := by
  have heq : R = integerHull R := by
    rw [integerHull_eq_convexHull_cubeVertices hRsub, hfull, convexHull_cubeVertices_eq_unitCube]
    refine Set.Subset.antisymm hRsub ?_
    rw [<- convexHull_cubeVertices_eq_unitCube]
    refine convexHull_min ?_ (isRationalPolyhedron_convex hR)
    intro x hx; rw [<- hfull] at hx; exact hx.1
  exact And.intro heq (Nat.eq_zero_of_le_zero (chvatalRank_le_of_eq heq))

/-- Any proper subset `S` of `cubeVertices n` has `1 <= notch S` and `1 <= gap S`. -/
theorem one_le_notch_and_gap_of_ne_full {n : Nat} {S : Set (Fin n -> Rat)}
    (hS : Set.Subset S (cubeVertices n)) (hne : Ne S (cubeVertices n)) :
    1 <= notch S /\ 1 <= gap S := by
  have hex : exists v : Fin n -> Rat, Membership.mem (cubeVertices n) v /\ Not (Membership.mem S v) := by
    by_contra hnone; apply hne; apply Set.Subset.antisymm hS
    intro v hv; by_contra hvS; exact hnone (Exists.intro v (And.intro hv hvS))
  cases hex with | intro v hv =>
    let I0 : Finset (Fin n) := Finset.univ.filter fun i => v i = 0
    let J0 : Finset (Fin n) := Finset.univ.filter fun i => v i = 1
    have hdisj : Disjoint I0 J0 := Finset.disjoint_left.mpr fun i h1 h2 => by
      have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2; linarith
    have hunion : Union.union I0 J0 = Finset.univ := by
      ext i; simp only [I0, J0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hv.1 i
    have hcard : I0.card + J0.card = n := by
      rw [<- Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hface_eq : forall x : Fin n -> Rat, Membership.mem (cubeFace I0 J0) x -> x = v := by
      intro x hx; funext i
      rcases hv.1 i with h0 | h1
      . rw [h0]; exact hx.2.1 i (Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) h0))
      . rw [h1]; exact hx.2.2 i (Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) h1))
    have hnotch_ge : 1 <= notch S := by
      by_contra h0
      have hn0 : notch S = 0 := by omega
      have hne0 := hasNotchLe_of_notch_le (le_of_eq hn0) I0 J0 hdisj (by omega)
      cases hne0 with | intro y hy =>
        have hyv := hface_eq y hy.1; rw [hyv] at hy; exact hv.2 hy.2
    have hgap_ge : 1 <= gap S := by
      by_contra h0
      have hg0 : gap S = 0 := by omega
      have hgl := hasGapLe_gap hS; rw [hg0] at hgl
      cases hgl with | intro m hm => cases hm with | intro c hc => cases hc with | intro I hI =>
        cases hI with | intro J hJ => cases hJ with | intro delta hd =>
          have hv_in : Membership.mem (convexHull Rat S) v := by
            rw [hd.2]; intro k
            have hdk : delta k = 0 := Nat.eq_zero_of_le_zero (hd.1 k).2.1
            rw [hdk, Nat.cast_zero]
            exact signedNatForm_nonneg_of_mem_unitCube _ _ _ (cubeVertices_subset_unitCube n hv.1)
          have hsep : forall x, Membership.mem S x -> (1 : Rat) <= signedForm (fun _ => 1) I0 J0 x := by
            intro x hx
            have hne_v : Ne x v := fun h => hv.2 (by rw [<- h]; exact hx)
            have hex_i : exists i : Fin n, Ne (x i) (v i) := by
              by_contra hall; apply hne_v; funext i; by_contra hni; exact hall (Exists.intro i hni)
            cases hex_i with | intro i0 hi0 =>
              have hxU := cubeVertices_subset_unitCube n (hS hx)
              have hsI_nn : 0 <= Finset.sum I0 (fun i => (1 : Rat) * x i) :=
                Finset.sum_nonneg fun i _ => by linarith [(hxU i).1]
              have hsJ_nn : 0 <= Finset.sum J0 (fun j => (1 : Rat) * (1 - x j)) :=
                Finset.sum_nonneg fun j _ => by linarith [(hxU j).2]
              rcases hv.1 i0 with hv0 | hv1
              . have hx1 : x i0 = 1 := (hS hx i0).resolve_left (by rw [<- hv0]; exact hi0)
                have hmem : Membership.mem I0 i0 := Finset.mem_filter.mpr (And.intro (Finset.mem_univ i0) hv0)
                have h1 : (1 : Rat) * x i0 <= Finset.sum I0 (fun i => (1 : Rat) * x i) :=
                  Finset.single_le_sum (f := fun i => (1 : Rat) * x i)
                    (fun i _ => by linarith [(hxU i).1]) hmem
                unfold signedForm; rw [hx1, mul_one] at h1; linarith
              . have hx0 : x i0 = 0 := (hS hx i0).resolve_right (by rw [<- hv1]; exact hi0)
                have hmem : Membership.mem J0 i0 := Finset.mem_filter.mpr (And.intro (Finset.mem_univ i0) hv1)
                have h1 : (1 : Rat) * (1 - x i0) <= Finset.sum J0 (fun j => (1 : Rat) * (1 - x j)) :=
                  Finset.single_le_sum (f := fun j => (1 : Rat) * (1 - x j))
                    (fun j _ => by linarith [(hxU j).2]) hmem
                unfold signedForm; rw [hx0] at h1; linarith
          have hv_ge : (1 : Rat) <= signedForm (fun _ => 1) I0 J0 v := by
            have hconv : Set.Subset (convexHull Rat S)
                {x : Fin n -> Rat | signedRhs (fun _ => (1 : Rat)) J0 1 <=
                  dotProduct (signedNormal (fun _ => (1 : Rat)) I0 J0) x} :=
              convexHull_min (fun x hx => (signedForm_ge_iff (fun _ => 1) hdisj 1 x).mp (hsep x hx))
                (convex_halfspace_ge _ _)
            exact (signedForm_ge_iff (fun _ => 1) hdisj 1 v).mpr (hconv hv_in)
          have hv0 : signedForm (fun _ => (1 : Rat)) I0 J0 v = 0 := by
            unfold signedForm
            have s1 : Finset.sum I0 (fun i => (1 : Rat) * v i) = 0 :=
              Finset.sum_eq_zero fun i hi => by rw [(Finset.mem_filter.mp hi).2, mul_zero]
            have s2 : Finset.sum J0 (fun j => (1 : Rat) * (1 - v j)) = 0 :=
              Finset.sum_eq_zero fun j hj => by rw [(Finset.mem_filter.mp hj).2]; ring
            rw [s1, s2, add_zero]
          linarith
    exact And.intro hnotch_ge hgap_ge

/-- Unconditional form of **Theorem 1**: for every rational polyhedron `R subseteq unitCube n`
with `S = R cap cubeVertices n`, `gcClosureIter (notch S + gap S - 1) R = integerHull R` and
`chvatalRank R <= notch S + gap S - 1`. -/
theorem theorem1_unconditional_rank_bound {n : Nat} {R : Set (Fin n -> Rat)}
    (hR : IsRationalPolyhedron R) (hRsub : Set.Subset R (unitCube n)) :
    let S := Inter.inter R (cubeVertices n)
    gcClosureIter (notch S + gap S - 1) R = integerHull R /\
      chvatalRank R <= notch S + gap S - 1 := by
  intro S
  have hS : Set.Subset S (cubeVertices n) := Set.inter_subset_right
  by_cases hfull : S = cubeVertices n
  . have h1 := theorem1_full_cube hR hRsub hfull
    have hn0 : notch S = 0 := by rw [hfull, notch_full]
    have hg0 : gap S = 0 := by rw [hfull, gap_full]
    rw [hn0, hg0]; exact And.intro h1.1 (Nat.le_of_eq h1.2)
  . have hge1 := one_le_notch_and_gap_of_ne_full hS hfull
    let t : Nat := notch S + gap S - 1
    have heq : gcClosureIter t R = integerHull R := by
      refine Set.Subset.antisymm ?_ (integerHull_subset_gcClosureIter_of_polyhedron t hR)
      rw [integerHull_eq_convexHull_cubeVertices hRsub]
      cases hasGapLe_gap hS with | intro m hm => cases hm with | intro c hc => cases hc with | intro I hI =>
        cases hI with | intro J hJ => cases hJ with | intro delta hd =>
          rw [hd.2]
          intro x hx k
          have hdisj := (hd.1 k).1
          have hd_le := (hd.1 k).2.1
          by_cases hd0 : delta k = 0
          . rw [hd0, Nat.cast_zero]
            exact signedNatForm_nonneg_of_mem_unitCube _ _ _
              (hRsub (gcClosureIter_antitone_of_isRationalPolyhedron hR (Nat.zero_le t) hx))
          . let d : Nat := delta k - 1
            have hdk : delta k = d + 1 := by omega
            have hle_t : notch S + d <= t := by dsimp only [t, d]; omega
            have hx_sub : Membership.mem (gcClosureIter (notch S + d) R) x :=
              gcClosureIter_antitone_of_isRationalPolyhedron hR hle_t hx
            have hvalid : forall y, Membership.mem S y ->
                ((d + 1 : Nat) : Rat) <= signedNatForm (c k) (I k) (J k) y := by
              intro y hy; rw [<- hdk]
              have hm := subset_convexHull Rat S hy; rw [hd.2] at hm; exact hm k
            rw [hdk]
            exact theorem1_signed_ineq_valid hR hRsub (hasNotchLe_notch S) d (c k) (I k) (J k) hdisj hvalid x hx_sub
    exact And.intro heq (chvatalRank_le_of_eq heq)

/-- **Theorem 1 (`BenchetritFHW16`)**: for any proper subset `S` of `{0, 1}^n` with notch `p` and
gap `Delta`, every rational polyhedron `R subseteq [0, 1]^n` with `R cap {0, 1}^n = S` satisfies
`1 <= notch S`, `1 <= gap S`, and `chvatalRank R <= notch S + gap S - 1`. -/
theorem theorem1_bounded_cg_rank {n : Nat} {R : Set (Fin n -> Rat)}
    (hR : IsRationalPolyhedron R) (hRsub : Set.Subset R (unitCube n))
    (hproper : Ne (Inter.inter R (cubeVertices n)) (cubeVertices n)) :
    let S := Inter.inter R (cubeVertices n)
    1 <= notch S /\ 1 <= gap S /\ chvatalRank R <= notch S + gap S - 1 := by
  intro S
  have h1 := one_le_notch_and_gap_of_ne_full Set.inter_subset_right hproper
  have h2 := theorem1_unconditional_rank_bound hR hRsub
  exact And.intro h1.1 (And.intro h1.2 h2.2)

/-- Every rational polyhedron `R subseteq unitCube n` has finite Chvatal-Gomory rank. -/
theorem exists_fin_cg_rank {n : Nat} {R : Set (Fin n -> Rat)}
    (hR : IsRationalPolyhedron R) (hRsub : Set.Subset R (unitCube n)) :
    exists k : Nat, gcClosureIter k R = integerHull R :=
  Exists.intro (notch (Inter.inter R (cubeVertices n)) + gap (Inter.inter R (cubeVertices n)) - 1)
    (theorem1_unconditional_rank_bound hR hRsub).1

/-- **Unconditional Proposition 3 (`BenchetritFHW16`)**: for every `S subseteq {0, 1}^n`, the
worst relaxation `worstRelaxation S` is a rational polyhedron in `[0, 1]^n` with
`worstRelaxation S cap {0, 1}^n = S` and `notch S - 1 <= chvatalRank (worstRelaxation S)`. -/
theorem prop3_rank_ge_notch_sub_one {n : Nat} {S : Set (Fin n -> Rat)}
    (hS : Set.Subset S (cubeVertices n)) :
    IsRationalPolyhedron (worstRelaxation S) /\
    Set.Subset (worstRelaxation S) (unitCube n) /\
    Inter.inter (worstRelaxation S) (cubeVertices n) = S /\
    notch S - 1 <= chvatalRank (worstRelaxation S) :=
  And.intro (worstRelaxation_isRationalPolyhedron S)
    (And.intro (worstRelaxation_subset_unitCube S)
      (And.intro (worstRelaxation_inter_cubeVertices hS)
        (prop3_rank_ge_notch_sub_one_of_fin hS
          (exists_fin_cg_rank (worstRelaxation_isRationalPolyhedron S) (worstRelaxation_subset_unitCube S)))))

/-- **Unconditional Corollary 8 (`BenchetritFHW16`, repaired `n >= 2`)**: for every `n >= 2`,
`R := intRelaxation (prop7Set n)` has `notch <= 7` yet `Omega(n / log n)` Chvatal-Gomory rank
(`2 ^ (n + 1) <= (2 * n + 2) ^ (chvatalRank R + 1)` and
`n + 1 <= (chvatalRank R + 1) * Nat.clog 2 (2 * n + 2)`). -/
theorem cor8_rank_lower_bound {n : Nat} (hn : 2 <= n) :
    let R := intRelaxation (prop7Set n)
    IsRationalPolyhedron R /\
    Set.Subset R (unitCube (2 * n + 2)) /\
    Inter.inter R (cubeVertices (2 * n + 2)) = prop7Set n /\
    notch (prop7Set n) <= 7 /\
    2 ^ (n + 1) <= (2 * n + 2) ^ (chvatalRank R + 1) /\
    n + 1 <= (chvatalRank R + 1) * Nat.clog 2 (2 * n + 2) := by
  intro R
  have hRpoly : IsRationalPolyhedron R := by
    cases intRelaxation_int_ge_linf_one (prop7Set n) with | intro m hm =>
      cases hm with | intro A hA => cases hA with | intro b hb =>
        dsimp only [R]; rw [hb.1]; exact isRationalPolyhedron_of_int_ge A b
  have hRsub : Set.Subset R (unitCube (2 * n + 2)) := intRelaxation_subset_unitCube (prop7Set n)
  have hRint : Inter.inter R (cubeVertices (2 * n + 2)) = prop7Set n :=
    intRelaxation_inter_cubeVertices (prop7Set_subset_cubeVertices n)
  have hfin := exists_fin_cg_rank hRpoly hRsub
  have hmem : gcClosureIter (chvatalRank R) R = integerHull R := Nat.sInf_mem hfin
  have hcor := cor8_notch_seven_rank_lower_bound hn hmem
  exact And.intro hRpoly (And.intro hRsub (And.intro hRint hcor))

/-- **Corollary 2 (`BenchetritFHW16`)**: if `H[S_bar]` avoids a `K_(t+2)`-subdivision, then every
rational polyhedron `R subseteq [0, 1]^n` with `R cap {0, 1}^n = S` has
`chvatalRank R <= t + 2 * Nat.sqrt (t ^ t)`. -/
theorem cor2_no_subdivision_cg_rank_bound {n t : Nat} {R : Set (Fin n -> Rat)}
    (hR : IsRationalPolyhedron R) (hRsub : Set.Subset R (unitCube n))
    (hno : Not (HasCubeSubdivision (Inter.inter R (cubeVertices n)) (t + 2))) :
    chvatalRank R <= t + 2 * Nat.sqrt (t ^ t) := by
  have h1 := theorem1_unconditional_rank_bound hR hRsub
  have h9 := lemma9_notch_and_gap_of_no_subdivision Set.inter_subset_right hno
  omega

/-- **Corollary 11 (`BenchetritFHW16`, Section 4)**: if `S = R cap {0, 1}^n` has `HasNotchLe S p`,
`0 < eps < 1`, `K : Nat` satisfies `K * eps = p`, and `K - 1 <= t`, then every valid nonnegative
signed inequality `signedForm c I J x >= delta` on `S` (with `0 <= c i <= delta`) satisfies the
`(1 - eps)`-approximation `(1 - eps) * delta <= signedForm c I J x` on `R^(t)`. -/
theorem cor11_approx_integer_hull {n p K t : Nat} {R : Set (Fin n -> Rat)}
    (hR : IsRationalPolyhedron R) (hRsub : Set.Subset R (unitCube n))
    (hp : HasNotchLe (Inter.inter R (cubeVertices n)) p)
    {eps : Rat} (heps0 : 0 < eps) (heps1 : eps < 1)
    (hK : (K : Rat) * eps = (p : Rat)) (ht : K - 1 <= t)
    (c : Fin n -> Rat) {I J : Finset (Fin n)} (hdisj : Disjoint I J) (delta : Rat)
    (hdelta_nn : 0 <= delta) (hc_nn : forall i, 0 <= c i) (_hc_le : forall i, c i <= delta)
    (hvalid : forall x, Membership.mem (Inter.inter R (cubeVertices n)) x ->
      delta <= signedForm c I J x) :
    forall x, Membership.mem (gcClosureIter t R) x ->
      (1 - eps) * delta <= signedForm c I J x := by
  intro x hx
  have hxU : Membership.mem (unitCube n) x :=
    hRsub (gcClosureIter_antitone_of_isRationalPolyhedron hR (Nat.zero_le t) hx)
  -- Case 1: `delta = 0`.
  by_cases hd0 : delta = 0
  . rw [hd0, mul_zero]; unfold signedForm
    exact add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hc_nn i) (hxU i).1)
      (Finset.sum_nonneg fun j _ => mul_nonneg (hc_nn j) (by linarith [(hxU j).2]))
  have hd_pos : 0 < delta := lt_of_le_of_ne hdelta_nn (Ne.symm hd0)
  -- Case 2: `p = 0` (`S = cubeVertices n`, so `R = unitCube n = integerHull R`).
  by_cases hp0 : p = 0
  . have hfull : Inter.inter R (cubeVertices n) = cubeVertices n := by
      apply Set.Subset.antisymm Set.inter_subset_right
      intro v hv
      let I0 : Finset (Fin n) := Finset.univ.filter fun i => v i = 0
      let J0 : Finset (Fin n) := Finset.univ.filter fun i => v i = 1
      have hdij : Disjoint I0 J0 := Finset.disjoint_left.mpr fun i h1 h2 => by
        linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      have hun : Union.union I0 J0 = Finset.univ := by
        ext i; simp only [I0, J0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact hv i
      have hcard : I0.card + J0.card = n := by
        rw [<- Finset.card_union_of_disjoint hdij, hun, Finset.card_univ, Fintype.card_fin]
      rw [hp0] at hp
      cases hp I0 J0 hdij (by omega) with | intro y hy =>
        have hyv : y = v := funext fun i => by
          rcases hv i with h0 | h1
          . rw [h0]; exact hy.1.2.1 i (Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) h0))
          . rw [h1]; exact hy.1.2.2 i (Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) h1))
        rw [<- hyv]; exact hy.2
    have hReq : R = convexHull Rat (Inter.inter R (cubeVertices n)) := by
      have h1 := (theorem1_full_cube hR hRsub hfull).1
      rw [gcClosureIter_zero, integerHull_eq_convexHull_cubeVertices hRsub] at h1; exact h1
    have hx_conv : Membership.mem (convexHull Rat (Inter.inter R (cubeVertices n))) x := by
      rw [<- hReq]; exact gcClosureIter_antitone_of_isRationalPolyhedron hR (Nat.zero_le t) hx
    have hge : delta <= signedForm c I J x := by
      have hsub : Set.Subset (convexHull Rat (Inter.inter R (cubeVertices n)))
          {y : Fin n -> Rat | signedRhs c J delta <= dotProduct (signedNormal c I J) y} :=
        convexHull_min (fun y hy => (signedForm_ge_iff c hdisj delta y).mp (hvalid y hy))
          (convex_halfspace_ge _ _)
      exact (signedForm_ge_iff c hdisj delta x).mpr (hsub hx_conv)
    nlinarith
  -- Case 3: `delta > 0` and `1 <= p`. Flip coordinates `J` and apply `theorem1_signed_ineq_valid`.
  have hp_ge1 : 1 <= p := by omega
  have hp_lt_K : p < K := by
    have hQ : (p : Rat) < (K : Rat) := by
      have hK_pos : (0 : Rat) < (K : Rat) := by
        have hpQ : (0 : Rat) < (p : Rat) := Nat.cast_pos.mpr hp_ge1
        by_contra hle; nlinarith
      nlinarith
    exact_mod_cast hQ
  have hK_pos : (0 : Rat) < (K : Rat) := Nat.cast_pos.mpr (by omega)
  let R' : Set (Fin n -> Rat) := flipVec J '' R
  let S' : Set (Fin n -> Rat) := flipVec J '' Inter.inter R (cubeVertices n)
  let U : Finset (Fin n) := Union.union I J
  have hR'poly : IsRationalPolyhedron R' := flipVec_isRationalPolyhedron J hR
  have hR'sub : Set.Subset R' (unitCube n) := fun y hy => by
    cases hy with | intro z hz => rw [<- hz.2]; exact (flipVec_mem_unitCube_iff J z).mpr (hRsub hz.1)
  have hS'_eq : Inter.inter R' (cubeVertices n) = S' := by
    ext y; constructor
    . intro hy; cases hy.1 with | intro z hz =>
        refine Exists.intro z (And.intro (And.intro hz.1 ?_) hz.2)
        rw [<- hz.2] at hy; exact (flipVec_mem_cubeVertices_iff J z).mp hy.2
    . intro hy; cases hy with | intro z hz =>
        refine And.intro (Exists.intro z (And.intro hz.1.1 hz.2)) ?_
        rw [<- hz.2]; exact (flipVec_mem_cubeVertices_iff J z).mpr hz.1.2
  have hp' : HasNotchLe (Inter.inter R' (cubeVertices n)) p := by
    rw [hS'_eq]; exact hasNotchLe_flipVec_imp J hp
  let a : Fin n -> Rat := fun i => c i / delta
  let w : Fin n -> Nat := fun i => (Int.floor ((K : Rat) * a i)).toNat
  have hw_bounds : forall i : Fin n, (K : Rat) * a i - 1 < (w i : Rat) /\ (w i : Rat) <= (K : Rat) * a i := by
    intro i
    have hann : 0 <= (K : Rat) * a i := mul_nonneg (le_of_lt hK_pos) (div_nonneg (hc_nn i) (le_of_lt hd_pos))
    have hfl_nn : 0 <= Int.floor ((K : Rat) * a i) := Int.floor_nonneg.mpr hann
    have hw_eq : (w i : Rat) = (Int.floor ((K : Rat) * a i) : Rat) := by
      dsimp only [w]; exact_mod_cast Int.toNat_of_nonneg hfl_nn
    rw [hw_eq]
    have h1 := Int.floor_le ((K : Rat) * a i)
    have h2 := Int.lt_floor_add_one ((K : Rat) * a i)
    exact And.intro (by linarith) h1
  -- Show `K - p <= signedNatForm w U empty y` for every `y in R' cap cubeVertices n`.
  have hvalid_w : forall y, Membership.mem (Inter.inter R' (cubeVertices n)) y ->
      (((K - p - 1) + 1 : Nat) : Rat) <= signedNatForm w U EmptyCollection.emptyCollection y := by
    intro y hy
    have hyV : Membership.mem (cubeVertices n) y := hy.2
    -- Find `z in R' cap cubeVertices n` with `z <= y` and support size at most `p`.
    let suppY : Finset (Fin n) := Finset.univ.filter fun i => y i = 1
    have hex_z : exists z : Fin n -> Rat, Membership.mem (Inter.inter R' (cubeVertices n)) z /\
        (forall i, z i <= y i) /\ (Finset.univ.filter fun i => z i = 1).card <= p := by
      by_cases hle : suppY.card <= p
      . exact Exists.intro y (And.intro hy (And.intro (fun _ => le_refl _) hle))
      . cases Finset.exists_subset_card_eq (by omega : p <= suppY.card) with | intro A hA =>
          have hdim : n - ((Finset.univ \ A).card + (EmptyCollection.emptyCollection : Finset (Fin n)).card) = p := by
            rw [Finset.card_empty, add_zero, Finset.card_sdiff, Finset.inter_univ,
                Finset.card_univ, Fintype.card_fin, hA.2]
            have hAn : A.card <= n := by simpa using Finset.card_le_univ A
            omega
          cases hp' (Finset.univ \ A) EmptyCollection.emptyCollection (Finset.disjoint_empty_right _) hdim with
          | intro z hz =>
            refine Exists.intro z (And.intro hz.2 (And.intro ?_ ?_))
            . intro i
              by_cases hiA : Membership.mem A i
              . have hy1 : y i = 1 := (Finset.mem_filter.mp (hA.1 hiA)).2
                rw [hy1]; exact (cubeVertices_subset_unitCube n hz.2.2 i).2
              . have hz0 : z i = 0 := hz.1.2.1 i (Finset.mem_sdiff.mpr (And.intro (Finset.mem_univ i) hiA))
                rw [hz0]; exact (cubeVertices_subset_unitCube n hyV i).1
            . have hsub : LE.le (Finset.univ.filter fun i => z i = 1) A := by
                intro i hi; by_contra hnotA
                have hz0 : z i = 0 := hz.1.2.1 i (Finset.mem_sdiff.mpr (And.intro (Finset.mem_univ i) hnotA))
                have hz1 : z i = 1 := (Finset.mem_filter.mp hi).2
                linarith
              exact le_trans (Finset.card_le_card hsub) (le_of_eq hA.2)
    cases hex_z with | intro z hz =>
      have hzS' : Membership.mem S' z := by rw [<- hS'_eq]; exact hz.1
      have hza_ge : (1 : Rat) <= Finset.sum U (fun i => a i * z i) := by
        cases hzS' with | intro z0 hz0 =>
          have hval0 := hvalid z0 hz0.1
          rw [signedForm_flipVec c hdisj z0, hz0.2] at hval0
          unfold signedForm at hval0; rw [Finset.sum_empty, add_zero] at hval0
          have hmul : delta * Finset.sum U (fun i => a i * z i) = Finset.sum U (fun i => c i * z i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [a]; field_simp [ne_of_gt hd_pos]
          have h1 : delta * 1 <= delta * Finset.sum U (fun i => a i * z i) := by rw [mul_one, hmul]; exact hval0
          exact le_of_mul_le_mul_left h1 hd_pos
      have hwy_ge_wz : signedNatForm w U EmptyCollection.emptyCollection z <=
          signedNatForm w U EmptyCollection.emptyCollection y := by
        unfold signedNatForm signedForm; rw [Finset.sum_empty, Finset.sum_empty, add_zero, add_zero]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hz.2.1 i) (Nat.cast_nonneg _)
      have hwz_ge : (K : Rat) - (p : Rat) <= signedNatForm w U EmptyCollection.emptyCollection z := by
        unfold signedNatForm signedForm; rw [Finset.sum_empty, add_zero]
        have hstep1 : Finset.sum U (fun i => ((K : Rat) * a i - 1) * z i) <=
            Finset.sum U (fun i => (w i : Rat) * z i) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (le_of_lt (hw_bounds i).1) (cubeVertices_subset_unitCube n hz.1.2 i).1
        have hstep2 : Finset.sum U (fun i => ((K : Rat) * a i - 1) * z i) =
            (K : Rat) * Finset.sum U (fun i => a i * z i) - Finset.sum U z := by
          have h1 : Finset.sum U (fun i => ((K : Rat) * a i - 1) * z i) =
              Finset.sum U (fun i => (K : Rat) * (a i * z i) - z i) :=
            Finset.sum_congr rfl fun i _ => by ring
          rw [h1, Finset.sum_sub_distrib, <- Finset.mul_sum]
        have hsumz_le : Finset.sum U z <= (p : Rat) := by
          have h1 : Finset.sum U z <= Finset.sum Finset.univ z :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
              (fun i _ _ => (cubeVertices_subset_unitCube n hz.1.2 i).1)
          have h2 : Finset.sum Finset.univ z = ((Finset.univ.filter fun i => z i = 1).card : Rat) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rcases hz.1.2 i with h0 | h1
            . simp [h0]
            . simp [h1]
          have h3 : ((Finset.univ.filter fun i => z i = 1).card : Rat) <= (p : Rat) := Nat.cast_le.mpr hz.2.2
          linarith
        have hKmul : (K : Rat) <= (K : Rat) * Finset.sum U (fun i => a i * z i) := by
          have := mul_le_mul_of_nonneg_left hza_ge (le_of_lt hK_pos); linarith
        linarith
      have hcast_kp : (((K - p - 1) + 1 : Nat) : Rat) = (K : Rat) - (p : Rat) := by
        rw [show K - p - 1 + 1 = K - p by omega, Nat.cast_sub (le_of_lt hp_lt_K)]
      rw [hcast_kp]; linarith
  -- Apply `theorem1_signed_ineq_valid` at `d = K - p - 1` (`p + d = K - 1 <= t`).
  have hx'_t : Membership.mem (gcClosureIter t R') (flipVec J x) := by
    dsimp only [R']; rw [gcClosureIter_flipVec]; exact Exists.intro x (And.intro hx rfl)
  have hx'_k : Membership.mem (gcClosureIter (p + (K - p - 1)) R') (flipVec J x) :=
    gcClosureIter_antitone_of_isRationalPolyhedron hR'poly (by omega : p + (K - p - 1) <= t) hx'_t
  have hw_x' := theorem1_signed_ineq_valid hR'poly hR'sub hp' (K - p - 1) w U EmptyCollection.emptyCollection
    (Finset.disjoint_empty_right U) hvalid_w (flipVec J x) hx'_k
  have hcast_kp : (((K - p - 1) + 1 : Nat) : Rat) = (K : Rat) - (p : Rat) := by
    rw [show K - p - 1 + 1 = K - p by omega, Nat.cast_sub (le_of_lt hp_lt_K)]
  rw [hcast_kp] at hw_x'
  have hx'U : Membership.mem (unitCube n) (flipVec J x) := (flipVec_mem_unitCube_iff J x).mpr hxU
  have hw_le_Ka : signedNatForm w U EmptyCollection.emptyCollection (flipVec J x) <=
      ((K : Rat) / delta) * signedForm c I J x := by
    rw [signedForm_flipVec c hdisj x]
    unfold signedNatForm signedForm; rw [Finset.sum_empty, Finset.sum_empty, add_zero, add_zero, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := mul_le_mul_of_nonneg_right (hw_bounds i).2 (hx'U i).1
    have h2 : (K : Rat) * a i * flipVec J x i = (K : Rat) / delta * (c i * flipVec J x i) := by
      dsimp only [a]; ring
    linarith
  have hmul : (K : Rat) / delta * ((1 - eps) * delta) = (K : Rat) - (p : Rat) := by
    have hdne : Ne delta 0 := ne_of_gt hd_pos
    calc (K : Rat) / delta * ((1 - eps) * delta)
        = (K : Rat) * (1 - eps) := by field_simp [hdne]
      _ = (K : Rat) - (K : Rat) * eps := by ring
      _ = (K : Rat) - (p : Rat) := by rw [hK]
  have hKd_pos : 0 < (K : Rat) / delta := div_pos hK_pos hd_pos
  have hfinal : (K : Rat) / delta * ((1 - eps) * delta) <= (K : Rat) / delta * signedForm c I J x := by
    rw [hmul]; exact le_trans hw_x' hw_le_Ka
  exact le_of_mul_le_mul_left hfinal hKd_pos

end Theorem1AndCorollaries

/-! ## Section 3: Repaired Theorem 12 (Notch-3 Classification) and Corollary 13 -/

section Theorem12AndCor13

/-- Clamping a nonnegative rational vector `w` to `min (w i) 1` dominates `w` on `[0, 1]^n` and
preserves validity of `1 <= dotProduct w x` on `0/1` vertices (`[BFHW16-P2-1]`). -/
theorem clamp_unit_valid_and_dom {n : Nat} {S' : Set (Fin n -> Rat)}
    (hS' : Set.Subset S' (cubeVertices n)) (w : Fin n -> Rat) (hw_nn : forall i, 0 <= w i)
    (hvalid : forall x, Membership.mem S' x -> (1 : Rat) <= dotProduct w x) :
    let w' : Fin n -> Rat := fun i => min (w i) 1
    (forall x, Membership.mem (unitCube n) x -> dotProduct w' x <= dotProduct w x) /\
    (forall x, Membership.mem S' x -> (1 : Rat) <= dotProduct w' x) := by
  intro w'
  refine And.intro (fun x hx => ?_) (fun x hx => ?_)
  . unfold dotProduct
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (min_le_left _ _) (hx i).1
  . have hxV := hS' hx
    have hxU := cubeVertices_subset_unitCube n hxV
    by_cases hex : exists i : Fin n, x i = 1 /\ 1 <= w i
    . cases hex with | intro i0 hi0 =>
        have hterm : (1 : Rat) <= w' i0 * x i0 := by
          dsimp only [w']; rw [hi0.1, mul_one, min_eq_right hi0.2]
        have hle : w' i0 * x i0 <= dotProduct w' x := by
          unfold dotProduct
          exact Finset.single_le_sum (f := fun i => w' i * x i)
            (fun i _ => mul_nonneg (le_min (hw_nn i) zero_le_one) (hxU i).1) (Finset.mem_univ i0)
        linarith
    . have heq : dotProduct w' x = dotProduct w x := by
        unfold dotProduct; refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [w']
        rcases hxV i with h0 | h1
        . rw [h0, mul_zero, mul_zero]
        . have hlt : w i < 1 := by
            by_contra hge; exact hex (Exists.intro i (And.intro h1 (le_of_not_gt hge)))
          rw [min_eq_left (le_of_lt hlt)]
      rw [heq]; exact hvalid x hx

/-- For any `0/1`-spanned nonnegative inequality `w . x >= 1`, every coordinate satisfies `w i <= 1`
automatically (`[BFHW16-P2-1]`). -/
theorem zeroOneSpanned_unit_le_one {n : Nat} (w : Fin n -> Rat) (hw_nn : forall i, 0 <= w i)
    (huniq : forall (u : Fin n -> Rat) (v : Rat),
      (forall x, Membership.mem (cubeVertices n) x -> dotProduct w x = 1 -> dotProduct u x = v) ->
      exists t : Rat, u = HSMul.hSMul t w /\ v = t) :
    forall i : Fin n, w i <= 1 := by
  intro i0; by_contra hgt
  have h1lt : 1 < w i0 := lt_of_not_ge hgt
  let e0 : Fin n -> Rat := fun i => if i = i0 then 1 else 0
  have he0 : forall x, Membership.mem (cubeVertices n) x -> dotProduct w x = 1 -> dotProduct e0 x = 0 := by
    intro x hx hwx
    have hxU := cubeVertices_subset_unitCube n hx
    have hxi0 : x i0 = 0 := by
      rcases hx i0 with h0 | h1
      . exact h0
      . have hterm : w i0 <= dotProduct w x := by
          unfold dotProduct
          have hle := Finset.single_le_sum (f := fun i => w i * x i)
            (fun i _ => mul_nonneg (hw_nn i) (hxU i).1) (Finset.mem_univ i0)
          rw [h1, mul_one] at hle; exact hle
        linarith
    unfold dotProduct; dsimp only [e0]
    rw [Finset.sum_eq_single i0]
    . simp [hxi0]
    . intro i _ hne; simp [hne]
    . intro hm; exact absurd (Finset.mem_univ i0) hm
  cases huniq e0 0 he0 with | intro t ht =>
    have ht0 : t = 0 := ht.2.symm
    have hval := congrFun ht.1 i0
    change e0 i0 = t * w i0 at hval
    rw [ht0, zero_mul] at hval; dsimp only [e0] at hval; simp at hval

/-- Classification predicate for the five canonical notch-`<= 3` inequality families `(5)-(9)` in
**Theorem 12 (`BenchetritFHW16`)**, incorporating the sharpened multiplicity thresholds
(`|I_2| >= 2` in `(8)` and `|I_3| >= 3` plus `|I_2| >= 4 \/ |I_4| >= 1` in `(9)` from
`[BFHW16-E5]`). -/
def IsNotch3Form {n : Nat} (c : Fin n -> Nat) (I J : Finset (Fin n)) (delta : Nat) : Prop :=
  let cEff : Fin n -> Nat := fun i => if Membership.mem (Union.union I J) i then c i else 0
  Disjoint I J /\
  ((delta = 1 /\ (forall i, cEff i = 0 \/ cEff i = 1) /\
      (Finset.univ.filter fun i => cEff i = 0).card = 2) \/
   (delta = 2 /\ (forall i, cEff i = 0 \/ cEff i = 1 \/ cEff i = 2) /\
      (Finset.univ.filter fun i => cEff i = 0).card <= 1) \/
   (delta = 3 /\ (forall i, cEff i = 1 \/ cEff i = 2 \/ cEff i = 3) /\
      3 <= (Finset.univ.filter fun i => cEff i = 1).card) \/
   (delta = 4 /\ (forall i, cEff i = 1 \/ cEff i = 2 \/ cEff i = 3 \/ cEff i = 4) /\
      (Finset.univ.filter fun i => cEff i = 1).card = 2 /\
      2 <= (Finset.univ.filter fun i => cEff i = 2).card) \/
   (delta = 6 /\ (forall i, cEff i = 2 \/ cEff i = 3 \/ cEff i = 4 \/ cEff i = 6) /\
      3 <= (Finset.univ.filter fun i => cEff i = 2).card /\
      3 <= (Finset.univ.filter fun i => cEff i = 3).card /\
      (4 <= (Finset.univ.filter fun i => cEff i = 2).card \/
        1 <= (Finset.univ.filter fun i => cEff i = 4).card)))

/-- Every `IsNotch3Form` inequality has `1 <= delta <= 6`. -/
theorem isNotch3Form_delta_bounds {n : Nat} {c : Fin n -> Nat} {I J : Finset (Fin n)} {delta : Nat}
    (h : IsNotch3Form c I J delta) : 1 <= delta /\ delta <= 6 := by
  rcases h.2 with h5 | h6 | h7 | h8 | h9 <;> omega

/-- Any realization of Form `(9)` (`delta = 6`) requires dimension at least `7` (`[BFHW16-E5]`). -/
theorem theorem12_form9_min_dim_seven {n : Nat} {c : Fin n -> Nat} {I J : Finset (Fin n)}
    (h : IsNotch3Form c I J 6) : 7 <= n := by
  rcases h.2 with h5 | h6 | h7 | h8 | h9
  . omega
  . omega
  . omega
  . omega
  . let cEff : Fin n -> Nat := fun i => if Membership.mem (Union.union I J) i then c i else 0
    let I2 := Finset.univ.filter fun i : Fin n => cEff i = 2
    let I3 := Finset.univ.filter fun i : Fin n => cEff i = 3
    let I4 := Finset.univ.filter fun i : Fin n => cEff i = 4
    have hd23 : Disjoint I2 I3 := Finset.disjoint_left.mpr fun i h1 h2 => by
      have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2; omega
    have hd234 : Disjoint (Union.union I2 I3) I4 := Finset.disjoint_left.mpr fun i h1 h2 => by
      have a2 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h1a | h1b <;>
        [have a1 := (Finset.mem_filter.mp h1a).2; have a1 := (Finset.mem_filter.mp h1b).2] <;> omega
    have hle_n : I2.card + I3.card + I4.card <= n := by
      have h1 : (Union.union (Union.union I2 I3) I4).card <= n := by
        simpa using Finset.card_le_univ (Union.union (Union.union I2 I3) I4)
      rw [Finset.card_union_of_disjoint hd234, Finset.card_union_of_disjoint hd23] at h1; exact h1
    have h2ge3 : 3 <= I2.card := h9.2.2.1; have h3ge3 : 3 <= I3.card := h9.2.2.2.1
    rcases h9.2.2.2.2 with h2ge4 | h4ge1
    . have h2ge4' : 4 <= I2.card := h2ge4; omega
    . have h4ge1' : 1 <= I4.card := h4ge1; omega

/-- Core perturbation classification for **Theorem 12**: any `0/1`-spanned nonnegative rational
inequality `w . x >= 1` (`w != 0`) valid on a subset `S' subseteq {0, 1}^n` with `HasNotchLe S' 3`
scales by an integer `K in {1, 2, 3, 4, 6}` into one of the five canonical families `(5)-(9)`. -/
theorem notch3_classify_unit_row {n : Nat} {S' : Set (Fin n -> Rat)}
    (hp3 : HasNotchLe S' 3) (w : Fin n -> Rat) (hw_nn : forall i, 0 <= w i) (_hw_ne : Ne w 0)
    (hvalid : forall x, Membership.mem S' x -> (1 : Rat) <= dotProduct w x)
    (huniq : forall (u : Fin n -> Rat) (v : Rat),
      (forall x, Membership.mem (cubeVertices n) x -> dotProduct w x = 1 -> dotProduct u x = v) ->
      exists t : Rat, u = HSMul.hSMul t w /\ v = t) :
    exists (K : Nat) (c' : Fin n -> Nat),
      1 <= K /\ K <= 6 /\
      (forall i, (c' i : Rat) = (K : Rat) * w i) /\
      IsNotch3Form c' Finset.univ EmptyCollection.emptyCollection K := by
  classical
  have hw_le1 : forall i : Fin n, w i <= 1 := zeroOneSpanned_unit_le_one w hw_nn huniq
  -- Step 1: Every 3-element subset of coordinates has `w`-sum at least `1`.
  have hsum3 : forall A : Finset (Fin n), A.card = 3 -> (1 : Rat) <= Finset.sum A w := by
    intro A hA
    have hdim : n - ((Finset.univ \ A).card + (EmptyCollection.emptyCollection : Finset (Fin n)).card) = 3 := by
      rw [Finset.card_empty, add_zero, Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ, Fintype.card_fin, hA]
      have hAn : A.card <= n := by simpa using Finset.card_le_univ A
      omega
    cases hp3 (Finset.univ \ A) EmptyCollection.emptyCollection (Finset.disjoint_empty_right _) hdim with
    | intro y hy =>
      have hy1 := hvalid y hy.2
      have hdot_le : dotProduct w y <= Finset.sum A w := by
        unfold dotProduct
        have hsub : Finset.sum A (fun i => w i * y i) = Finset.sum Finset.univ (fun i => w i * y i) :=
          Finset.sum_subset (Finset.subset_univ A) fun i _ hnot => by
            have hy0 : y i = 0 := hy.1.2.1 i (Finset.mem_sdiff.mpr (And.intro (Finset.mem_univ i) hnot))
            rw [hy0, mul_zero]
        rw [<- hsub]
        refine Finset.sum_le_sum fun i _ => ?_
        have := mul_le_mul_of_nonneg_left (hy.1.1 i).2 (hw_nn i); linarith
      linarith
  -- Step 2: Positive support of any tight `0/1` point has size at most `3`.
  let posSupp : (Fin n -> Bool) -> Finset (Fin n) := fun a => Finset.univ.filter fun i => a i = true /\ 0 < w i
  have hdot_posSupp : forall (u : Fin n -> Rat) (a : Fin n -> Bool),
      (forall i, w i = 0 -> u i = 0) ->
      dotProduct u (boolToRat a) = Finset.sum (posSupp a) u := by
    intro u a hu0; unfold dotProduct
    have hsub : Finset.sum (posSupp a) (fun i => u i * boolToRat a i) =
        Finset.sum Finset.univ (fun i => u i * boolToRat a i) :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ hnot => by
        by_cases ha : a i = true
        . have hw0 : w i = 0 := by
            have hle : Not (0 < w i) := fun hpos =>
              hnot (Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) (And.intro ha hpos)))
            exact le_antisymm (le_of_not_gt hle) (hw_nn i)
          rw [hu0 i hw0, zero_mul]
        . have haf : a i = false := Bool.eq_false_iff.mpr ha
          unfold boolToRat; simp [haf]
    rw [<- hsub]; refine Finset.sum_congr rfl fun i hi => by
      unfold boolToRat; simp [(Finset.mem_filter.mp hi).2.1]
  have htight_sum : forall a : Fin n -> Bool, dotProduct w (boolToRat a) = 1 ->
      Finset.sum (posSupp a) w = 1 := fun a ha => by
    rw [<- hdot_posSupp w a (fun _ h => h)]; exact ha
  have htight_card_le3 : forall a : Fin n -> Bool, dotProduct w (boolToRat a) = 1 ->
      (posSupp a).card <= 3 := by
    intro a ha; by_contra hgt
    cases Finset.exists_subset_card_eq (by omega : 3 <= (posSupp a).card) with | intro A hA =>
      have hdiff_ne : (posSupp a \ A).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA.1]; omega)
      cases hdiff_ne with | intro r hr =>
        have hr_in : Membership.mem (posSupp a) r := (Finset.mem_sdiff.mp hr).1
        have hr_notA : Not (Membership.mem A r) := (Finset.mem_sdiff.mp hr).2
        have hsub : LE.le (insert r A) (posSupp a) := Finset.insert_subset_iff.mpr (And.intro hr_in hA.1)
        have hsum_le : Finset.sum (insert r A) w <= Finset.sum (posSupp a) w :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hw_nn i)
        rw [Finset.sum_insert hr_notA, htight_sum a ha] at hsum_le
        have hwr : 0 < w r := (Finset.mem_filter.mp hr_in).2.2
        linarith [hsum3 A hA.2]
  -- Helper: vanishing `u` on all tight `0/1` points forces `u = 0`.
  have huniq_zero : forall u : Fin n -> Rat,
      (forall a : Fin n -> Bool, dotProduct w (boolToRat a) = 1 -> dotProduct u (boolToRat a) = 0) -> u = 0 := by
    intro u hu
    have h1 : forall x, Membership.mem (cubeVertices n) x -> dotProduct w x = 1 -> dotProduct u x = 0 := by
      intro x hx hwx
      cases exists_boolToRat_of_mem_cubeVertices hx with | intro a ha =>
        rw [<- ha] at hwx; rw [<- ha]; exact hu a hwx
    cases huniq u 0 h1 with | intro t ht =>
      have ht0 : t = 0 := ht.2.symm; rw [ht.1, ht0, zero_smul]
  -- Step 3: Perturbation vector `vGamma gamma` vanishes on all tight points with `|posSupp| <= 2`.
  let vGamma : Rat -> Fin n -> Rat := fun gamma i =>
    if w i = gamma then 1 else if w i = 1 - gamma then -1 else 0
  have hvGamma_zero : forall (gamma : Rat), 0 < gamma -> gamma < 1 / 2 ->
      forall i, w i = 0 -> vGamma gamma i = 0 := fun gamma hg0 hg1 i hi => by
    dsimp only [vGamma]; have h1 : Ne (w i) gamma := by linarith
    have h2 : Ne (w i) (1 - gamma) := by linarith
    simp [h1, h2]
  have hvGamma_dot_le2 : forall (gamma : Rat), 0 < gamma -> gamma < 1 / 2 ->
      forall a : Fin n -> Bool, dotProduct w (boolToRat a) = 1 -> (posSupp a).card <= 2 ->
      dotProduct (vGamma gamma) (boolToRat a) = 0 := by
    intro gamma hg0 hg1 a ha hle2
    rw [hdot_posSupp (vGamma gamma) a (hvGamma_zero gamma hg0 hg1)]
    have hsum1 := htight_sum a ha
    have hcard_ne0 : Ne (posSupp a).card 0 := by
      intro h0; rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hsum1; norm_num at hsum1
    have hcases : (posSupp a).card = 1 \/ (posSupp a).card = 2 := by omega
    rcases hcases with hc1 | hc2
    . cases Finset.card_eq_one.mp hc1 with | intro i hi =>
        rw [hi, Finset.sum_singleton] at hsum1; rw [hi, Finset.sum_singleton]
        have h1 : Ne (w i) gamma := by linarith
        have h2 : Ne (w i) (1 - gamma) := by linarith
        simp [h1, h2]
    . cases Finset.card_eq_two.mp hc2 with | intro i hi => cases hi with | intro j hij =>
        rw [hij.2, Finset.sum_pair hij.1] at hsum1; rw [hij.2, Finset.sum_pair hij.1]
        by_cases hwi : w i = gamma
        . have hwj : w j = 1 - gamma := by linarith
          have hne : Ne (1 - gamma) gamma := by linarith
          simp [hwi, hwj, hne]
        . by_cases hwi2 : w i = 1 - gamma
          . have hwj : w j = gamma := by linarith
            have hne : Ne (1 - gamma) gamma := by linarith
            simp [hwi2, hwj, hne]
          . have hwj1 : Ne (w j) gamma := by intro h; exact hwi2 (by linarith)
            have hwj2 : Ne (w j) (1 - gamma) := by intro h; exact hwi (by linarith)
            simp [hwi, hwi2, hwj1, hwj2]
  -- Step 4: Case split on whether any tight `0/1` point has `(posSupp a).card = 3`.
  let J0 : Finset (Fin n) := Finset.univ.filter fun i => w i = 0
  by_cases hex3 : exists a0 : Fin n -> Bool, dotProduct w (boolToRat a0) = 1 /\ (posSupp a0).card = 3
  . -- Case 2: There exists a tight `0/1` point `a0` with `|posSupp a0| = 3`.
    cases hex3 with | intro a0 ha0 =>
      let A0 : Finset (Fin n) := posSupp a0
      have hA0_card : A0.card = 3 := ha0.2
      have hA0_sum : Finset.sum A0 w = 1 := htight_sum a0 ha0.1
      -- Substep 4a: Every `x in A0` and `r notin A0` satisfies `w x <= w r`.
      have hA0_min : forall x r : Fin n, Membership.mem A0 x -> Not (Membership.mem A0 r) -> w x <= w r := by
        intro x r hx hr
        have hnot_er : Not (Membership.mem (A0.erase x) r) := fun h => hr (Finset.mem_of_mem_erase h)
        have hcard' : (insert r (A0.erase x)).card = 3 := by
          rw [Finset.card_insert_of_notMem hnot_er, Finset.card_erase_of_mem hx, hA0_card]
        have hge1 := hsum3 (insert r (A0.erase x)) hcard'
        rw [Finset.sum_insert hnot_er] at hge1
        have hadd := Finset.add_sum_erase A0 w hx
        linarith
      -- Substep 4b: Every coordinate has `0 < w i` (`J0 = empty`).
      have hw_pos : forall r : Fin n, 0 < w r := by
        intro r
        by_cases hrA : Membership.mem A0 r
        . exact (Finset.mem_filter.mp hrA).2.2
        . have hneA : A0.Nonempty := Finset.card_pos.mp (by omega)
          cases hneA with | intro x hx =>
            exact lt_of_lt_of_le (Finset.mem_filter.mp hx).2.2 (hA0_min x r hx hrA)
      -- Substep 4c: For ANY tight `a` with `|posSupp a| = 3` and ANY `f : Rat -> Rat`,
      -- `sum_{posSupp a} (f o w) = sum_{A0} (f o w)`.
      have hcard3_sum_eq : forall (a : Fin n -> Bool), dotProduct w (boolToRat a) = 1 ->
          (posSupp a).card = 3 -> forall f : Rat -> Rat,
            Finset.sum (posSupp a) (fun i => f (w i)) = Finset.sum A0 (fun i => f (w i)) := by
        intro a ha ha3 f
        let A1 : Finset (Fin n) := posSupp a
        have hA1_min : forall y x : Fin n, Membership.mem A1 y -> Not (Membership.mem A1 x) -> w y <= w x := by
          intro y x hy hx
          have hnot_er : Not (Membership.mem (A1.erase y) x) := fun h => hx (Finset.mem_of_mem_erase h)
          have hcard' : (insert x (A1.erase y)).card = 3 := by
            rw [Finset.card_insert_of_notMem hnot_er, Finset.card_erase_of_mem hy, ha3]
          have hge1 := hsum3 (insert x (A1.erase y)) hcard'
          rw [Finset.sum_insert hnot_er] at hge1
          have hadd := Finset.add_sum_erase A1 w hy
          linarith [htight_sum a ha]
        have hsplit1 : Finset.sum A1 (fun i => f (w i)) =
            Finset.sum (Inter.inter A1 A0) (fun i => f (w i)) + Finset.sum (A1 \ A0) (fun i => f (w i)) := by
          have hd : Disjoint (Inter.inter A1 A0) (A1 \ A0) := Finset.disjoint_left.mpr fun i h1 h2 =>
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
          rw [<- Finset.sum_union hd]; congr 1; ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          by_cases h0 : Membership.mem A0 i <;> simp [h0]
        have hsplit0 : Finset.sum A0 (fun i => f (w i)) =
            Finset.sum (Inter.inter A1 A0) (fun i => f (w i)) + Finset.sum (A0 \ A1) (fun i => f (w i)) := by
          have hd : Disjoint (Inter.inter A1 A0) (A0 \ A1) := Finset.disjoint_left.mpr fun i h1 h2 =>
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
          rw [<- Finset.sum_union hd]; congr 1; ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          by_cases h1 : Membership.mem A1 i <;> simp [h1]
        have hcards_eq : (A1 \ A0).card = (A0 \ A1).card := by
          have hc1 : (Inter.inter A1 A0).card + (A1 \ A0).card = 3 := by
            rw [Finset.card_inter_add_card_sdiff]; exact ha3
          have hc0 : (Inter.inter A0 A1).card + (A0 \ A1).card = 3 := by
            rw [Finset.card_inter_add_card_sdiff]; exact hA0_card
          rw [Finset.inter_comm] at hc0; omega
        rw [hsplit1, hsplit0]; congr 1
        by_cases hemp : (A1 \ A0).card = 0
        . have h1 : A1 \ A0 = EmptyCollection.emptyCollection := Finset.card_eq_zero.mp hemp
          have h0 : A0 \ A1 = EmptyCollection.emptyCollection := Finset.card_eq_zero.mp (by omega)
          rw [h1, h0]
        . cases Finset.card_pos.mp (by omega : 0 < (A1 \ A0).card) with | intro y0 hy0 =>
          cases Finset.card_pos.mp (by omega : 0 < (A0 \ A1).card) with | intro x0 hx0 =>
            have hw_xy : w x0 = w y0 := le_antisymm
              (hA0_min x0 y0 (Finset.mem_sdiff.mp hx0).1 (Finset.mem_sdiff.mp hy0).2)
              (hA1_min y0 x0 (Finset.mem_sdiff.mp hy0).1 (Finset.mem_sdiff.mp hx0).2)
            have hs1 : Finset.sum (A1 \ A0) (fun i => f (w i)) = Finset.sum (A1 \ A0) (fun _ => f (w x0)) :=
              Finset.sum_congr rfl fun y hy => by
                have heq : w y = w x0 := le_antisymm
                  (hA1_min y x0 (Finset.mem_sdiff.mp hy).1 (Finset.mem_sdiff.mp hx0).2)
                  (hA0_min x0 y (Finset.mem_sdiff.mp hx0).1 (Finset.mem_sdiff.mp hy).2)
                rw [heq]
            have hs0 : Finset.sum (A0 \ A1) (fun i => f (w i)) = Finset.sum (A0 \ A1) (fun _ => f (w x0)) :=
              Finset.sum_congr rfl fun x hx => by
                have heq : w x = w y0 := le_antisymm
                  (hA0_min x y0 (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy0).2)
                  (hA1_min y0 x (Finset.mem_sdiff.mp hy0).1 (Finset.mem_sdiff.mp hx).2)
                rw [heq, hw_xy]
            rw [hs1, hs0, Finset.sum_const, Finset.sum_const, hcards_eq]
      -- Substep 4d: For `gamma in (0, 1/2)`, `dotProduct (vGamma gamma) (boolToRat a)` is constant
      -- `lam gamma := sum_{A0} (vGamma gamma)` on all tight `|posSupp| = 3` points, and nonzero if `gamma` appears!
      have hvGamma_dot_eq3 : forall (gamma : Rat), 0 < gamma -> gamma < 1 / 2 ->
          forall a : Fin n -> Bool, dotProduct w (boolToRat a) = 1 -> (posSupp a).card = 3 ->
          dotProduct (vGamma gamma) (boolToRat a) = Finset.sum A0 (vGamma gamma) := by
        intro gamma hg0 hg1 a ha ha3
        rw [hdot_posSupp (vGamma gamma) a (hvGamma_zero gamma hg0 hg1)]
        exact hcard3_sum_eq a ha ha3 (fun r => if r = gamma then 1 else if r = 1 - gamma then -1 else 0)
      have hlam_ne0 : forall (gamma : Rat), 0 < gamma -> gamma < 1 / 2 ->
          (exists i : Fin n, w i = gamma \/ w i = 1 - gamma) -> Ne (Finset.sum A0 (vGamma gamma)) 0 := by
        intro gamma hg0 hg1 hex hlam0
        have hv0 : vGamma gamma = 0 := huniq_zero (vGamma gamma) fun a ha => by
          have hc := htight_card_le3 a ha
          by_cases h3 : (posSupp a).card = 3
          . rw [hvGamma_dot_eq3 gamma hg0 hg1 a ha h3, hlam0]
          . exact hvGamma_dot_le2 gamma hg0 hg1 a ha (by omega)
        cases hex with | intro i hi =>
          have hvi := congrFun hv0 i; change vGamma gamma i = 0 at hvi; dsimp only [vGamma] at hvi
          rcases hi with h1 | h2
          . simp [h1] at hvi
          . have hne : Ne (1 - gamma) gamma := by linarith
            simp [h2, hne] at hvi
      have hgamma_uniq : forall (g1 g2 : Rat), 0 < g1 -> g1 < 1 / 2 -> 0 < g2 -> g2 < 1 / 2 ->
          (exists i : Fin n, w i = g1 \/ w i = 1 - g1) ->
          (exists i : Fin n, w i = g2 \/ w i = 1 - g2) -> g1 = g2 := by
        intro g1 g2 hg10 hg11 hg20 hg21 hex1 hex2
        by_contra hne
        let l1 : Rat := Finset.sum A0 (vGamma g1)
        let l2 : Rat := Finset.sum A0 (vGamma g2)
        let u : Fin n -> Rat := fun i => l2 * vGamma g1 i - l1 * vGamma g2 i
        have hu0 : u = 0 := huniq_zero u fun a ha => by
          have hdot_u : dotProduct u (boolToRat a) =
              l2 * dotProduct (vGamma g1) (boolToRat a) - l1 * dotProduct (vGamma g2) (boolToRat a) := by
            unfold dotProduct; dsimp only [u]
            rw [Finset.mul_sum, Finset.mul_sum, <- Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [hdot_u]
          have hc := htight_card_le3 a ha
          by_cases h3 : (posSupp a).card = 3
          . rw [hvGamma_dot_eq3 g1 hg10 hg11 a ha h3, hvGamma_dot_eq3 g2 hg20 hg21 a ha h3]; dsimp only [l1, l2]; ring
          . rw [hvGamma_dot_le2 g1 hg10 hg11 a ha (by omega), hvGamma_dot_le2 g2 hg20 hg21 a ha (by omega)]; ring
        cases hex1 with | intro i1 hi1 =>
          have hvg2_0 : vGamma g2 i1 = 0 := by
            dsimp only [vGamma]
            rcases hi1 with ha | hb
            . have h1 : Ne (w i1) g2 := by rw [ha]; exact hne
              have h2 : Ne (w i1) (1 - g2) := by linarith
              simp [h1, h2]
            . have h1 : Ne (w i1) g2 := by linarith
              have h2 : Ne (w i1) (1 - g2) := by intro h; apply hne; linarith
              simp [h1, h2]
          have hvg1_ne : Ne (vGamma g1 i1) 0 := by
            dsimp only [vGamma]
            rcases hi1 with ha | hb
            . simp [ha]
            . have h1 : Ne (1 - g1) g1 := by linarith
              simp [hb, h1]
          have hui1 := congrFun hu0 i1; change l2 * vGamma g1 i1 - l1 * vGamma g2 i1 = 0 at hui1
          rw [hvg2_0, mul_zero, sub_zero] at hui1
          exact hlam_ne0 g2 hg20 hg21 hex2 ((mul_eq_zero.mp hui1).resolve_right hvg1_ne)
      -- Substep 4e: Find the unique `alpha in (0, 1/2)` and solve `m * alpha + (3 - m) * (1/2) = 1`.
      have hex_alpha : exists alpha : Rat, 0 < alpha /\ alpha < 1 / 2 /\ exists i : Fin n, w i = alpha := by
        have hlt_half : exists i, Membership.mem A0 i /\ w i < 1 / 2 := by
          by_contra hnone
          have hge : Finset.sum A0 (fun _ => (1 / 2 : Rat)) <= Finset.sum A0 w :=
            Finset.sum_le_sum fun i hi => by
              by_contra hlt; exact hnone (Exists.intro i (And.intro hi (lt_of_not_ge hlt)))
          rw [Finset.sum_const, hA0_card, nsmul_eq_mul] at hge; linarith
        cases hlt_half with | intro i0 hi0 =>
          exact Exists.intro (w i0) (And.intro (hw_pos i0) (And.intro hi0.2 (Exists.intro i0 rfl)))
      cases hex_alpha with | intro alpha halpha =>
        have hw_vals : forall i : Fin n, w i = alpha \/ w i = 1 / 2 \/ w i = 1 - alpha \/ w i = 1 := by
          intro i
          by_cases hhalf : w i = 1 / 2
          . exact Or.inr (Or.inl hhalf)
          . by_cases hone : w i = 1
            . exact Or.inr (Or.inr (Or.inr hone))
            . have hpos_i := hw_pos i
              have hlt1 : w i < 1 := lt_of_le_of_ne (hw_le1 i) hone
              rcases lt_or_gt_of_ne hhalf with hlt | hgt
              . have heq := hgamma_uniq (w i) alpha hpos_i hlt halpha.1 halpha.2.1
                  (Exists.intro i (Or.inl rfl))
                  (by cases halpha.2.2 with | intro j hj => exact Exists.intro j (Or.inl hj))
                exact Or.inl heq
              . have heq := hgamma_uniq (1 - w i) alpha (by linarith) (by linarith) halpha.1 halpha.2.1
                  (Exists.intro i (Or.inr (by ring)))
                  (by cases halpha.2.2 with | intro j hj => exact Exists.intro j (Or.inl hj))
                exact Or.inr (Or.inr (Or.inl (by linarith)))
        have hA0_vals : forall i, Membership.mem A0 i -> w i = alpha \/ w i = 1 / 2 := by
          intro i hi
          have hge_alpha : forall j : Fin n, alpha <= w j := fun j => by
            rcases hw_vals j with h | h | h | h <;> linarith [halpha.1, halpha.2.1]
          have her_card : (A0.erase i).card = 2 := by rw [Finset.card_erase_of_mem hi, hA0_card]
          have her_sum : 2 * alpha <= Finset.sum (A0.erase i) w := by
            have h1 := Finset.sum_le_sum (s := A0.erase i) (fun j _ => hge_alpha j)
            rw [Finset.sum_const, her_card, nsmul_eq_mul] at h1; push_cast at h1; linarith
          have hadd := Finset.add_sum_erase A0 w hi
          rcases hw_vals i with h | h | h | h
          . exact Or.inl h
          . exact Or.inr h
          . linarith [halpha.1]
          . linarith [halpha.1]
        let A_al := A0.filter fun i => w i = alpha
        let A_hf := A0.filter fun i => w i = 1 / 2
        have hdisjA : Disjoint A_al A_hf := Finset.disjoint_left.mpr fun i h1 h2 => by
          have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2
          linarith [halpha.2.1]
        have hunionA : Union.union A_al A_hf = A0 := by
          ext i; simp only [A_al, A_hf, Finset.mem_union, Finset.mem_filter]; constructor
          . intro h; rcases h with h1 | h2
            . exact h1.1
            . exact h2.1
          . intro hi; rcases hA0_vals i hi with h1 | h2
            . exact Or.inl (And.intro hi h1)
            . exact Or.inr (And.intro hi h2)
        have hcardA : A_al.card + A_hf.card = 3 := by
          rw [<- Finset.card_union_of_disjoint hdisjA, hunionA]; exact hA0_card
        have hsumA_eq : (A_al.card : Rat) * alpha + (A_hf.card : Rat) * (1 / 2) = 1 := by
          have h1 : Finset.sum A0 w = Finset.sum A_al w + Finset.sum A_hf w := by
            rw [<- hunionA, Finset.sum_union hdisjA]
          have h2 : Finset.sum A_al w = (A_al.card : Rat) * alpha := by
            have heq : Finset.sum A_al w = Finset.sum A_al (fun _ => alpha) :=
              Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
            rw [heq, Finset.sum_const, nsmul_eq_mul]
          have h3 : Finset.sum A_hf w = (A_hf.card : Rat) * (1 / 2) := by
            have heq : Finset.sum A_hf w = Finset.sum A_hf (fun _ => (1 / 2 : Rat)) :=
              Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
            rw [heq, Finset.sum_const, nsmul_eq_mul]
          linarith
        have hm_cases : A_al.card = 2 \/ A_al.card = 3 := by
          have h0 : Ne A_al.card 0 := fun h => by
            have hf3 : A_hf.card = 3 := by omega
            rw [h, hf3] at hsumA_eq; norm_num at hsumA_eq
          have h1 : Ne A_al.card 1 := fun h => by
            have hf2 : A_hf.card = 2 := by omega
            rw [h, hf2] at hsumA_eq; norm_num at hsumA_eq; linarith [halpha.1]
          omega
        rcases hm_cases with hm2 | hm3
        . -- Form (8): `alpha = 1/4`, `K = 4`, `|I_1| = 2`, `|I_2| >= 2`.
          have hhf1 : A_hf.card = 1 := by omega
          have hal_eq : alpha = 1 / 4 := by rw [hm2, hhf1] at hsumA_eq; norm_num at hsumA_eq; linarith
          let c' : Fin n -> Nat := fun i =>
            if w i = 1 / 4 then 1 else if w i = 1 / 2 then 2 else if w i = 3 / 4 then 3 else 4
          have hc'_eq : forall i, (c' i : Rat) = (4 : Rat) * w i := fun i => by
            dsimp only [c']; rcases hw_vals i with h | h | h | h <;> rw [hal_eq] at * <;> rw [h] <;> norm_num
          have hc'_vals : forall i, c' i = 1 \/ c' i = 2 \/ c' i = 3 \/ c' i = 4 := fun i => by
            have h := hc'_eq i
            rcases hw_vals i with hv | hv | hv | hv
            . rw [hal_eq] at hv; rw [hv] at h; norm_num at h; exact Or.inl (by exact_mod_cast h)
            . rw [hv] at h; norm_num at h; exact Or.inr (Or.inl (by exact_mod_cast h))
            . rw [hal_eq] at hv; rw [hv] at h; norm_num at h; exact Or.inr (Or.inr (Or.inl (by exact_mod_cast h)))
            . rw [hv] at h; norm_num at h; exact Or.inr (Or.inr (Or.inr (by exact_mod_cast h)))
          let I1 := Finset.univ.filter fun i : Fin n => c' i = 1
          let I2 := Finset.univ.filter fun i : Fin n => c' i = 2
          have hI1_ge2 : 2 <= I1.card := by
            have hsub : LE.le A_al I1 := fun i hi => Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) (by
              have hwi : w i = 1 / 4 := by rw [<- hal_eq]; exact (Finset.mem_filter.mp hi).2
              have h := hc'_eq i; rw [hwi] at h; norm_num at h; exact_mod_cast h))
            exact le_trans (by omega : 2 <= A_al.card) (Finset.card_le_card hsub)
          have hI1_le2 : I1.card <= 2 := by
            by_contra hgt
            cases Finset.exists_subset_card_eq (by omega : 3 <= I1.card) with | intro B hB =>
              have hsumB : Finset.sum B w = 3 / 4 := by
                have h1 : Finset.sum B w = Finset.sum B (fun _ => (1 / 4 : Rat)) :=
                  Finset.sum_congr rfl fun i hi => by
                    have hci : c' i = 1 := (Finset.mem_filter.mp (hB.1 hi)).2
                    have h := hc'_eq i; rw [hci] at h; norm_num at h; linarith
                rw [h1, Finset.sum_const, hB.2, nsmul_eq_mul]; norm_num
              linarith [hsum3 B hB.2]
          have hI1_eq2 : I1.card = 2 := by omega
          have hI2_ge1 : 1 <= I2.card := by
            have hsub : LE.le A_hf I2 := fun i hi => Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) (by
              have hwi : w i = 1 / 2 := (Finset.mem_filter.mp hi).2
              have h := hc'_eq i; rw [hwi] at h; norm_num at h; exact_mod_cast h))
            exact le_trans (by omega : 1 <= A_hf.card) (Finset.card_le_card hsub)
          have hI2_ge2 : 2 <= I2.card := by
            by_contra hlt2
            have hI2_eq1 : I2.card = 1 := by omega
            let u : Fin n -> Rat := fun i =>
              if c' i = 1 then 1 else if c' i = 2 then -2 else if c' i = 3 then -1 else 0
            have hu0 : u = 0 := huniq_zero u fun a ha => by
              have hsum4 : Finset.sum (posSupp a) c' = 4 := by
                have hQ : ((Finset.sum (posSupp a) c' : Nat) : Rat) = 4 := by
                  rw [Nat.cast_sum]
                  have h1 : Finset.sum (posSupp a) (fun i => (c' i : Rat)) = 4 * Finset.sum (posSupp a) w := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hc'_eq i
                  rw [h1, htight_sum a ha]; norm_num
                exact_mod_cast hQ
              rw [hdot_posSupp u a (fun i h0 => False.elim (ne_of_gt (hw_pos i) h0))]
              by_cases hex2 : exists q, Membership.mem (posSupp a) q /\ c' q = 2
              . cases hex2 with | intro q hq =>
                  have her2 : Finset.sum ((posSupp a).erase q) c' = 2 := by
                    have hadd : c' q + Finset.sum ((posSupp a).erase q) c' = Finset.sum (posSupp a) c' :=
                      Finset.add_sum_erase (posSupp a) c' hq.1
                    omega
                  have her_sub_I1 : LE.le ((posSupp a).erase q) I1 := by
                    intro r hr
                    have hne_q : Ne r q := (Finset.mem_erase.mp hr).1
                    have hle2 : c' r <= 2 := by
                      have h1 : c' r <= Finset.sum ((posSupp a).erase q) c' :=
                        Finset.single_le_sum (f := c') (fun _ _ => Nat.zero_le _) hr
                      omega
                    have hne2 : Ne (c' r) 2 := fun hc2 => by
                      cases Finset.card_eq_one.mp hI2_eq1 with | intro q0 hq0 =>
                        have hq_in : Membership.mem I2 q := Finset.mem_filter.mpr (And.intro (Finset.mem_univ q) hq.2)
                        have hr_in : Membership.mem I2 r := Finset.mem_filter.mpr (And.intro (Finset.mem_univ r) hc2)
                        rw [hq0, Finset.mem_singleton] at hq_in hr_in; exact hne_q (hr_in.trans hq_in.symm)
                    rcases hc'_vals r with h1 | h2 | h3 | h4
                    . exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ r) h1)
                    . exact False.elim (hne2 h2)
                    . omega
                    . omega
                  have her_card : ((posSupp a).erase q).card = 2 := by
                    have h1 : Finset.sum ((posSupp a).erase q) c' = ((posSupp a).erase q).card := by
                      have heq : Finset.sum ((posSupp a).erase q) c' = Finset.sum ((posSupp a).erase q) (fun _ => 1) :=
                        Finset.sum_congr rfl fun r hr => (Finset.mem_filter.mp (her_sub_I1 hr)).2
                      rw [heq, Finset.sum_const, smul_eq_mul, mul_one]
                    omega
                  rw [<- Finset.add_sum_erase (posSupp a) u hq.1]
                  have huq : u q = -2 := by dsimp only [u]; rw [hq.2]; norm_num
                  have huer : Finset.sum ((posSupp a).erase q) u = 2 := by
                    have h1 : Finset.sum ((posSupp a).erase q) u =
                        Finset.sum ((posSupp a).erase q) (fun _ => (1 : Rat)) :=
                      Finset.sum_congr rfl fun r hr => by
                        have hc1 : c' r = 1 := (Finset.mem_filter.mp (her_sub_I1 hr)).2
                        dsimp only [u]; rw [hc1]; norm_num
                    rw [h1, Finset.sum_const, her_card, nsmul_eq_mul]; norm_num
                  linarith
              . -- No `c' = 2` element in `posSupp a`.
                by_cases hex4 : exists r, Membership.mem (posSupp a) r /\ c' r = 4
                . cases hex4 with | intro r hr =>
                    have hps_eq : posSupp a = {r} := by
                      ext j; simp only [Finset.mem_singleton]; constructor
                      . intro hj; by_contra hne
                        have h1 : c' j <= Finset.sum ((posSupp a).erase r) c' :=
                          Finset.single_le_sum (f := c') (fun _ _ => Nat.zero_le _)
                            (Finset.mem_erase.mpr (And.intro hne hj))
                        have hadd : c' r + Finset.sum ((posSupp a).erase r) c' = Finset.sum (posSupp a) c' :=
                          Finset.add_sum_erase (posSupp a) c' hr.1
                        have hpos : 1 <= c' j := by rcases hc'_vals j with h | h | h | h <;> omega
                        omega
                      . intro hj; rw [hj]; exact hr.1
                    rw [hps_eq, Finset.sum_singleton, hr.2]; norm_num
                . by_cases hex3 : exists r, Membership.mem (posSupp a) r /\ c' r = 3
                  . cases hex3 with | intro r hr =>
                      have her1 : Finset.sum ((posSupp a).erase r) c' = 1 := by
                        have hadd : c' r + Finset.sum ((posSupp a).erase r) c' = Finset.sum (posSupp a) c' :=
                          Finset.add_sum_erase (posSupp a) c' hr.1
                        omega
                      have her_ne : ((posSupp a).erase r).Nonempty := by
                        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at her1; omega
                      cases her_ne with | intro s hs =>
                        have hcs1 : c' s = 1 := by
                          have h1 : c' s <= Finset.sum ((posSupp a).erase r) c' :=
                            Finset.single_le_sum (f := c') (fun _ _ => Nat.zero_le _) hs
                          have hpos : 1 <= c' s := by rcases hc'_vals s with h | h | h | h <;> omega
                          omega
                        have her_eq : (posSupp a).erase r = {s} := by
                          ext j; simp only [Finset.mem_singleton]; constructor
                          . intro hj; by_contra hne
                            have h1 : c' j <= Finset.sum (((posSupp a).erase r).erase s) c' :=
                              Finset.single_le_sum (f := c') (fun _ _ => Nat.zero_le _)
                                (Finset.mem_erase.mpr (And.intro hne hj))
                            have hadd : c' s + Finset.sum (((posSupp a).erase r).erase s) c' =
                                Finset.sum ((posSupp a).erase r) c' :=
                              Finset.add_sum_erase ((posSupp a).erase r) c' hs
                            have hpos : 1 <= c' j := by rcases hc'_vals j with h | h | h | h <;> omega
                            omega
                          . intro hj; rw [hj]; exact hs
                        rw [<- Finset.add_sum_erase (posSupp a) u hr.1, her_eq, Finset.sum_singleton]
                        dsimp only [u]; rw [hr.2, hcs1]; norm_num
                  . -- All elements in `posSupp a` have `c' i = 1`, impossible since `|I1| = 2 < 4`!
                    have hsubI1 : LE.le (posSupp a) I1 := fun r hr => by
                      rcases hc'_vals r with h1 | h2 | h3 | h4
                      . exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ r) h1)
                      . exact False.elim (hex2 (Exists.intro r (And.intro hr h2)))
                      . exact False.elim (hex3 (Exists.intro r (And.intro hr h3)))
                      . exact False.elim (hex4 (Exists.intro r (And.intro hr h4)))
                    have hsum_eq : Finset.sum (posSupp a) c' = (posSupp a).card := by
                      have h1 : Finset.sum (posSupp a) c' = Finset.sum (posSupp a) (fun _ => 1) :=
                        Finset.sum_congr rfl fun r hr => (Finset.mem_filter.mp (hsubI1 hr)).2
                      rw [h1, Finset.sum_const, smul_eq_mul, mul_one]
                    have hle := Finset.card_le_card hsubI1
                    omega
            cases Finset.card_pos.mp (by omega : 0 < I1.card) with | intro i1 hi1 =>
              have hval := congrFun hu0 i1; change u i1 = 0 at hval; dsimp only [u] at hval
              rw [(Finset.mem_filter.mp hi1).2] at hval; norm_num at hval
          refine Exists.intro 4 (Exists.intro c' (And.intro (by omega) (And.intro (by omega) (And.intro hc'_eq ?_))))
          refine And.intro (Finset.disjoint_empty_right Finset.univ)
            (Or.inr (Or.inr (Or.inr (Or.inl (And.intro rfl ?_)))))
          have hceff : forall i, (if Membership.mem (Union.union Finset.univ EmptyCollection.emptyCollection) i
              then c' i else 0) = c' i := fun i => by simp
          simp_rw [hceff]
          exact And.intro hc'_vals (And.intro hI1_eq2 hI2_ge2)
        . -- `alpha = 1/3`: Form (7) (`J_{1/2} = empty`) or Form (9) (`J_{1/2}` nonempty)!
          have hhf0 : A_hf.card = 0 := by omega
          have hal_eq : alpha = 1 / 3 := by rw [hm3, hhf0] at hsumA_eq; norm_num at hsumA_eq; linarith
          let Jhf : Finset (Fin n) := Finset.univ.filter fun i => w i = 1 / 2
          by_cases hJhf0 : Jhf.card = 0
          . -- Form (7): `K = 3`, `w i in {1/3, 2/3, 1}`, `|I_1| >= 3`.
            let c' : Fin n -> Nat := fun i => if w i = 1 / 3 then 1 else if w i = 2 / 3 then 2 else 3
            have hno_hf : forall i : Fin n, Ne (w i) (1 / 2) := fun i hi => by
              have hpos : 0 < Jhf.card := Finset.card_pos.mpr
                (Exists.intro i (Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) hi)))
              omega
            have hc'_eq : forall i, (c' i : Rat) = (3 : Rat) * w i := fun i => by
              dsimp only [c']
              rcases hw_vals i with h | h | h | h
              . rw [hal_eq] at h; rw [h]; norm_num
              . exact False.elim (hno_hf i h)
              . rw [hal_eq] at h; rw [h]; norm_num
              . rw [h]; norm_num
            have hc'_vals : forall i, c' i = 1 \/ c' i = 2 \/ c' i = 3 := fun i => by
              have h := hc'_eq i
              rcases hw_vals i with hv | hv | hv | hv
              . rw [hal_eq] at hv; rw [hv] at h; norm_num at h; exact Or.inl (by exact_mod_cast h)
              . exact False.elim (hno_hf i hv)
              . rw [hal_eq] at hv; rw [hv] at h; norm_num at h; exact Or.inr (Or.inl (by exact_mod_cast h))
              . rw [hv] at h; norm_num at h; exact Or.inr (Or.inr (by exact_mod_cast h))
            have hI1_ge3 : 3 <= (Finset.univ.filter fun i : Fin n => c' i = 1).card := by
              have hsub : LE.le A_al (Finset.univ.filter fun i : Fin n => c' i = 1) := fun i hi =>
                Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) (by
                  have hwi : w i = 1 / 3 := by rw [<- hal_eq]; exact (Finset.mem_filter.mp hi).2
                  have h := hc'_eq i; rw [hwi] at h; norm_num at h; exact_mod_cast h))
              exact le_trans (by omega : 3 <= A_al.card) (Finset.card_le_card hsub)
            refine Exists.intro 3 (Exists.intro c' (And.intro (by omega) (And.intro (by omega) (And.intro hc'_eq ?_))))
            refine And.intro (Finset.disjoint_empty_right Finset.univ)
              (Or.inr (Or.inr (Or.inl (And.intro rfl ?_))))
            have hceff : forall i, (if Membership.mem (Union.union Finset.univ EmptyCollection.emptyCollection) i
                then c' i else 0) = c' i := fun i => by simp
            simp_rw [hceff]; exact And.intro hc'_vals hI1_ge3
          . -- Form (9): `K = 6`, `w i in {1/3, 1/2, 2/3, 1}`, `|I_2| >= 3`, `|I_3| >= 3`, `|I_2| >= 4 \/ |I_4| >= 1`.
            let c' : Fin n -> Nat := fun i =>
              if w i = 1 / 3 then 2 else if w i = 1 / 2 then 3 else if w i = 2 / 3 then 4 else 6
            have hc'_eq : forall i, (c' i : Rat) = (6 : Rat) * w i := fun i => by
              dsimp only [c']; rcases hw_vals i with h | h | h | h <;> rw [hal_eq] at * <;> rw [h] <;> norm_num
            have hc'_vals : forall i, c' i = 2 \/ c' i = 3 \/ c' i = 4 \/ c' i = 6 := fun i => by
              have h := hc'_eq i
              rcases hw_vals i with hv | hv | hv | hv
              . rw [hal_eq] at hv; rw [hv] at h; norm_num at h; exact Or.inl (by exact_mod_cast h)
              . rw [hv] at h; norm_num at h; exact Or.inr (Or.inl (by exact_mod_cast h))
              . rw [hal_eq] at hv; rw [hv] at h; norm_num at h; exact Or.inr (Or.inr (Or.inl (by exact_mod_cast h)))
              . rw [hv] at h; norm_num at h; exact Or.inr (Or.inr (Or.inr (by exact_mod_cast h)))
            let I2 := Finset.univ.filter fun i : Fin n => c' i = 2
            let I3 := Finset.univ.filter fun i : Fin n => c' i = 3
            let I4 := Finset.univ.filter fun i : Fin n => c' i = 4
            have hI2_ge3 : 3 <= I2.card := by
              have hsub : LE.le A_al I2 := fun i hi => Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) (by
                have hwi : w i = 1 / 3 := by rw [<- hal_eq]; exact (Finset.mem_filter.mp hi).2
                have h := hc'_eq i; rw [hwi] at h; norm_num at h; exact_mod_cast h))
              exact le_trans (by omega : 3 <= A_al.card) (Finset.card_le_card hsub)
            -- Parity key lemma: any tight `0/1` point touching `I3` must be a pair `{q1, q2} subseteq I3`!
            have hsum6 : forall a : Fin n -> Bool, dotProduct w (boolToRat a) = 1 ->
                Finset.sum (posSupp a) c' = 6 := fun a ha => by
              have hQ : ((Finset.sum (posSupp a) c' : Nat) : Rat) = 6 := by
                rw [Nat.cast_sum]
                have h1 : Finset.sum (posSupp a) (fun i => (c' i : Rat)) = 6 * Finset.sum (posSupp a) w := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hc'_eq i
                rw [h1, htight_sum a ha]; norm_num
              exact_mod_cast hQ
            have htouch_I3 : forall (a : Fin n -> Bool) (q : Fin n),
                dotProduct w (boolToRat a) = 1 -> Membership.mem (posSupp a) q -> c' q = 3 ->
                exists q2 : Fin n, Ne q2 q /\ c' q2 = 3 /\ posSupp a = {q, q2} := by
              intro a q ha hq hcq
              have hs6 := hsum6 a ha
              have her3 : Finset.sum ((posSupp a).erase q) c' = 3 := by
                have hadd : c' q + Finset.sum ((posSupp a).erase q) c' = Finset.sum (posSupp a) c' :=
                  Finset.add_sum_erase (posSupp a) c' hq
                omega
              have hex_q2 : exists q2, Membership.mem ((posSupp a).erase q) q2 /\ c' q2 = 3 := by
                by_contra hno3
                have heven : Dvd.dvd 2 (Finset.sum ((posSupp a).erase q) c') := by
                  refine Finset.dvd_sum fun r hr => ?_
                  change Dvd.dvd 2 (c' r)
                  rcases hc'_vals r with h | h | h | h
                  . rw [h]
                  . exact False.elim (hno3 (Exists.intro r (And.intro hr h)))
                  . rw [h]; decide
                  . rw [h]; decide
                rw [her3] at heven; cases heven with | intro k hk => omega
              cases hex_q2 with | intro q2 hq2 =>
                have hne : Ne q2 q := (Finset.mem_erase.mp hq2.1).1
                refine Exists.intro q2 (And.intro hne (And.intro hq2.2 ?_))
                ext r; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
                . intro hr; by_contra hnot
                  have hne_q : Ne r q := fun h => hnot (Or.inl h)
                  have hne_q2 : Ne r q2 := fun h => hnot (Or.inr h)
                  have hr_er : Membership.mem (((posSupp a).erase q).erase q2) r :=
                    Finset.mem_erase.mpr (And.intro hne_q2 (Finset.mem_erase.mpr (And.intro hne_q hr)))
                  have hle : c' r <= Finset.sum (((posSupp a).erase q).erase q2) c' :=
                    Finset.single_le_sum (f := c') (fun _ _ => Nat.zero_le _) hr_er
                  have hadd : c' q2 + Finset.sum (((posSupp a).erase q).erase q2) c' =
                      Finset.sum ((posSupp a).erase q) c' :=
                    Finset.add_sum_erase ((posSupp a).erase q) c' hq2.1
                  have hpos : 2 <= c' r := by rcases hc'_vals r with h | h | h | h <;> omega
                  omega
                . intro hr; rcases hr with h1 | h2
                  . rw [h1]; exact hq
                  . rw [h2]; exact Finset.mem_of_mem_erase hq2.1
            have hI3_eq_Jhf : I3 = Jhf := by
              ext i; simp only [I3, Jhf, Finset.mem_filter, Finset.mem_univ, true_and]
              have h := hc'_eq i; constructor
              . intro h3; rw [h3] at h; norm_num at h; linarith
              . intro h2; rw [h2] at h; norm_num at h; exact_mod_cast h
            have hI3_ge3 : 3 <= I3.card := by
              have hI3_pos : 1 <= I3.card := by rw [hI3_eq_Jhf]; omega
              by_contra hlt3
              have hcases : I3.card = 1 \/ I3.card = 2 := by omega
              rcases hcases with hc1 | hc2
              . cases Finset.card_eq_one.mp hc1 with | intro q hq =>
                  have hq_mem : Membership.mem I3 q := by rw [hq]; exact Finset.mem_singleton_self q
                  have hcq : c' q = 3 := (Finset.mem_filter.mp hq_mem).2
                  let eq_vec : Fin n -> Rat := fun i => if i = q then 1 else 0
                  have he0 : eq_vec = 0 := huniq_zero eq_vec fun a ha => by
                    rw [hdot_posSupp eq_vec a (fun i h0 => False.elim (ne_of_gt (hw_pos i) h0))]
                    have hqnot : Not (Membership.mem (posSupp a) q) := fun hqin => by
                      cases htouch_I3 a q ha hqin hcq with | intro q2 hq2 =>
                        have hq2_in : Membership.mem I3 q2 :=
                          Finset.mem_filter.mpr (And.intro (Finset.mem_univ q2) hq2.2.1)
                        rw [hq, Finset.mem_singleton] at hq2_in; exact hq2.1 hq2_in
                    exact Finset.sum_eq_zero fun r hr => by
                      have hne : Ne r q := fun h => hqnot (by rw [<- h]; exact hr)
                      simp [hne]
                  have hv := congrFun he0 q; dsimp only [eq_vec] at hv; simp at hv
              . cases Finset.card_eq_two.mp hc2 with | intro q1 hq1 => cases hq1 with | intro q2 hq12 =>
                  have hq1_mem : Membership.mem I3 q1 := by rw [hq12.2]; exact Finset.mem_insert_self q1 {q2}
                  have hq2_mem : Membership.mem I3 q2 := by
                    rw [hq12.2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q2)
                  have hcq1 : c' q1 = 3 := (Finset.mem_filter.mp hq1_mem).2
                  have hcq2 : c' q2 = 3 := (Finset.mem_filter.mp hq2_mem).2
                  let u : Fin n -> Rat := fun i => if i = q1 then 1 else if i = q2 then -1 else 0
                  have hu0 : u = 0 := huniq_zero u fun a ha => by
                    rw [hdot_posSupp u a (fun i h0 => False.elim (ne_of_gt (hw_pos i) h0))]
                    by_cases h1 : Membership.mem (posSupp a) q1
                    . cases htouch_I3 a q1 ha h1 hcq1 with | intro r hr =>
                        have hr_in : Membership.mem I3 r :=
                          Finset.mem_filter.mpr (And.intro (Finset.mem_univ r) hr.2.1)
                        rw [hq12.2, Finset.mem_insert, Finset.mem_singleton] at hr_in
                        have hr2 : r = q2 := hr_in.resolve_left hr.1
                        rw [hr.2.2, hr2, Finset.sum_pair hq12.1]; simp [Ne.symm hq12.1]
                    . by_cases h2 : Membership.mem (posSupp a) q2
                      . cases htouch_I3 a q2 ha h2 hcq2 with | intro r hr =>
                          have hr_in : Membership.mem I3 r :=
                            Finset.mem_filter.mpr (And.intro (Finset.mem_univ r) hr.2.1)
                          rw [hq12.2, Finset.mem_insert, Finset.mem_singleton] at hr_in
                          have hr1 : r = q1 := hr_in.resolve_right hr.1
                          rw [hr1] at hr
                          have h1in : Membership.mem (posSupp a) q1 := by
                            rw [hr.2.2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q1)
                          exact False.elim (h1 h1in)
                      . exact Finset.sum_eq_zero fun r hr => by
                          have hn1 : Ne r q1 := fun h => h1 (by rw [<- h]; exact hr)
                          have hn2 : Ne r q2 := fun h => h2 (by rw [<- h]; exact hr)
                          simp [hn1, hn2]
                  have hv := congrFun hu0 q1; dsimp only [u] at hv; simp at hv
            have hI2_or_I4 : 4 <= I2.card \/ 1 <= I4.card := by
              by_contra hboth
              have hI2_eq3 : I2.card = 3 := by omega
              have hI4_eq0 : I4.card = 0 := by omega
              cases Finset.exists_subset_card_eq (by omega : 2 <= I2.card) with | intro P hP =>
                cases Finset.card_eq_two.mp hP.2 with | intro p1 hp1 => cases hp1 with | intro p2 hp12 =>
                  let u : Fin n -> Rat := fun i => if i = p1 then 1 else if i = p2 then -1 else 0
                  have hu0 : u = 0 := huniq_zero u fun a ha => by
                    rw [hdot_posSupp u a (fun i h0 => False.elim (ne_of_gt (hw_pos i) h0))]
                    have hs6 := hsum6 a ha
                    by_cases htouch : exists r, Membership.mem (posSupp a) r /\ c' r = 2
                    . cases htouch with | intro r hr =>
                        -- Since `I4 = empty` and touching `I3` excludes `I2`, `posSupp a` must be `I2`!
                        have hsub_I2 : LE.le (posSupp a) I2 := fun j hj => by
                          rcases hc'_vals j with h2 | h3 | h4 | h6
                          . exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ j) h2)
                          . cases htouch_I3 a j ha hj h3 with | intro q2 hq2 =>
                              have hr_in : Membership.mem ({j, q2} : Finset (Fin n)) r := by rw [<- hq2.2.2]; exact hr.1
                              rcases Finset.mem_insert.mp hr_in with h | h
                              . rw [h] at hr; omega
                              . rw [Finset.mem_singleton.mp h] at hr; omega
                          . have hpos : 0 < I4.card := Finset.card_pos.mpr
                              (Exists.intro j (Finset.mem_filter.mpr (And.intro (Finset.mem_univ j) h4)))
                            omega
                          . by_cases hne : r = j
                            . rw [hne] at hr; omega
                            . have hle : c' r <= Finset.sum ((posSupp a).erase j) c' :=
                                Finset.single_le_sum (f := c') (fun _ _ => Nat.zero_le _)
                                  (Finset.mem_erase.mpr (And.intro hne hr.1))
                              have hadd : c' j + Finset.sum ((posSupp a).erase j) c' = Finset.sum (posSupp a) c' :=
                                Finset.add_sum_erase (posSupp a) c' hj
                              omega
                        have hsum_eq : Finset.sum (posSupp a) c' = 2 * (posSupp a).card := by
                          have h1 : Finset.sum (posSupp a) c' = Finset.sum (posSupp a) (fun _ => 2) :=
                            Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp (hsub_I2 hj)).2
                          rw [h1, Finset.sum_const, smul_eq_mul]; ring
                        have hcard_eq : (posSupp a).card = I2.card := by omega
                        have hps_eq : posSupp a = I2 := Finset.eq_of_subset_of_card_le hsub_I2 (le_of_eq hcard_eq.symm)
                        have hp1_in : Membership.mem (posSupp a) p1 := by
                          rw [hps_eq]; exact hP.1 (by rw [hp12.2]; exact Finset.mem_insert_self p1 {p2})
                        have hp2_in : Membership.mem (posSupp a) p2 := by
                          rw [hps_eq]
                          exact hP.1 (by rw [hp12.2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self p2))
                        have hsub_pair : Finset.sum ({p1, p2} : Finset (Fin n)) u = Finset.sum (posSupp a) u :=
                          Finset.sum_subset (Finset.insert_subset_iff.mpr (And.intro hp1_in
                            (Finset.singleton_subset_iff.mpr hp2_in))) fun j _ hnot => by
                              have hn1 : Ne j p1 := fun h => hnot (by rw [h]; exact Finset.mem_insert_self _ _)
                              have hn2 : Ne j p2 := fun h =>
                                hnot (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                              simp [hn1, hn2]
                        rw [<- hsub_pair, Finset.sum_pair hp12.1]; simp [Ne.symm hp12.1]
                    . exact Finset.sum_eq_zero fun j hj => by
                        have hcj : Ne (c' j) 2 := fun h => htouch (Exists.intro j (And.intro hj h))
                        have hp1_I2 : Membership.mem I2 p1 :=
                          hP.1 (by rw [hp12.2]; exact Finset.mem_insert_self _ _)
                        have hp2_I2 : Membership.mem I2 p2 :=
                          hP.1 (by rw [hp12.2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                        have hn1 : Ne j p1 := fun h => hcj (by rw [h]; exact (Finset.mem_filter.mp hp1_I2).2)
                        have hn2 : Ne j p2 := fun h => hcj (by rw [h]; exact (Finset.mem_filter.mp hp2_I2).2)
                        simp [hn1, hn2]
                  have hv := congrFun hu0 p1; dsimp only [u] at hv; simp at hv
            refine Exists.intro 6 (Exists.intro c' (And.intro (by omega) (And.intro (by omega) (And.intro hc'_eq ?_))))
            refine And.intro (Finset.disjoint_empty_right Finset.univ)
              (Or.inr (Or.inr (Or.inr (Or.inr (And.intro rfl ?_)))))
            have hceff : forall i, (if Membership.mem (Union.union Finset.univ EmptyCollection.emptyCollection) i
                then c' i else 0) = c' i := fun i => by simp
            simp_rw [hceff]
            exact And.intro hc'_vals (And.intro hI2_ge3 (And.intro hI3_ge3 hI2_or_I4))
  . -- Case 1: No tight `0/1` point has `(posSupp a).card = 3`.
    -- Every `gamma in (0, 1/2)` gives `vGamma gamma = 0`, so `w i in {0, 1/2, 1}`!
    have hw_half_vals : forall i : Fin n, w i = 0 \/ w i = 1 / 2 \/ w i = 1 := by
      intro i
      by_cases h0 : w i = 0
      . exact Or.inl h0
      . by_cases hh : w i = 1 / 2
        . exact Or.inr (Or.inl hh)
        . by_cases h1 : w i = 1
          . exact Or.inr (Or.inr h1)
          . exfalso
            have hpos : 0 < w i := lt_of_le_of_ne (hw_nn i) (Ne.symm h0)
            have hlt1 : w i < 1 := lt_of_le_of_ne (hw_le1 i) h1
            let gamma : Rat := min (w i) (1 - w i)
            have hg0 : 0 < gamma := lt_min hpos (by linarith)
            have hg1 : gamma < 1 / 2 := by
              rcases lt_or_gt_of_ne hh with hlt | hgt
              . exact lt_of_le_of_lt (min_le_left _ _) hlt
              . exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
            have hv0 : vGamma gamma = 0 := huniq_zero (vGamma gamma) fun a ha => by
              have hc := htight_card_le3 a ha
              have hne3 : Ne (posSupp a).card 3 := fun h3 => hex3 (Exists.intro a (And.intro ha h3))
              exact hvGamma_dot_le2 gamma hg0 hg1 a ha (by omega)
            have hvi := congrFun hv0 i; change vGamma gamma i = 0 at hvi; dsimp only [vGamma] at hvi
            rcases lt_or_gt_of_ne hh with hlt | hgt
            . have hge : gamma = w i := min_eq_left (by linarith)
              simp [hge] at hvi
            . have hge : gamma = 1 - w i := min_eq_right (by linarith)
              have heq2 : w i = 1 - gamma := by linarith
              have hne2 : Ne (1 - gamma) gamma := by linarith
              rw [heq2] at hvi; simp [hne2] at hvi
    have hJ0_le2 : J0.card <= 2 := by
      by_contra hgt
      cases Finset.exists_subset_card_eq (by omega : 3 <= J0.card) with | intro B hB =>
        have hsumB : Finset.sum B w = 0 := Finset.sum_eq_zero fun i hi => (Finset.mem_filter.mp (hB.1 hi)).2
        linarith [hsum3 B hB.2]
    by_cases hJ0_eq2 : J0.card = 2
    . -- Form (5): `J0.card = 2` forbids `w i = 1/2`, so `w i in {0, 1}`, `K = 1`.
      have hno_half : forall i : Fin n, Ne (w i) (1 / 2) := fun i hi => by
        have hnotJ0 : Not (Membership.mem J0 i) := fun h => by
          have := (Finset.mem_filter.mp h).2; linarith
        have hcard3 : (insert i J0).card = 3 := by rw [Finset.card_insert_of_notMem hnotJ0, hJ0_eq2]
        have hsum := hsum3 (insert i J0) hcard3
        rw [Finset.sum_insert hnotJ0, Finset.sum_eq_zero fun j hj => (Finset.mem_filter.mp hj).2, add_zero] at hsum
        linarith
      let c' : Fin n -> Nat := fun i => if w i = 0 then 0 else 1
      have hc'_eq : forall i, (c' i : Rat) = (1 : Rat) * w i := fun i => by
        dsimp only [c']; rcases hw_half_vals i with h | h | h
        . simp [h]
        . exact False.elim (hno_half i h)
        . rw [h]; norm_num
      have hc'_vals : forall i, c' i = 0 \/ c' i = 1 := fun i => by
        dsimp only [c']; by_cases h0 : w i = 0 <;> simp [h0]
      have hI0_eq : (Finset.univ.filter fun i : Fin n => c' i = 0) = J0 := by
        ext i; simp only [J0, Finset.mem_filter, Finset.mem_univ, true_and]; dsimp only [c']
        by_cases h0 : w i = 0 <;> simp [h0]
      refine Exists.intro 1 (Exists.intro c' (And.intro (by omega) (And.intro (by omega) (And.intro hc'_eq ?_))))
      refine And.intro (Finset.disjoint_empty_right Finset.univ) (Or.inl (And.intro rfl ?_))
      have hceff : forall i, (if Membership.mem (Union.union Finset.univ EmptyCollection.emptyCollection) i
          then c' i else 0) = c' i := fun i => by simp
      simp_rw [hceff]; rw [hI0_eq]; exact And.intro hc'_vals hJ0_eq2
    . -- Form (6): `J0.card <= 1`, `K = 2`, `2 * w i in {0, 1, 2}`.
      have hJ0_le1 : J0.card <= 1 := by omega
      let c' : Fin n -> Nat := fun i => if w i = 0 then 0 else if w i = 1 / 2 then 1 else 2
      have hc'_eq : forall i, (c' i : Rat) = (2 : Rat) * w i := fun i => by
        dsimp only [c']; rcases hw_half_vals i with h | h | h <;> rw [h] <;> norm_num
      have hc'_vals : forall i, c' i = 0 \/ c' i = 1 \/ c' i = 2 := fun i => by
        dsimp only [c']; rcases hw_half_vals i with h | h | h <;> rw [h] <;> norm_num
      have hI0_eq : (Finset.univ.filter fun i : Fin n => c' i = 0) = J0 := by
        ext i; simp only [J0, Finset.mem_filter, Finset.mem_univ, true_and]; dsimp only [c']
        rcases hw_half_vals i with h | h | h <;> rw [h] <;> norm_num
      refine Exists.intro 2 (Exists.intro c' (And.intro (by omega) (And.intro (by omega) (And.intro hc'_eq ?_))))
      refine And.intro (Finset.disjoint_empty_right Finset.univ) (Or.inr (Or.inl (And.intro rfl ?_)))
      have hceff : forall i, (if Membership.mem (Union.union Finset.univ EmptyCollection.emptyCollection) i
          then c' i else 0) = c' i := fun i => by simp
      simp_rw [hceff]; rw [hI0_eq]; exact And.intro hc'_vals hJ0_le1

/-- Flipping `J` on an `IsNotch3Form` inequality `c'` over `(Finset.univ, empty)` yields an
`IsNotch3Form` inequality over `(Finset.univ \ J, J)`. -/
theorem isNotch3Form_unflip {n : Nat} (c' : Fin n -> Nat) (J : Finset (Fin n)) (K : Nat)
    (h : IsNotch3Form c' Finset.univ EmptyCollection.emptyCollection K) :
    IsNotch3Form c' (Finset.univ \ J) J K := by
  have hunion : Union.union (Finset.univ \ J) J = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    exact (em (Membership.mem J i)).symm
  unfold IsNotch3Form at h; unfold IsNotch3Form
  rw [hunion]; rw [Finset.union_empty] at h; exact And.intro Finset.sdiff_disjoint h.2

/-- Packaging `[0, 1]^n` intersected with `m` `0/1`-spanned signed inequalities of RHS at most `D`
into a `HasGapLe S D` witness by appending the `2n` box inequalities. -/
theorem hasGapLe_of_unitCube_inter_rows {n m D : Nat} {S : Set (Fin n -> Rat)}
    (c : Fin m -> Fin n -> Nat) (I J : Fin m -> Finset (Fin n)) (delta : Fin m -> Nat)
    (hrows : forall k : Fin m,
      Disjoint (I k) (J k) /\ delta k <= D /\ IsZeroOneSpanned (c k) (I k) (J k) (delta k))
    (hconv : convexHull Rat S = Inter.inter (unitCube n)
      {x : Fin n -> Rat | forall k : Fin m, (delta k : Rat) <= signedNatForm (c k) (I k) (J k) x}) :
    HasGapLe S D := by
  let M : Nat := m + n + n
  let cAll : Fin M -> Fin n -> Nat := fun idx =>
    if h1 : idx.1 < m then c (Fin.mk idx.1 h1) else fun _ => 1
  let IAll : Fin M -> Finset (Fin n) := fun idx =>
    if h1 : idx.1 < m then I (Fin.mk idx.1 h1)
    else if h2 : idx.1 < m + n then {Fin.mk (idx.1 - m) (by omega)}
    else EmptyCollection.emptyCollection
  let JAll : Fin M -> Finset (Fin n) := fun idx =>
    if h1 : idx.1 < m then J (Fin.mk idx.1 h1)
    else if idx.1 < m + n then EmptyCollection.emptyCollection
    else {Fin.mk (idx.1 - (m + n)) (by have := idx.2; omega)}
  let dAll : Fin M -> Nat := fun idx =>
    if h1 : idx.1 < m then delta (Fin.mk idx.1 h1) else 0
  refine Exists.intro M (Exists.intro cAll (Exists.intro IAll (Exists.intro JAll (Exists.intro dAll
    (And.intro ?_ ?_)))))
  . intro idx; dsimp only [cAll, IAll, JAll, dAll]
    by_cases h1 : idx.1 < m
    . simp only [h1, dite_true]; exact hrows (Fin.mk idx.1 h1)
    . by_cases h2 : idx.1 < m + n
      . simp only [h1, h2, dite_false, dite_true, ite_true]
        exact And.intro (Finset.disjoint_empty_right _) (And.intro (Nat.zero_le D) (isZeroOneSpanned_box_zero _))
      . simp only [h1, h2, dite_false, ite_false]
        exact And.intro (Finset.disjoint_empty_left _) (And.intro (Nat.zero_le D) (isZeroOneSpanned_box_one _))
  . rw [hconv]; ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; constructor
    . intro hx idx; dsimp only [cAll, IAll, JAll, dAll]
      by_cases h1 : idx.1 < m
      . simp only [h1, dite_true]; exact hx.2 (Fin.mk idx.1 h1)
      . by_cases h2 : idx.1 < m + n
        . simp only [h1, h2, dite_false, dite_true, ite_true, Nat.cast_zero]
          unfold signedNatForm signedForm; simp [(hx.1 _).1]
        . simp only [h1, h2, dite_false, ite_false, Nat.cast_zero]
          unfold signedNatForm signedForm; simp
          linarith [(hx.1 (Fin.mk (idx.1 - (m + n)) (by have := idx.2; omega))).2]
    . intro hx; refine And.intro (fun i => And.intro ?_ ?_) (fun k => ?_)
      . have h := hx (Fin.mk (m + i.1) (by have := i.2; omega))
        dsimp only [cAll, IAll, JAll, dAll] at h
        have h1 : Not (m + i.1 < m) := by omega
        have h2 : m + i.1 < m + n := by have := i.2; omega
        simp only [h1, h2, dite_false, dite_true, ite_true, Nat.cast_zero] at h
        unfold signedNatForm signedForm at h; simp at h; exact h
      . have h := hx (Fin.mk (m + n + i.1) (by have := i.2; omega))
        dsimp only [cAll, IAll, JAll, dAll] at h
        have h1 : Not (m + n + i.1 < m) := by omega
        have h2 : Not (m + n + i.1 < m + n) := by omega
        simp only [h1, h2, dite_false, ite_false, Nat.cast_zero] at h
        unfold signedNatForm signedForm at h; simp at h; linarith
      . have h := hx (Fin.mk k.1 (by have := k.2; omega))
        dsimp only [cAll, IAll, JAll, dAll] at h
        simp only [k.2, dite_true] at h; exact h

/-- **Repaired Theorem 12 (`BenchetritFHW16`, `[BFHW16-E4, E5, P2-1]`)**: for any nonempty
`S subseteq {0, 1}^n` with `HasNotchLe S 3`, `convexHull Rat S` is described by `[0, 1]^n`
together with finitely many `0/1`-spanned inequalities of the five canonical families `(5)-(9)`
(each satisfying `IsNotch3Form` with sharpened multiplicities), and in particular `gap S <= 6`. -/
theorem theorem12_notch3_classification {n : Nat} {S : Set (Fin n -> Rat)}
    (hS : Set.Subset S (cubeVertices n)) (hSne : S.Nonempty) (hp3 : HasNotchLe S 3) :
    (exists (m : Nat) (c : Fin m -> Fin n -> Nat) (I J : Fin m -> Finset (Fin n)) (delta : Fin m -> Nat),
      (forall k : Fin m, IsNotch3Form (c k) (I k) (J k) (delta k) /\
        IsZeroOneSpanned (c k) (I k) (J k) (delta k)) /\
      convexHull Rat S = Inter.inter (unitCube n)
        {x : Fin n -> Rat | forall k : Fin m, (delta k : Rat) <= signedNatForm (c k) (I k) (J k) x}) /\
    gap S <= 6 := by
  classical
  cases hasGapLe_gap hS with | intro m hm => cases hm with | intro c hc => cases hc with | intro I hI =>
    cases hI with | intro J hJ => cases hJ with | intro delta hd =>
      -- Classify every row `k` with `delta k >= 1`.
      have hrow : forall k : Fin m, 0 < delta k ->
          exists (c' : Fin n -> Nat) (I' J' : Finset (Fin n)) (d' : Nat),
            IsNotch3Form c' I' J' d' /\ IsZeroOneSpanned c' I' J' d' /\
            forall x : Fin n -> Rat, ((delta k : Rat) <= signedNatForm (c k) (I k) (J k) x <->
              (d' : Rat) <= signedNatForm c' I' J' x) := by
        intro k hdk_pos
        have hdisj := (hd.1 k).1
        have hsp := (hd.1 k).2.2
        rcases hsp with hmain | hzero
        . have hd_pos : (0 : Rat) < (delta k : Rat) := Nat.cast_pos.mpr hdk_pos
          let S' : Set (Fin n -> Rat) := flipVec (J k) '' S
          have hp3' : HasNotchLe S' 3 := hasNotchLe_flipVec_imp (J k) hp3
          let U : Finset (Fin n) := Union.union (I k) (J k)
          let w : Fin n -> Rat := fun i => if Membership.mem U i then (c k i : Rat) / (delta k : Rat) else 0
          have hw_nn : forall i, 0 <= w i := fun i => by
            dsimp only [w]; by_cases hi : Membership.mem U i
            . simp only [hi, ite_true]; exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hd_pos)
            . simp [hi]
          have hw_ne : Ne w 0 := by
            intro hw0; apply hmain.1; funext i
            have hi := congrFun hw0 i; change w i = 0 at hi; dsimp only [w] at hi
            unfold signedNormal
            by_cases hIk : Membership.mem (I k) i
            . have hU : Membership.mem U i := Finset.mem_union_left (J k) hIk
              simp only [hU, ite_true] at hi
              have hc0 : (c k i : Rat) = 0 := (div_eq_zero_iff.mp hi).resolve_right (ne_of_gt hd_pos)
              simp [hIk, hc0]
            . by_cases hJk : Membership.mem (J k) i
              . have hU : Membership.mem U i := Finset.mem_union_right (I k) hJk
                simp only [hU, ite_true] at hi
                have hc0 : (c k i : Rat) = 0 := (div_eq_zero_iff.mp hi).resolve_right (ne_of_gt hd_pos)
                simp [hIk, hJk, hc0]
              . simp [hIk, hJk]
          have hdot_w : forall y : Fin n -> Rat,
              dotProduct w y = signedNatForm (c k) (I k) (J k) (flipVec (J k) y) / (delta k : Rat) := fun y => by
            rw [signedNatForm, signedForm_flipVec _ hdisj, signedForm, Finset.sum_empty, add_zero, flipVec_involutive]
            unfold dotProduct; dsimp only [w, U]
            have hdiv : (Finset.sum (Union.union (I k) (J k)) (fun i => (c k i : Rat) * y i)) / (delta k : Rat) =
                Finset.sum (Union.union (I k) (J k)) (fun i => (c k i : Rat) / (delta k : Rat) * y i) := by
              rw [div_eq_iff (ne_of_gt hd_pos), Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by field_simp [ne_of_gt hd_pos]
            rw [hdiv]
            have hsub : Finset.sum (Union.union (I k) (J k))
                (fun i => (if Membership.mem (Union.union (I k) (J k)) i then
                  (c k i : Rat) / (delta k : Rat) else 0) * y i) =
                Finset.sum Finset.univ
                  (fun i => (if Membership.mem (Union.union (I k) (J k)) i then
                    (c k i : Rat) / (delta k : Rat) else 0) * y i) :=
              Finset.sum_subset (Finset.subset_univ _) fun i _ hnot => by simp [hnot]
            rw [<- hsub]; refine Finset.sum_congr rfl fun i hi => by simp only [hi, ite_true]
          have hvalid' : forall y, Membership.mem S' y -> (1 : Rat) <= dotProduct w y := by
            intro y hy; cases hy with | intro x hx =>
              rw [<- hx.2, hdot_w, flipVec_involutive]
              have hxk : (delta k : Rat) <= signedNatForm (c k) (I k) (J k) x := by
                have hm := subset_convexHull Rat S hx.1; rw [hd.2] at hm; exact hm k
              exact (one_le_div hd_pos).mpr hxk
          have huniq' : forall (u : Fin n -> Rat) (v : Rat),
              (forall y, Membership.mem (cubeVertices n) y -> dotProduct w y = 1 -> dotProduct u y = v) ->
              exists t : Rat, u = HSMul.hSMul t w /\ v = t := by
            intro u v hu
            let u' : Fin n -> Rat := fun i => if Membership.mem (J k) i then -u i else u i
            let v' : Rat := v - Finset.sum (J k) u
            have huv' : forall x, Membership.mem (cubeVertices n) x ->
                dotProduct (signedNormal (fun i => (c k i : Rat)) (I k) (J k)) x =
                  signedRhs (fun i => (c k i : Rat)) (J k) (delta k : Rat) ->
                dotProduct u' x = v' := by
              intro x hx hax
              have hfy := (signedForm_eq_iff (fun i => (c k i : Rat)) hdisj (delta k : Rat) x).mpr hax
              have hwy : dotProduct w (flipVec (J k) x) = 1 := by
                rw [hdot_w, flipVec_involutive]; unfold signedNatForm; rw [hfy, div_self (ne_of_gt hd_pos)]
              have huy := hu (flipVec (J k) x) ((flipVec_mem_cubeVertices_iff (J k) x).mpr hx) hwy
              rw [dotProduct_flipVec] at huy; dsimp only [u', v']; linarith
            cases hmain.2 u' v' huv' with | intro s hs =>
              refine Exists.intro (s * (delta k : Rat)) (And.intro ?_ ?_)
              . funext i; show u i = s * (delta k : Rat) * w i
                have hi := congrFun hs.1 i
                change u' i = s * signedNormal (fun r => (c k r : Rat)) (I k) (J k) i at hi
                dsimp only [u', w] at hi; dsimp only [w]; unfold signedNormal at hi
                by_cases hJk : Membership.mem (J k) i
                . have hU : Membership.mem U i := Finset.mem_union_right (I k) hJk
                  have hnotI : Not (Membership.mem (I k) i) := Finset.disjoint_right.mp hdisj hJk
                  simp only [hJk, hnotI, ite_true, ite_false] at hi; simp only [hU, ite_true]
                  have hne := ne_of_gt hd_pos; field_simp [hne]; linarith
                . simp only [hJk, ite_false] at hi
                  by_cases hIk : Membership.mem (I k) i
                  . have hU : Membership.mem U i := Finset.mem_union_left (J k) hIk
                    simp only [hIk, ite_true] at hi; simp only [hU, ite_true]
                    have hne := ne_of_gt hd_pos; field_simp [hne]; linarith
                  . have hnotU : Not (Membership.mem U i) := fun h => by
                      rcases Finset.mem_union.mp h with h1 | h2
                      . exact hIk h1
                      . exact hJk h2
                    simp only [hIk, ite_false] at hi; simp only [hnotU, ite_false]; linarith
              . have hsumJ : Finset.sum (J k) u = s * Finset.sum (J k) (fun i => (c k i : Rat)) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
                  have h := congrFun hs.1 j
                  change u' j = s * signedNormal (fun i => (c k i : Rat)) (I k) (J k) j at h
                  dsimp only [u'] at h; unfold signedNormal at h
                  simp only [hj, Finset.disjoint_right.mp hdisj hj, ite_false, ite_true] at h; linarith
                have h2 := hs.2; dsimp only [v'] at h2; unfold signedRhs at h2; linarith
          cases notch3_classify_unit_row hp3' w hw_nn hw_ne hvalid' huniq' with | intro K hK =>
            cases hK with | intro c' hc' =>
              have hK_pos : (0 : Rat) < (K : Rat) := Nat.cast_pos.mpr hc'.1
              let I' : Finset (Fin n) := Finset.univ \ J k
              let J' : Finset (Fin n) := J k
              have hdisj' : Disjoint I' J' := Finset.sdiff_disjoint
              have hscale_a : signedNormal (fun i => (c' i : Rat)) I' J' =
                  HSMul.hSMul ((K : Rat) / (delta k : Rat)) (signedNormal (fun i => (c k i : Rat)) (I k) (J k)) := by
                funext i; show signedNormal (fun r => (c' r : Rat)) I' J' i =
                  ((K : Rat) / (delta k : Rat)) * signedNormal (fun r => (c k r : Rat)) (I k) (J k) i
                unfold signedNormal; dsimp only [I', J']
                by_cases hJk : Membership.mem (J k) i
                . have hnotI : Not (Membership.mem (I k) i) := Finset.disjoint_right.mp hdisj hJk
                  have hnotS : Not (Membership.mem (Finset.univ \ J k) i) := fun h => (Finset.mem_sdiff.mp h).2 hJk
                  have hU : Membership.mem U i := Finset.mem_union_right (I k) hJk
                  simp only [hnotS, hJk, hnotI, ite_false, ite_true, hc'.2.2.1 i]
                  dsimp only [w]; simp only [hU, ite_true]; ring
                . have hInS : Membership.mem (Finset.univ \ J k) i :=
                    Finset.mem_sdiff.mpr (And.intro (Finset.mem_univ i) hJk)
                  by_cases hIk : Membership.mem (I k) i
                  . have hU : Membership.mem U i := Finset.mem_union_left (J k) hIk
                    simp only [hInS, hIk, ite_true, hc'.2.2.1 i]
                    dsimp only [w]; simp only [hU, ite_true]; ring
                  . have hnotU : Not (Membership.mem U i) := fun h => by
                      rcases Finset.mem_union.mp h with h1 | h2
                      . exact hIk h1
                      . exact hJk h2
                    simp only [hInS, hIk, hJk, ite_true, ite_false, hc'.2.2.1 i]
                    dsimp only [w]; simp only [hnotU, ite_false]; ring
              have hscale_b : signedRhs (fun i => (c' i : Rat)) J' (K : Rat) =
                  ((K : Rat) / (delta k : Rat)) * signedRhs (fun i => (c k i : Rat)) (J k) (delta k : Rat) := by
                unfold signedRhs; dsimp only [J']
                have hsumJ : Finset.sum (J k) (fun i => (c' i : Rat)) =
                    ((K : Rat) / (delta k : Rat)) * Finset.sum (J k) (fun i => (c k i : Rat)) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
                  have hU : Membership.mem U j := Finset.mem_union_right (I k) hj
                  rw [hc'.2.2.1 j]; dsimp only [w]; simp only [hU, ite_true]; ring
                rw [hsumJ]; field_simp [ne_of_gt hd_pos]
              have hsp' : IsZeroOneSpanned c' I' J' K :=
                isZeroOneSpanned_of_pos_scale (Or.inl hmain) hmain.1 (div_pos hK_pos hd_pos) hscale_a hscale_b
              refine Exists.intro c' (Exists.intro I' (Exists.intro J' (Exists.intro K
                (And.intro (isNotch3Form_unflip c' (J k) K hc'.2.2.2) (And.intro hsp' fun x => ?_)))))
              rw [signedNatForm, signedForm_ge_iff _ hdisj, signedNatForm, signedForm_ge_iff _ hdisj',
                  hscale_a, hscale_b, smul_dotProduct, smul_eq_mul]
              have hs_pos : (0 : Rat) < (K : Rat) / (delta k : Rat) := div_pos hK_pos hd_pos
              exact Iff.intro (fun h => mul_le_mul_of_nonneg_left h (le_of_lt hs_pos))
                (fun h => le_of_mul_le_mul_left h hs_pos)
        . -- `n = 0 /\ delta k = 1` contradicts `S.Nonempty`!
          exfalso
          cases hSne with | intro x0 hx0 =>
            have hxk : (delta k : Rat) <= signedNatForm (c k) (I k) (J k) x0 := by
              have hm := subset_convexHull Rat S hx0; rw [hd.2] at hm; exact hm k
            have hI0 : I k = EmptyCollection.emptyCollection := by
              ext i; exact False.elim (by have := i.2; omega)
            have hJ0 : J k = EmptyCollection.emptyCollection := by
              ext j; exact False.elim (by have := j.2; omega)
            rw [hI0, hJ0, hzero.2] at hxk; unfold signedNatForm signedForm at hxk; norm_num at hxk
      -- Package the `delta k > 0` rows into a finite family indexed by `Fin m'`.
      let posIdx : Finset (Fin m) := Finset.univ.filter fun k => 0 < delta k
      let m' : Nat := posIdx.card
      let eP : Equiv (Fin m') {k : Fin m // Membership.mem posIdx k} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe posIdx)).symm
      let hrow_sub : forall r : Fin m',
          exists (c' : Fin n -> Nat) (I' J' : Finset (Fin n)) (d' : Nat),
            IsNotch3Form c' I' J' d' /\ IsZeroOneSpanned c' I' J' d' /\
            forall x : Fin n -> Rat,
              ((delta (eP r).1 : Rat) <= signedNatForm (c (eP r).1) (I (eP r).1) (J (eP r).1) x <->
                (d' : Rat) <= signedNatForm c' I' J' x) := fun r =>
        hrow (eP r).1 (Finset.mem_filter.mp (eP r).2).2
      let c' : Fin m' -> Fin n -> Nat := fun r => Classical.choose (hrow_sub r)
      let I' : Fin m' -> Finset (Fin n) := fun r => Classical.choose (Classical.choose_spec (hrow_sub r))
      let J' : Fin m' -> Finset (Fin n) := fun r =>
        Classical.choose (Classical.choose_spec (Classical.choose_spec (hrow_sub r)))
      let d' : Fin m' -> Nat := fun r =>
        Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hrow_sub r))))
      have hspec : forall r : Fin m',
          IsNotch3Form (c' r) (I' r) (J' r) (d' r) /\ IsZeroOneSpanned (c' r) (I' r) (J' r) (d' r) /\
          forall x : Fin n -> Rat,
            ((delta (eP r).1 : Rat) <= signedNatForm (c (eP r).1) (I (eP r).1) (J (eP r).1) x <->
              (d' r : Rat) <= signedNatForm (c' r) (I' r) (J' r) x) := fun r =>
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hrow_sub r))))
      have hconv_eq : convexHull Rat S = Inter.inter (unitCube n)
          {x : Fin n -> Rat | forall r : Fin m', (d' r : Rat) <= signedNatForm (c' r) (I' r) (J' r) x} := by
        ext x; constructor
        . intro hx
          have hxU : Membership.mem (unitCube n) x :=
            convexHull_subset_unitCube (Set.Subset.trans hS (cubeVertices_subset_unitCube n)) hx
          rw [hd.2] at hx
          exact And.intro hxU fun r => ((hspec r).2.2 x).mp (hx (eP r).1)
        . intro hx; rw [hd.2]; intro k
          by_cases hdk0 : delta k = 0
          . rw [hdk0, Nat.cast_zero]; exact signedNatForm_nonneg_of_mem_unitCube _ _ _ hx.1
          . have hk_in : Membership.mem posIdx k := Finset.mem_filter.mpr (And.intro (Finset.mem_univ k) (by omega))
            let r : Fin m' := eP.symm (Subtype.mk k hk_in)
            have hr_eq : (eP r).1 = k := congrArg Subtype.val (Equiv.apply_symm_apply eP (Subtype.mk k hk_in))
            have h1 := ((hspec r).2.2 x).mpr (hx.2 r)
            rw [hr_eq] at h1; exact h1
      have hgap6 : gap S <= 6 := gap_le_of_hasGapLe (hasGapLe_of_unitCube_inter_rows c' I' J' d'
        (fun r => And.intro (hspec r).1.1 (And.intro (isNotch3Form_delta_bounds (hspec r).1).2 (hspec r).2.1))
        hconv_eq)
      exact And.intro (Exists.intro m' (Exists.intro c' (Exists.intro I' (Exists.intro J' (Exists.intro d'
        (And.intro (fun r => And.intro (hspec r).1 (hspec r).2.1) hconv_eq)))))) hgap6

/-- When `3 <= n`, `HasNotchLe S 3` implies `S.Nonempty`, so **Theorem 12** applies directly. -/
theorem theorem12_notch3_of_three_le_dim {n : Nat} (hn : 3 <= n) {S : Set (Fin n -> Rat)}
    (hS : Set.Subset S (cubeVertices n)) (hp3 : HasNotchLe S 3) :
    S.Nonempty /\ gap S <= 6 := by
  cases Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa using hn) with
  | intro A hA =>
    have hdim : n - ((Finset.univ \ A).card + (EmptyCollection.emptyCollection : Finset (Fin n)).card) = 3 := by
      rw [Finset.card_empty, add_zero, Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ, Fintype.card_fin, hA.2]
      have hAn : A.card <= n := by simpa using Finset.card_le_univ A
      omega
    cases hp3 (Finset.univ \ A) EmptyCollection.emptyCollection (Finset.disjoint_empty_right _) hdim with
    | intro y hy =>
      have hne : S.Nonempty := Exists.intro y hy.2
      exact And.intro hne (theorem12_notch3_classification hS hne hp3).2

/-- **Corollary 13 (Part 1, `BenchetritFHW16`)**: if `R subseteq [0, 1]^n` is a rational polyhedron
whose `0/1` vertices `S` satisfy `HasNotchLe S 3`, then `chvatalRank R <= 8`. -/
theorem cor13_notch3_cg_rank_le_eight {n : Nat} {R : Set (Fin n -> Rat)}
    (hR : IsRationalPolyhedron R) (hRsub : Set.Subset R (unitCube n))
    (hp3 : HasNotchLe (Inter.inter R (cubeVertices n)) 3) :
    chvatalRank R <= 8 := by
  let S := Inter.inter R (cubeVertices n)
  have hS : Set.Subset S (cubeVertices n) := Set.inter_subset_right
  have hn3 : notch S <= 3 := notch_le_of_hasNotchLe hp3
  have h1 : chvatalRank R <= notch S + gap S - 1 := (theorem1_unconditional_rank_bound hR hRsub).2
  by_cases hSne : S.Nonempty
  . have hg6 : gap S <= 6 := (theorem12_notch3_classification hS hSne hp3).2
    omega
  . have hSemp : S = EmptyCollection.emptyCollection := Set.not_nonempty_iff_eq_empty.mp hSne
    have hg1 : gap S = 1 := by rw [hSemp, gap_empty]
    omega

/-- **Corollary 13 (Part 2, Cornuejols-Lee bound 4)**: if `H[S_bar]` avoids a `K_4`-subdivision
(which includes all graphs of treewidth at most `2`), then `gap S <= 2` and every rational
polyhedron `R subseteq [0, 1]^n` with `R cap {0, 1}^n = S` has `chvatalRank R <= 4`. -/
theorem cor13_no_k4_cg_rank_le_four {n : Nat} {R : Set (Fin n -> Rat)}
    (hR : IsRationalPolyhedron R) (hRsub : Set.Subset R (unitCube n))
    (hno4 : Not (HasCubeSubdivision (Inter.inter R (cubeVertices n)) 4)) :
    gap (Inter.inter R (cubeVertices n)) <= 2 /\ chvatalRank R <= 4 := by
  let S := Inter.inter R (cubeVertices n)
  have hS : Set.Subset S (cubeVertices n) := Set.inter_subset_right
  have hn3 : notch S <= 3 := lemma9_notch_le_of_no_subdivision (t := 2) hno4
  have hp3 : HasNotchLe S 3 := hasNotchLe_of_notch_le hn3
  have hgap2 : gap S <= 2 := by
    by_cases hSne : S.Nonempty
    . cases (theorem12_notch3_classification hS hSne hp3).1 with
      | intro m hm => cases hm with | intro c hc => cases hc with | intro I hI =>
        cases hI with | intro J hJ => cases hJ with | intro delta hd =>
          -- Every classified row must have `delta k <= 2` (forms (7)-(9) force a `K_4`-subdivision!).
          have hle2 : forall k : Fin m, delta k <= 2 := by
            intro k
            have hnf := (hd.1 k).1
            have hdisj := hnf.1
            let cEff : Fin n -> Nat := fun i => if Membership.mem (Union.union (I k) (J k)) i then c k i else 0
            -- Helper: if 3 distinct indices have every pairwise `cEff` sum `< delta k`, `H[S_bar]` has `K_4`!
            have hno_triple : forall (a b d : Fin n), Ne a b -> Ne a d -> Ne b d ->
                cEff a + cEff b < delta k -> cEff a + cEff d < delta k -> cEff b + cEff d < delta k -> False := by
              intro a b d hab had hbd hab_lt had_lt hbd_lt
              let S' : Set (Fin n -> Rat) := flipVec (J k) '' S
              have hno4' : Not (HasCubeSubdivision S' 4) := fun h => hno4 ((hasCubeSubdivision_flipVec (J k) S).mp h)
              have hvalid' : forall y, Membership.mem S' y ->
                  (delta k : Rat) <= Finset.sum Finset.univ (fun i => (cEff i : Rat) * y i) := by
                intro y hy; cases hy with | intro x hx =>
                  have hx_in : Membership.mem (convexHull Rat S) x := subset_convexHull Rat S hx.1
                  rw [hd.2] at hx_in
                  have hxk := hx_in.2 k
                  rw [signedNatForm, signedForm_flipVec _ hdisj, signedForm, Finset.sum_empty, add_zero, hx.2] at hxk
                  have hsub : Finset.sum (Union.union (I k) (J k)) (fun i => (cEff i : Rat) * y i) =
                      Finset.sum Finset.univ (fun i => (cEff i : Rat) * y i) :=
                    Finset.sum_subset (Finset.subset_univ _) fun i _ hnot => by dsimp only [cEff]; simp [hnot]
                  rw [<- hsub]
                  have heq : Finset.sum (Union.union (I k) (J k)) (fun i => (cEff i : Rat) * y i) =
                      Finset.sum (Union.union (I k) (J k)) (fun i => (c k i : Rat) * y i) :=
                    Finset.sum_congr rfl fun i hi => by dsimp only [cEff]; simp [hi]
                  rw [heq]; exact hxk
              let idx : Fin 3 -> Fin n := fun r => if r.1 = 0 then a else if r.1 = 1 then b else d
              have hinj : Function.Injective idx := by
                intro r1 r2 hr; dsimp only [idx] at hr
                match r1, r2 with
                | Fin.mk 0 _, Fin.mk 0 _ | Fin.mk 1 _, Fin.mk 1 _ | Fin.mk 2 _, Fin.mk 2 _ => rfl
                | Fin.mk 0 _, Fin.mk 1 _ => exact False.elim (hab (by simpa using hr))
                | Fin.mk 0 _, Fin.mk 2 _ => exact False.elim (had (by simpa using hr))
                | Fin.mk 1 _, Fin.mk 0 _ => exact False.elim (hab (by simpa using hr.symm))
                | Fin.mk 1 _, Fin.mk 2 _ => exact False.elim (hbd (by simpa using hr))
                | Fin.mk 2 _, Fin.mk 0 _ => exact False.elim (had (by simpa using hr.symm))
                | Fin.mk 2 _, Fin.mk 1 _ => exact False.elim (hbd (by simpa using hr.symm))
                | Fin.mk (_ + 3) h, _ | _, Fin.mk (_ + 3) h => exact False.elim (by omega)
              let z0 : Fin n -> Bool := fun _ => false
              have hnot_of_lt : forall u : Fin n -> Bool,
                  Finset.sum Finset.univ (fun i => (cEff i : Rat) * boolToRat u i) < (delta k : Rat) ->
                  Not (Membership.mem S' (boolToRat u)) := fun u hlt hm => by linarith [hvalid' _ hm]
              apply hno4'
              refine hasCubeSubdivision_of_star_subset z0 idx hinj ?_ ?_ ?_
              . apply hnot_of_lt
                have h0 : Finset.sum Finset.univ (fun i => (cEff i : Rat) * boolToRat z0 i) = 0 :=
                  Finset.sum_eq_zero fun i _ => by unfold boolToRat; dsimp only [z0]; simp
                rw [h0]; exact Nat.cast_pos.mpr (by omega)
              . intro r; apply hnot_of_lt
                have hsum1 : Finset.sum Finset.univ (fun i => (cEff i : Rat) *
                    boolToRat (flipOptBit (some (idx r)) z0) i) = (cEff (idx r) : Rat) := by
                  rw [Finset.sum_eq_single (idx r)]
                  . unfold boolToRat flipOptBit; dsimp only [z0]; simp
                  . intro i _ hne; unfold boolToRat flipOptBit; dsimp only [z0]; simp [hne]
                  . intro hm; exact absurd (Finset.mem_univ _) hm
                rw [hsum1]; apply Nat.cast_lt.mpr; dsimp only [idx]
                match r with
                | Fin.mk 0 _ => simp; omega
                | Fin.mk 1 _ => simp; omega
                | Fin.mk 2 _ => simp; omega
                | Fin.mk (_ + 3) h => omega
              . intro r1 r2 hlt; apply hnot_of_lt
                have hne : Ne (idx r1) (idx r2) := fun h => ne_of_lt hlt (hinj h)
                have hsum2 : Finset.sum Finset.univ (fun i => (cEff i : Rat) *
                    boolToRat (flipOptBit (some (idx r2)) (flipOptBit (some (idx r1)) z0)) i) =
                    (cEff (idx r1) : Rat) + (cEff (idx r2) : Rat) := by
                  have hsub : Finset.sum ({idx r1, idx r2} : Finset (Fin n)) (fun i => (cEff i : Rat) *
                      boolToRat (flipOptBit (some (idx r2)) (flipOptBit (some (idx r1)) z0)) i) =
                      Finset.sum Finset.univ (fun i => (cEff i : Rat) *
                        boolToRat (flipOptBit (some (idx r2)) (flipOptBit (some (idx r1)) z0)) i) :=
                    Finset.sum_subset (Finset.subset_univ _) fun i _ hnot => by
                      have h1 : Ne i (idx r1) := fun h => hnot (by rw [h]; exact Finset.mem_insert_self _ _)
                      have h2 : Ne i (idx r2) := fun h =>
                        hnot (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                      unfold boolToRat flipOptBit; dsimp only [z0]; simp [h1, h2]
                  rw [<- hsub, Finset.sum_pair hne]; unfold boolToRat flipOptBit; dsimp only [z0]
                  simp [hne, Ne.symm hne]
                rw [hsum2]; have hltN : cEff (idx r1) + cEff (idx r2) < delta k := by
                  have hr12 : r1.1 < r2.1 := hlt; dsimp only [idx]
                  match r1, r2 with
                  | Fin.mk 0 _, Fin.mk 1 _ => simpa using hab_lt
                  | Fin.mk 0 _, Fin.mk 2 _ => simpa using had_lt
                  | Fin.mk 1 _, Fin.mk 2 _ => simpa using hbd_lt
                  | Fin.mk 0 _, Fin.mk 0 _ | Fin.mk 1 _, Fin.mk 0 _ | Fin.mk 1 _, Fin.mk 1 _
                  | Fin.mk 2 _, Fin.mk 0 _ | Fin.mk 2 _, Fin.mk 1 _ | Fin.mk 2 _, Fin.mk 2 _ => simp at hr12
                  | Fin.mk (_ + 3) h, _ | _, Fin.mk (_ + 3) h => omega
                exact_mod_cast hltN
            have hno_const3 : forall (v : Nat), 2 * v < delta k ->
                3 <= (Finset.univ.filter fun i : Fin n => cEff i = v).card -> False := by
              intro v hv3 hcard
              cases Finset.exists_subset_card_eq hcard with | intro T hT =>
                cases Finset.card_eq_three.mp hT.2 with | intro a ha =>
                  cases ha with | intro b hb => cases hb with | intro d hd3 =>
                    have hca : cEff a = v :=
                      (Finset.mem_filter.mp (hT.1 (by rw [hd3.2.2.2]; exact Finset.mem_insert_self _ _))).2
                    have hcb : cEff b = v := (Finset.mem_filter.mp
                      (hT.1 (by rw [hd3.2.2.2]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))).2
                    have hcd : cEff d = v := (Finset.mem_filter.mp (hT.1 (by
                      rw [hd3.2.2.2]; exact Finset.mem_insert_of_mem
                        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))).2
                    exact hno_triple a b d hd3.1 hd3.2.1 hd3.2.2.1 (by omega) (by omega) (by omega)
            rcases hnf.2 with h5 | h6 | h7 | h8 | h9
            . omega
            . omega
            . exact False.elim (hno_const3 1 (by omega) h7.2.2)
            . exfalso
              let F1 := Finset.univ.filter fun i : Fin n => cEff i = 1
              let F2 := Finset.univ.filter fun i : Fin n => cEff i = 2
              have hF1 : F1.card = 2 := h8.2.2.1; have hF2 : 2 <= F2.card := h8.2.2.2
              cases Finset.card_eq_two.mp hF1 with | intro a ha => cases ha with | intro b hab =>
                cases Finset.card_pos.mp (by omega : 0 < F2.card) with | intro d hd_in =>
                  have ha_in : Membership.mem F1 a := by rw [hab.2]; exact Finset.mem_insert_self _ _
                  have hb_in : Membership.mem F1 b := by
                    rw [hab.2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                  have hca : cEff a = 1 := (Finset.mem_filter.mp ha_in).2
                  have hcb : cEff b = 1 := (Finset.mem_filter.mp hb_in).2
                  have hcd : cEff d = 2 := (Finset.mem_filter.mp hd_in).2
                  have had : Ne a d := fun h => by rw [h] at hca; omega
                  have hbd : Ne b d := fun h => by rw [h] at hcb; omega
                  exact hno_triple a b d hab.1 had hbd (by omega) (by omega) (by omega)
            . exact False.elim (hno_const3 2 (by omega) h9.2.2.1)
          exact gap_le_of_hasGapLe (hasGapLe_of_unitCube_inter_rows c I J delta
            (fun k => And.intro (hd.1 k).1.1 (And.intro (hle2 k) (hd.1 k).2)) hd.2)
    . have hSemp : S = EmptyCollection.emptyCollection := Set.not_nonempty_iff_eq_empty.mp hSne
      rw [hSemp, gap_empty]; omega
  have h1 : chvatalRank R <= notch S + gap S - 1 := (theorem1_unconditional_rank_bound hR hRsub).2
  exact And.intro hgap2 (by omega)

/-- The `0/1` vectors of support at least `3`: witnesses that notch `<= 3` strictly generalizes
bounded treewidth (`H[S_bar]` contains a `K_(n+1)`-subdivision). -/
def suppGe3Set (n : Nat) : Set (Fin n -> Rat) :=
  {x | Membership.mem (cubeVertices n) x /\ 3 <= (Finset.univ.filter fun i : Fin n => x i = 1).card}

/-- **Strict Generalization Witness (Section 5 of `BenchetritFHW16`)**: for every `n : Nat`,
`suppGe3Set n` has notch at most `3` (so every relaxation has CG-rank at most `8`) while its
complement graph `H[S_bar]` contains a subdivision of `K_(n + 1)`. -/
theorem cor13_supp3_strict_generalization (n : Nat) :
    Set.Subset (suppGe3Set n) (cubeVertices n) /\
    HasNotchLe (suppGe3Set n) 3 /\
    HasCubeSubdivision (suppGe3Set n) (n + 1) := by
  refine And.intro (fun _ hx => hx.1) (And.intro ?_ ?_)
  . intro I J hdisj hdim
    let y : Fin n -> Rat := fun i => if Membership.mem I i then 0 else 1
    have hyU : Membership.mem (unitCube n) y := fun i => by
      dsimp only [y]; by_cases h : Membership.mem I i <;> simp [h]
    have hyV : Membership.mem (cubeVertices n) y := fun i => by
      dsimp only [y]; by_cases h : Membership.mem I i
      . simp only [h, ite_true]; exact Or.inl rfl
      . simp only [h, ite_false]; exact Or.inr rfl
    refine Exists.intro y (And.intro (And.intro hyU
      (And.intro (fun i hi => by dsimp only [y]; simp [hi])
        (fun j hj => by dsimp only [y]; simp [Finset.disjoint_right.mp hdisj hj]))) (And.intro hyV ?_))
    have hfilt : (Finset.univ.filter fun i : Fin n => y i = 1) = Finset.univ \ I := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]; dsimp only [y]
      by_cases h : Membership.mem I i <;> simp [h]
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  . let z0 : Fin n -> Bool := fun _ => false
    refine hasCubeSubdivision_of_star_subset z0 (fun a : Fin n => a) (fun _ _ h => h) ?_ ?_ ?_
    . intro hm
      have h0 : (Finset.univ.filter fun i : Fin n => boolToRat z0 i = 1) = EmptyCollection.emptyCollection := by
        ext i; simp [boolToRat, z0]
      have h3 := hm.2; rw [h0, Finset.card_empty] at h3; omega
    . intro a hm
      have h1 : (Finset.univ.filter fun i : Fin n => boolToRat (flipOptBit (some a) z0) i = 1) = {a} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        unfold boolToRat flipOptBit; dsimp only [z0]
        by_cases hia : i = a <;> simp [hia]
      have h3 := hm.2; rw [h1, Finset.card_singleton] at h3; omega
    . intro a b hab hm
      have hne : Ne a b := ne_of_lt hab
      have h2 : (Finset.univ.filter fun i : Fin n =>
          boolToRat (flipOptBit (some b) (flipOptBit (some a) z0)) i = 1) = {a, b} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        unfold boolToRat flipOptBit; dsimp only [z0]
        by_cases hib : i = b
        . subst hib; simp [Ne.symm hne]
        . by_cases hia : i = a <;> simp [hib, hia, hne]
      have h3 := hm.2; rw [h2, Finset.card_pair hne] at h3; omega

end Theorem12AndCor13

end PNP.BenchetritFHW16
