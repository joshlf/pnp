/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BenchetritFHW16BoundedCGRankTheorem

/-!
# Bounded Zero-One Chvatal-Gomory Rank: Unified Atlas, Concrete Witnesses, and Negative Controls

This top-level synthesis module (zero direct Mathlib imports, zero `Real`, importing only
`PNP.BenchetritFHW16BoundedCGRankTheorem`) unifies the complete four-module formalization of
Yohann Benchetrit, Samuel Fiorini, Tony Huynh, and Stefan Weltge, *"Characterizing Polytopes in
the 0/1-Cube with Bounded Chvatal-Gomory Rank"* (*Mathematics of Operations Research*
43(3):718-725, 2018, `doi:10.1287/moor.2017.0880`; `arXiv:1611.06593v3`).

## Main Components

1. **Unified Master Synthesis (`Section 1`):**
   - `BenchetritFHW16Atlas` and `benchetritFHW16_atlas` bundle every core theorem across all three
     foundation modules:
     - `M1` (`PNP.BenchetritFHW16ChvatalClosureAndFacesCore`): iterated face invariance
       (`cubeFace_invariance_iter`), empty-face termination (`empty_cubeFace_termination`),
       dual-BFS `Lemma 5` (`lemma5_chvatal_closure_linf_bound`, `[BFHW16-E2]`), `Lemma 10`
       (`lemma10_unit_signed_ineq`), and exact cube-corner CG-rank (`cube_corner_exact_rank`).
     - `M2` (`PNP.BenchetritFHW16NotchGapAndProp7Core`): `Proposition 4` (`prop4_small_notch_opt`),
       pure-`Nat` `Proposition 6` (`prop6_gapInt_le_pow`, `prop6_fullDim_gap_le_pow`,
       `[BFHW16-E3]`), repaired `Proposition 7` (`prop7_notch_le_seven_and_gap_ge_pow`, `2 <= n`,
       `[BFHW16-E1]`), and `[BFHW16-E1]` negative controls (`prop7_nc_zero`, `prop7_nc_one`).
     - `M3` (`PNP.BenchetritFHW16BoundedCGRankTheorem`): pure-`Rat` Hadamard bounds
       (`hadamard_det_sq_le_prod_col_sq`, `det_natAbs_le_sqrt_pow_of_neg_one_zero_one`),
       `Lemma 9` (`lemma9_notch_and_gap_of_no_subdivision`), `Theorem 1`
       (`theorem1_full_cube`, `theorem1_unconditional_rank_bound`, `theorem1_bounded_cg_rank`),
       `Corollary 2` (`cor2_no_subdivision_cg_rank_bound`), unconditional `Proposition 3`
       (`prop3_rank_ge_notch_sub_one`), unconditional `Corollary 8` (`cor8_rank_lower_bound`),
       `Corollary 11` (`cor11_approx_integer_hull`), repaired `Theorem 12`
       (`theorem12_notch3_classification`, `theorem12_notch3_of_three_le_dim`,
       `clamp_unit_valid_and_dom`, `zeroOneSpanned_unit_le_one`,
       `theorem12_form9_min_dim_seven`), and `Corollary 13` (`cor13_notch3_cg_rank_le_eight`,
       `cor13_no_k4_cg_rank_le_four`, `cor13_supp3_strict_generalization`).
2. **Concrete Witnesses and Negative Controls (`Section 2`):**
   - `[BFHW16-E1]`: `prop7_nc_zero` (`n = 0`), `prop7_nc_one` (`n = 1`), and `prop7_n2_witness`
     (`n = 2`: `notch <= 7` and `8 <= gapInt <= gap`).
   - `[BFHW16-E4]`: `theorem1_full_cube_witness` (`R = unitCube 2`, `notch = gap = rank = 0`),
     `theorem12_nc_n2_empty` (`n = 2`, empty family: `notch = 3 <= 3` yet `Not S.Nonempty`), and
     `theorem12_nc_n0_empty` (`n = 0`, empty family: `notch = 1 <= 3`, `gap = 1`, yet no
     `0/1`-spanned `IsNotch3Form` exists).
   - `[BFHW16-E5]`: `theorem12_nc_form9_n6_impossible` (`n = 6`: Form `(9)` impossible) contrasted
     with `form9_n7_witness` (`n = 7`: explicit full-dimensional `0/1`-spanned Form `(9)` witness
     with weights `(2, 2, 2, 4, 3, 3, 3)`, `HasNotchLe _ 3`, and exact `gapInt = gap = 6`).
   - `[BFHW16-P2-1]`: `theorem12_p2_1_clamp_witness` (`w = (2, 1)` on `{(1,0), (0,1), (1,1)}`
     clamped to `(1, 1)` strictly dominates at `(1/2, 0)` and fails `0/1`-spanned uniqueness).
   - Strict generalization witness: `cor13_supp3_n4_witness` (`suppGe3Set 4` has `HasNotchLe _ 3`,
     `notch <= 3`, and `HasCubeSubdivision _ 5`).
   - Consolidated bundle `BenchetritFHW16Witnesses` and `benchetritFHW16_witnesses`.
-/

set_option autoImplicit false

namespace PNP.BenchetritFHW16

open PNP.RationalPolyhedronBitSizeCore
open PNP.FMP18TwoLevelConfigAndSimplicialCore
open scoped Pointwise

/-! ## Section 1: Unified Master Synthesis Structure and Witness -/

section MasterAtlas

/-- Unified master synthesis record bundling all main theorems across `M1` (`ChvatalClosureAndFacesCore`),
`M2` (`NotchGapAndProp7Core`), and `M3` (`BoundedCGRankTheorem`) of Benchetrit-Fiorini-Huynh-Weltge
(2018). -/
structure BenchetritFHW16Atlas : Prop where
  -- Iterated cube-face invariance (`[CCZ14] Lem 5.17`, `M1`).
  face_invariance :
    forall {n : Nat} (t : Nat) {R : Set (Fin n -> Rat)},
      IsRationalPolyhedron R -> Set.Subset R (unitCube n) ->
      forall {I J : Finset (Fin n)}, Disjoint I J ->
      gcClosureIter t (Inter.inter R (cubeFace I J)) =
        Inter.inter (gcClosureIter t R) (cubeFace I J)
  -- Empty cube-face termination in `k` CG rounds (`[ES03] Lem 2.2`, `M1`).
  empty_face_termination :
    forall {n : Nat} (k : Nat) (I J : Finset (Fin n)) (R : Set (Fin n -> Rat)),
      Disjoint I J ->
      n - (I.card + J.card) = k ->
      IsRationalPolyhedron R ->
      Set.Subset R (cubeFace I J) ->
      Inter.inter R (cubeVertices n) = EmptyCollection.emptyCollection ->
      gcClosureIter k R = EmptyCollection.emptyCollection
  -- Dual-BFS `Lemma 5` with inline Schrijver polyhedrality (`[BFHW16-E2]`, `M1`).
  lemma5_linf_bound :
    forall {m n : Nat} (A : Matrix (Fin m) (Fin n) Int) (b : Fin m -> Int),
      let P : Set (Fin n -> Rat) :=
        {x | forall i : Fin m, (b i : Rat) <= dotProduct (intVecToRat (A i)) x}
      exists (m' : Nat) (B : Matrix (Fin m') (Fin n) Int) (c : Fin m' -> Int),
        gcClosure P = {x | forall i : Fin m', (c i : Rat) <= dotProduct (intVecToRat (B i)) x} /\
        matLinfNormInt B <= n * matLinfNormInt A
  -- Unit-coefficient signed inequality validity (`Lemma 10`, `M1`).
  lemma10_unit_signed :
    forall {n : Nat} {R : Set (Fin n -> Rat)},
      IsRationalPolyhedron R -> Set.Subset R (unitCube n) ->
      forall {I J : Finset (Fin n)}, Disjoint I J ->
      (forall x, Membership.mem (Inter.inter R (cubeVertices n)) x ->
        (1 : Rat) <= signedForm (fun _ => 1) I J x) ->
      forall x, Membership.mem (gcClosureIter (n + 1 - (I.card + J.card)) R) x ->
        (1 : Rat) <= signedForm (fun _ => 1) I J x
  -- Exact cube-corner CG-rank `chvatalRank (cornerRelaxation d) = d` (`[CCH89] Lem 7.2`, `M1`).
  cube_corner_rank :
    forall d : Nat, chvatalRank (cornerRelaxation d) = d
  -- Small-notch combinatorial optimization (`Proposition 4`, `M2`).
  prop4_opt :
    forall {n p : Nat} {S : Set (Fin n -> Rat)},
      Set.Subset S (cubeVertices n) -> HasNotchLe S p -> p <= n ->
      forall c : Fin n -> Rat,
      exists vOpt : Fin n -> Bool,
        Membership.mem (hammingBall (xStar c) p) vOpt /\
        Membership.mem S (boolToRat vOpt) /\
        (forall x, Membership.mem S x -> dotProduct c (boolToRat vOpt) <= dotProduct c x) /\
        (hammingBall (xStar c) p).card <= (n + 1) ^ p
  -- Pure-`Nat` `Proposition 6` for integer-representation gap (`[BFHW16-E3]`, `M2`).
  prop6_gapInt :
    forall {n k : Nat} {S : Set (Fin n -> Rat)},
      Set.Subset S (cubeVertices n) -> S.Nonempty ->
      gcClosureIter k (intRelaxation S) = integerHull (intRelaxation S) ->
      gapInt S <= n ^ (k + 1)
  -- Pure-`Nat` `Proposition 6` for full-dimensional `0/1`-spanned gap (`[BFHW16-E3]`, `M2`).
  prop6_fullDim_gap :
    forall {n k : Nat} {S : Set (Fin n -> Rat)},
      Set.Subset S (cubeVertices n) -> S.Nonempty -> IsFullDim S ->
      gcClosureIter k (intRelaxation S) = integerHull (intRelaxation S) ->
      gap S <= n ^ (k + 1)
  -- Repaired `Proposition 7` (`2 <= n`, `[BFHW16-E1]`, `M2`): notch `<= 7` and gap `>= 2^(n+1)`.
  prop7_gap_separation :
    forall {n : Nat}, 2 <= n ->
      notch (prop7Set n) <= 7 /\
      2 ^ (n + 1) <= gapInt (prop7Set n) /\
      2 ^ (n + 1) <= gap (prop7Set n)
  -- `[BFHW16-E1]` negative control at `n = 0` (`M2`).
  prop7_nc_zero_rec :
    Not (exists c2 : Int, 2 * c2 = 1) /\
    gap (EmptyCollection.emptyCollection : Set (Fin 2 -> Rat)) < 2 ^ (0 + 1)
  -- `[BFHW16-E1]` negative control at `n = 1` (`M2`).
  prop7_nc_one_rec :
    (forall x, Membership.mem prop7SetOne x -> x 0 = 1) /\
    gap prop7SetOne <= 2 /\ gap prop7SetOne < 2 ^ (1 + 1)
  -- Pure-`Rat` Hadamard squared determinant bound (`M3`).
  hadamard_rat :
    forall {k : Nat} (M : Matrix (Fin k) (Fin k) Rat),
      M.det * M.det <=
        Finset.prod Finset.univ (fun j : Fin k => dotProduct (fun i => M i j) (fun i => M i j))
  -- Pure-`Nat` Hadamard bound for `{-1, 0, 1}` matrices (`M3`).
  hadamard_neg_one_zero_one :
    forall {r t : Nat}, r <= t ->
      forall (E : Matrix (Fin r) (Fin r) Int),
        (forall i j : Fin r, (E i j).natAbs <= 1) ->
        E.det.natAbs <= Nat.sqrt (t ^ t)
  -- `Lemma 9` (`M3`): no `K_(t+2)`-subdivision implies `notch <= t + 1` and `gap <= 2 * sqrt(t^t)`.
  lemma9_no_subdiv :
    forall {n t : Nat} {S : Set (Fin n -> Rat)},
      Set.Subset S (cubeVertices n) -> Not (HasCubeSubdivision S (t + 2)) ->
      notch S <= t + 1 /\ gap S <= 2 * Nat.sqrt (t ^ t)
  -- `Theorem 1` full-cube boundary (`[BFHW16-E4]`, `M3`): `S = {0, 1}^n` gives `chvatalRank R = 0`.
  theorem1_full :
    forall {n : Nat} {R : Set (Fin n -> Rat)},
      IsRationalPolyhedron R -> Set.Subset R (unitCube n) ->
      Inter.inter R (cubeVertices n) = cubeVertices n ->
      gcClosureIter 0 R = integerHull R /\ chvatalRank R = 0
  -- `Theorem 1` unconditional form (`M3`): `chvatalRank R <= notch S + gap S - 1`.
  theorem1_unconditional :
    forall {n : Nat} {R : Set (Fin n -> Rat)},
      IsRationalPolyhedron R -> Set.Subset R (unitCube n) ->
      let S := Inter.inter R (cubeVertices n)
      gcClosureIter (notch S + gap S - 1) R = integerHull R /\
        chvatalRank R <= notch S + gap S - 1
  -- `Theorem 1` proper-subset form (`[BFHW16-E4]`, `M3`): `1 <= notch S`, `1 <= gap S`, and rank bound.
  theorem1_proper :
    forall {n : Nat} {R : Set (Fin n -> Rat)},
      IsRationalPolyhedron R -> Set.Subset R (unitCube n) ->
      Ne (Inter.inter R (cubeVertices n)) (cubeVertices n) ->
      let S := Inter.inter R (cubeVertices n)
      1 <= notch S /\ 1 <= gap S /\ chvatalRank R <= notch S + gap S - 1
  -- `Corollary 2` (`M3`): no `K_(t+2)`-subdivision implies `chvatalRank R <= t + 2 * sqrt(t^t)`.
  cor2_no_subdiv_rank :
    forall {n t : Nat} {R : Set (Fin n -> Rat)},
      IsRationalPolyhedron R -> Set.Subset R (unitCube n) ->
      Not (HasCubeSubdivision (Inter.inter R (cubeVertices n)) (t + 2)) ->
      chvatalRank R <= t + 2 * Nat.sqrt (t ^ t)
  -- Unconditional `Proposition 3` (`M3`): `worstRelaxation S` has `chvatalRank >= notch S - 1`.
  prop3_lower_bound :
    forall {n : Nat} {S : Set (Fin n -> Rat)},
      Set.Subset S (cubeVertices n) ->
      IsRationalPolyhedron (worstRelaxation S) /\
      Set.Subset (worstRelaxation S) (unitCube n) /\
      Inter.inter (worstRelaxation S) (cubeVertices n) = S /\
      notch S - 1 <= chvatalRank (worstRelaxation S)
  -- Unconditional `Corollary 8` (`2 <= n`, `M3`): notch `<= 7` with `Omega(n / log n)` CG-rank.
  cor8_lower_bound :
    forall {n : Nat}, 2 <= n ->
      let R := intRelaxation (prop7Set n)
      IsRationalPolyhedron R /\
      Set.Subset R (unitCube (2 * n + 2)) /\
      Inter.inter R (cubeVertices (2 * n + 2)) = prop7Set n /\
      notch (prop7Set n) <= 7 /\
      2 ^ (n + 1) <= (2 * n + 2) ^ (chvatalRank R + 1) /\
      n + 1 <= (chvatalRank R + 1) * Nat.clog 2 (2 * n + 2)
  -- `Corollary 11` (`M3`): `(1 - eps)`-approximation of the integer hull under bounded notch alone.
  cor11_approx :
    forall {n p K t : Nat} {R : Set (Fin n -> Rat)},
      IsRationalPolyhedron R -> Set.Subset R (unitCube n) ->
      HasNotchLe (Inter.inter R (cubeVertices n)) p ->
      forall {eps : Rat}, 0 < eps -> eps < 1 ->
      (K : Rat) * eps = (p : Rat) -> K - 1 <= t ->
      forall (c : Fin n -> Rat) {I J : Finset (Fin n)}, Disjoint I J ->
      forall delta : Rat, 0 <= delta ->
      (forall i, 0 <= c i) -> (forall i, c i <= delta) ->
      (forall x, Membership.mem (Inter.inter R (cubeVertices n)) x ->
        delta <= signedForm c I J x) ->
      forall x, Membership.mem (gcClosureIter t R) x ->
        (1 - eps) * delta <= signedForm c I J x
  -- `[BFHW16-P2-1]` clamping dominance (`M3`): clamping `w` to `min (w i) 1` dominates on `[0,1]^n`.
  theorem12_clamp_dom :
    forall {n : Nat} {S' : Set (Fin n -> Rat)},
      Set.Subset S' (cubeVertices n) ->
      forall (w : Fin n -> Rat), (forall i, 0 <= w i) ->
      (forall x, Membership.mem S' x -> (1 : Rat) <= dotProduct w x) ->
      let w' : Fin n -> Rat := fun i => min (w i) 1
      (forall x, Membership.mem (unitCube n) x -> dotProduct w' x <= dotProduct w x) /\
      (forall x, Membership.mem S' x -> (1 : Rat) <= dotProduct w' x)
  -- `[BFHW16-P2-1]` `0/1`-spanned unit-RHS bound (`M3`): every coefficient satisfies `w i <= 1`.
  theorem12_unit_le_one :
    forall {n : Nat} (w : Fin n -> Rat), (forall i, 0 <= w i) ->
      (forall (u : Fin n -> Rat) (v : Rat),
        (forall x, Membership.mem (cubeVertices n) x -> dotProduct w x = 1 -> dotProduct u x = v) ->
        exists t : Rat, u = HSMul.hSMul t w /\ v = t) ->
      forall i : Fin n, w i <= 1
  -- `[BFHW16-E5]` Form `(9)` minimum dimension threshold (`M3`): `IsNotch3Form c I J 6 -> 7 <= n`.
  theorem12_form9_dim7 :
    forall {n : Nat} {c : Fin n -> Nat} {I J : Finset (Fin n)},
      IsNotch3Form c I J 6 -> 7 <= n
  -- Repaired `Theorem 12` (`S.Nonempty`, `[BFHW16-E4, E5, P2-1]`, `M3`): forms `(5)-(9)` and `gap <= 6`.
  theorem12_classification :
    forall {n : Nat} {S : Set (Fin n -> Rat)},
      Set.Subset S (cubeVertices n) -> S.Nonempty -> HasNotchLe S 3 ->
      (exists (m : Nat) (c : Fin m -> Fin n -> Nat) (I J : Fin m -> Finset (Fin n)) (delta : Fin m -> Nat),
        (forall k : Fin m, IsNotch3Form (c k) (I k) (J k) (delta k) /\
          IsZeroOneSpanned (c k) (I k) (J k) (delta k)) /\
        convexHull Rat S = Inter.inter (unitCube n)
          {x : Fin n -> Rat | forall k : Fin m, (delta k : Rat) <= signedNatForm (c k) (I k) (J k) x}) /\
      gap S <= 6
  -- `Theorem 12` automatic nonemptiness for `3 <= n` (`M3`).
  theorem12_dim3 :
    forall {n : Nat}, 3 <= n ->
      forall {S : Set (Fin n -> Rat)}, Set.Subset S (cubeVertices n) -> HasNotchLe S 3 ->
      S.Nonempty /\ gap S <= 6
  -- `Corollary 13` (`M3`): notch `<= 3` implies `chvatalRank R <= 8`.
  cor13_notch3_rank :
    forall {n : Nat} {R : Set (Fin n -> Rat)},
      IsRationalPolyhedron R -> Set.Subset R (unitCube n) ->
      HasNotchLe (Inter.inter R (cubeVertices n)) 3 ->
      chvatalRank R <= 8
  -- `Corollary 13` / Cornuejols-Lee (`M3`): no `K_4`-subdivision implies `gap <= 2` and `chvatalRank R <= 4`.
  cor13_no_k4_rank :
    forall {n : Nat} {R : Set (Fin n -> Rat)},
      IsRationalPolyhedron R -> Set.Subset R (unitCube n) ->
      Not (HasCubeSubdivision (Inter.inter R (cubeVertices n)) 4) ->
      gap (Inter.inter R (cubeVertices n)) <= 2 /\ chvatalRank R <= 4
  -- `Corollary 13` strict generalization (`M3`): `suppGe3Set n` has notch `<= 3` and `K_(n+1)`-subdivision.
  cor13_strict_gen :
    forall n : Nat,
      Set.Subset (suppGe3Set n) (cubeVertices n) /\
      HasNotchLe (suppGe3Set n) 3 /\
      HasCubeSubdivision (suppGe3Set n) (n + 1)

/-- Master witness inhabiting `BenchetritFHW16Atlas` across all foundation modules `M1` through `M3`. -/
theorem benchetritFHW16_atlas : BenchetritFHW16Atlas where
  face_invariance := cubeFace_invariance_iter
  empty_face_termination := empty_cubeFace_termination
  lemma5_linf_bound := lemma5_chvatal_closure_linf_bound
  lemma10_unit_signed := lemma10_unit_signed_ineq
  cube_corner_rank := cube_corner_exact_rank
  prop4_opt := prop4_small_notch_opt
  prop6_gapInt := prop6_gapInt_le_pow
  prop6_fullDim_gap := prop6_fullDim_gap_le_pow
  prop7_gap_separation := prop7_notch_le_seven_and_gap_ge_pow
  prop7_nc_zero_rec := prop7_nc_zero
  prop7_nc_one_rec := prop7_nc_one
  hadamard_rat := hadamard_det_sq_le_prod_col_sq
  hadamard_neg_one_zero_one := det_natAbs_le_sqrt_pow_of_neg_one_zero_one
  lemma9_no_subdiv := lemma9_notch_and_gap_of_no_subdivision
  theorem1_full := theorem1_full_cube
  theorem1_unconditional := theorem1_unconditional_rank_bound
  theorem1_proper := theorem1_bounded_cg_rank
  cor2_no_subdiv_rank := cor2_no_subdivision_cg_rank_bound
  prop3_lower_bound := prop3_rank_ge_notch_sub_one
  cor8_lower_bound := cor8_rank_lower_bound
  cor11_approx := cor11_approx_integer_hull
  theorem12_clamp_dom := clamp_unit_valid_and_dom
  theorem12_unit_le_one := zeroOneSpanned_unit_le_one
  theorem12_form9_dim7 := theorem12_form9_min_dim_seven
  theorem12_classification := theorem12_notch3_classification
  theorem12_dim3 := theorem12_notch3_of_three_le_dim
  cor13_notch3_rank := cor13_notch3_cg_rank_le_eight
  cor13_no_k4_rank := cor13_no_k4_cg_rank_le_four
  cor13_strict_gen := cor13_supp3_strict_generalization

end MasterAtlas

/-! ## Section 2: Concrete Witnesses and Adversarial Negative Controls -/

section ConcreteWitnesses

/-- Concrete `n = 2` Proposition 7 positive witness (`[BFHW16-E1]`): `prop7Set 2` in `{0, 1}^6`
attains `notch (prop7Set 2) <= 7` and `8 <= gapInt (prop7Set 2) <= gap (prop7Set 2)`, contrasting
with the `n = 0` (`prop7_nc_zero`) and `n = 1` (`prop7_nc_one`) counterexamples. -/
theorem prop7_n2_witness :
    notch (prop7Set 2) <= 7 /\
    8 <= gapInt (prop7Set 2) /\
    8 <= gap (prop7Set 2) :=
  prop7_notch_le_seven_and_gap_ge_pow (n := 2) (by decide)

/-- Concrete `Theorem 1` full-cube witness (`[BFHW16-E4]`): `R = unitCube 2` has `notch = 0`,
`gap = 0`, `gcClosureIter 0 R = integerHull R`, and `chvatalRank R = 0` without `Nat` underflow. -/
theorem theorem1_full_cube_witness :
    let R := unitCube 2
    IsRationalPolyhedron R /\
    Inter.inter R (cubeVertices 2) = cubeVertices 2 /\
    notch (cubeVertices 2) = 0 /\
    gap (cubeVertices 2) = 0 /\
    gcClosureIter 0 R = integerHull R /\
    chvatalRank R = 0 := by
  have hpoly : IsRationalPolyhedron (unitCube 2) := unitCube_isRationalPolyhedron 2
  have hinter : Inter.inter (unitCube 2) (cubeVertices 2) = cubeVertices 2 :=
    Set.inter_eq_right.mpr (cubeVertices_subset_unitCube 2)
  have hthm1 := theorem1_full_cube hpoly (Set.Subset.refl _) hinter
  exact And.intro hpoly (And.intro hinter
    (And.intro (notch_full 2) (And.intro (gap_full 2) hthm1)))

/-- Negative control (`[BFHW16-E4]`, `n = 2`, empty family): `S = empty` in `{0, 1}^2` satisfies
`HasNotchLe S 3` and `notch S = 3 <= 3` (with `gap S = 1`), yet fails `S.Nonempty`. -/
theorem theorem12_nc_n2_empty :
    let S : Set (Fin 2 -> Rat) := EmptyCollection.emptyCollection
    HasNotchLe S 3 /\ notch S = 3 /\ gap S = 1 /\ Not S.Nonempty := by
  refine And.intro (hasNotchLe_n_add_one _) (And.intro (notch_empty 2) (And.intro (gap_empty 2) ?_))
  intro hne; cases hne with | intro x hx => exact hx

/-- Negative control (`[BFHW16-E4]`, `n = 0`, empty family): `S = empty` in `{0, 1}^0` has
`HasNotchLe S 3`, `notch S = 1 <= 3`, `gap S = 1`, and `Not S.Nonempty`, while NO `0/1`-spanned
`IsNotch3Form` inequality exists at all in dimension `0`. -/
theorem theorem12_nc_n0_empty :
    let S : Set (Fin 0 -> Rat) := EmptyCollection.emptyCollection
    HasNotchLe S 3 /\ notch S = 1 /\ gap S = 1 /\ Not S.Nonempty /\
    Not (exists (c : Fin 0 -> Nat) (I J : Finset (Fin 0)) (delta : Nat),
      IsNotch3Form c I J delta /\ IsZeroOneSpanned c I J delta) := by
  have hnotch3 : HasNotchLe (EmptyCollection.emptyCollection : Set (Fin 0 -> Rat)) 3 := by
    intro I J _ hdim; omega
  refine And.intro hnotch3 (And.intro (notch_empty 0) (And.intro (gap_empty 0) (And.intro ?_ ?_)))
  . intro hne; cases hne with | intro x hx => exact hx
  . intro hex
    cases hex with | intro c hc => cases hc with | intro I hI => cases hI with | intro J hJ =>
      cases hJ with | intro delta hd =>
        rcases hd.2 with hpos | hzero
        . apply hpos.1
          funext i; exact i.elim0
        . have hd1 : delta = 1 := hzero.2
          subst hd1
          rcases hd.1.2 with h1 | h2 | h3 | h4 | h6
          . have hcard_eq := h1.2.2
            rw [Finset.eq_empty_of_isEmpty (Finset.univ.filter _)] at hcard_eq
            simp at hcard_eq
          . have hne := h2.1; omega
          . have hne := h3.1; omega
          . have hne := h4.1; omega
          . have hne := h6.1; omega

/-- Negative control (`[BFHW16-E5]`, `n = 6`): no Form `(9)` (`delta = 6`) inequality of
`IsNotch3Form` can exist in dimension `6`. -/
theorem theorem12_nc_form9_n6_impossible (c : Fin 6 -> Nat) (I J : Finset (Fin 6)) :
    Not (IsNotch3Form c I J 6) :=
  fun h => by have h7 := theorem12_form9_min_dim_seven h; omega

/-- Concrete `n = 7` Form `(9)` weight vector `(2, 2, 2, 4, 3, 3, 3)` (`[BFHW16-E5]`). -/
def form9WitnessWeights : Fin 7 -> Nat :=
  fun i => if i.1 < 3 then 2 else if i.1 = 3 then 4 else 3

/-- Concrete `n = 7` `0/1` vertex family `{x in {0, 1}^7 | 2(x_0+x_1+x_2) + 4 x_3 + 3(x_4+x_5+x_6) >= 6}`. -/
def form9WitnessSet : Set (Fin 7 -> Rat) :=
  {x | Membership.mem (cubeVertices 7) x /\
    (6 : Rat) <= signedNatForm form9WitnessWeights Finset.univ EmptyCollection.emptyCollection x}

/-- Simplification of `signedNormal` for `form9WitnessWeights` over `I = univ, J = empty`. -/
private theorem form9Witness_normal_eq (i : Fin 7) :
    signedNormal (fun j => (form9WitnessWeights j : Rat)) Finset.univ EmptyCollection.emptyCollection i =
      (form9WitnessWeights i : Rat) := by
  unfold signedNormal; simp

/-- Simplification of `signedNatForm` for `form9WitnessWeights` over `I = univ, J = empty`. -/
private theorem form9Witness_form_eq (x : Fin 7 -> Rat) :
    signedNatForm form9WitnessWeights Finset.univ EmptyCollection.emptyCollection x =
      dotProduct (fun i => (form9WitnessWeights i : Rat)) x := by
  unfold signedNatForm signedForm dotProduct; simp

/-- Unique affine-span determination from the seven tight `0/1` vertices `{0,1,2}`, `{0,3}`,
`{1,3}`, `{2,3}`, `{4,5}`, `{4,6}`, `{5,6}` in `form9WitnessSet`. -/
private theorem form9Witness_tight_span (u : Fin 7 -> Rat) (v : Rat)
    (htight : forall x, Membership.mem form9WitnessSet x ->
      dotProduct (signedNormal (fun i => (form9WitnessWeights i : Rat))
          Finset.univ EmptyCollection.emptyCollection) x =
        signedRhs (fun i => (form9WitnessWeights i : Rat)) EmptyCollection.emptyCollection (6 : Rat) ->
      dotProduct u x = v) :
    exists t : Rat,
      u = HSMul.hSMul t (signedNormal (fun i => (form9WitnessWeights i : Rat))
            Finset.univ EmptyCollection.emptyCollection) /\
      v = t * signedRhs (fun i => (form9WitnessWeights i : Rat))
            EmptyCollection.emptyCollection (6 : Rat) := by
  have ha_eq : signedNormal (fun i => (form9WitnessWeights i : Rat))
      Finset.univ EmptyCollection.emptyCollection =
      fun i => (form9WitnessWeights i : Rat) := funext form9Witness_normal_eq
  have hb_eq : signedRhs (fun i => (form9WitnessWeights i : Rat))
      EmptyCollection.emptyCollection (6 : Rat) = 6 := by
    unfold signedRhs; simp
  have evalA : forall A : Finset (Fin 7),
      Finset.sum A (fun i => (form9WitnessWeights i : Rat)) = 6 ->
      Finset.sum A u = v := by
    intro A hA
    have hdotA : dotProduct (fun i => (form9WitnessWeights i : Rat)) (finsetInd A) = 6 := by
      rw [dotProduct_finsetInd]; exact hA
    have hmem : Membership.mem form9WitnessSet (finsetInd A) := by
      refine And.intro (finsetInd_mem_cubeVertices A) ?_
      rw [form9Witness_form_eq, hdotA]
    have hres := htight (finsetInd A) hmem (by rw [ha_eq, hb_eq, hdotA])
    rw [dotProduct_finsetInd] at hres
    exact hres
  have e012 : u 0 + (u 1 + u 2) = v := by
    have h := evalA {(0 : Fin 7), 1, 2} (by
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      unfold form9WitnessWeights; norm_num)
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h; exact h
  have e03 : u 0 + u 3 = v := by
    have h := evalA {(0 : Fin 7), 3} (by
      rw [Finset.sum_pair (by decide)]; unfold form9WitnessWeights; norm_num)
    rw [Finset.sum_pair (by decide)] at h; exact h
  have e13 : u 1 + u 3 = v := by
    have h := evalA {(1 : Fin 7), 3} (by
      rw [Finset.sum_pair (by decide)]; unfold form9WitnessWeights; norm_num)
    rw [Finset.sum_pair (by decide)] at h; exact h
  have e23 : u 2 + u 3 = v := by
    have h := evalA {(2 : Fin 7), 3} (by
      rw [Finset.sum_pair (by decide)]; unfold form9WitnessWeights; norm_num)
    rw [Finset.sum_pair (by decide)] at h; exact h
  have e45 : u 4 + u 5 = v := by
    have h := evalA {(4 : Fin 7), 5} (by
      rw [Finset.sum_pair (by decide)]; unfold form9WitnessWeights; norm_num)
    rw [Finset.sum_pair (by decide)] at h; exact h
  have e46 : u 4 + u 6 = v := by
    have h := evalA {(4 : Fin 7), 6} (by
      rw [Finset.sum_pair (by decide)]; unfold form9WitnessWeights; norm_num)
    rw [Finset.sum_pair (by decide)] at h; exact h
  have e56 : u 5 + u 6 = v := by
    have h := evalA {(5 : Fin 7), 6} (by
      rw [Finset.sum_pair (by decide)]; unfold form9WitnessWeights; norm_num)
    rw [Finset.sum_pair (by decide)] at h; exact h
  refine Exists.intro (v / 6) (And.intro ?_ (by rw [hb_eq]; ring))
  rw [ha_eq]
  funext i
  change u i = (v / 6) * (form9WitnessWeights i : Rat)
  match i with
  | Fin.mk 0 _ => change u 0 = (v / 6) * (form9WitnessWeights 0 : Rat); unfold form9WitnessWeights; norm_num; linarith
  | Fin.mk 1 _ => change u 1 = (v / 6) * (form9WitnessWeights 1 : Rat); unfold form9WitnessWeights; norm_num; linarith
  | Fin.mk 2 _ => change u 2 = (v / 6) * (form9WitnessWeights 2 : Rat); unfold form9WitnessWeights; norm_num; linarith
  | Fin.mk 3 _ => change u 3 = (v / 6) * (form9WitnessWeights 3 : Rat); unfold form9WitnessWeights; norm_num; linarith
  | Fin.mk 4 _ => change u 4 = (v / 6) * (form9WitnessWeights 4 : Rat); unfold form9WitnessWeights; norm_num; linarith
  | Fin.mk 5 _ => change u 5 = (v / 6) * (form9WitnessWeights 5 : Rat); unfold form9WitnessWeights; norm_num; linarith
  | Fin.mk 6 _ => change u 6 = (v / 6) * (form9WitnessWeights 6 : Rat); unfold form9WitnessWeights; norm_num; linarith
  | Fin.mk (k + 7) hk => omega

/-- Explicit `n = 7` full-rank Form `(9)` `Delta = 6` sharpness witness (`[BFHW16-E5]`):
`(form9WitnessWeights, univ, empty, 6)` satisfies `IsNotch3Form` and `IsZeroOneSpanned`, and the
resulting family `form9WitnessSet` is full-dimensional with `HasNotchLe form9WitnessSet 3` and
exact `gapInt = gap = 6`. -/
theorem form9_n7_witness :
    IsNotch3Form form9WitnessWeights Finset.univ EmptyCollection.emptyCollection 6 /\
    IsZeroOneSpanned form9WitnessWeights Finset.univ EmptyCollection.emptyCollection 6 /\
    IsFullDim form9WitnessSet /\
    HasNotchLe form9WitnessSet 3 /\
    gapInt form9WitnessSet = 6 /\
    gap form9WitnessSet = 6 := by
  have ha_eq : signedNormal (fun i => (form9WitnessWeights i : Rat))
      Finset.univ EmptyCollection.emptyCollection =
      fun i => (form9WitnessWeights i : Rat) := funext form9Witness_normal_eq
  have ha_ne : Ne (signedNormal (fun i => (form9WitnessWeights i : Rat))
      Finset.univ EmptyCollection.emptyCollection) 0 := by
    intro h0; have h := congrFun h0 0; rw [ha_eq] at h; unfold form9WitnessWeights at h; norm_num at h
  have hform : IsNotch3Form form9WitnessWeights Finset.univ EmptyCollection.emptyCollection 6 := by
    refine And.intro (Finset.disjoint_empty_right _) (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
    refine And.intro rfl ?_
    simp only [Finset.mem_union, Finset.mem_univ, true_or, ite_true]
    exact And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (Or.inr (by decide))))
  have hspan : IsZeroOneSpanned form9WitnessWeights Finset.univ EmptyCollection.emptyCollection 6 := by
    refine Or.inl (And.intro ha_ne ?_)
    intro u v huv
    exact form9Witness_tight_span u v (fun x hx hax => huv x hx.1 hax)
  have hsum_all : Finset.sum (Finset.univ : Finset (Fin 7)) (fun i => (form9WitnessWeights i : Rat)) = 19 := by
    have hnat : Finset.sum (Finset.univ : Finset (Fin 7)) form9WitnessWeights = 19 := by decide
    rw [<- Nat.cast_sum, hnat]; norm_num
  have hall_mem : Membership.mem form9WitnessSet (finsetInd (Finset.univ : Finset (Fin 7))) := by
    refine And.intro (finsetInd_mem_cubeVertices _) ?_
    rw [form9Witness_form_eq, dotProduct_finsetInd, hsum_all]; norm_num
  have hfull : IsFullDim form9WitnessSet := by
    intro u v huv
    cases form9Witness_tight_span u v (fun x hx _ => huv x hx) with
    | intro t ht =>
      have hv_all := huv (finsetInd (Finset.univ : Finset (Fin 7))) hall_mem
      rw [ht.1, ha_eq, smul_dotProduct, smul_eq_mul, dotProduct_finsetInd, hsum_all] at hv_all
      have hb_eq : signedRhs (fun i => (form9WitnessWeights i : Rat))
          EmptyCollection.emptyCollection (6 : Rat) = 6 := by unfold signedRhs; simp
      rw [hb_eq] at ht
      have ht0 : t = 0 := by linarith [ht.2]
      refine And.intro ?_ (by rw [ht.2, ht0, zero_mul])
      rw [ht.1, ht0, zero_smul]
  have hnotch : HasNotchLe form9WitnessSet 3 := by
    intro I J hdisj hdim
    let A : Finset (Fin 7) := Finset.univ \ I
    refine Exists.intro (finsetInd A) (And.intro (And.intro
      (cubeVertices_subset_unitCube 7 (finsetInd_mem_cubeVertices A))
      (And.intro
        (fun i hi => by unfold finsetInd A; simp [hi])
        (fun j hj => by unfold finsetInd A; simp [Finset.disjoint_right.mp hdisj hj])))
      (And.intro (finsetInd_mem_cubeVertices A) ?_))
    rw [form9Witness_form_eq, dotProduct_finsetInd]
    have hge2 : forall i : Fin 7, (2 : Rat) <= (form9WitnessWeights i : Rat) := fun i => by
      have hnat : 2 <= form9WitnessWeights i := by
        unfold form9WitnessWeights; by_cases h1 : i.1 < 3 <;> by_cases h2 : i.1 = 3 <;> simp [h1, h2]
      exact_mod_cast hnat
    have hcard : 3 <= A.card := by
      have hcs : A.card = 7 - I.card := by
        unfold A; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    have hsum_ge : ((A.card : Nat) : Rat) * 2 <= Finset.sum A (fun i => (form9WitnessWeights i : Rat)) := by
      have h1 : Finset.sum A (fun _ : Fin 7 => (2 : Rat)) <=
          Finset.sum A (fun i => (form9WitnessWeights i : Rat)) :=
        Finset.sum_le_sum fun i _ => hge2 i
      simpa only [Finset.sum_const, nsmul_eq_mul] using h1
    have hcard_rat : (3 : Rat) <= (A.card : Rat) := by exact_mod_cast hcard
    linarith
  have hge6_int : 6 <= gapInt form9WitnessSet := by
    refine signed_facet_delta_le_gapInt (fun _ hx => hx.1) form9WitnessWeights
      (Finset.disjoint_empty_right _) 6 ha_ne (fun _ hx => hx.2) form9Witness_tight_span
      (Exists.intro (finsetInd Finset.univ) (And.intro hall_mem (by
        rw [form9Witness_form_eq, dotProduct_finsetInd, hsum_all]; norm_num))) ?_
    intro g hg
    have h0 := hg 0
    have h4 := hg 4
    unfold signedNormalInt form9WitnessWeights at h0 h4
    simp only [Finset.mem_univ, ite_true] at h0 h4
    have hd2 : Dvd.dvd g 2 := by simpa using h0
    have hd3 : Dvd.dvd g 3 := by simpa using h4
    have h2 : g <= 2 := Nat.le_of_dvd (by decide) hd2
    have h1 : Dvd.dvd g (3 - 2) := Nat.dvd_sub hd3 hd2
    exact Nat.dvd_one.mp h1
  have hle6 : gap form9WitnessSet <= 6 :=
    (theorem12_notch3_of_three_le_dim (by decide) (fun _ hx => hx.1) hnotch).2
  have hle_int : gapInt form9WitnessSet <= gap form9WitnessSet :=
    gapInt_le_gap (fun _ hx => hx.1)
  exact And.intro hform (And.intro hspan (And.intro hfull (And.intro hnotch
    (And.intro (by omega) (by omega)))))

/-- Concrete `[BFHW16-P2-1]` weight vector `w = (2, 1)` violating `w i <= 1`. -/
def p2_1_clamp_weights : Fin 2 -> Rat :=
  fun i => if i.1 = 0 then 2 else 1

/-- Concrete `[BFHW16-P2-1]` `0/1` family `S' = {(1, 0), (0, 1), (1, 1)}` where `2 x_0 + x_1 >= 1`. -/
def p2_1_clamp_family : Set (Fin 2 -> Rat) :=
  {x | Membership.mem (cubeVertices 2) x /\ (1 : Rat) <= dotProduct p2_1_clamp_weights x}

/-- Concrete `[BFHW16-P2-1]` separation probe `x0 = (1/2, 0)` inside `[0, 1]^2`. -/
def p2_1_probe_point : Fin 2 -> Rat :=
  fun i => if i.1 = 0 then (1 / 2 : Rat) else 0

/-- Concrete `[BFHW16-P2-1]` clamping-dominance witness: clamping `w = (2, 1)` to `w' = (1, 1)`
preserves validity on `S' = {(1, 0), (0, 1), (1, 1)}`, dominates `w` across `[0, 1]^2`, strictly
cuts off `x0 = (1/2, 0)` (`w . x0 = 1` vs `w' . x0 = 1/2 < 1`), and confirms `w` cannot be
`0/1`-spanned at RHS `1`. -/
theorem theorem12_p2_1_clamp_witness :
    let w := p2_1_clamp_weights
    let w' : Fin 2 -> Rat := fun i => min (w i) 1
    let S' := p2_1_clamp_family
    let x0 := p2_1_probe_point
    (forall x, Membership.mem (unitCube 2) x -> dotProduct w' x <= dotProduct w x) /\
    (forall x, Membership.mem S' x -> (1 : Rat) <= dotProduct w' x) /\
    Membership.mem (unitCube 2) x0 /\
    dotProduct w x0 = 1 /\
    dotProduct w' x0 = 1 / 2 /\
    dotProduct w' x0 < 1 /\
    Not (forall (u : Fin 2 -> Rat) (v : Rat),
      (forall x, Membership.mem (cubeVertices 2) x -> dotProduct w x = 1 -> dotProduct u x = v) ->
      exists t : Rat, u = HSMul.hSMul t w /\ v = t) := by
  have hw_nn : forall i : Fin 2, 0 <= p2_1_clamp_weights i := fun i => by
    unfold p2_1_clamp_weights; by_cases h : i.1 = 0 <;> simp [h]
  have hclamp := clamp_unit_valid_and_dom (S' := p2_1_clamp_family)
    (fun _ hx => hx.1) p2_1_clamp_weights hw_nn (fun _ hx => hx.2)
  have hx0_cube : Membership.mem (unitCube 2) p2_1_probe_point := fun i => by
    unfold p2_1_probe_point; by_cases h : i.1 = 0
    . simp only [h, ite_true]; constructor <;> norm_num
    . simp only [h, ite_false]; constructor <;> norm_num
  have hwx0 : dotProduct p2_1_clamp_weights p2_1_probe_point = 1 := by
    unfold dotProduct p2_1_clamp_weights p2_1_probe_point
    rw [Fin.sum_univ_two]; norm_num
  have hw'x0 : dotProduct (fun i => min (p2_1_clamp_weights i) 1) p2_1_probe_point = 1 / 2 := by
    unfold dotProduct p2_1_clamp_weights p2_1_probe_point
    rw [Fin.sum_univ_two]; norm_num
  have hnot_span : Not (forall (u : Fin 2 -> Rat) (v : Rat),
      (forall x, Membership.mem (cubeVertices 2) x ->
        dotProduct p2_1_clamp_weights x = 1 -> dotProduct u x = v) ->
      exists t : Rat, u = HSMul.hSMul t p2_1_clamp_weights /\ v = t) := by
    intro huniq
    have hle := zeroOneSpanned_unit_le_one p2_1_clamp_weights hw_nn huniq 0
    unfold p2_1_clamp_weights at hle; norm_num at hle
  refine And.intro hclamp.1 (And.intro hclamp.2 (And.intro hx0_cube
    (And.intro hwx0 (And.intro hw'x0 (And.intro (by linarith) hnot_span)))))

/-- Concrete strict-generalization witness (`Section 5` / `Corollary 13`): `suppGe3Set 4` in
`{0, 1}^4` satisfies `HasNotchLe (suppGe3Set 4) 3` (hence `notch <= 3` and every relaxation has
CG-rank `<= 8`), while its complement graph contains a `K_5`-subdivision (`HasCubeSubdivision _ 5`). -/
theorem cor13_supp3_n4_witness :
    Set.Subset (suppGe3Set 4) (cubeVertices 4) /\
    HasNotchLe (suppGe3Set 4) 3 /\
    notch (suppGe3Set 4) <= 3 /\
    HasCubeSubdivision (suppGe3Set 4) 5 := by
  have h := cor13_supp3_strict_generalization 4
  exact And.intro h.1 (And.intro h.2.1 (And.intro (notch_le_of_hasNotchLe h.2.1) h.2.2))

/-- Consolidated Prop bundle collecting all concrete witnesses and adversarial negative controls
(`E1`, `E4`, `E5`, `P2-1`, and `Corollary 13` strict generalization). -/
structure BenchetritFHW16Witnesses : Prop where
  -- `[BFHW16-E1]` `n = 0` negative control.
  nc_prop7_zero :
    Not (exists c2 : Int, 2 * c2 = 1) /\
    gap (EmptyCollection.emptyCollection : Set (Fin 2 -> Rat)) < 2 ^ (0 + 1)
  -- `[BFHW16-E1]` `n = 1` negative control.
  nc_prop7_one :
    (forall x, Membership.mem prop7SetOne x -> x 0 = 1) /\
    gap prop7SetOne <= 2 /\ gap prop7SetOne < 2 ^ (1 + 1)
  -- `[BFHW16-E1]` `n = 2` positive witness.
  wit_prop7_n2 :
    notch (prop7Set 2) <= 7 /\ 8 <= gapInt (prop7Set 2) /\ 8 <= gap (prop7Set 2)
  -- `[BFHW16-E4]` `Theorem 1` full-cube witness at `n = 2`.
  wit_thm1_full_cube :
    let R := unitCube 2
    IsRationalPolyhedron R /\
    Inter.inter R (cubeVertices 2) = cubeVertices 2 /\
    notch (cubeVertices 2) = 0 /\
    gap (cubeVertices 2) = 0 /\
    gcClosureIter 0 R = integerHull R /\
    chvatalRank R = 0
  -- `[BFHW16-E4]` `Theorem 12` `n = 2` empty negative control.
  nc_thm12_n2_empty :
    let S : Set (Fin 2 -> Rat) := EmptyCollection.emptyCollection
    HasNotchLe S 3 /\ notch S = 3 /\ gap S = 1 /\ Not S.Nonempty
  -- `[BFHW16-E4]` `Theorem 12` `n = 0` empty negative control.
  nc_thm12_n0_empty :
    let S : Set (Fin 0 -> Rat) := EmptyCollection.emptyCollection
    HasNotchLe S 3 /\ notch S = 1 /\ gap S = 1 /\ Not S.Nonempty /\
    Not (exists (c : Fin 0 -> Nat) (I J : Finset (Fin 0)) (delta : Nat),
      IsNotch3Form c I J delta /\ IsZeroOneSpanned c I J delta)
  -- `[BFHW16-E5]` `Theorem 12` Form `(9)` `n = 6` impossibility negative control.
  nc_form9_n6 :
    forall (c : Fin 6 -> Nat) (I J : Finset (Fin 6)), Not (IsNotch3Form c I J 6)
  -- `[BFHW16-E5]` `Theorem 12` Form `(9)` `n = 7` full-rank `Delta = 6` witness.
  wit_form9_n7 :
    IsNotch3Form form9WitnessWeights Finset.univ EmptyCollection.emptyCollection 6 /\
    IsZeroOneSpanned form9WitnessWeights Finset.univ EmptyCollection.emptyCollection 6 /\
    IsFullDim form9WitnessSet /\
    HasNotchLe form9WitnessSet 3 /\
    gapInt form9WitnessSet = 6 /\
    gap form9WitnessSet = 6
  -- `[BFHW16-P2-1]` clamping dominance and non-`0/1`-spannedness witness.
  wit_p2_1_clamp :
    let w := p2_1_clamp_weights
    let w' : Fin 2 -> Rat := fun i => min (w i) 1
    let S' := p2_1_clamp_family
    let x0 := p2_1_probe_point
    (forall x, Membership.mem (unitCube 2) x -> dotProduct w' x <= dotProduct w x) /\
    (forall x, Membership.mem S' x -> (1 : Rat) <= dotProduct w' x) /\
    Membership.mem (unitCube 2) x0 /\
    dotProduct w x0 = 1 /\
    dotProduct w' x0 = 1 / 2 /\
    dotProduct w' x0 < 1 /\
    Not (forall (u : Fin 2 -> Rat) (v : Rat),
      (forall x, Membership.mem (cubeVertices 2) x -> dotProduct w x = 1 -> dotProduct u x = v) ->
      exists t : Rat, u = HSMul.hSMul t w /\ v = t)
  -- `Corollary 13` strict generalization concrete witness at `n = 4`.
  wit_cor13_supp3_n4 :
    Set.Subset (suppGe3Set 4) (cubeVertices 4) /\
    HasNotchLe (suppGe3Set 4) 3 /\
    notch (suppGe3Set 4) <= 3 /\
    HasCubeSubdivision (suppGe3Set 4) 5

/-- Master witness inhabiting `BenchetritFHW16Witnesses`. -/
theorem benchetritFHW16_witnesses : BenchetritFHW16Witnesses where
  nc_prop7_zero := prop7_nc_zero
  nc_prop7_one := prop7_nc_one
  wit_prop7_n2 := prop7_n2_witness
  wit_thm1_full_cube := theorem1_full_cube_witness
  nc_thm12_n2_empty := theorem12_nc_n2_empty
  nc_thm12_n0_empty := theorem12_nc_n0_empty
  nc_form9_n6 := theorem12_nc_form9_n6_impossible
  wit_form9_n7 := form9_n7_witness
  wit_p2_1_clamp := theorem12_p2_1_clamp_witness
  wit_cor13_supp3_n4 := cor13_supp3_n4_witness

end ConcreteWitnesses

end PNP.BenchetritFHW16
