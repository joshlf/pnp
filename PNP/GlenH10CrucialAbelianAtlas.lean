/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GlenH10AbelianPowerCore
import PNP.GlenH10CubeLowerBound
import PNP.GlenH10GeneralConstruction

/-!
# Glen, Halldorsson, & Kitaev (DMTCS 2010) Module 4: Unified Crucial Abelian Words Atlas

This capstone module unifies the complete pure standalone `Init` (zero-Mathlib, zero-black-box)
formalization of Amy Glen, Bjarni V. Halldorsson, and Sergey Kitaev, *"Crucial abelian
k-power-free words"*, *Discrete Mathematics and Theoretical Computer Science (DMTCS)*,
Vol. 12:5, pp. 83-96 (2010), `doi:10.46298/dmtcs.513`.

## Contents

1. **Exact Minimal Crucial Lengths (`Corollary 9` and `Remark 1` Exact):**
   - `corollary9_exact_cube_min_length`: `l_3(n) = 9 * n - 13` for all `n >= 5`, combining
     Theorem 2 (`Ecube n = Dword n 3`) with Theorem 8 (`RightCubeCrucial` bucket lower bound).
   - `remark1_exact_n1`, `remark1_exact_n2`, `remark1_exact_n3`, `remark1_exact_n4`, and
     `remark1_exact_small_n`: exact minimal lengths `l_3(1) = 2`, `l_3(2) = 5`, `l_3(3) = 11`,
     and `l_3(4) = 20`, combining kernel-checked optimal witnesses `optCube1..4` with the
     `RightCubeCrucial` lower bounds.
   - `general_k_bounds_summary`: paired polynomial upper bound `k * k * (n - 1) - k - 1`
     (Theorem 11) and linear lower bound `k * (3 * n - 4) - 1` (Theorem 12) for all `n >= 5, k >= 3`.
2. **Unified Capstone Structure (`GlenH10Atlas`) and Master Theorem (`glenh10_atlas`):**
   - Zero-assumption certificate bundling generalized Zimin words (`Z_{n,k}`), Theorems 1, 2, 8,
     10, 11, and 12, Lemmas 3-7 on `RightCubeFamily`, Corollary 9, Remarks 1, 2, and 3, the
     repaired Step-2 recursion equivalence for `D_{n,k}`, auxiliary constructions `W_n` and greedy
     `T_n`, and all certified negative controls.
-/

namespace GlenH10

/-! ### Section 1: Exact Minimal Crucial Lengths (Corollary 9 & Remark 1) -/

/-- Corollary 9 (Section 2.2, p. 90): for every `n >= 5`, the minimal length of a crucial abelian
    cube-free word over `{1, ..., n}` is exactly `9 * n - 13`. -/
theorem corollary9_exact_cube_min_length {n : Nat} (hn : 5 <= n) :
    IsMinimalCrucialLen n 3 (9 * n - 13) :=
  And.intro (theorem2_cube_upper_bound (by omega)) (fun _ hc => theorem8_cube_lower_bound hn hc)

/-- Remark 1 exact (`n = 1`): the minimal length of a crucial abelian cube-free word over `{1}` is `2`. -/
theorem remark1_exact_n1 : IsMinimalCrucialLen 1 3 2 :=
  And.intro (Exists.intro optCube1 remark1_witnesses_crucial.1) (fun _ hc => remark1_lower_n1 hc)

/-- Remark 1 exact (`n = 2`): the minimal length of a crucial abelian cube-free word over `{1, 2}` is `5`. -/
theorem remark1_exact_n2 : IsMinimalCrucialLen 2 3 5 :=
  And.intro (Exists.intro optCube2 remark1_witnesses_crucial.2.1) (fun _ hc => remark1_lower_n2 hc)

/-- Remark 1 exact (`n = 3`): the minimal length of a crucial abelian cube-free word over `{1..3}` is `11`. -/
theorem remark1_exact_n3 : IsMinimalCrucialLen 3 3 11 :=
  And.intro (Exists.intro optCube3 remark1_witnesses_crucial.2.2.1) (fun _ hc => remark1_lower_n3 hc)

/-- Remark 1 exact (`n = 4`): the minimal length of a crucial abelian cube-free word over `{1..4}` is `20`. -/
theorem remark1_exact_n4 : IsMinimalCrucialLen 4 3 20 :=
  And.intro (Exists.intro optCube4 remark1_witnesses_crucial.2.2.2) (fun _ hc => remark1_lower_n4 hc)

/-- Combined Remark 1 exact values: `l_3(1) = 2`, `l_3(2) = 5`, `l_3(3) = 11`, `l_3(4) = 20`. -/
theorem remark1_exact_small_n :
    IsMinimalCrucialLen 1 3 2 /\
    IsMinimalCrucialLen 2 3 5 /\
    IsMinimalCrucialLen 3 3 11 /\
    IsMinimalCrucialLen 4 3 20 :=
  And.intro remark1_exact_n1 (And.intro remark1_exact_n2 (And.intro remark1_exact_n3 remark1_exact_n4))

/-- Complete abelian cube minimal-length classification across all `n >= 1` (`Corollary 9` + `Remark 1`). -/
theorem complete_cube_minimal_length_classification :
    IsMinimalCrucialLen 1 3 2 /\
    IsMinimalCrucialLen 2 3 5 /\
    IsMinimalCrucialLen 3 3 11 /\
    IsMinimalCrucialLen 4 3 20 /\
    (forall n, 5 <= n -> IsMinimalCrucialLen n 3 (9 * n - 13)) :=
  And.intro remark1_exact_n1
    (And.intro remark1_exact_n2
      (And.intro remark1_exact_n3
        (And.intro remark1_exact_n4 (fun _ hn => corollary9_exact_cube_min_length hn))))

/-- General `k`-power two-sided bounds summary (Theorems 11 and 12) for all `n >= 5` and `k >= 3`:
    `k * (3 * n - 4) - 1 <= l_k(n) <= k * k * (n - 1) - k - 1`. -/
theorem general_k_bounds_summary {n k : Nat} (hn : 5 <= n) (hk : 3 <= k) :
    (exists w, IsCrucial n k w /\ w.length = k * k * (n - 1) - k - 1) /\
    (forall w, IsCrucial n k w -> k * (3 * n - 4) - 1 <= w.length) :=
  And.intro (theorem11_general_upper_bound (by omega) (by omega))
    (fun _ hc => theorem12_general_lower_bound hn hk hc)

/-! ### Section 2: Unified Capstone Structure (`GlenH10Atlas`) and Master Theorem -/

/-- Master capstone structure bundling every theorem, lemma, remark, construction, repair, and
    negative control from Glen, Halldorsson, & Kitaev (DMTCS 2010). -/
structure GlenH10Atlas : Prop where
  zimin_crucial :
    forall n k, 1 <= n -> 2 <= k ->
      IsCrucial n k (ziminWord n k) /\ (ziminWord n k).length = k ^ n - 1
  theorem1_cube_exp :
    forall n, 1 <= n -> exists w, IsCrucial n 3 w /\ w.length = 3 * 2 ^ (n - 1) - 1
  theorem2_cube_linear :
    forall n, 4 <= n -> exists w, IsCrucial n 3 w /\ w.length = 9 * n - 13
  lemma3_rightCube :
    forall {n : Nat} {S : List Nat} {delta : Nat -> List Nat},
      RightCubeFamily n S delta ->
      forall {x y m : Nat}, 1 <= x -> x < y -> y < m -> m <= n ->
        count x (delta m) = 6 -> count y (delta m) = 6 ->
        Not (count x (delta x) = 5) /\ count x (delta x) = 2
  lemma4_rightCube :
    forall {n : Nat} {S : List Nat} {delta : Nat -> List Nat},
      RightCubeFamily n S delta ->
      forall {x y : Nat}, 1 <= x -> x < y -> y < n ->
        count x S = 3 -> count y S = 3 -> False
  lemma5_rightCube :
    forall {n : Nat} {S : List Nat} {delta : Nat -> List Nat},
      RightCubeFamily n S delta ->
      forall {x y z : Nat}, 1 <= x -> x < y -> y < z -> z < n ->
        count x S = 6 -> count y S = 6 -> count z S = 6 -> False
  lemma6_rightCube :
    forall {n : Nat} {S : List Nat} {delta : Nat -> List Nat},
      RightCubeFamily n S delta ->
      forall {x y z : Nat}, 1 <= x -> 1 <= y -> 1 <= z ->
        x < n -> y < n -> z < n ->
        Not (x = y) -> Not (x = z) -> Not (y = z) ->
        count x S = 3 -> count y S = 6 -> count z S = 6 -> False
  lemma7_rightCube :
    forall {n : Nat} {S : List Nat} {delta : Nat -> List Nat},
      RightCubeFamily n S delta ->
      forall {t x y z : Nat}, 1 <= t -> t < n ->
        1 <= x -> x < y -> y < z -> z < n ->
        count n S = 2 -> count t S = 3 ->
        ((count x S = 6 /\ count y S = 9 /\ count z S = 9) \/
         (count x S = 9 /\ count y S = 6 /\ count z S = 9) \/
         (count x S = 9 /\ count y S = 9 /\ count z S = 6)) -> False
  theorem8_cube_lb :
    forall n X, 5 <= n -> IsCrucial n 3 X -> 9 * n - 13 <= X.length
  corollary9_exact_cube :
    forall n, 5 <= n -> IsMinimalCrucialLen n 3 (9 * n - 13)
  remark1_exact :
    IsMinimalCrucialLen 1 3 2 /\
    IsMinimalCrucialLen 2 3 5 /\
    IsMinimalCrucialLen 3 3 11 /\
    IsMinimalCrucialLen 4 3 20
  remark2_squares :
    forall n, 4 <= n ->
      Dword n 2 = Dsquare n /\ IsCrucial n 2 (Dsquare n) /\ (Dsquare n).length = 4 * n - 7
  remark3_cubes :
    forall n, 4 <= n ->
      Dword n 3 = Ecube n /\ (Ecube n).length = 9 * n - 13
  theorem10_general_exp :
    forall n k, 1 <= n -> 3 <= k ->
      exists w, IsCrucial n k w /\ w.length = k * (k - 1) ^ (n - 1) - 1
  theorem11_general_poly :
    forall n k, 4 <= n -> 2 <= k ->
      IsCrucial n k (Dword n k) /\ (Dword n k).length = k * k * (n - 1) - k - 1
  theorem11_repaired_recursion :
    forall n k, 4 <= n -> 2 <= k ->
      DwordRecBlocks n k = DwordClosedBlocks n k /\ (DwordRecBlocks n k).flatten = Dword n k
  theorem12_general_lb :
    forall n k X, 5 <= n -> 3 <= k -> IsCrucial n k X -> k * (3 * n - 4) - 1 <= X.length
  theorem12_beats_companion :
    forall n, 5 <= n -> n <= 16 -> 16 * n - 85 < 4 * (3 * n - 4) - 1
  auxiliary_Wword :
    (forall n, 4 <= n -> (Wword n).length = 9 * n - 10) /\
    IsCrucial 4 3 (Wword 4)
  auxiliary_greedy :
    (forall n, 1 <= n ->
      greedyTotalLen n =
        sum0To ((n - 1) / 2) (fun j => 2 * 3 ^ j) + sum1To (n / 2) (fun j => 3 ^ j)) /\
    (greedyTotalLen 1 = 2 /\ greedyTotalLen 2 = 5 /\ greedyTotalLen 3 = 11 /\
     greedyTotalLen 4 = 20 /\ greedyTotalLen 5 = 38 /\ greedyTotalLen 6 = 65)
  negative_control_non_nested :
    let S : List Nat := [1, 1, 2, 2, 1, 2, 3, 3]
    WordOver 3 S /\ S.length = 8 /\ count 1 S = 3 /\ count 2 S = 3 /\ count 3 S = 2 /\
    (IsFactor [1, 1] S /\ IsAbelianKPower 3 ([1, 1] ++ [1])) /\
    (IsFactor [2, 2] S /\ IsAbelianKPower 3 ([2, 2] ++ [2])) /\
    (IsSuffix [3, 3] S /\ IsAbelianKPower 3 ([3, 3] ++ [3]))
  negative_control_literal_step2 :
    literalStep2D44.length = 44 /\
    (Dword 4 4).length = 43 /\
    count 4 (literalStep2D44 ++ [4]) = 13 /\
    Not (IsAbelianKPower 4 (literalStep2D44 ++ [4]))
  negative_control_Wword_omission :
    let b1 := downPairs 3 1 2
    let b2Omitted := [4] ++ downReps 3 2 2 ++ downPairs 4 2 0
    let b3 := downPairs 3 1 0 ++ upReps 2 3 2 ++ [4]
    let wOmitted := b1 ++ b2Omitted ++ b3
    wOmitted.length = 25 /\ count 1 b1 = 1 /\ count 1 b2Omitted = 0 /\
    Not (SameParikh b1 b2Omitted) /\ Not (IsAbelianKPower 3 (wOmitted ++ [4]))
  negative_control_greedy_typo :
    Not (3 ^ 0 = greedyBlockLen 2) /\ Not (2 * 3 ^ 0 + 3 ^ 0 = greedyTotalLen 2)

/-- Zero-assumption master theorem certifying all results of Glen, Halldorsson, & Kitaev (DMTCS 2010). -/
theorem glenh10_atlas : GlenH10Atlas where
  zimin_crucial := fun _ _ hn hk => And.intro (ziminWord_crucial hn hk) (ziminWord_length hn hk)
  theorem1_cube_exp := fun _ hn => theorem1_cube_exp_upper_bound hn
  theorem2_cube_linear := fun _ hn => theorem2_cube_upper_bound hn
  lemma3_rightCube := fun {_ _ _} hf {_ _ _} hx1 hxy hym hmn hcx hcy =>
    And.intro (lemma3_rightCubeFamily hf hx1 hxy hym hmn hcx hcy)
      (lemma3_count_self_eq_two hf hx1 hxy hym hmn hcx hcy)
  lemma4_rightCube := fun {_ _ _} hf {_ _} hx1 hxy hyn hcx hcy =>
    lemma4_rightCubeFamily hf hx1 hxy hyn hcx hcy
  lemma5_rightCube := fun {_ _ _} hf {_ _ _} hx1 hxy hyz hzn hcx hcy hcz =>
    lemma5_rightCubeFamily hf hx1 hxy hyz hzn hcx hcy hcz
  lemma6_rightCube := fun {_ _ _} hf {_ _ _} hx1 hy1 hz1 hxn hyn hzn hxy hxz hyz hcx hcy hcz =>
    lemma6_rightCubeFamily hf hx1 hy1 hz1 hxn hyn hzn hxy hxz hyz hcx hcy hcz
  lemma7_rightCube := fun {_ _ _} hf {_ _ _ _} ht1 htn hx1 hxy hyz hzn hcn hct hxyz =>
    lemma7_rightCubeFamily hf ht1 htn hx1 hxy hyz hzn hcn hct hxyz
  theorem8_cube_lb := fun _ _ hn hc => theorem8_cube_lower_bound hn hc
  corollary9_exact_cube := fun _ hn => corollary9_exact_cube_min_length hn
  remark1_exact := remark1_exact_small_n
  remark2_squares := fun _ hn =>
    And.intro (remark2_Dword_eq_Dsquare hn).1 (Dsquare_crucial hn)
  remark3_cubes := fun _ hn => remark3_Dword_eq_Ecube hn
  theorem10_general_exp := fun _ _ hn hk => theorem10_exp_upper_bound hn hk
  theorem11_general_poly := fun _ _ hn hk => And.intro (Dword_crucial hn hk) (Dword_length hn hk)
  theorem11_repaired_recursion := fun _ _ hn hk => DwordRecBlocks_eq_closedForm hn hk
  theorem12_general_lb := fun _ _ _ hn hk hc => theorem12_general_lower_bound hn hk hc
  theorem12_beats_companion := fun _ hn1 hn2 => theorem12_beats_companion_k4 hn1 hn2
  auxiliary_Wword := And.intro (fun _ hn => Wword_length hn) Wword_4_crucial.2
  auxiliary_greedy :=
    And.intro (fun _ hn => greedyTotalLen_eq_split_sum hn) greedy_lengths_and_typo_control.2.1
  negative_control_non_nested := non_nested_factors_break_lemma4
  negative_control_literal_step2 := literalStep2_D44_fails
  negative_control_Wword_omission := Wword4_printed_omission_fails
  negative_control_greedy_typo := greedy_lengths_and_typo_control.2.2

end GlenH10
