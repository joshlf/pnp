/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GlenH10AbelianPowerCore

/-!
# Glen, Halldorsson, & Kitaev (DMTCS 2010) Module 2: Lower Bounds (Lemmas 3-7, Theorems 8 & 12, Remark 1)

This module proves all lower bounds from Amy Glen, Bjarni V. Halldorsson, and Sergey Kitaev,
*"Crucial abelian k-power-free words"*, *Discrete Mathematics and Theoretical Computer Science
(DMTCS)*, Vol. 12:5, pp. 83-96 (2010), `doi:10.46298/dmtcs.513`, strictly in standalone `Init`
(zero-Mathlib, zero-black-box).

## Contents

1. **Right-Cube-Crucial Family Combinatorics (`RightCubeFamily`):**
   - Modular count congruences (`count_delta_self_mod`, `count_delta_other_mod`), block splitting
     (`cube_split_at`), and nested difference decompositions (`delta_split`, `delta_split2`).
   - Crucially, NONE of Lemmas 3-7 assumes abelian cube-freeness; they rely solely on
     `RightCubeCrucial`, certifying Theorem 12 via tail-3 extraction from `GlenH10AbelianPowerCore`.
2. **Forbidden Count Configurations (Lemmas 3-7, Section 2.2):**
   - `lemma3_rightCubeFamily` and `lemma3_count_self_eq_two`: for `x < y < m` with
     `count x (delta m) = count y (delta m) = 6`, `count x (delta x) = 2`.
   - `lemma4_at` and `lemma4_rightCubeCrucial`: no two letters `< m` both occur `3` times in `delta m`.
   - `lemma5_rightCubeCrucial`: no three letters `< n` occur `(6, 6, 6)` times (explicitly ruling out
     `|A_3|_x = 4` and avoiding the invalid Lemma 4 call on `Delta_y`).
   - `lemma6_rightCubeCrucial`: no three letters `< n` occur `(3, 6, 6)` times (repaired Case 3).
   - `lemma7_rightCubeCrucial`: forbids `count n S = 2` together with any four letters `< n` having
     counts `(3, 6, 9, 9)` for all `n >= 5` (applying Lemma 4 to `x` and `y` inside `Delta_z`).
3. **Bucket Accounting, Theorem 8, Remark 1 Lower Bounds, and Theorem 12:**
   - `theorem8_rightCubeCrucial` and `theorem8_cube_lower_bound`: `9 * n - 13 <= X.length` (`n >= 5`).
   - `remark1_lower_n1`, `remark1_lower_n2`, `remark1_lower_n3`, `remark1_lower_n4`: exact lower
     bounds `2, 5, 11, 20` for `n = 1, 2, 3, 4`.
   - `theorem12_general_lower_bound`: `k * (3 * n - 4) - 1 <= X.length` for all `n >= 5, k >= 3`
     (in particular `k >= 4`), plus `theorem12_beats_agh10_k4` comparing against the companion bound
     at `k = 4, 5 <= n <= 16`.
   - `non_nested_factors_break_lemma4`: explicit negative control showing suffix nesting is essential.
-/

namespace GlenH10

/-! ### Section 1: Right-Cube-Crucial Family Combinatorics -/

/-- Named predicate packaging the strictly nested suffix family `delta` witnessing `RightCubeCrucial n S`. -/
def RightCubeFamily (n : Nat) (S : List Nat) (delta : Nat -> List Nat) : Prop :=
  WordOver n S /\
  delta n = S /\
  (forall i, 1 <= i -> i <= n -> IsSuffix (delta i) S) /\
  (forall i j, 1 <= i -> i < j -> j <= n -> (delta i).length < (delta j).length) /\
  (forall i, 1 <= i -> i <= n -> IsAbelianKPower 3 (delta i ++ [i]))

/-- Unpack `RightCubeCrucial n S` into an explicit `RightCubeFamily`. -/
theorem rightCubeCrucial_iff_family (n : Nat) (S : List Nat) :
    RightCubeCrucial n S <-> exists delta, RightCubeFamily n S delta := by
  constructor
  . intro h
    cases h.2 with
    | intro delta hd =>
      exact Exists.intro delta (And.intro h.1 hd)
  . intro h
    cases h with
    | intro delta hd =>
      exact And.intro hd.1 (Exists.intro delta hd.2)

/-- Three-block decomposition of `delta m`: `u1 ++ u2 ++ u3' = delta m` with equal Parikh blocks
    `u1`, `u2`, and `u3' ++ [m]`. -/
theorem cube_split_at {n : Nat} {S : List Nat} {delta : Nat -> List Nat}
    (hf : RightCubeFamily n S delta) {m : Nat} (hm1 : 1 <= m) (hmn : m <= n) :
    exists u1 u2 u3' : List Nat,
      u1 ++ u2 ++ u3' = delta m /\
      IsPrefix u1 (delta m) /\
      IsPrefix (u1 ++ u2) (delta m) /\
      IsSuffix u3' (delta m) /\
      (forall x, Not (x = m) ->
        count x (delta m) = 3 * count x u1 /\
        count x u2 = count x u1 /\
        count x u3' = count x u1) /\
      (count m (delta m) + 1 = 3 * count m u1 /\
       count m u2 = count m u1 /\
       count m u3' + 1 = count m u1) := by
  have hcube := (isAbelianCube_iff (delta m ++ [m])).mp (hf.2.2.2.2 m hm1 hmn)
  cases hcube with
  | intro u1 h1 =>
    cases h1 with
    | intro u2 h2 =>
      cases h2 with
      | intro u3 h3 =>
        let .intro hu1_pos (.intro hsp2 (.intro hsp3 hflat)) := h3
        have hu3_pos : 0 < u3.length := by rw [hsp3.length_eq]; exact hu1_pos
        have hsuf3 : IsSuffix u3 (delta m ++ [m]) :=
          Exists.intro (u1 ++ u2) (by simpa [List.append_assoc] using hflat)
        cases suffix_append_singleton_of_pos hsuf3 hu3_pos with
        | intro u3' hu3' =>
          have hdm : u1 ++ u2 ++ u3' = delta m := by
            have h1 : (u1 ++ u2 ++ u3') ++ [m] = delta m ++ [m] := by
              rw [List.append_assoc, <- hu3'.2]; exact hflat
            have hr : ((u1 ++ u2 ++ u3') ++ [m]).reverse = (delta m ++ [m]).reverse :=
              congrArg List.reverse h1
            simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.singleton_append, List.cons.injEq] at hr
            have := congrArg List.reverse hr.2
            simpa using this
          refine Exists.intro u1 (Exists.intro u2 (Exists.intro u3'
            (And.intro hdm (And.intro (Exists.intro (u2 ++ u3') (by simpa [List.append_assoc] using hdm))
              (And.intro (Exists.intro u3' hdm)
                (And.intro (Exists.intro (u1 ++ u2) hdm) (And.intro ?_ ?_)))))))
          . intro x hxm
            have h3x : count x u3' = count x u1 := by
              have := hsp3 x
              rw [hu3'.2, count_append, count_singleton] at this
              have hmx : Not (m = x) := fun h => hxm h.symm
              simp only [hmx, ite_false, Nat.add_zero] at this
              exact this
            have h2x : count x u2 = count x u1 := hsp2 x
            have htot : count x (delta m) = 3 * count x u1 := by
              rw [<- hdm, count_append, count_append, h2x, h3x]; omega
            exact And.intro htot (And.intro h2x h3x)
          . have h3m : count m u3' + 1 = count m u1 := by
              have := hsp3 m
              rw [hu3'.2, count_append, count_singleton] at this
              simp only [ite_true] at this
              exact this
            have h2m : count m u2 = count m u1 := hsp2 m
            have htot : count m (delta m) + 1 = 3 * count m u1 := by
              rw [<- hdm, count_append, count_append, h2m]; omega
            exact And.intro htot (And.intro h2m h3m)

/-- For `1 <= m <= n`, `count m (delta m) % 3 = 2` and `2 <= count m (delta m)`. -/
theorem count_delta_self {n : Nat} {S : List Nat} {delta : Nat -> List Nat}
    (hf : RightCubeFamily n S delta) {m : Nat} (hm1 : 1 <= m) (hmn : m <= n) :
    count m (delta m) % 3 = 2 /\ 2 <= count m (delta m) := by
  cases cube_split_at hf hm1 hmn with
  | intro u1 h1 =>
    cases h1 with
    | intro u2 h2 =>
      cases h2 with
      | intro u3' h3 =>
        have hm := h3.2.2.2.2.2
        omega

/-- For `1 <= m <= n` and `x != m`, `count x (delta m) % 3 = 0`. -/
theorem count_delta_other {n : Nat} {S : List Nat} {delta : Nat -> List Nat}
    (hf : RightCubeFamily n S delta) {m x : Nat} (hm1 : 1 <= m) (hmn : m <= n) (hxm : Not (x = m)) :
    count x (delta m) % 3 = 0 := by
  cases cube_split_at hf hm1 hmn with
  | intro u1 h1 =>
    cases h1 with
    | intro u2 h2 =>
      cases h2 with
      | intro u3' h3 =>
        have hx := (h3.2.2.2.2.1 x hxm).1
        omega

/-- Nested suffix split: for `1 <= i < j <= n`, `delta j = A ++ delta i` with
    `count j A % 3 = 2` (`>= 2`), `count i A % 3 = 1` (`>= 1`), and `3 <= count i (delta j)`. -/
theorem delta_split {n : Nat} {S : List Nat} {delta : Nat -> List Nat}
    (hf : RightCubeFamily n S delta) {i j : Nat} (hi1 : 1 <= i) (hij : i < j) (hjn : j <= n) :
    exists A : List Nat,
      A ++ delta i = delta j /\
      IsPrefix A (delta j) /\
      IsSuffix (delta i) (delta j) /\
      (count j A % 3 = 2 /\ 2 <= count j A) /\
      (count i A % 3 = 1 /\ 1 <= count i A) /\
      3 <= count i (delta j) /\
      (forall z, Not (z = i) -> Not (z = j) -> count z A % 3 = 0) := by
  have hsi := hf.2.2.1 i hi1 (by omega)
  have hsj := hf.2.2.1 j (by omega) hjn
  have hlt := hf.2.2.2.1 i j hi1 hij hjn
  have hsuf : IsSuffix (delta i) (delta j) := isSuffix_of_length_le hsi hsj (Nat.le_of_lt hlt)
  cases hsuf with
  | intro A hA =>
    have hself_i := count_delta_self hf hi1 (by omega)
    have hself_j := count_delta_self hf (by omega) hjn
    have hji : Not (j = i) := by omega
    have hij_ne : Not (i = j) := by omega
    have hoth_ji := count_delta_other hf hi1 (by omega) hji
    have hoth_ij := count_delta_other hf (by omega) hjn hij_ne
    have hcnt_j : count j A + count j (delta i) = count j (delta j) := by
      rw [<- count_append, hA]
    have hcnt_i : count i A + count i (delta i) = count i (delta j) := by
      rw [<- count_append, hA]
    refine Exists.intro A (And.intro hA (And.intro (Exists.intro (delta i) hA)
      (And.intro (Exists.intro A hA) (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))
    . omega
    . omega
    . omega
    . intro z hzi hzj
      have ho1 := count_delta_other hf hi1 (by omega) hzi
      have ho2 := count_delta_other hf (by omega) hjn hzj
      have hcz : count z A + count z (delta i) = count z (delta j) := by
        rw [<- count_append, hA]
      omega

/-- Two-step nested split for `1 <= i < j < m <= n`: `delta m = (A1 ++ A2) ++ delta i`
    with `A1 ++ delta j = delta m` and `A2 ++ delta i = delta j`. -/
theorem delta_split2 {n : Nat} {S : List Nat} {delta : Nat -> List Nat}
    (hf : RightCubeFamily n S delta) {i j m : Nat}
    (hi1 : 1 <= i) (hij : i < j) (hjm : j < m) (hmn : m <= n) :
    exists A1 A2 : List Nat,
      A1 ++ delta j = delta m /\
      A2 ++ delta i = delta j /\
      (A1 ++ A2) ++ delta i = delta m /\
      IsPrefix (A1 ++ A2) (delta m) /\
      IsSuffix (delta i) (delta m) /\
      1 <= count j A1 /\
      2 <= count j A2 /\
      3 <= count j (A1 ++ A2) /\
      1 <= count i A2 /\
      2 <= count i (delta i) := by
  cases delta_split hf (by omega : 1 <= j) hjm hmn with
  | intro A1 hA1 =>
    cases delta_split hf hi1 hij (by omega) with
    | intro A2 hA2 =>
      have htot : (A1 ++ A2) ++ delta i = delta m := by
        rw [List.append_assoc, hA2.1, hA1.1]
      have hself_i := count_delta_self hf hi1 (by omega)
      have hj12 : 3 <= count j (A1 ++ A2) := by
        rw [count_append]
        have := hA1.2.2.2.2.1.2
        have := hA2.2.2.2.1.2
        omega
      exact Exists.intro A1 (Exists.intro A2
        (And.intro hA1.1 (And.intro hA2.1 (And.intro htot
          (And.intro (Exists.intro (delta i) htot)
            (And.intro (Exists.intro (A1 ++ A2) htot)
              (And.intro hA1.2.2.2.2.1.2
                (And.intro hA2.2.2.2.1.2
                  (And.intro hj12 (And.intro hA2.2.2.2.2.1.2 hself_i.2))))))))))

/-- Every letter `i` with `1 <= i < n` occurs at least `3` times in `S` and `count i S % 3 = 0`. -/
theorem count_lt_n_ge_three {n : Nat} {S : List Nat} {delta : Nat -> List Nat}
    (hf : RightCubeFamily n S delta) {i : Nat} (hi1 : 1 <= i) (hin : i < n) :
    3 <= count i S /\ count i S % 3 = 0 := by
  cases delta_split hf hi1 hin (Nat.le_refl n) with
  | intro A hA =>
    have hge := hA.2.2.2.2.2.1
    rw [hf.2.1] at hge
    have hmod := count_delta_other hf (by omega) (Nat.le_refl n) (by omega : Not (i = n))
    rw [hf.2.1] at hmod
    exact And.intro hge hmod

/-! ### Section 2: Forbidden Count Configurations (Lemmas 3-7) -/

/-- Lemma 3 (Section 2.2, p. 88): for `1 <= x < y < m <= n` with
    `count x (delta m) = 6` and `count y (delta m) = 6`, `count x (delta x)` cannot be `5`. -/
theorem lemma3_rightCubeFamily {n : Nat} {S : List Nat} {delta : Nat -> List Nat}
    (hf : RightCubeFamily n S delta) {x y m : Nat}
    (hx1 : 1 <= x) (hxy : x < y) (hym : y < m) (hmn : m <= n)
    (hcx : count x (delta m) = 6) (hcy : count y (delta m) = 6) :
    Not (count x (delta x) = 5) := by
  intro h5
  cases delta_split2 hf hx1 hxy hym hmn with
  | intro A1 h1 =>
    cases h1 with
    | intro A2 h2 =>
      let .intro _ (.intro _ (.intro htot (.intro hpre (.intro _ (.intro _ (.intro _ (.intro hy12 _))))))) := h2
      have hx12 : count x (A1 ++ A2) = 1 := by
        have := congrArg (count x) htot
        rw [count_append] at this
        omega
      cases cube_split_at hf (by omega : 1 <= m) hmn with
      | intro u1 hu1 =>
        cases hu1 with
        | intro u2 hu2 =>
          cases hu2 with
          | intro u3' hu3' =>
            have hu1_x : count x u1 = 2 := by
              have := (hu3'.2.2.2.2.1 x (by omega)).1; omega
            have hu1_y : count y u1 = 2 := by
              have := (hu3'.2.2.2.2.1 y (by omega)).1; omega
            exact no_prefix_crossing (x := x) (y := y) hpre hu3'.2.1 (by omega) (by omega)

/-- Corollary of Lemma 3: under the hypotheses of Lemma 3, `count x (delta x) = 2`. -/
theorem lemma3_count_self_eq_two {n : Nat} {S : List Nat} {delta : Nat -> List Nat}
    (hf : RightCubeFamily n S delta) {x y m : Nat}
    (hx1 : 1 <= x) (hxy : x < y) (hym : y < m) (hmn : m <= n)
    (hcx : count x (delta m) = 6) (hcy : count y (delta m) = 6) :
    count x (delta x) = 2 := by
  have hno5 := lemma3_rightCubeFamily hf hx1 hxy hym hmn hcx hcy
  have hself := count_delta_self hf hx1 (by omega)
  cases delta_split hf hx1 (by omega : x < m) hmn with
  | intro A hA =>
    have hle := count_le_of_isSuffix hA.2.2.1 x
    omega

/-- Generalized Lemma 4 (Section 2.2, p. 88): for any `1 <= x < y < m <= n`,
    `delta m` cannot have `count x (delta m) = 3` and `count y (delta m) = 3`. -/
theorem lemma4_at {n : Nat} {S : List Nat} {delta : Nat -> List Nat}
    (hf : RightCubeFamily n S delta) {x y m : Nat}
    (hx1 : 1 <= x) (hxy : x < y) (hym : y < m) (hmn : m <= n)
    (hcx : count x (delta m) = 3) (hcy : count y (delta m) = 3) : False := by
  cases delta_split2 hf hx1 hxy hym hmn with
  | intro A1 h1 =>
    cases h1 with
    | intro A2 h2 =>
      let .intro _ (.intro hA2 (.intro htot (.intro _ (.intro hsuf_x
        (.intro _ (.intro _ (.intro hy12 (.intro hxA2 hxself)))))))) := h2
      have hy_dx : count y (delta x) = 0 := by
        have := congrArg (count y) htot
        rw [count_append] at this
        omega
      have hx_dx : count x (delta x) = 2 := by
        have hle := congrArg (count x) htot
        simp only [count_append] at hle
        omega
      cases cube_split_at hf (by omega : 1 <= m) hmn with
      | intro u1 hu1 =>
        cases hu1 with
        | intro u2 hu2 =>
          cases hu2 with
          | intro u3' hu3' =>
            have hx_u3 : count x u3' = 1 := by
              have h := hu3'.2.2.2.2.1 x (by omega); omega
            have hy_u3 : count y u3' = 1 := by
              have h := hu3'.2.2.2.2.1 y (by omega); omega
            exact no_suffix_crossing (x := x) (y := y) hu3'.2.2.2.1 hsuf_x (by omega) (by omega)

/-- Lemma 4 (Section 2.2, p. 88): no two distinct letters `< n` both occur `3` times in `S`. -/
theorem lemma4_rightCubeFamily {n : Nat} {S : List Nat} {delta : Nat -> List Nat}
    (hf : RightCubeFamily n S delta) {x y : Nat}
    (hx1 : 1 <= x) (hxy : x < y) (hyn : y < n)
    (hcx : count x S = 3) (hcy : count y S = 3) : False := by
  rw [<- hf.2.1] at hcx hcy
  exact lemma4_at hf hx1 hxy hyn (Nat.le_refl n) hcx hcy

/-- Lemma 5 (Section 2.2, p. 88-89): no three letters `x < y < z < n` all occur `6` times in `S`.
    Explicitly rules out `|A_3|_x = 4` (`count x (delta y) = 6`) and closes the `delta y`
    contradiction directly via suffix crossing without misapplying Lemma 4 to `delta y`. -/
theorem lemma5_rightCubeFamily {n : Nat} {S : List Nat} {delta : Nat -> List Nat}
    (hf : RightCubeFamily n S delta) {x y z : Nat}
    (hx1 : 1 <= x) (hxy : x < y) (hyz : y < z) (hzn : z < n)
    (hcx : count x S = 6) (hcy : count y S = 6) (hcz : count z S = 6) : False := by
  have hcxn : count x (delta n) = 6 := by rw [hf.2.1]; exact hcx
  have hcyn : count y (delta n) = 6 := by rw [hf.2.1]; exact hcy
  have hczn : count z (delta n) = 6 := by rw [hf.2.1]; exact hcz
  have hdx_x : count x (delta x) = 2 :=
    lemma3_count_self_eq_two hf hx1 hxy (by omega) (Nat.le_refl n) hcxn hcyn
  have hdy_y : count y (delta y) = 2 :=
    lemma3_count_self_eq_two hf (by omega) hyz hzn (Nat.le_refl n) hcyn hczn
  cases delta_split2 hf (by omega : 1 <= y) hyz hzn (Nat.le_refl n) with
  | intro A1 h1 =>
    cases h1 with
    | intro A2 h2 =>
      let .intro _ (.intro _ (.intro htot_y (.intro hpre_y (.intro hsuf_y
        (.intro _ (.intro _ (.intro hz12 _))))))) := h2
      cases delta_split hf hx1 hxy (by omega) with
      | intro A3 hA3 =>
        have hy_dx : count y (delta x) = 0 := by
          have hmod := count_delta_other hf hx1 (by omega) (by omega : Not (y = x))
          have hle := count_le_of_isSuffix hA3.2.2.1 y
          omega
        have hy_py : count y (A1 ++ A2) = 4 := by
          have := congrArg (count y) htot_y
          rw [count_append] at this
          omega
        have hx_dy_mod := count_delta_other hf (by omega : 1 <= y) (by omega) (by omega : Not (x = y))
        have hx_dy_ge : 3 <= count x (delta y) := hA3.2.2.2.2.2.1
        have hx_dy_le : count x (delta y) <= 6 := by
          have := count_le_of_isSuffix hsuf_y x; omega
        cases cube_split_at hf (by omega : 1 <= n) (Nat.le_refl n) with
        | intro u1 hu1 =>
          cases hu1 with
          | intro u2 hu2 =>
            cases hu2 with
            | intro u3' hu3' =>
              have hu1_x : count x u1 = 2 := by have := (hu3'.2.2.2.2.1 x (by omega)).1; omega
              have hu1_y : count y u1 = 2 := by have := (hu3'.2.2.2.2.1 y (by omega)).1; omega
              have hu3_x : count x u3' = 2 := by have := hu3'.2.2.2.2.1 x (by omega); omega
              have hu3_y : count y u3' = 2 := by have := hu3'.2.2.2.2.1 y (by omega); omega
              have hu3_z : count z u3' = 2 := by have := hu3'.2.2.2.2.1 z (by omega); omega
              by_cases hx_dy6 : count x (delta y) = 6
              . have hx_py : count x (A1 ++ A2) = 0 := by
                  have := congrArg (count x) htot_y
                  rw [count_append] at this
                  omega
                exact no_prefix_crossing (x := x) (y := y) hpre_y hu3'.2.1 (by omega) (by omega)
              . have hx_dy3 : count x (delta y) = 3 := by omega
                have hsuf_x_n : IsSuffix (delta x) (delta n) := isSuffix_trans hA3.2.2.1 hsuf_y
                have hdx_le_u3 : IsSuffix (delta x) u3' :=
                  suffix_le_of_count_lt hsuf_x_n hu3'.2.2.2.1 (by omega : count y (delta x) < count y u3')
                have hz_dx_le : count z (delta x) <= 2 := by
                  have := count_le_of_isSuffix hdx_le_u3 z; omega
                have hz_dx_mod := count_delta_other hf hx1 (by omega) (by omega : Not (z = x))
                have hz_dx0 : count z (delta x) = 0 := by omega
                have hu3_le_dy : IsSuffix u3' (delta y) :=
                  suffix_le_of_count_lt hu3'.2.2.2.1 hsuf_y (by omega : count x u3' < count x (delta y))
                have hz_dy_ge : 2 <= count z (delta y) := by
                  have := count_le_of_isSuffix hu3_le_dy z; omega
                have hz_dy_mod := count_delta_other hf (by omega : 1 <= y) (by omega) (by omega : Not (z = y))
                have hz_dy_le : count z (delta y) <= 3 := by
                  have := congrArg (count z) htot_y
                  rw [count_append] at this
                  omega
                have hz_dy3 : count z (delta y) = 3 := by omega
                cases cube_split_at hf (by omega : 1 <= y) (by omega) with
                | intro v1 hv1 =>
                  cases hv1 with
                  | intro v2 hv2 =>
                    cases hv2 with
                    | intro v3' hv3' =>
                      have hv3_x : count x v3' = 1 := by have := hv3'.2.2.2.2.1 x (by omega); omega
                      have hv3_z : count z v3' = 1 := by have := hv3'.2.2.2.2.1 z (by omega); omega
                      exact no_suffix_crossing (x := x) (y := z) hv3'.2.2.2.1 hA3.2.2.1 (by omega) (by omega)

/-- Ordered Lemma 6 (Section 2.2, p. 89): for `x, y, z < n` with `z < y` and `x` distinct from `y, z`,
    we cannot have `count x S = 3` and `count y S = count z S = 6`. -/
theorem lemma6_ordered {n : Nat} {S : List Nat} {delta : Nat -> List Nat}
    (hf : RightCubeFamily n S delta) {x y z : Nat}
    (hx1 : 1 <= x) (hz1 : 1 <= z) (hzy : z < y) (hyn : y < n) (hxn : x < n)
    (hxy_ne : Not (x = y)) (hxz_ne : Not (x = z))
    (hcx : count x S = 3) (hcy : count y S = 6) (hcz : count z S = 6) : False := by
  have hcxn : count x (delta n) = 3 := by rw [hf.2.1]; exact hcx
  have hcyn : count y (delta n) = 6 := by rw [hf.2.1]; exact hcy
  have hczn : count z (delta n) = 6 := by rw [hf.2.1]; exact hcz
  cases cube_split_at hf (by omega : 1 <= n) (Nat.le_refl n) with
  | intro u1 hu1 =>
    cases hu1 with
    | intro u2 hu2 =>
      cases hu2 with
      | intro u3' hu3' =>
        have hu1_x : count x u1 = 1 := by have := (hu3'.2.2.2.2.1 x (by omega)).1; omega
        have hu1_y : count y u1 = 2 := by have := (hu3'.2.2.2.2.1 y (by omega)).1; omega
        have hu1_z : count z u1 = 2 := by have := (hu3'.2.2.2.2.1 z (by omega)).1; omega
        have hu3_x : count x u3' = 1 := by have := hu3'.2.2.2.2.1 x (by omega); omega
        have hu3_y : count y u3' = 2 := by have := hu3'.2.2.2.2.1 y (by omega); omega
        have hu3_z : count z u3' = 2 := by have := hu3'.2.2.2.2.1 z (by omega); omega
        by_cases hcase1 : y < x
        . -- Case 1: z < y < x < n
          cases delta_split2 hf (by omega : 1 <= y) hcase1 hxn (Nat.le_refl n) with
          | intro B1 h1 =>
            cases h1 with
            | intro B2 h2 =>
              let .intro _ (.intro _ (.intro htot (.intro _ (.intro hsuf_y
                (.intro _ (.intro _ (.intro hx12 _))))))) := h2
              have hx_dy : count x (delta y) = 0 := by
                have := congrArg (count x) htot; rw [count_append] at this; omega
              cases delta_split hf hz1 hzy (by omega) with
              | intro B3 hB3 =>
                have hz_dy : 3 <= count z (delta y) := hB3.2.2.2.2.2.1
                exact no_suffix_crossing (x := x) (y := z) hsuf_y hu3'.2.2.2.1 (by omega) (by omega)
        . by_cases hcase2 : x < z
          . -- Case 2: x < z < y < n
            cases delta_split2 hf hz1 hzy hyn (Nat.le_refl n) with
            | intro A1 h1 =>
              cases h1 with
              | intro A2 h2 =>
                let .intro _ (.intro _ (.intro htot (.intro hpre (.intro _
                  (.intro _ (.intro _ (.intro hy12 _))))))) := h2
                cases delta_split hf hx1 hcase2 (by omega) with
                | intro B hB =>
                  have hx_dz : 3 <= count x (delta z) := hB.2.2.2.2.2.1
                  have hx_A : count x (A1 ++ A2) = 0 := by
                    have := congrArg (count x) htot; rw [count_append] at this; omega
                  exact no_prefix_crossing (x := x) (y := y) hpre hu3'.2.1 (by omega) (by omega)
          . -- Case 3: z < x < y < n (repaired contradictions)
            have hzx : z < x := by omega
            have hxy : x < y := by omega
            cases delta_split2 hf hx1 hxy hyn (Nat.le_refl n) with
            | intro A1 h1 =>
              cases h1 with
              | intro A2 h2 =>
                let .intro _ (.intro _ (.intro htot_x (.intro hpre_x (.intro hsuf_x
                  (.intro _ (.intro _ (.intro hy12 (.intro hxA2 hxself)))))))) := h2
                cases delta_split hf hz1 hzx (by omega) with
                | intro A3 hA3 =>
                  have hx_dx : count x (delta x) = 2 := by
                    have := congrArg (count x) htot_x; simp only [count_append] at this; omega
                  have hy_dx_mod := count_delta_other hf hx1 (by omega) (by omega : Not (y = x))
                  have hy_dx_le : count y (delta x) <= 3 := by
                    have := congrArg (count y) htot_x; rw [count_append] at this; omega
                  by_cases hy_dx0 : count y (delta x) = 0
                  . exact no_suffix_crossing (x := x) (y := y) hu3'.2.2.2.1 hsuf_x (by omega) (by omega)
                  . have hy_dx3 : count y (delta x) = 3 := by omega
                    have hy_12 : count y (A1 ++ A2) = 3 := by
                      have := congrArg (count y) htot_x; rw [count_append] at this; omega
                    have hy_dz_mod := count_delta_other hf hz1 (by omega) (by omega : Not (y = z))
                    have hy_dz_le : count y (delta z) <= 3 := by
                      have := count_le_of_isSuffix hA3.2.2.1 y; omega
                    cases cube_split_at hf hx1 (by omega) with
                    | intro v1 hv1 =>
                      cases hv1 with
                      | intro v2 hv2 =>
                        cases hv2 with
                        | intro v3' hv3' =>
                          have hv1_x : count x v1 = 1 := by have := hv3'.2.2.2.2.2.1; omega
                          have hv1_y : count y v1 = 1 := by have := (hv3'.2.2.2.2.1 y (by omega)).1; omega
                          have hv3_y : count y v3' = 1 := by have := hv3'.2.2.2.2.1 y (by omega); omega
                          by_cases hy_dz3 : count y (delta z) = 3
                          . have hy_A3 : count y A3 = 0 := by
                              have := congrArg (count y) hA3.1; rw [count_append] at this; omega
                            have hx_dz : count x (delta z) = 0 := by
                              have hm := count_delta_other hf hz1 (by omega) (by omega : Not (x = z))
                              have hl := count_le_of_isSuffix hA3.2.2.1 x; omega
                            have hx_A3 : count x A3 = 2 := by
                              have := congrArg (count x) hA3.1; rw [count_append] at this; omega
                            exact no_prefix_crossing (x := x) (y := y) hv3'.2.1 hA3.2.1 (by omega) (by omega)
                          . have hy_dz0 : count y (delta z) = 0 := by omega
                            have hz_dx_mod := count_delta_other hf hx1 (by omega) (by omega : Not (z = x))
                            have hz_dx_ge : 3 <= count z (delta x) := hA3.2.2.2.2.2.1
                            have hz_dx_le : count z (delta x) <= 6 := by
                              have := count_le_of_isSuffix hsuf_x z; omega
                            by_cases hz_dx3 : count z (delta x) = 3
                            . have hz_dz : count z (delta z) = 2 := by
                                have h1 := count_delta_self hf hz1 (by omega)
                                have h2 := congrArg (count z) hA3.1
                                rw [count_append] at h2
                                have h3 := hA3.2.2.2.2.1.2
                                omega
                              have hv3_z : count z v3' = 1 := by have := hv3'.2.2.2.2.1 z (by omega); omega
                              exact no_suffix_crossing (x := z) (y := y) hv3'.2.2.2.1 hA3.2.2.1 (by omega) (by omega)
                            . have hz_dx6 : count z (delta x) = 6 := by omega
                              have hz_12 : count z (A1 ++ A2) = 0 := by
                                have := congrArg (count z) htot_x; rw [count_append] at this; omega
                              exact no_prefix_crossing (x := z) (y := y) hpre_x hu3'.2.1 (by omega) (by omega)

/-- Lemma 6 (Section 2.2, p. 89): for any three pairwise distinct letters `x, y, z < n`,
    we cannot have `count x S = 3` and `count y S = count z S = 6`. -/
theorem lemma6_rightCubeFamily {n : Nat} {S : List Nat} {delta : Nat -> List Nat}
    (hf : RightCubeFamily n S delta) {x y z : Nat}
    (hx1 : 1 <= x) (hy1 : 1 <= y) (hz1 : 1 <= z)
    (hxn : x < n) (hyn : y < n) (hzn : z < n)
    (hxy : Not (x = y)) (hxz : Not (x = z)) (hyz : Not (y = z))
    (hcx : count x S = 3) (hcy : count y S = 6) (hcz : count z S = 6) : False := by
  by_cases hzy : z < y
  . exact lemma6_ordered hf hx1 hz1 hzy hyn hxn hxy hxz hcx hcy hcz
  . exact lemma6_ordered hf hx1 hy1 (by omega) hzn hxn hxz hxy hcx hcz hcy

/-- Lemma 7 (Section 2.2, p. 89-90): for any `n >= 5`, `S` cannot satisfy `count n S = 2` together
    with four distinct letters `t, x, y, z < n` (`x < y < z`) where `count t S = 3` and the counts
    of `x, y, z` in `S` are a permutation of `(6, 9, 9)`. -/
theorem lemma7_rightCubeFamily {n : Nat} {S : List Nat} {delta : Nat -> List Nat}
    (hf : RightCubeFamily n S delta) {t x y z : Nat}
    (ht1 : 1 <= t) (htn : t < n)
    (hx1 : 1 <= x) (hxy : x < y) (hyz : y < z) (hzn : z < n)
    (hcn : count n S = 2) (hct : count t S = 3)
    (hxyz : (count x S = 6 /\ count y S = 9 /\ count z S = 9) \/
            (count x S = 9 /\ count y S = 6 /\ count z S = 9) \/
            (count x S = 9 /\ count y S = 9 /\ count z S = 6)) : False := by
  have hcn_dn : count n (delta n) = 2 := by rw [hf.2.1]; exact hcn
  have hct_dn : count t (delta n) = 3 := by rw [hf.2.1]; exact hct
  cases cube_split_at hf (by omega : 1 <= n) (Nat.le_refl n) with
  | intro u1 hu1 =>
    cases hu1 with
    | intro u2 hu2 =>
      cases hu2 with
      | intro u3' hu3' =>
        have hu1_n : count n u1 = 1 := by have := hu3'.2.2.2.2.2.1; omega
        have hu1_t : count t u1 = 1 := by have := (hu3'.2.2.2.2.1 t (by omega)).1; omega
        have hu3_t : count t u3' = 1 := by have := hu3'.2.2.2.2.1 t (by omega); omega
        have ht_top : t = n - 1 := by
          by_cases hteq : t = n - 1
          . exact hteq
          . exfalso
            have htlt : t < n - 1 := by omega
            cases delta_split hf (by omega : 1 <= n - 1) (by omega : n - 1 < n) (Nat.le_refl n) with
            | intro Yn hYn =>
              have hn_dn1 : count n (delta (n - 1)) = 0 := by
                have hm := count_delta_other hf (by omega) (by omega) (by omega : Not (n = n - 1))
                have hl := count_le_of_isSuffix hYn.2.2.1 n
                omega
              have hn_Yn : count n Yn = 2 := by
                have := congrArg (count n) hYn.1; rw [count_append] at this; omega
              cases delta_split hf ht1 htlt (by omega) with
              | intro B hB =>
                have ht_dn1 : 3 <= count t (delta (n - 1)) := hB.2.2.2.2.2.1
                have ht_Yn : count t Yn = 0 := by
                  have := congrArg (count t) hYn.1; rw [count_append] at this; omega
                exact no_prefix_crossing (x := t) (y := n) hYn.2.1 hu3'.2.1 (by omega) (by omega)
        have htz : Not (t = z) := fun heq => by
          subst heq
          cases hxyz with
          | inl h => omega
          | inr h => cases h with | inl h => omega | inr h => omega
        have hzt : z < t := by omega
        cases delta_split2 hf (by omega : 1 <= z) hzt htn (Nat.le_refl n) with
        | intro A1 h1 =>
          cases h1 with
          | intro A2 h2 =>
            let .intro _ (.intro _ (.intro htot_z (.intro _ (.intro hsuf_z
              (.intro _ (.intro _ (.intro ht12 _))))))) := h2
            have ht_dz : count t (delta z) = 0 := by
              have := congrArg (count t) htot_z; rw [count_append] at this; omega
            have hdz_le_u3 : IsSuffix (delta z) u3' :=
              suffix_le_of_count_lt hsuf_z hu3'.2.2.2.1 (by omega : count t (delta z) < count t u3')
            have hx_dz_ge : 3 <= count x (delta z) := by
              cases delta_split hf hx1 (by omega : x < z) (by omega) with
              | intro Bx hBx => exact hBx.2.2.2.2.2.1
            have hy_dz_ge : 3 <= count y (delta z) := by
              cases delta_split hf (by omega : 1 <= y) hyz (by omega) with
              | intro By hBy => exact hBy.2.2.2.2.2.1
            have hx_dz_le : count x (delta z) <= count x u3' := count_le_of_isSuffix hdz_le_u3 x
            have hy_dz_le : count y (delta z) <= count y u3' := count_le_of_isSuffix hdz_le_u3 y
            have hx_u3 : count x S = 3 * count x u3' := by
              have h := hu3'.2.2.2.2.1 x (by omega); rw [hf.2.1] at h; omega
            have hy_u3 : count y S = 3 * count y u3' := by
              have h := hu3'.2.2.2.2.1 y (by omega); rw [hf.2.1] at h; omega
            have hcx_dz3 : count x (delta z) = 3 := by
              cases hxyz with
              | inl h => omega
              | inr h => cases h with | inl h => omega | inr h => omega
            have hcy_dz3 : count y (delta z) = 3 := by
              cases hxyz with
              | inl h => omega
              | inr h => cases h with | inl h => omega | inr h => omega
            exact lemma4_at hf hx1 hxy hyz (by omega) hcx_dz3 hcy_dz3

/-! ### Section 3: Bucket Accounting, Theorem 8, Remark 1 Lower Bounds, & Theorem 12 -/

/-- Count how many `i` in `{1, ..., m}` satisfy boolean predicate `p`. -/
def countPred (m : Nat) (p : Nat -> Bool) : Nat :=
  sum1To m (fun i => if p i then 1 else 0)

/-- If `countPred m p >= 1`, there exists `x` in `[1, m]` with `p x = true`. -/
theorem exists1_of_countPred {m : Nat} {p : Nat -> Bool} (h : 1 <= countPred m p) :
    exists x, 1 <= x /\ x <= m /\ p x = true := by
  induction m with
  | zero => simp [countPred, sum1To] at h
  | succ r ih =>
    simp only [countPred, sum1To] at h
    by_cases hr : p (r + 1) = true
    . exact Exists.intro (r + 1) (And.intro (by omega) (And.intro (Nat.le_refl _) hr))
    . have hpf : p (r + 1) = false := by
        cases hp : p (r + 1) with | false => rfl | true => exact absurd hp hr
      simp only [hpf, Bool.false_eq_true, ite_false, Nat.add_zero] at h
      cases ih h with
      | intro x hx => exact Exists.intro x (And.intro hx.1 (And.intro (by omega) hx.2.2))

/-- If `countPred m p >= 2`, there exist `1 <= x < y <= m` with `p x = p y = true`. -/
theorem exists2_of_countPred {m : Nat} {p : Nat -> Bool} (h : 2 <= countPred m p) :
    exists x y, 1 <= x /\ x < y /\ y <= m /\ p x = true /\ p y = true := by
  induction m with
  | zero => simp [countPred, sum1To] at h
  | succ r ih =>
    simp only [countPred, sum1To] at h
    cases hp : p (r + 1) with
    | true =>
      simp only [hp, ite_true] at h
      have hr : 1 <= countPred r p := by unfold countPred; omega
      cases exists1_of_countPred hr with
      | intro x hx =>
        exact Exists.intro x (Exists.intro (r + 1)
          (And.intro hx.1 (And.intro (by omega) (And.intro (Nat.le_refl _) (And.intro hx.2.2 hp)))))
    | false =>
      simp only [hp, Bool.false_eq_true, ite_false, Nat.add_zero] at h
      cases ih h with
      | intro x hx =>
        cases hx with
        | intro y hy =>
          exact Exists.intro x (Exists.intro y
            (And.intro hy.1 (And.intro hy.2.1 (And.intro (by omega) hy.2.2.2))))

/-- If `countPred m p >= 3`, there exist `1 <= x < y < z <= m` with `p x = p y = p z = true`. -/
theorem exists3_of_countPred {m : Nat} {p : Nat -> Bool} (h : 3 <= countPred m p) :
    exists x y z, 1 <= x /\ x < y /\ y < z /\ z <= m /\
      p x = true /\ p y = true /\ p z = true := by
  induction m with
  | zero => simp [countPred, sum1To] at h
  | succ r ih =>
    simp only [countPred, sum1To] at h
    cases hp : p (r + 1) with
    | true =>
      simp only [hp, ite_true] at h
      have hr : 2 <= countPred r p := by unfold countPred; omega
      cases exists2_of_countPred hr with
      | intro x hx =>
        cases hx with
        | intro y hy =>
          exact Exists.intro x (Exists.intro y (Exists.intro (r + 1)
            (And.intro hy.1 (And.intro hy.2.1 (And.intro (by omega)
              (And.intro (Nat.le_refl _) (And.intro hy.2.2.2.1 (And.intro hy.2.2.2.2 hp))))))))
    | false =>
      simp only [hp, Bool.false_eq_true, ite_false, Nat.add_zero] at h
      cases ih h with
      | intro x hx =>
        cases hx with
        | intro y hy =>
          cases hy with
          | intro z hz =>
            exact Exists.intro x (Exists.intro y (Exists.intro z
              (And.intro hz.1 (And.intro hz.2.1 (And.intro hz.2.2.1
                (And.intro (by omega) hz.2.2.2.2))))))

/-- Bucket partition identity and lower bound for any function `f` whose values on `[1, m]`
    are positive multiples of `3`. -/
theorem sum1To_bucket_bound (m : Nat) (f : Nat -> Nat)
    (hmult : forall i, 1 <= i -> i <= m -> f i = 3 \/ f i = 6 \/ 9 <= f i) :
    let c3 := countPred m (fun i => f i == 3)
    let c6 := countPred m (fun i => f i == 6)
    let c9 := countPred m (fun i => decide (9 <= f i))
    c3 + c6 + c9 = m /\
    3 * c3 + 6 * c6 + 9 * c9 <= sum1To m f /\
    ((exists w, 1 <= w /\ w <= m /\ 12 <= f w) ->
      3 * c3 + 6 * c6 + 9 * c9 + 3 <= sum1To m f) := by
  induction m with
  | zero =>
    refine And.intro rfl (And.intro (Nat.le_refl 0) ?_)
    intro hex; cases hex with | intro w hw => omega
  | succ r ih =>
    have hih := ih (fun i hi1 hir => hmult i hi1 (by omega))
    let .intro hpart (.intro hsum hbonus) := hih
    have htop := hmult (r + 1) (by omega) (Nat.le_refl _)
    simp only [countPred, sum1To] at hpart hsum hbonus |-
    have hcases :
        ((f (r + 1) == 3) = true /\ (f (r + 1) == 6) = false /\ decide (9 <= f (r + 1)) = false /\ f (r + 1) = 3) \/
        ((f (r + 1) == 3) = false /\ (f (r + 1) == 6) = true /\ decide (9 <= f (r + 1)) = false /\ f (r + 1) = 6) \/
        ((f (r + 1) == 3) = false /\ (f (r + 1) == 6) = false /\ decide (9 <= f (r + 1)) = true /\ 9 <= f (r + 1)) := by
      cases htop with
      | inl h3 =>
        left
        refine And.intro (by simp [h3]) (And.intro (by simp [h3]) (And.intro (by simp [h3]) h3))
      | inr h =>
        cases h with
        | inl h6 =>
          right; left
          refine And.intro (by simp [h6]) (And.intro (by simp [h6]) (And.intro (by simp [h6]) h6))
        | inr h9 =>
          right; right
          have hn3 : (f (r + 1) == 3) = false := beq_false_of_ne (by omega)
          have hn6 : (f (r + 1) == 6) = false := beq_false_of_ne (by omega)
          have hd9 : decide (9 <= f (r + 1)) = true := decide_eq_true h9
          exact And.intro hn3 (And.intro hn6 (And.intro hd9 h9))
    refine And.intro ?_ (And.intro ?_ ?_)
    . cases hcases with
      | inl h => simp only [h.1, h.2.1, h.2.2.1, ite_true, Bool.false_eq_true, ite_false]; omega
      | inr h =>
        cases h with
        | inl h => simp only [h.1, h.2.1, h.2.2.1, ite_true, Bool.false_eq_true, ite_false]; omega
        | inr h => simp only [h.1, h.2.1, h.2.2.1, ite_true, Bool.false_eq_true, ite_false]; omega
    . cases hcases with
      | inl h => simp only [h.1, h.2.1, h.2.2.1, ite_true, Bool.false_eq_true, ite_false]; omega
      | inr h =>
        cases h with
        | inl h => simp only [h.1, h.2.1, h.2.2.1, ite_true, Bool.false_eq_true, ite_false]; omega
        | inr h => simp only [h.1, h.2.1, h.2.2.1, ite_true, Bool.false_eq_true, ite_false]; omega
    . intro hex
      cases hex with
      | intro w hw =>
        by_cases hwr : w = r + 1
        . subst hwr
          have h12 : 12 <= f (r + 1) := hw.2.2
          cases hcases with
          | inl h => omega
          | inr h =>
            cases h with
            | inl h => omega
            | inr h =>
              simp only [h.1, h.2.1, h.2.2.1, ite_true, Bool.false_eq_true, ite_false]
              omega
        . have hb := hbonus (Exists.intro w (And.intro hw.1 (And.intro (by omega) hw.2.2)))
          cases hcases with
          | inl h => simp only [h.1, h.2.1, h.2.2.1, ite_true, Bool.false_eq_true, ite_false]; omega
          | inr h =>
            cases h with
            | inl h => simp only [h.1, h.2.1, h.2.2.1, ite_true, Bool.false_eq_true, ite_false]; omega
            | inr h => simp only [h.1, h.2.1, h.2.2.1, ite_true, Bool.false_eq_true, ite_false]; omega

/-- Universal bucket deficit lemma for any `RightCubeCrucial n S` (`n >= 1`):
    `c3 <= 1`, `c6 <= 2`, `c3 >= 1 -> c6 <= 1`, and
    `S.length >= count n S + 3 * c3 + 6 * c6 + 9 * c9`. -/
theorem rightCubeFamily_bucket_constraints {n : Nat} {S : List Nat} {delta : Nat -> List Nat}
    (hn : 1 <= n) (hf : RightCubeFamily n S delta) :
    let c3 := countPred (n - 1) (fun i => count i S == 3)
    let c6 := countPred (n - 1) (fun i => count i S == 6)
    let c9 := countPred (n - 1) (fun i => decide (9 <= count i S))
    c3 + c6 + c9 = n - 1 /\
    c3 <= 1 /\
    c6 <= 2 /\
    (1 <= c3 -> c6 <= 1) /\
    (count n S % 3 = 2 /\ 2 <= count n S) /\
    count n S + 3 * c3 + 6 * c6 + 9 * c9 <= S.length /\
    ((exists w, 1 <= w /\ w <= n - 1 /\ 12 <= count w S) ->
      count n S + 3 * c3 + 6 * c6 + 9 * c9 + 3 <= S.length) := by
  have hmult : forall i, 1 <= i -> i <= n - 1 -> count i S = 3 \/ count i S = 6 \/ 9 <= count i S := by
    intro i hi1 hir
    have hc := count_lt_n_ge_three hf hi1 (by omega)
    omega
  have hbuck := sum1To_bucket_bound (n - 1) (fun i => count i S) hmult
  have hlen_eq : sum1To (n - 1) (fun i => count i S) + count n S = S.length := by
    have hsum := sum1To_count_eq_length n S hf.1
    cases n with
    | zero => omega
    | succ m => simpa [sum1To] using hsum
  have hself_n : count n S % 3 = 2 /\ 2 <= count n S := by
    have h := count_delta_self hf hn (Nat.le_refl n)
    rw [hf.2.1] at h
    exact h
  have hc3_le1 : countPred (n - 1) (fun i => count i S == 3) <= 1 := by
    by_cases hle : countPred (n - 1) (fun i => count i S == 3) <= 1
    . exact hle
    . exfalso
      cases exists2_of_countPred (by omega : 2 <= countPred (n - 1) (fun i => count i S == 3)) with
      | intro x hx =>
        cases hx with
        | intro y hy =>
          exact lemma4_rightCubeFamily hf hy.1 hy.2.1 (by omega)
            (beq_iff_eq.mp hy.2.2.2.1) (beq_iff_eq.mp hy.2.2.2.2)
  have hc6_le2 : countPred (n - 1) (fun i => count i S == 6) <= 2 := by
    by_cases hle : countPred (n - 1) (fun i => count i S == 6) <= 2
    . exact hle
    . exfalso
      cases exists3_of_countPred (by omega : 3 <= countPred (n - 1) (fun i => count i S == 6)) with
      | intro x hx =>
        cases hx with
        | intro y hy =>
          cases hy with
          | intro z hz =>
            exact lemma5_rightCubeFamily hf hz.1 hz.2.1 hz.2.2.1 (by omega)
              (beq_iff_eq.mp hz.2.2.2.2.1) (beq_iff_eq.mp hz.2.2.2.2.2.1)
              (beq_iff_eq.mp hz.2.2.2.2.2.2)
  have hc3_c6 : 1 <= countPred (n - 1) (fun i => count i S == 3) ->
      countPred (n - 1) (fun i => count i S == 6) <= 1 := by
    intro h3
    by_cases hle : countPred (n - 1) (fun i => count i S == 6) <= 1
    . exact hle
    . exfalso
      cases exists1_of_countPred h3 with
      | intro x hx =>
        cases exists2_of_countPred (by omega : 2 <= countPred (n - 1) (fun i => count i S == 6)) with
        | intro y hy =>
          cases hy with
          | intro z hz =>
            have hcx : count x S = 3 := beq_iff_eq.mp hx.2.2
            have hcy : count y S = 6 := beq_iff_eq.mp hz.2.2.2.1
            have hcz : count z S = 6 := beq_iff_eq.mp hz.2.2.2.2
            have hxy : Not (x = y) := fun heq => by subst heq; omega
            have hxz : Not (x = z) := fun heq => by subst heq; omega
            exact lemma6_rightCubeFamily hf hx.1 hz.1 (by omega) (by omega) (by omega) (by omega)
              hxy hxz (by omega) hcx hcy hcz
  refine And.intro hbuck.1 (And.intro hc3_le1 (And.intro hc6_le2 (And.intro hc3_c6
    (And.intro hself_n (And.intro (by omega) ?_)))))
  intro hex
  have hb := hbuck.2.2 hex
  omega

/-- Sort three distinct natural numbers into strictly increasing order `(a, b, c)` preserving
    the multiset of values `{6, 9, 9}`. -/
private theorem sort3_counts {a b c : Nat} {f : Nat -> Nat}
    (hab : Not (a = b)) (hac : Not (a = c)) (hbc : Not (b = c))
    (hfa : f a = 6) (hfb : f b = 9) (hfc : f c = 9) :
    exists x y z,
      x < y /\ y < z /\
      (x = a \/ x = b \/ x = c) /\
      (y = a \/ y = b \/ y = c) /\
      (z = a \/ z = b \/ z = c) /\
      ((f x = 6 /\ f y = 9 /\ f z = 9) \/
       (f x = 9 /\ f y = 6 /\ f z = 9) \/
       (f x = 9 /\ f y = 9 /\ f z = 6)) := by
  by_cases hbc_lt : b < c
  . by_cases hab_lt : a < b
    . exact Exists.intro a (Exists.intro b (Exists.intro c
        (And.intro hab_lt (And.intro hbc_lt
          (And.intro (Or.inl rfl) (And.intro (Or.inr (Or.inl rfl)) (And.intro (Or.inr (Or.inr rfl))
            (Or.inl (And.intro hfa (And.intro hfb hfc))))))))))
    . by_cases hac_lt : a < c
      . exact Exists.intro b (Exists.intro a (Exists.intro c
          (And.intro (by omega) (And.intro hac_lt
            (And.intro (Or.inr (Or.inl rfl)) (And.intro (Or.inl rfl) (And.intro (Or.inr (Or.inr rfl))
              (Or.inr (Or.inl (And.intro hfb (And.intro hfa hfc)))))))))))
      . exact Exists.intro b (Exists.intro c (Exists.intro a
          (And.intro hbc_lt (And.intro (by omega)
            (And.intro (Or.inr (Or.inl rfl)) (And.intro (Or.inr (Or.inr rfl)) (And.intro (Or.inl rfl)
              (Or.inr (Or.inr (And.intro hfb (And.intro hfc hfa)))))))))))
  . have hcb_lt : c < b := by omega
    by_cases hac_lt : a < c
    . exact Exists.intro a (Exists.intro c (Exists.intro b
        (And.intro hac_lt (And.intro hcb_lt
          (And.intro (Or.inl rfl) (And.intro (Or.inr (Or.inr rfl)) (And.intro (Or.inr (Or.inl rfl))
            (Or.inl (And.intro hfa (And.intro hfc hfb))))))))))
    . by_cases hab_lt : a < b
      . exact Exists.intro c (Exists.intro a (Exists.intro b
          (And.intro (by omega) (And.intro hab_lt
            (And.intro (Or.inr (Or.inr rfl)) (And.intro (Or.inl rfl) (And.intro (Or.inr (Or.inl rfl))
              (Or.inr (Or.inl (And.intro hfc (And.intro hfa hfb)))))))))))
      . exact Exists.intro c (Exists.intro b (Exists.intro a
          (And.intro hcb_lt (And.intro (by omega)
            (And.intro (Or.inr (Or.inr rfl)) (And.intro (Or.inr (Or.inl rfl)) (And.intro (Or.inl rfl)
              (Or.inr (Or.inr (And.intro hfc (And.intro hfb hfa)))))))))))

/-- Theorem 8 on `RightCubeCrucial` (Section 2.2, p. 90): for every `n >= 5`, any
    `RightCubeCrucial n S` word has length at least `9 * n - 13`. -/
theorem theorem8_rightCubeCrucial {n : Nat} {S : List Nat}
    (hn : 5 <= n) (hrcc : RightCubeCrucial n S) : 9 * n - 13 <= S.length := by
  cases (rightCubeCrucial_iff_family n S).mp hrcc with
  | intro delta hf =>
    have hbc := rightCubeFamily_bucket_constraints (by omega) hf
    let .intro hpart (.intro hc3 (.intro hc6 (.intro hc36 (.intro hn_mod (.intro hlen hbonus))))) := hbc
    by_cases hn5 : 5 <= count n S
    . omega
    . have hn2 : count n S = 2 := by omega
      by_cases hcrit : countPred (n - 1) (fun i => count i S == 3) = 1 /\
                       countPred (n - 1) (fun i => count i S == 6) = 1
      . by_cases hex12 : exists w, 1 <= w /\ w <= n - 1 /\ 12 <= count w S
        . have hb := hbonus hex12; omega
        . exfalso
          have hno12 : forall w, 1 <= w -> w <= n - 1 -> count w S < 12 := fun w hw1 hwr => by
            by_cases hlt : count w S < 12
            . exact hlt
            . exact absurd (Exists.intro w (And.intro hw1 (And.intro hwr (by omega)))) hex12
          have hc9_ge2 : 2 <= countPred (n - 1) (fun i => decide (9 <= count i S)) := by omega
          cases exists1_of_countPred (by omega : 1 <= countPred (n - 1) (fun i => count i S == 3)) with
          | intro t ht =>
            cases exists1_of_countPred (by omega : 1 <= countPred (n - 1) (fun i => count i S == 6)) with
            | intro a ha =>
              cases exists2_of_countPred hc9_ge2 with
              | intro b hb =>
                cases hb with
                | intro c hc =>
                  have hct : count t S = 3 := beq_iff_eq.mp ht.2.2
                  have hca : count a S = 6 := beq_iff_eq.mp ha.2.2
                  have hcb_ge : 9 <= count b S := of_decide_eq_true hc.2.2.2.1
                  have hcc_ge : 9 <= count c S := of_decide_eq_true hc.2.2.2.2
                  have hcb_mod := (count_lt_n_ge_three hf (i := b) hc.1 (by omega)).2
                  have hcc_mod := (count_lt_n_ge_three hf (i := c) (by omega) (by omega)).2
                  have hcb_lt := hno12 b hc.1 (by omega)
                  have hcc_lt := hno12 c (by omega) hc.2.2.1
                  have hcb : count b S = 9 := by omega
                  have hcc : count c S = 9 := by omega
                  have hab : Not (a = b) := fun heq => by subst heq; omega
                  have hac : Not (a = c) := fun heq => by subst heq; omega
                  have hbc_ne : Not (b = c) := by omega
                  cases sort3_counts (f := fun i => count i S) hab hac hbc_ne hca hcb hcc with
                  | intro x hx =>
                    cases hx with
                    | intro y hy =>
                      cases hy with
                      | intro z hz =>
                        let .intro hxy (.intro hyz (.intro hxmem (.intro hymem (.intro hzmem hxyz)))) := hz
                        have hbounds : forall u, (u = a \/ u = b \/ u = c) ->
                            1 <= u /\ u < n /\ Not (t = u) := fun u hu => by
                          cases hu with
                          | inl h => subst h; exact And.intro ha.1 (And.intro (by omega) (fun e => by subst e; omega))
                          | inr h =>
                            cases h with
                            | inl h => subst h; exact And.intro hc.1 (And.intro (by omega) (fun e => by subst e; omega))
                            | inr h =>
                              subst h
                              exact And.intro (by omega) (And.intro (by omega) (fun e => by subst e; omega))
                        have hbx := hbounds x hxmem
                        have hby := hbounds y hymem
                        have hbz := hbounds z hzmem
                        exact lemma7_rightCubeFamily hf ht.1 (by omega)
                          hbx.1 hxy hyz hbz.2.1 hn2 hct hxyz
      . have hdef : countPred (n - 1) (fun i => count i S == 3) = 0 \/
                    countPred (n - 1) (fun i => count i S == 6) = 0 := by omega
        omega

/-- Theorem 8 (Section 2.2, p. 90): for every `n >= 5`, every crucial abelian cube-free word
    over `{1, ..., n}` has length at least `9 * n - 13`. -/
theorem theorem8_cube_lower_bound {n : Nat} {X : List Nat}
    (hn : 5 <= n) (hc : IsCrucial n 3 X) : 9 * n - 13 <= X.length := by
  cases isCrucial_cube_to_rightCubeCrucial (by omega) hc with
  | intro S hS =>
    have hlb := theorem8_rightCubeCrucial hn hS.1
    omega

/-- Remark 1 lower bound for `n = 1`: every crucial abelian cube-free word over `{1}` has length `>= 2`. -/
theorem remark1_lower_n1 {X : List Nat} (hc : IsCrucial 1 3 X) : 2 <= X.length := by
  cases isCrucial_cube_to_rightCubeCrucial (Nat.le_refl 1) hc with
  | intro S hS =>
    cases (rightCubeCrucial_iff_family 1 S).mp hS.1 with
    | intro delta hf =>
      have hbc := rightCubeFamily_bucket_constraints (Nat.le_refl 1) hf
      omega

/-- Remark 1 lower bound for `n = 2`: every crucial abelian cube-free word over `{1, 2}` has length `>= 5`. -/
theorem remark1_lower_n2 {X : List Nat} (hc : IsCrucial 2 3 X) : 5 <= X.length := by
  cases isCrucial_cube_to_rightCubeCrucial (by omega) hc with
  | intro S hS =>
    cases (rightCubeCrucial_iff_family 2 S).mp hS.1 with
    | intro delta hf =>
      have hbc := rightCubeFamily_bucket_constraints (by omega) hf
      omega

/-- Remark 1 lower bound for `n = 3`: every crucial abelian cube-free word over `{1, 2, 3}` has length `>= 11`. -/
theorem remark1_lower_n3 {X : List Nat} (hc : IsCrucial 3 3 X) : 11 <= X.length := by
  cases isCrucial_cube_to_rightCubeCrucial (by omega) hc with
  | intro S hS =>
    cases (rightCubeCrucial_iff_family 3 S).mp hS.1 with
    | intro delta hf =>
      have hbc := rightCubeFamily_bucket_constraints (by omega) hf
      omega

/-- Remark 1 lower bound for `n = 4`: every crucial abelian cube-free word over `{1..4}` has length `>= 20`. -/
theorem remark1_lower_n4 {X : List Nat} (hc : IsCrucial 4 3 X) : 20 <= X.length := by
  cases isCrucial_cube_to_rightCubeCrucial (by omega) hc with
  | intro S hS =>
    cases (rightCubeCrucial_iff_family 4 S).mp hS.1 with
    | intro delta hf =>
      have hbc := rightCubeFamily_bucket_constraints (by omega) hf
      omega

/-- Theorem 12 (Section 3.2, p. 95): for all `n >= 5` and `k >= 3` (in particular `k >= 4`),
    every crucial abelian `k`-power-free word over `{1, ..., n}` has length at least
    `k * (3 * n - 4) - 1`. Proved completely rigorously via `RightCubeCrucial` tail-3 extraction. -/
theorem theorem12_general_lower_bound {n k : Nat} {X : List Nat}
    (hn : 5 <= n) (hk : 3 <= k) (hc : IsCrucial n k X) :
    k * (3 * n - 4) - 1 <= X.length := by
  cases isCrucial_to_rightCubeCrucial (by omega) hk hc with
  | intro S hS =>
    cases hS with
    | intro B hB =>
      let .intro hRCC (.intro _ (.intro h3 hkB)) := hB
      have hlb : 9 * n - 13 <= S.length := theorem8_rightCubeCrucial hn hRCC
      have hB_ge : 3 * n - 4 <= B := by omega
      have hmul : k * (3 * n - 4) <= k * B := Nat.mul_le_mul_left k hB_ge
      omega

/-- Non-supersession check at `k = 4`: Theorem 12's bound `4 * (3 * n - 4) - 1` strictly beats
    the companion linear bound `16 * n - (2 * 4^3 - 3 * 4^2 + 4 + 1) = 16 * n - 85` for all
    `5 <= n <= 16`, and ties at `n = 17` (`187 = 187`). -/
theorem theorem12_beats_companion_k4 {n : Nat} (hn1 : 5 <= n) (hn2 : n <= 16) :
    16 * n - 85 < 4 * (3 * n - 4) - 1 := by
  omega

/-- Negative control: dropping the suffix-nesting requirement from `RightCubeCrucial` allows
    a word of length `8 < 11` over `{1, 2, 3}` with counts `(3, 3, 2)` whose factors `[1, 1]`,
    `[2, 2]` and suffix `[3, 3]` extend to abelian cubes, violating Lemma 4. -/
theorem non_nested_factors_break_lemma4 :
    let S : List Nat := [1, 1, 2, 2, 1, 2, 3, 3]
    WordOver 3 S /\
    S.length = 8 /\
    count 1 S = 3 /\
    count 2 S = 3 /\
    count 3 S = 2 /\
    (IsFactor [1, 1] S /\ IsAbelianKPower 3 ([1, 1] ++ [1])) /\
    (IsFactor [2, 2] S /\ IsAbelianKPower 3 ([2, 2] ++ [2])) /\
    (IsSuffix [3, 3] S /\ IsAbelianKPower 3 ([3, 3] ++ [3])) := by
  refine And.intro ?_ (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
    (And.intro (And.intro (Exists.intro [] (Exists.intro [2, 2, 1, 2, 3, 3] rfl))
        (isAbelianKPower_replicate 3 1))
      (And.intro (And.intro (Exists.intro [1, 1] (Exists.intro [1, 2, 3, 3] rfl))
          (isAbelianKPower_replicate 3 2))
        (And.intro (Exists.intro [1, 1, 2, 2, 1, 2] rfl)
          (isAbelianKPower_replicate 3 3))))))))
  intro a hm
  cases hm with
  | head => omega
  | tail _ hm => cases hm with
    | head => omega
    | tail _ hm => cases hm with
      | head => omega
      | tail _ hm => cases hm with
        | head => omega
        | tail _ hm => cases hm with
          | head => omega
          | tail _ hm => cases hm with
            | head => omega
            | tail _ hm => cases hm with
              | head => omega
              | tail _ hm => cases hm with
                | head => omega
                | tail _ hm => cases hm

end GlenH10
