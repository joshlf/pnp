/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Bullock04AbelianSquareCore
import PNP.Bullock04UpperBoundTheorem
import PNP.Bullock04LowerBoundTheorem

/-!
# Bullock (EJC 2004) Module 4: Unified Maximal Abelian Square-Free Words Atlas

This capstone module unifies the complete pure standalone `Init` (zero-Mathlib, zero-black-box)
formalization of Evan M. Bullock, *"Improved bounds on the length of maximal abelian square-free
words"*, *The Electronic Journal of Combinatorics*, Vol. 11(1), Paper R17, pp. 1-12 (2004),
`doi:10.37236/1770`.

## Contents

1. **Combined Asymptotic and Small-Alphabet Corollaries:**
   - `bullock04_asymptotic_sandwich`: for every `k >= 8`, pairs Bullock's upper bound
     `HasMaximalASFOfLen k (6 * k - 12)` (Theorem 2.1) with the subtraction-safe lower bound
     `6 * k <= w.length + 29` (Theorem 3.1) on all maximal words over `Sigma_k`.
   - `bullock04_asymptotic_bounds_nat`: explicit `6 * k - 29 <= w.length` and
     `5 * k - 11 <= w.length` forms for `k >= 8` and `k >= 7`, establishing
     `6 * k - 29 <= l(k) <= 6 * k - 12` for all `k >= 8`.
   - `bullock04_improves_korn_and_zimin`: for every `k >= 8`, Bullock's `6 * k - 12` upper bound
     strictly improves both Korn's `6 * k - 10` construction and Zimin's `2 ^ k - 1` bound.
   - `bullock04_small_k_table`: exact minimal maximal abelian square-free lengths
     `l(1) = 1`, `l(2) = 3`, `l(3) = 6`, `l(6) = 20`, plus sharp bounds `24 <= l(7) <= 28` and
     Korn's `6 * k - 10` witnesses at `k = 4, 5` (`14` and `20`).
2. **Unified Capstone Structure (`Bullock04Atlas`) and Master Theorem (`bullock04_atlas`):**
   - Zero-assumption certificate bundling **Theorem 2.1**, **Lemma 2.2**, **Theorem 3.1**,
     **Lemmas 3.2-3.6**, **Claims 3.3b and 3.3c**, inline **Korn `4 * k - 7`** left-maximal
     decomposition and lower bound, **Zimin `2 ^ k - 1`** words, letter-deletion invariance,
     small-alphabet exact values and bounds, and all five certified negative and sharpness controls.
-/

namespace Bullock04

/-! ### Section 1: Combined Asymptotic Bounds and Small-Alphabet Classification -/

/-- Combined asymptotic sandwich (Theorems 2.1 and 3.1): for every `k >= 8`, there exists a
    maximal abelian square-free word of length `6 * k - 12`, while every maximal word over
    `Sigma_k` satisfies the subtraction-safe bound `6 * k <= w.length + 29`. -/
theorem bullock04_asymptotic_sandwich {k : Nat} (hk : 8 <= k) :
    HasMaximalASFOfLen k (6 * k - 12) /\
    (forall w, IsMaximal k w -> 6 * k <= w.length + 29) :=
  And.intro (theorem2_1 hk) (fun _ hm => theorem3_1_six_bound hm)

/-- Explicit `Nat`-subtraction asymptotic sandwich for `k >= 8`: `6 * k - 29 <= l(k) <= 6 * k - 12`,
    paired with the `5 * k - 11` lower bound for `k >= 7`. -/
theorem bullock04_asymptotic_bounds_nat :
    (forall k, 8 <= k ->
      HasMaximalASFOfLen k (6 * k - 12) /\
      (forall w, IsMaximalASF k w -> 6 * k - 29 <= w.length)) /\
    (forall k, 7 <= k -> forall w, IsMaximal k w -> 5 * k - 11 <= w.length) := by
  refine And.intro ?_ ?_
  . intro k hk
    refine And.intro (theorem2_1 hk) ?_
    intro w h
    have hlb := theorem3_1_six_bound h.1
    omega
  . intro k hk w hm
    have hlb := theorem3_1_five_bound hk hm
    omega

/-- Auxiliary exponential dominance lemma: `6 * k - 10 <= 2 ^ k - 1` for all `k >= 6`. -/
private theorem six_mul_sub_ten_le_pow2 : forall k, 6 <= k -> 6 * k - 10 <= 2 ^ k - 1 := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ m ih =>
      intro hk
      by_cases hm6 : 6 <= m
      . have hih := ih hm6
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by
          rw [Nat.pow_succ]
          omega
        omega
      . have hm5 : m = 5 := by omega
        subst hm5
        decide

/-- For every `k >= 8`, Bullock's `6 * k - 12` upper bound strictly improves both Korn's
    `6 * k - 10` construction and Zimin's `2 ^ k - 1` bound. -/
theorem bullock04_improves_korn_and_zimin {k : Nat} (hk : 8 <= k) :
    6 * k - 12 < 6 * k - 10 /\ 6 * k - 12 < 2 ^ k - 1 := by
  have hz := six_mul_sub_ten_le_pow2 k (by omega)
  omega

/-- Combined small-alphabet exact classification and sharp bounds across `k in {1, 2, 3, 4, 5, 6, 7}`:
    exact values `l(1) = 1`, `l(2) = 3`, `l(3) = 6`, `l(6) = 20`, sharp `24 <= l(7) <= 28`, and
    Korn upper/lower bounds `9 <= l(4) <= 14` and `13 <= l(5) <= 20`. -/
theorem bullock04_small_k_table :
    IsMinMaximalASFLen 1 1 /\
    IsMinMaximalASFLen 2 3 /\
    IsMinMaximalASFLen 3 6 /\
    (HasMaximalASFOfLen 4 14 /\ forall w, IsMaximal 4 w -> 9 <= w.length) /\
    (HasMaximalASFOfLen 5 20 /\ forall w, IsMaximal 5 w -> 13 <= w.length) /\
    IsMinMaximalASFLen 6 20 /\
    (HasMaximalASFOfLen 7 28 /\ forall w, IsMaximal 7 w -> 24 <= w.length) := by
  refine And.intro exact_min_len_k1
    (And.intro exact_min_len_k2
      (And.intro exact_min_len_k3
        (And.intro ?_ (And.intro ?_ (And.intro exact_min_len_k6 bounds_k7)))))
  . exact And.intro (Exists.intro kornY4 korn_y4_to_y7_maximalASF.1)
      (fun _ hm => by have := korn_leftMaximal_lower_bound (k := 4) (by omega) hm.1; omega)
  . exact And.intro (Exists.intro kornY5 korn_y4_to_y7_maximalASF.2.1)
      (fun _ hm => by have := korn_leftMaximal_lower_bound (k := 5) (by omega) hm.1; omega)

/-! ### Section 2: Unified Capstone Structure (`Bullock04Atlas`) and Master Theorem -/

/-- Master capstone structure bundling every theorem, lemma, claim, inline foundation, exact
    small-alphabet classification, and certified negative/sharpness control from Bullock
    (EJC 2004, Paper R17). -/
structure Bullock04Atlas : Prop where
  -- Theorem 2.1 (p. 2): existence of a maximal abelian square-free word of length `6 * k - 12` for `k >= 8`
  thm2_1 : forall k, 8 <= k -> HasMaximalASFOfLen k (6 * k - 12)
  -- Explicit `bullockXk` construction is maximal abelian square-free of exact length `6 * k - 12`
  xk_maximal_and_len :
    forall k, 8 <= k -> IsMaximalASF k (bullockXk k) /\ (bullockXk k).length = 6 * k - 12
  -- Mirror-reflection symmetry `(bullockXk k).reverse = (bullockXk k).map (fun i => k - 1 - i)`
  xk_symmetry :
    forall k, 8 <= k -> (bullockXk k).reverse = (bullockXk k).map (fun i => k - 1 - i)
  -- Exact equality of `bullockXk 8`, `bullockXk 9`, and `bullockXk 10` with Bullock's printed words (p. 3)
  xk_printed_examples :
    bullockXk 8 =
      [0, 1, 0, 2, 1, 3, 2, 4, 3, 5, 7, 4, 6, 3, 4, 5, 6, 0,
       7, 1, 2, 3, 4, 1, 3, 0, 2, 4, 3, 5, 4, 6, 5, 7, 6, 7] /\
    bullockXk 9 =
      [0, 1, 0, 2, 1, 3, 2, 4, 3, 5, 4, 6, 8, 5, 7, 3, 4, 5, 6, 7, 0,
       8, 1, 2, 3, 4, 5, 1, 3, 0, 2, 4, 3, 5, 4, 6, 5, 7, 6, 8, 7, 8] /\
    bullockXk 10 =
      [0, 1, 0, 2, 1, 3, 2, 4, 3, 5, 4, 6, 5, 7, 9, 6, 8, 3, 4, 5, 6, 7, 8, 0,
       9, 1, 2, 3, 4, 5, 6, 1, 3, 0, 2, 4, 3, 5, 4, 6, 5, 7, 6, 8, 7, 9, 8, 9]
  -- Lemma 2.2 (p. 3): `bullockXk k` is left-maximal and abelian square-free for all `k >= 8`
  lem2_2 : forall k, 8 <= k -> IsLeftMaximal k (bullockXk k) /\ IsAbelianSquareFree (bullockXk k)
  -- Projection of `bullockXk k` onto extremal letters equals the constant length-24 word `yProj`
  proj_xk_eq_yProj : forall k, 8 <= k -> projWord k (bullockXk k) = yProj
  -- Exhaustive two-square theorem on `yProj`: only `[0..18)` and `[6..24)` are nonempty abelian squares
  yProj_two_squares :
    forall {p s q : List Nat}, yProj = p ++ s ++ q -> IsAbelianSquare s -> Not (s = []) ->
      (p.length = 0 /\ s.length = 18) \/ (p.length = 6 /\ s.length = 18)
  -- Theorem 3.1 (p. 4): unified subtraction-safe lower bounds `6 * k <= |w| + 29` and `5 * k <= |w| + 11`
  thm3_1 :
    forall k w, IsMaximal k w ->
      6 * k <= w.length + 29 /\ (7 <= k -> 5 * k <= w.length + 11)
  -- Theorem 3.1 five-bound component (`k >= 7`)
  thm3_1_five : forall k w, 7 <= k -> IsMaximal k w -> 5 * k <= w.length + 11
  -- Theorem 3.1 six-bound component (all `k`)
  thm3_1_six : forall k w, IsMaximal k w -> 6 * k <= w.length + 29
  -- Lemma 3.2 (pp. 4-5): deletion-amplification induction from count thresholds `(A, B, C)`
  lem3_2 :
    forall {A B C : Nat}, 1 <= B -> B <= A ->
      (forall w, IsMaximal A w -> Not (forall a, a < A -> count a w <= 5)) ->
      (forall w, IsMaximal B w -> Not (forall a, a < B -> count a w <= 4)) ->
      (forall w, IsMaximal (B - 1) w -> C <= w.length) ->
      forall k w, B - 1 <= k -> IsMaximal k w ->
        5 * (k - (B - 1)) + C <= w.length /\
        (A <= k -> 6 * (k - A + 1) + 5 * (A - B) + C <= w.length)
  -- Lemma 3.3 (pp. 6-7): full structural characterization of `e = []`, `count <= 4` decompositions (`k >= 6`)
  lem3_3 :
    forall {k : Nat} {w : List Nat} {L : Nat -> Nat},
      IsLeftMaxDecomp k w L -> 6 <= k -> w.length = L (k - 1) ->
      (forall a, count a w <= 4) ->
      Not (count (k - 1) w = 1 /\ count (k - 1) (w.drop (w.length - 6)) = 1) ->
      Lemma33Result k w L
  -- Claim 3.3b (p. 8): eliminates isolated `k - 1` in last 6 letters for maximal `count <= 4` (`k >= 8`)
  clm3_3b :
    forall {k : Nat} {w : List Nat} {L : Nat -> Nat},
      IsLeftMaxDecomp k w L -> IsMaximal k w -> 8 <= k -> (forall a, count a w <= 4) ->
      Not (count (k - 1) (prefixP w L (k - 1)) = 1 /\
        count (k - 1) ((prefixP w L (k - 1)).drop (L (k - 1) - 6)) = 1)
  -- Claim 3.3c (p. 8): eliminates isolated `k - 1` in last 6 letters for maximal `count <= 5` (`k >= 15`)
  clm3_3c :
    forall {k : Nat} {w : List Nat} {L : Nat -> Nat},
      IsLeftMaxDecomp k w L -> IsMaximal k w -> 15 <= k -> (forall a, count a w <= 5) ->
      Not (count (k - 1) (prefixP w L (k - 1)) = 1 /\
        count (k - 1) ((prefixP w L (k - 1)).drop (L (k - 1) - 6)) = 1)
  -- Lemma 3.4 (pp. 8-9): `A = 19`, no maximal word over `Sigma_k` (`k >= 19`) has all counts `<= 5`
  lem3_4 : forall k w, 19 <= k -> IsMaximal k w -> Not (forall a, a < k -> count a w <= 5)
  -- Lemma 3.5 (pp. 9-10): `B = 8`, no maximal word over `Sigma_k` (`k >= 8`) has all counts `<= 4`
  lem3_5 : forall k w, 8 <= k -> IsMaximal k w -> Not (forall a, a < k -> count a w <= 4)
  -- Lemma 3.6 (pp. 10-11): `4 * k - 4 <= w.length` for every maximal word over `Sigma_k` (`k >= 6`), giving `C = 24`
  lem3_6 : forall k w, 6 <= k -> IsMaximal k w -> 4 * k - 4 <= w.length
  -- Inline Korn left-maximal decomposition existence (`0 w_1 ... w_{k-1} e` up to permutation)
  korn_decomp :
    forall k w, IsLeftMaximal k w ->
      exists f g L, PermOn k f g /\ IsLeftMaxDecomp k (w.map f) L
  -- Inline Korn lower bound `4 * k - 7 <= w.length` for `k >= 2` and subtraction-safe form for `k >= 1`
  korn_lower :
    (forall k w, 2 <= k -> IsLeftMaximal k w -> 4 * k - 7 <= w.length) /\
    (forall k w, 1 <= k -> IsLeftMaximal k w -> 4 * k <= w.length + 7)
  -- Permutation-invariant Korn bound: at most 3 distinct letters occur `< 4` times in left-maximal words (`k >= 3`)
  korn_four_letter_bound :
    forall {k : Nat} {w : List Nat}, 3 <= k -> IsLeftMaximal k w ->
      forall {a0 a1 a2 a3 : Nat}, a0 < k -> a1 < k -> a2 < k -> a3 < k ->
        Not (a0 = a1) -> Not (a0 = a2) -> Not (a0 = a3) ->
        Not (a1 = a2) -> Not (a1 = a3) -> Not (a2 = a3) ->
        count a0 w < 4 -> count a1 w < 4 -> count a2 w < 4 -> count a3 w < 4 -> False
  -- Korn's maximal abelian square-free words `y_4..y_7` (`6 * k - 10`) and their optimal `4 * k - 7` prefixes
  korn_witnesses :
    ((IsMaximalASF 4 kornY4 /\ kornY4.length = 14) /\
     (IsMaximalASF 5 kornY5 /\ kornY5.length = 20) /\
     (IsMaximalASF 6 kornY6 /\ kornY6.length = 26) /\
     (IsMaximalASF 7 kornY7 /\ kornY7.length = 32)) /\
    ((IsLeftMaximal 4 (kornY4.take 9) /\ IsAbelianSquareFree (kornY4.take 9)) /\
     (IsLeftMaximal 5 (kornY5.take 13) /\ IsAbelianSquareFree (kornY5.take 13)) /\
     (IsLeftMaximal 6 (kornY6.take 17) /\ IsAbelianSquareFree (kornY6.take 17)) /\
     (IsLeftMaximal 7 (kornY7.take 21) /\ IsAbelianSquareFree (kornY7.take 21)))
  -- Zimin words `z_k`: maximal abelian square-free of exact length `2 ^ k - 1`, plus `z_1..z_4` examples
  zimin_foundations :
    (forall k, IsMaximalASF k (ziminWord k) /\ (ziminWord k).length = 2 ^ k - 1) /\
    (forall k, HasMaximalASFOfLen k (2 ^ k - 1)) /\
    (ziminWord 1 = [0] /\
     ziminWord 2 = [0, 1, 0] /\
     ziminWord 3 = [0, 1, 0, 2, 0, 1, 0] /\
     ziminWord 4 = [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0])
  -- Letter deletion preserves both left-maximality and two-sided maximality
  deletion_invariance :
    (forall k a w, a < k + 1 -> IsLeftMaximal (k + 1) w -> IsLeftMaximal k (deleteLetter a w)) /\
    (forall k a w, a < k + 1 -> IsMaximal (k + 1) w -> IsMaximal k (deleteLetter a w))
  -- Exact small-alphabet minimal lengths `l(1)=1, l(2)=3, l(3)=6, l(6)=20` and sharp `24 <= l(7) <= 28`
  small_k_classification :
    IsMinMaximalASFLen 1 1 /\
    IsMinMaximalASFLen 2 3 /\
    IsMinMaximalASFLen 3 6 /\
    IsMinMaximalASFLen 6 20 /\
    (HasMaximalASFOfLen 7 28 /\ forall w, IsMaximal 7 w -> 24 <= w.length)
  -- Combined asymptotic sandwich `6 * k - 29 <= l(k) <= 6 * k - 12` for all `k >= 8`
  asymptotic_sandwich :
    forall k, 8 <= k ->
      HasMaximalASFOfLen k (6 * k - 12) /\
      (forall w, IsMaximal k w -> 6 * k <= w.length + 29) /\
      (6 * k - 12 < 6 * k - 10 /\ 6 * k - 12 < 2 ^ k - 1)
  -- Negative control 1 (`k = 2` boundary): `001` is left-maximal with empty `t_1`, requiring `k >= 3` guard
  control_k2_empty_t1 :
    IsLeftMaximal 2 [0, 0, 1] /\
    Not (IsAbelianSquareFree [0, 0, 1]) /\
    IsAbelianSquare [1, 0, 0, 1] /\
    ([1, 0, 0, 1].take 2 = [1, 0])
  -- Negative control 2 (Lemma 2.2 prefix boundary at `k = 8`, lengths 27 & 28): odd counts `5` block squares
  control_lemma2_2_prefix_boundary :
    (projWord 8 ((bullockXk 8).take 27) = yProj.take 18 /\
      count 3 ((bullockXk 8).take 27) = 5 /\
      Not (IsAbelianSquare ((bullockXk 8).take 27))) /\
    (projWord 8 ((bullockXk 8).take 28) = yProj.take 18 /\
      count 4 ((bullockXk 8).take 28) = 5 /\
      Not (IsAbelianSquare ((bullockXk 8).take 28)))
  -- Negative control 3 (Lemma 3.3 `m = 2, j = 1` witness `wM2J1` over `Sigma_7`, p. 8): left-max, not right-max
  control_lemma3_3_m2_j1 :
    IsLeftMaximal 7 wM2J1 /\
    (forall a, count a wM2J1 <= 4) /\
    count 6 wM2J1 = 1 /\
    count 6 (wM2J1.drop (wM2J1.length - 6)) = 1 /\
    Not (IsRightMaximal 7 wM2J1)
  -- Sharpness control 4 (Lemma 3.5 `B = 8` boundary, p. 10): length-28 maximal ASF word `w7Sharp` with all counts `4`
  control_lemma3_5_sharp_k7 :
    IsMaximalASF 7 w7Sharp /\ w7Sharp.length = 28 /\ (forall a, a < 7 -> count a w7Sharp = 4)
  -- Sharpness control 5 (Lemma 3.6 `k = 6` boundary, p. 11): length-20 maximal ASF word `w6Sharp`
  control_lemma3_6_sharp_k6 : IsMaximalASF 6 w6Sharp /\ w6Sharp.length = 20

/-- Zero-assumption master theorem certifying all theorems, lemmas, inline foundations, small-alphabet
    classifications, and negative/sharpness controls of Bullock (EJC 2004, Paper R17). -/
theorem bullock04_atlas : Bullock04Atlas where
  thm2_1 := fun _ hk => theorem2_1 hk
  xk_maximal_and_len := fun _ hk => And.intro (bullockXk_maximalASF hk) (bullockXk_length hk)
  xk_symmetry := fun _ hk => bullockXk_rev_eq_map_flip hk
  xk_printed_examples := bullockXk_printed_examples
  lem2_2 := fun _ hk => lemma2_2 hk
  proj_xk_eq_yProj := fun _ hk => projWord_bullockXk hk
  yProj_two_squares := fun heq hsq hne => yProj_only_two_squares heq hsq hne
  thm3_1 := fun _ _ hm => theorem3_1 hm
  thm3_1_five := fun _ _ hk hm => theorem3_1_five_bound hk hm
  thm3_1_six := fun _ _ hm => theorem3_1_six_bound hm
  lem3_2 := fun hB1 hBA hA hB hC => lemma3_2 hB1 hBA hA hB hC
  lem3_3 := fun d hk he hcap hno => lemma3_3 d hk he hcap hno
  clm3_3b := fun d hm hk hcap => claim3_3b d hm hk hcap
  clm3_3c := fun d hm hk hcap => claim3_3c d hm hk hcap
  lem3_4 := fun _ _ hk hm => lemma3_4 hk hm
  lem3_5 := fun _ _ hk hm => lemma3_5 hk hm
  lem3_6 := fun _ _ hk hm => lemma3_6 hk hm
  korn_decomp := fun _ _ hlm => exists_leftMaxDecomp hlm
  korn_lower :=
    And.intro (fun _ _ hk hlm => korn_leftMaximal_lower_bound hk hlm)
      (fun _ _ hk hlm => korn_leftMaximal_lower_bound_safe hk hlm)
  korn_four_letter_bound := fun {_ _} hk hlm {_ _ _ _} h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 c0 c1 c2 c3 =>
    korn_at_most_three_lt_four hk hlm h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 c0 c1 c2 c3
  korn_witnesses := And.intro korn_y4_to_y7_maximalASF korn_y4_to_y7_leftMax_prefixes
  zimin_foundations :=
    And.intro (fun k => And.intro (ziminWord_maximalASF k) (ziminWord_length k))
      (And.intro zimin_upper_bound ziminWord_examples)
  deletion_invariance :=
    And.intro (fun _ _ _ ha h => deleteLetter_isLeftMaximal ha h)
      (fun _ _ _ ha h => deleteLetter_isMaximal ha h)
  small_k_classification :=
    And.intro exact_min_len_k1
      (And.intro exact_min_len_k2
        (And.intro exact_min_len_k3
          (And.intro exact_min_len_k6 bounds_k7)))
  asymptotic_sandwich := fun _ hk =>
    And.intro (theorem2_1 hk)
      (And.intro (fun _ hm => theorem3_1_six_bound hm)
        (bullock04_improves_korn_and_zimin hk))
  control_k2_empty_t1 := k2_empty_t1_control
  control_lemma2_2_prefix_boundary := lemma2_2_prefix_boundary_control
  control_lemma3_3_m2_j1 := lemma3_3_m2_j1_control
  control_lemma3_5_sharp_k7 := lemma3_5_sharp_k7
  control_lemma3_6_sharp_k6 := lemma3_6_sharp_k6

end Bullock04
