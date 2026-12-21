/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Saarela17PowerProductCommutationTheorem

/-!
# Word Equations Where a Power Equals a Product of Powers: Witnesses, Controls, and Atlas

This module completes the standalone, pure-`Int` Lean 4 stdlib formalization of:
- Aleksi Saarela, *"Word Equations Where a Power Equals a Product of Powers"*,
  *34th Symposium on Theoretical Aspects of Computer Science (STACS 2017)*,
  LIPIcs Vol. 66, Article 55, pp. 55:1-55:9 (`doi:10.4230/LIPIcs.STACS.2017.55`).

## Contents

1. **Concrete Paper Examples and Computational Witnesses (Section 1):**
   - Example 2 (`w = bbcaac`), Figure 1 (`w = aaabbaa`), integer-scaled Lemma 3 normalization on
     Figure 1, and Example 5 (`x_0 = abbaabbaab`, `x_1 = abba`, `x_2 = ab`, `x_3 = baab`) through
     minimal zero-sum compression to `y_0 = cdcdc` and `K(x_0, x_1, x_2, x_3) = {1, 2}`.
2. **Negative Controls (Section 2):**
   - Empty factor in `I_1` (`x_0 = [1, -1]`, `xs = [[1], [], [-1]]` with `s_2 = 1 != 0`, `x_2 = []`,
     `1 in indexI1 xs`, and `pswScaledPow 1 [] k = []` for all `k`), demonstrating why Lemma 7
     must use a universal upper bound and dispatch empty words explicitly.
   - `k = 0` counterexample and 2-exponent sharpness `(ababa)^k = (ab)^k a^k (ba)^k`.
   - Zero-sum necessity control for Lemma 8: when all words are zero-sum and commute,
     `psw(x_0^k) = psw(x_1^k x_2^k)` holds for all `k : Nat`.
3. **Unified Capstone Atlas (Section 3):**
   - `Saarela17Atlas` and `saarela17_atlas` bundling all prefix-sum laws, Lemmas 3, 4, 6, 7, 8,
     Theorem 9 (Conjecture 1), Eq. (3) corollary, boundary cases, common-root and primitive-root
     equivalences, paper examples, and all negative controls.
-/

set_option autoImplicit false

namespace PNP.Saarela17WordEquationsPowerProductAtlas

open PNP.Saarela17PrefixSumAndZeroSumMonoidCore
open PNP.Saarela17PowerProductCommutationTheorem

/-! ## Section 1: Concrete Paper Examples and Computational Witnesses -/

/-- Saarela Example 2 word `bbcaac` with `a = 1, b = 2, c = -3`. -/
def example2Word : List Int := [2, 2, -3, 1, 1, -3]

/-- Saarela Figure 1 word `aaabbaa` with `a = 1, b = -2`. -/
def figure1Word : List Int := [1, 1, 1, -2, -2, 1, 1]

/-- Saarela Example 5 left-hand word `x_0 = abbaabbaab` with `a = 1, b = -1`. -/
def example5X0 : List Int := [1, -1, -1, 1, 1, -1, -1, 1, 1, -1]

/-- Saarela Example 5 right-hand tuple `[abba, ab, baab]` with `a = 1, b = -1`. -/
def example5Xs : List (List Int) := [[1, -1, -1, 1], [1, -1], [-1, 1, 1, -1]]

/-- Saarela Example 5 compressed left-hand word `y_0 = cdcdc` with `c = 2, d = -3`. -/
def example5Y0 : List Int := [2, -3, 2, -3, 2]

/-- Saarela Example 5 compressed right-hand tuple `[cd, c, dc]` with `c = 2, d = -3`. -/
def example5Ys : List (List Int) := [[2, -3], [2], [-3, 2]]

/-- Computational verification of Saarela Example 2 (`bbcaac`): length `6`, zero-sum,
`psw(w) = [2, 4, 1, 2, 3, 0]`, `max(psw(w)) = 4`, `min(psw(w)) = 0`, single minimal factor. -/
theorem witness_example2 :
    example2Word.length = 6 /\
    weightSum example2Word = 0 /\
    psw example2Word = [2, 4, 1, 2, 3, 0] /\
    wordMax (psw example2Word) = 4 /\
    wordMin (psw example2Word) = 0 /\
    zeroSumFactor example2Word = [example2Word] := by
  decide

/-- Computational verification of Saarela Figure 1 (`aaabbaa`) and integer-scaled Lemma 3
normalization (`h(a) = 7 * a - 1`). -/
theorem witness_figure1_and_lemma3 :
    figure1Word.length = 7 /\
    weightSum figure1Word = 1 /\
    psw figure1Word = [1, 2, 3, 1, -1, 0, 1] /\
    wordMax (psw figure1Word) = 3 /\
    wordMin (psw figure1Word) = -1 /\
    zeroSumNormalize figure1Word figure1Word = [6, 6, 6, -15, -15, 6, 6] /\
    weightSum (zeroSumNormalize figure1Word figure1Word) = 0 := by
  decide

/-- Computational verification of Saarela Example 5: all four words are zero-sum, minimal zero-sum
factorization compresses `x_0` from length `10` to length `5` over `{ab, ba}`, the re-weighted
compressed system `(y_0, y_1, y_2, y_3)` has `max(psw(y_0)) = 2 < 3 = max(psw(y_1^3 y_2^3 y_3^3))`,
and `x_0^k = x_1^k x_2^k x_3^k` holds for `k = 1, 2`, fails at `k = 3`, without commuting. -/
theorem witness_example5 :
    weightSum example5X0 = 0 /\
    zeroSumFactor example5X0 = [[1, -1], [-1, 1], [1, -1], [-1, 1], [1, -1]] /\
    (zeroSumFactor example5X0).length < example5X0.length /\
    weightSum example5Y0 = 0 /\
    wordMax (psw example5Y0) = 2 /\
    wordMax (psw (powerProd example5Ys 3)) = 3 /\
    SatisfiesPowerEq example5X0 example5Xs 1 /\
    SatisfiesPowerEq example5X0 example5Xs 2 /\
    Not (SatisfiesPowerEq example5X0 example5Xs 3) /\
    Not (AllCommute (example5X0 :: example5Xs)) := by
  refine And.intro (by decide)
    (And.intro (by decide)
      (And.intro (by decide)
        (And.intro (by decide)
          (And.intro (by decide)
            (And.intro (by decide)
              (And.intro (And.intro (by omega) (by decide))
                (And.intro (And.intro (by omega) (by decide))
                  (And.intro ?_ ?_))))))))
  . intro h
    have hbad : wordPow example5X0 3 != powerProd example5Xs 3 := by decide
    exact absurd h.2 (bne_iff_ne.mp hbad)
  . intro hcomm
    have hc := hcomm [1, -1, -1, 1] (by simp [example5Xs]) [1, -1] (by simp [example5Xs])
    have hbad : Not (WordsCommute ([1, -1, -1, 1] : List Int) [1, -1]) := by
      unfold WordsCommute
      decide
    exact hbad hc

/-! ## Section 2: Negative Controls -/

/-- Left-hand zero-sum word for the empty-factor-in-`I_1` negative control. -/
def emptyFactorX0 : List Int := [1, -1]

/-- Right-hand tuple `[[1], [], [-1]]` where index `1` (`x_2 = []`) has `s_2 = 1 != 0`. -/
def emptyFactorXs : List (List Int) := [[1], [], [-1]]

/-- Negative control 1 (empty factor in `I_1`): index `1` has `x_2 = []` and `s_2 = 1 != 0`, so
`1 in indexI1 emptyFactorXs` even though `pswScaledPow 1 [] k = []` for every `k : Nat`, showing
why Lemma 7 must use a universal upper bound and dispatch `x = []` explicitly before Eq. (5). -/
theorem neg_control_empty_factor_in_I1 :
    weightSum emptyFactorX0 = 0 /\
    emptyFactorXs.getD 1 [] = [] /\
    prefixWeight emptyFactorXs 1 = 1 /\
    inI0 emptyFactorXs 1 = false /\
    Membership.mem (indexI1 emptyFactorXs) 1 /\
    forall k : Nat, pswScaledPow (prefixWeight emptyFactorXs 1) (emptyFactorXs.getD 1 []) k = [] := by
  refine And.intro (by decide)
    (And.intro (by decide)
      (And.intro (by decide)
        (And.intro (by decide)
          (And.intro (by decide) ?_))))
  intro k
  simp [emptyFactorXs, pswScaledPow, wordPow_nil, pswShift]

/-- Negative control 2 (`k = 0` necessity): `(ababa)^k = (ab)^k a^k (ba)^k` holds for three
distinct natural exponents `k = 0, 1, 2` while failing pairwise commutation. -/
theorem neg_control_k0_noncommuting :
    wordPow sharpnessX0 0 = powerProd sharpnessXs 0 /\
    wordPow sharpnessX0 1 = powerProd sharpnessXs 1 /\
    wordPow sharpnessX0 2 = powerProd sharpnessXs 2 /\
    Not (AllCommute (sharpnessX0 :: sharpnessXs)) :=
  saarela17_k0_counterexample

/-- Negative control 3 (2-exponent sharpness): `(ababa)^k = (ab)^k a^k (ba)^k` holds for two
distinct positive exponents `k = 1, 2`, fails at `k = 3`, and fails pairwise commutation. -/
theorem neg_control_two_exponents_sharp :
    SatisfiesPowerEq sharpnessX0 sharpnessXs 1 /\
    SatisfiesPowerEq sharpnessX0 sharpnessXs 2 /\
    Not (SatisfiesPowerEq sharpnessX0 sharpnessXs 3) /\
    Not (AllCommute (sharpnessX0 :: sharpnessXs)) :=
  saarela17_sharpness_two_exponents

/-- Negative control 4 (non-zero-sum hypothesis in Lemma 8): when all words are zero-sum and
commute (`x_0 = [1, -1, 1, -1]`, `xs = [[1, -1], [1, -1]]`), `psw(x_0^k)` and `psw(x_1^k x_2^k)`
are equal (hence abelian equivalent) for every `k : Nat`, not at most two. -/
theorem neg_control_lemma8_all_zerosum :
    let x0 : List Int := [1, -1, 1, -1]
    let xs : List (List Int) := [[1, -1], [1, -1]]
    weightSum x0 = 0 /\
    (forall x, Membership.mem xs x -> weightSum x = 0) /\
    forall k : Nat, AbelianEquiv (psw (wordPow x0 k)) (psw (powerProd xs k)) := by
  refine And.intro (by decide) (And.intro ?_ ?_)
  . intro x hx
    cases List.mem_cons.mp hx with
    | inl h => subst h; decide
    | inr h =>
      have h2 := List.mem_singleton.mp h
      subst h2; decide
  . intro k
    apply abelianEquiv_of_eq
    apply congrArg psw
    have hpow : wordPow ([1, -1, 1, -1] : List Int) k =
        wordPow ([1, -1] : List Int) k ++ wordPow ([1, -1] : List Int) k := by
      have h2 : ([1, -1, 1, -1] : List Int) = wordPow [1, -1] 2 := rfl
      rw [h2, wordPow_mul, <- wordPow_add]
      have hmul : 2 * k = k + k := by omega
      rw [hmul]
    simpa [powerProd] using hpow

/-! ## Section 3: Unified Capstone Atlas -/

/-- Unified capstone certificate bundling all core prefix-sum laws, Lemmas 3, 4, 6, 7, 8,
Theorem 9 (Conjecture 1), Eq. (3) corollary, boundary cases, common-root and primitive-root
equivalences, concrete paper examples, and all negative controls for Saarela (STACS 2017). -/
structure Saarela17Atlas : Prop where
  -- Fixed-shift injectivity of `psw_r` on integer words.
  psw_shift_inj :
    forall r : Int, forall u v : List Int, pswShift r u = pswShift r v -> u = v
  -- Shift injectivity of `psw_r` on nonempty words.
  psw_shift_param_inj :
    forall w : List Int, w != [] -> forall r1 r2 : Int, pswShift r1 w = pswShift r2 w -> r1 = r2
  -- Concatenation formula for `psw_r`.
  psw_concat :
    forall r : Int, forall u v : List Int,
      pswShift r (u ++ v) = pswShift r u ++ pswShift (r + weightSum u) v
  -- Power formula Eq. (4) for `psw_r(w^k)`.
  psw_pow_eq4 :
    forall r : Int, forall w : List Int, forall k : Nat,
      pswShift r (wordPow w k) =
        (List.range k).flatMap (fun (i : Nat) => pswShift (r + (i : Int) * weightSum w) w)
  -- Power-product formula Eq. (6) for `psw(x_1^k ... x_n^k)`.
  psw_power_prod_eq6 :
    forall xs : List (List Int), forall k : Nat,
      psw (powerProd xs k) =
        (List.range xs.length).flatMap (fun (i : Nat) =>
          pswShift ((k : Int) * prefixWeight xs i) (wordPow (xs.getD i []) k))
  -- Lemma 3: pure-`Int` injective zero-sum normalization.
  lemma3 :
    forall w : List Int,
      exists h : Int -> Int, (forall a b, h a = h b -> a = b) /\ weightSum (w.map h) = 0
  -- Lemma 4: unique factorization of zero-sum words into minimal zero-sum factors.
  lemma4 :
    forall w : List Int, weightSum w = 0 ->
      exists zs : List (List Int),
        wordProd zs = w /\
        (forall z, Membership.mem zs z -> IsMinimalZeroSum z) /\
        (forall zs' : List (List Int), wordProd zs' = w ->
          (forall z, Membership.mem zs' z -> IsMinimalZeroSum z) -> zs' = zs)
  -- Lemma 6: finite-vocabulary pure-`Int` zero-sum compression with strict length decrease.
  lemma6 :
    forall x0 : List Int, forall xs : List (List Int),
      weightSum x0 = 0 ->
      (forall x, Membership.mem xs x -> weightSum x = 0) ->
      Not (IsAllZeros x0) ->
      exists y0 : List Int, exists ys : List (List Int),
        ys.length = xs.length /\
        y0.length < x0.length /\
        (forall k : Nat, wordPow y0 k = powerProd ys k <-> wordPow x0 k = powerProd xs k) /\
        (forall k : Nat, SatisfiesPowerEq y0 ys k <-> SatisfiesPowerEq x0 xs k) /\
        (AllCommute (y0 :: ys) <-> AllCommute (x0 :: xs))
  -- Eq. (5) maximum identity for nonempty words `x` and `k >= 1`.
  lemma7_eq5 :
    forall x : List Int, forall s : Int, forall k : Nat,
      x != [] -> 1 <= k ->
      wordMax (pswScaledPow s x k) =
        if weightSum x <= 0 then (k : Int) * s + wordMax (psw x)
        else (k : Int) * (s + weightSum x) - weightSum x + wordMax (psw x)
  -- Repaired Lemma 7: universal upper bound and explicit empty-word dispatch.
  lemma7 :
    forall x : List Int, forall s a : Int, forall k1 k2 k3 : Nat,
      (weightSum x != 0 \/ s != 0) ->
      1 <= k1 -> k1 < k2 -> k2 < k3 ->
      (forall b, Membership.mem
        (pswScaledPow s x k1 ++ pswScaledPow s x k2 ++ pswScaledPow s x k3) b -> b <= a) ->
      countLetter (pswScaledPow s x k2) a <= countLetter (pswScaledPow s x k1) a
  -- Subtraction-free additive Eq. (8).
  lemma8_eq8 :
    forall x0 : List Int, forall xs : List (List Int), forall k : Nat, forall a : Int,
      weightSum x0 = 0 ->
      AbelianEquiv (psw (wordPow x0 k)) (psw (powerProd xs k)) ->
      k * countLetter (psw x0) a =
        k * ((indexI0 xs).map (fun i => countLetter (psw (xs.getD i [])) a)).sum +
          ((indexI1 xs).map (fun i =>
            countLetter (pswScaledPow (prefixWeight xs i) (xs.getD i []) k) a)).sum
  -- Lemma 8: at most two positive abelian-equivalent exponents when some `x_i` is not zero-sum.
  lemma8 :
    forall x0 : List Int, forall xs : List (List Int), forall k1 k2 k3 : Nat,
      weightSum x0 = 0 ->
      (exists x, Membership.mem xs x /\ weightSum x != 0) ->
      1 <= k1 -> k1 < k2 -> k2 < k3 ->
      AbelianEquiv (psw (wordPow x0 k1)) (psw (powerProd xs k1)) ->
      AbelianEquiv (psw (wordPow x0 k2)) (psw (powerProd xs k2)) ->
      AbelianEquiv (psw (wordPow x0 k3)) (psw (powerProd xs k3)) ->
      False
  -- Theorem 9 / Conjecture 1: three pairwise distinct positive solutions imply commutation.
  theorem9 :
    forall {alpha : Type} [DecidableEq alpha]
      (x0 : List alpha) (xs : List (List alpha)) (k1 k2 k3 : Nat),
      k1 != k2 -> k1 != k3 -> k2 != k3 ->
      SatisfiesPowerEq x0 xs k1 ->
      SatisfiesPowerEq x0 xs k2 ->
      SatisfiesPowerEq x0 xs k3 ->
      AllCommute (x0 :: xs)
  -- Eq. (3) corollary: two distinct exponents `k >= 2` for `(x_1...x_n)^k = x_1^k...x_n^k`.
  eq3_corollary :
    forall {alpha : Type} [DecidableEq alpha]
      (xs : List (List alpha)) (k1 k2 : Nat),
      2 <= k1 -> 2 <= k2 -> k1 != k2 ->
      wordPow (wordProd xs) k1 = powerProd xs k1 ->
      wordPow (wordProd xs) k2 = powerProd xs k2 ->
      AllCommute (wordProd xs :: xs) /\ AllCommute xs
  -- Pairwise commutation equivalence with common root.
  pairwise_common_root :
    forall {alpha : Type} (u v : List alpha),
      WordsCommute u v <->
        exists r : List alpha, exists p q : Nat, u = wordPow r p /\ v = wordPow r q
  -- Tuple commutation equivalence with common primitive root on tuples with a nonempty word.
  tuple_common_primitive_root :
    forall {alpha : Type} (ws : List (List alpha)),
      (exists w0, Membership.mem ws w0 /\ Not (w0 = [])) ->
      (AllCommute ws <->
        exists r : List alpha, IsPrimitive r /\
          forall w, Membership.mem ws w -> exists m : Nat, w = wordPow r m)
  -- Common-root form of Theorem 9.
  theorem9_root :
    forall {alpha : Type} [DecidableEq alpha]
      (x0 : List alpha) (xs : List (List alpha)) (k1 k2 k3 : Nat),
      1 <= k1 -> 1 <= k2 -> 1 <= k3 ->
      k1 != k2 -> k1 != k3 -> k2 != k3 ->
      wordPow x0 k1 = powerProd xs k1 ->
      wordPow x0 k2 = powerProd xs k2 ->
      wordPow x0 k3 = powerProd xs k3 ->
      exists r : List alpha,
        forall w, Membership.mem (x0 :: xs) w -> exists m : Nat, w = wordPow r m
  -- Explicit boundary cases `n = 0`, `n = 1`, and `x_0 = []`.
  boundary_cases :
    (forall {alpha : Type} (x0 : List alpha) (k : Nat),
      1 <= k -> wordPow x0 k = powerProd [] k -> x0 = [] /\ AllCommute [x0]) /\
    (forall {alpha : Type} (x0 x1 : List alpha) (k : Nat),
      1 <= k -> wordPow x0 k = powerProd [x1] k -> x0 = x1 /\ AllCommute [x0, x1]) /\
    (forall {alpha : Type} (xs : List (List alpha)) (k : Nat),
      1 <= k -> wordPow ([] : List alpha) k = powerProd xs k ->
      (forall x, Membership.mem xs x -> x = []) /\ AllCommute ([] :: xs))
  -- Concrete paper examples (Example 2, Figure 1, Example 5).
  paper_examples :
    (psw example2Word = [2, 4, 1, 2, 3, 0] /\ wordMax (psw example2Word) = 4) /\
    (psw figure1Word = [1, 2, 3, 1, -1, 0, 1] /\
      weightSum (zeroSumNormalize figure1Word figure1Word) = 0) /\
    (SatisfiesPowerEq example5X0 example5Xs 1 /\ SatisfiesPowerEq example5X0 example5Xs 2 /\
      Not (SatisfiesPowerEq example5X0 example5Xs 3) /\ Not (AllCommute (example5X0 :: example5Xs)))
  -- Negative control 1: empty factor `x_2 = []` belonging to `I_1`.
  control_empty_I1 :
    emptyFactorXs.getD 1 [] = [] /\ prefixWeight emptyFactorXs 1 = 1 /\
    Membership.mem (indexI1 emptyFactorXs) 1 /\
    forall k : Nat, pswScaledPow (prefixWeight emptyFactorXs 1) (emptyFactorXs.getD 1 []) k = []
  -- Negative controls 2 and 3: `k = 0` counterexample and 2-exponent sharpness.
  control_sharpness_and_k0 :
    wordPow sharpnessX0 0 = powerProd sharpnessXs 0 /\
    SatisfiesPowerEq sharpnessX0 sharpnessXs 1 /\
    SatisfiesPowerEq sharpnessX0 sharpnessXs 2 /\
    Not (SatisfiesPowerEq sharpnessX0 sharpnessXs 3) /\
    Not (AllCommute (sharpnessX0 :: sharpnessXs))
  -- Negative control 4: all-zero-sum commuting tuple satisfies Lemma 8's abelian equation for all `k`.
  control_lemma8_zerosum :
    forall k : Nat,
      AbelianEquiv
        (psw (wordPow ([1, -1, 1, -1] : List Int) k))
        (psw (powerProd ([[1, -1], [1, -1]] : List (List Int)) k))

/-- Master capstone theorem inhabiting `Saarela17Atlas`. -/
theorem saarela17_atlas : Saarela17Atlas :=
  { psw_shift_inj := pswShift_injective
    psw_shift_param_inj := pswShift_shift_injective
    psw_concat := pswShift_append
    psw_pow_eq4 := pswShift_wordPow
    psw_power_prod_eq6 := psw_powerProd
    lemma3 := lemma3_zeroSum_isomorphism
    lemma4 := lemma4_zeroSum_free_monoid
    lemma6 := lemma6_zeroSum_compression
    lemma7_eq5 := lemma7_eq5_wordMax
    lemma7 := lemma7_count_ge
    lemma8_eq8 := lemma8_eq8_additive
    lemma8 := lemma8_at_most_two_abelian
    theorem9 := fun x0 xs k1 k2 k3 h12 h13 h23 s1 s2 s3 =>
      theorem9_conjecture1 x0 xs k1 k2 k3 h12 h13 h23 s1 s2 s3
    eq3_corollary := fun xs k1 k2 hk1 hk2 hne e1 e2 =>
      theorem9_eq3_corollary xs k1 k2 hk1 hk2 hne e1 e2
    pairwise_common_root := fun u v => wordsCommute_iff_common_root u v
    tuple_common_primitive_root := fun ws hne => allCommute_iff_common_primitive_root ws hne
    theorem9_root := fun x0 xs k1 k2 k3 hk1 hk2 hk3 h12 h13 h23 e1 e2 e3 =>
      theorem9_common_root x0 xs k1 k2 k3 hk1 hk2 hk3 h12 h13 h23 e1 e2 e3
    boundary_cases :=
      And.intro (fun x0 k hk heq => theorem9_boundary_n0 x0 k hk heq)
        (And.intro (fun x0 x1 k hk heq => theorem9_boundary_n1 x0 x1 k hk heq)
          (fun xs k hk heq => theorem9_boundary_x0_empty xs k hk heq))
    paper_examples :=
      And.intro (And.intro witness_example2.2.2.1 witness_example2.2.2.2.1)
        (And.intro (And.intro witness_figure1_and_lemma3.2.2.1 witness_figure1_and_lemma3.2.2.2.2.2.2)
          (And.intro witness_example5.2.2.2.2.2.2.1
            (And.intro witness_example5.2.2.2.2.2.2.2.1
              (And.intro witness_example5.2.2.2.2.2.2.2.2.1 witness_example5.2.2.2.2.2.2.2.2.2))))
    control_empty_I1 :=
      And.intro neg_control_empty_factor_in_I1.2.1
        (And.intro neg_control_empty_factor_in_I1.2.2.1
          (And.intro neg_control_empty_factor_in_I1.2.2.2.2.1
            neg_control_empty_factor_in_I1.2.2.2.2.2))
    control_sharpness_and_k0 :=
      And.intro neg_control_k0_noncommuting.1
        (And.intro neg_control_two_exponents_sharp.1
          (And.intro neg_control_two_exponents_sharp.2.1
            (And.intro neg_control_two_exponents_sharp.2.2.1
              neg_control_two_exponents_sharp.2.2.2)))
    control_lemma8_zerosum := neg_control_lemma8_all_zerosum.2.2 }

end PNP.Saarela17WordEquationsPowerProductAtlas
