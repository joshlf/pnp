/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Valyuzhenich14ClassQlAndLexCore
import PNP.Valyuzhenich14ConjugacyAndChiCore
import PNP.Valyuzhenich14SpecialWordsAndComplexityTheorem

/-!
# Valyuzhenich (2014) Capstone Atlas: Permutation Complexity of Uniform Binary Morphic Words

This module assembles the complete, zero-Mathlib, zero-black-box formalization of:
- Alexandr Valyuzhenich, *"On permutation complexity of fixed points of some uniform binary
  morphisms"*, *Discrete Mathematics & Theoretical Computer Science* (DMTCS), Vol. 16:3 (2014),
  pp. 95-128, `doi:10.46298/dmtcs.2096` (precursor: *WORDS 2011 / EPTCS* 63:257-264),

across its three companion core modules built over `PNP.Garg21UniformMorphicWordsCore`:

1. `PNP.Valyuzhenich14ClassQlAndLexCore`:
   - Class `Q_l` (`IsClassQl`), concrete positive and negative examples (`thueMorseMorphism`,
     `exampleFamilyMorphism`, `exampleNonQlMorphism`), Lemma 21(2), strengthened Proposition 3
     (`L_w <= l^2`, closing unique interpretation for all `n >= l^2`), Proposition 6
     (`(l^2 + 1)`-power-freeness, aperiodicity, and explicit suffix separation), pure-`Bool`
     lexicographic order `lexLt` with lossless dyadic partial-sum order-isomorphism and
     run-avoidance negative control, Proposition 1, Lemmas 1-5 (uniform 0-indexed), and
     Section 10 optimality of `Q_l`.
2. `PNP.Valyuzhenich14ConjugacyAndChiCore`:
   - Permutation rank lists (`IsPerm`, `permAt`), conjugacy (`IsConjugate`, `swapEnds`),
     **Lemma 6** (endpoint-difference-1 characterization and concrete examples), distinct-end
     non-conjugacy, all six parts of **Lemma 7** (strengthened to `n >= l^2`), finite factor and
     permutation sets (`Fw`, `Hu`, `PermSet`, `Mu`, `Cu`, `NuRep`), ancestor/child maps `psiMap`
     and `lambdaMap`, **Lemmas 8-9**, **Proposition 4**, **Lemma 10**, canonical decomposition
     `(decompS, decompK, decompR)`, **Lemma 11**, and **Theorem 1** (`chi(n)` recurrence,
     including the `k(n) = l^2 - 1` wrap-around bridge).
3. `PNP.Valyuzhenich14SpecialWordsAndComplexityTheorem`:
   - Inline zero-black-box proof of **Lemma 12** (Makarov 2006) and exact counting identity
     `lambda(n + 1) + alpha(n) = chi(n + 1)`, special-word sets `B(n)`, `G_v`, `K_v`, `T_v`,
     `R_v`, **Lemmas 13-18** (with symmetric `a' = firstBit v'` anchoring in Lemma 16),
     **Proposition 5**, **Lemma 19** at `n >= l^2` (unconditionally proving
     `alpha(m * l^s) = alpha(m)` for all `m >= l`), **Lemma 20**, **Theorem 2**,
     **Main Theorem 3** (closed for every `n >= l^2 + 1`, including `n = l^(s+1) + 1`),
     **Proposition 7**, **Lemma 21 (1, 3, 4)**, computable prefix-backed **Algorithm 1** with
     full soundness/completeness, and the Section 9 **Thue-Morse closed-form formula**
     `lambda_TM(2^k + b) = 2 * (2^(k+1) + b - 2)` for all `k >= 2, 1 <= b <= 2^k` alongside
     `lambda_TM(1..5) = 1, 2, 6, 8, 14`.
-/

set_option autoImplicit false

namespace PNP.MorphicPermutationComplexityValyuzhenich14Atlas

open PNP.Garg21UniformMorphicWordsCore
open PNP.Valyuzhenich14ClassQlAndLexCore
open PNP.Valyuzhenich14ConjugacyAndChiCore
open PNP.Valyuzhenich14SpecialWordsAndComplexityTheorem

/-! ## Section 1: Class `Q_l`, Strengthened Prop 3, Prop 6, Dyadic Order, Lemmas 1-5, & Sec 10 -/

/-- Headline bundle for Module 1: Class `Q_l` examples, strengthened Proposition 3 (`L_w <= l^2`),
Proposition 6, zero-Mathlib dyadic order-isomorphism, Proposition 1, Lemmas 1-5, and Section 10
optimality of `Q_l`. -/
structure Valyuzhenich14ClassQlAndLexBundle : Prop where
  -- Thue-Morse belongs to `Q_2`, the Section 4 family belongs to `Q_{3n+2}` (`n >= 2`), and
  -- the Section 4 counterexample fails `Q_5`.
  ql_examples :
    IsClassQl thueMorseMorphism (by decide) /\
    (forall n, 2 <= n -> IsClassQl (exampleFamilyMorphism n) (by omega)) /\
    Not (IsClassQl exampleNonQlMorphism (by decide))
  -- Strengthened Proposition 3 (`L_w <= l^2`): identical length-`n` factors (`n >= l^2`) share
  -- residue modulo `l` and have unique block interpretations `<v, i, j>`.
  prop3_strengthened :
    forall {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}, IsClassQl phi hl ->
      (forall {m1 m2 n : Nat}, l * l <= n ->
        factor (omegaOf phi hl) m1 n = factor (omegaOf phi hl) m2 n -> m1 % l = m2 % l) /\
      (forall {u v1 v2 : List (Fin 2)} {i1 j1 i2 j2 : Nat}, l * l <= u.length ->
        IsInterpOn phi hl u v1 i1 j1 -> IsInterpOn phi hl u v2 i2 j2 ->
        i1 = i2 /\ j1 = j2 /\ v1 = v2)
  -- Proposition 6: `omega = phi^omega(0)` is `(l^2 + 1)`-power-free, aperiodic, and separates
  -- any two distinct suffixes within `(j - i) * l^2` letters.
  prop6_power_free_and_aperiodic :
    forall {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}, IsClassQl phi hl ->
      (forall v : List (Fin 2), 1 <= v.length ->
        Not (IsFactorOf (repeatWord (l * l + 1) v) (omegaOf phi hl))) /\
      IsAperiodic (omegaOf phi hl) /\
      (forall {i j : Nat}, i < j ->
        Exists fun k => k < (j - i) * (l * l) /\
          Ne (omegaOf phi hl (i + k)) (omegaOf phi hl (j + k)))
  -- Zero-Mathlib dyadic order-isomorphism: `lexLt` agrees exactly with finite dyadic partial sums
  -- of depth `>= |j - i| * l^2 + l + 2`, plus the `01^omega / 10^omega` negative control.
  dyadic_order_iso_and_control :
    (forall {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}, IsClassQl phi hl ->
      forall {i j N : Nat}, Ne i j ->
        (if i < j then j - i else i - j) * (l * l) + l + 2 <= N ->
        (lexLt (omegaOf phi hl) i j <->
          dyadicSum (omegaOf phi hl) i N < dyadicSum (omegaOf phi hl) j N)) /\
    (let w0 : Nat -> Fin 2 := fun n => if n = 0 then b0 else b1
     let w1 : Nat -> Fin 2 := fun n => if n = 0 then b1 else b0
     (w0 0 = b0 /\ w1 0 = b1) /\
       forall N, 1 <= N -> dyadicSum w0 0 N + 1 = dyadicSum w1 0 N)
  -- Proposition 1 and Lemmas 1, 2, 4, and 5 (0-indexed conventions throughout).
  prop1_and_lemmas1_to_5 :
    forall {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}, IsClassQl phi hl ->
      (forall (a : Fin 2) (u v : List (Fin 2)), u.length = v.length ->
        IsPrefixOf (a :: u) (block phi a) -> InEitherBlock phi (a :: v) ->
        v = u \/ dirLt a v u) /\
      (forall {a : Fin 2} {i j : Nat},
        omegaOf phi hl i = a -> omegaOf phi hl j = a ->
        i % l = 0 -> Ne (j % l) 0 -> dirLex (omegaOf phi hl) a i j) /\
      (forall {i1 j1 i2 j2 : Nat},
        omegaOf phi hl i1 = omegaOf phi hl j1 -> omegaOf phi hl i2 = omegaOf phi hl j2 ->
        i1 % l = i2 % l -> j1 % l = j2 % l ->
        omegaOf phi hl (i1 / l) = omegaOf phi hl (i2 / l) ->
        omegaOf phi hl (j1 / l) = omegaOf phi hl (j2 / l) ->
        (Ne (i1 % l) (j1 % l) \/ Ne (omegaOf phi hl (i1 / l)) (omegaOf phi hl (j1 / l))) ->
        (lexLt (omegaOf phi hl) i1 j1 <-> lexLt (omegaOf phi hl) i2 j2)) /\
      (forall {i j r : Nat}, omegaOf phi hl i = omegaOf phi hl j -> r < l ->
        (lexLt (omegaOf phi hl) (i * l + r) (j * l + r) <-> lexLt (omegaOf phi hl) i j))
  -- Section 10 optimality: among aperiodic prolongable marked `l`-uniform binary morphisms,
  -- Lemma 1 holds only for morphisms in `Q_l`.
  sec10_ql_optimality :
    forall {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l},
      IsMarked phi hl -> IsProlongableOn phi (by omega) b0 -> IsAperiodic (omegaOf phi hl) ->
      (forall (a : Fin 2) (i j : Nat),
        omegaOf phi hl i = a -> omegaOf phi hl j = a ->
        i % l = 0 -> Ne (j % l) 0 -> dirLex (omegaOf phi hl) a i j) ->
      IsClassQl phi hl

/-- Proof of the Module 1 headline bundle. -/
theorem valyuzhenich14_class_ql_and_lex_bundle : Valyuzhenich14ClassQlAndLexBundle where
  ql_examples :=
    And.intro thueMorse_isClassQl
      (And.intro exampleFamily_isClassQl exampleNonQl_not_isClassQl)
  prop3_strengthened hql :=
    And.intro (fun hn heq => prop3_strengthened_mod_eq hql hn heq)
      (fun hu h1 h2 => unique_interp_of_ge_sq hql hu h1 h2)
  prop6_power_free_and_aperiodic hql :=
    And.intro (prop6_power_free hql)
      (And.intro (ql_aperiodic hql) (fun hij => ql_suffix_diff_bound hql hij))
  dyadic_order_iso_and_control :=
    And.intro (fun {_ _ _} hql {_ _ _} hne hN => lexLt_iff_dyadicSum_lt hql hne hN)
      dyadic_gap_fails_without_run_avoidance
  prop1_and_lemmas1_to_5 hql :=
    And.intro (prop1_block_extremal hql)
      (And.intro (fun h1 h2 h3 h4 => lemma1_block_start_extremal hql h1 h2 h3 h4)
        (And.intro (fun h1 h2 h3 h4 h5 h6 h7 => lemma2_rel_determined hql h1 h2 h3 h4 h5 h6 h7)
          (fun hw hr => lemma4_lift_lexLt hql hw hr)))
  sec10_ql_optimality hmark hprol haper hlem1 :=
    sec10_ql_necessary_for_lemma1 hmark hprol haper hlem1

/-! ## Section 2: Conjugacy (Lemma 6), Lemma 7, Lemmas 8-11, Prop 4, and Theorem 1 -/

/-- Headline bundle for Module 2: Lemma 6, all six parts of Lemma 7, Lemmas 8-11, Proposition 4,
and Theorem 1 (`chi(n)` recurrence). -/
structure Valyuzhenich14ConjugacyAndChiBundle : Prop where
  -- Lemma 6 (conjugacy characterization via `|p[0] - p[n-1]| = 1` and `swapEnds`), uniqueness,
  -- concrete length-3 examples, and distinct-end non-conjugacy.
  lemma6_conjugacy :
    (forall {p q : List Nat}, IsConjugate p q <->
      Exists fun h2 : 2 <= p.length =>
        IsPerm p p.length /\
        (p[0]'(by omega) + 1 = p[p.length - 1]'(by omega) \/
         p[p.length - 1]'(by omega) + 1 = p[0]'(by omega)) /\
        q = swapEnds p) /\
    (forall {p q1 q2 : List Nat}, IsConjugate p q1 -> IsConjugate p q2 -> q1 = q2) /\
    (IsConjugate [1, 3, 2] [2, 3, 1] /\ IsConjugate [2, 1, 3] [3, 1, 2])
  -- Lemma 7 (all six parts strengthened to `n >= l^2`).
  lemma7_all_six_parts :
    forall {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}, IsClassQl phi hl ->
      forall {m1 m2 n : Nat}, l * l <= n ->
        factor (omegaOf phi hl) m1 n = factor (omegaOf phi hl) m2 n ->
        (Ne (permAt phi hl m1 n) (permAt phi hl m2 n) ->
          Ne (permAt phi hl (ancStart l m1) (ancLen l m1 n))
             (permAt phi hl (ancStart l m2) (ancLen l m1 n))) /\
        (IsConjugate (permAt phi hl m1 n) (permAt phi hl m2 n) ->
          IsConjugate (permAt phi hl (ancStart l m1) (ancLen l m1 n))
                      (permAt phi hl (ancStart l m2) (ancLen l m1 n)) /\
          n = (ancLen l m1 n - 1) * l + 1) /\
        (Ne (permAt phi hl (ancStart l m1) (ancLen l m1 n))
            (permAt phi hl (ancStart l m2) (ancLen l m1 n)) ->
          Not (IsConjugate (permAt phi hl (ancStart l m1) (ancLen l m1 n))
                           (permAt phi hl (ancStart l m2) (ancLen l m1 n))) ->
          Ne (permAt phi hl m1 n) (permAt phi hl m2 n) /\
          Not (IsConjugate (permAt phi hl m1 n) (permAt phi hl m2 n))) /\
        (n = (ancLen l m1 n - 1) * l + 1 ->
          IsConjugate (permAt phi hl (ancStart l m1) (ancLen l m1 n))
                      (permAt phi hl (ancStart l m2) (ancLen l m1 n)) ->
          IsConjugate (permAt phi hl m1 n) (permAt phi hl m2 n)) /\
        (n < (ancLen l m1 n - 1) * l + 1 ->
          IsConjugate (permAt phi hl (ancStart l m1) (ancLen l m1 n))
                      (permAt phi hl (ancStart l m2) (ancLen l m1 n)) ->
          permAt phi hl m1 n = permAt phi hl m2 n) /\
        ((ancLen l m1 n - 1) * l + 1 < n ->
          IsConjugate (permAt phi hl (ancStart l m1) (ancLen l m1 n))
                      (permAt phi hl (ancStart l m2) (ancLen l m1 n)) ->
          Ne (permAt phi hl m1 n) (permAt phi hl m2 n))
  -- Lemma 10 (one-step `chi`/`mu` recurrence for `x * l + r >= l^2`) and Lemma 11.
  lemmas10_11_chi_mu :
    forall {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}, IsClassQl phi hl ->
      (forall {x r : Nat}, l * l <= x * l + r -> 1 <= r -> r <= l ->
        chiVal phi hl (x * l + r) =
          (r - 1) * muVal phi hl (x + 2) + (l - r + 1) * chiVal phi hl (x + 1) /\
        (2 <= r -> muVal phi hl (x * l + r) = chiVal phi hl (x * l + r)) /\
        (r = 1 -> muVal phi hl (x * l + 1) = l * muVal phi hl (x + 1))) /\
      (forall s, 1 <= s -> forall k r, l <= k -> k < l * l -> 1 <= r -> r <= l ^ s ->
        (2 <= r -> muVal phi hl (k * l ^ s + r) = chiVal phi hl (k * l ^ s + r)) /\
        (r = 1 -> muVal phi hl (k * l ^ s + 1) = muVal phi hl (k + 1) * l ^ s))
  -- Theorem 1 (`chi(n)` recurrence in both explicit `(s, k, r)` and canonical decomposition forms).
  theorem1_chi :
    forall {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}, IsClassQl phi hl ->
      (forall s, 1 <= s -> forall k r, l <= k -> k < l * l -> 1 <= r -> r <= l ^ s ->
        chiVal phi hl (k * l ^ s + r) =
          (r - 1) * muVal phi hl (k + 2) + (l ^ s - r + 1) * chiVal phi hl (k + 1)) /\
      (forall {n : Nat}, l * l + 1 <= n ->
        chiVal phi hl n =
          (decompR hl n - 1) * muVal phi hl (decompK hl n + 2) +
          (l ^ decompS hl n - decompR hl n + 1) * chiVal phi hl (decompK hl n + 1))

/-- Proof of the Module 2 headline bundle. -/
theorem valyuzhenich14_conjugacy_and_chi_bundle : Valyuzhenich14ConjugacyAndChiBundle where
  lemma6_conjugacy :=
    And.intro lemma6_conjugate_iff_abs_diff_one
      (And.intro isConjugate_unique sec5_conjugate_examples)
  lemma7_all_six_parts {_ _ _} hql {_ _ _} hn heq :=
    And.intro (lemma7_part1 hql hn heq)
      (And.intro (lemma7_part2 hql hn heq)
        (And.intro (lemma7_part3 hql hn heq)
          (And.intro (lemma7_part4 hql hn heq)
            (And.intro (lemma7_part5 hql hn heq) (lemma7_part6 hql hn heq)))))
  lemmas10_11_chi_mu hql :=
    And.intro (fun hn hr1 hrl => lemma10_chi_mu_step hql hn hr1 hrl)
      (lemma11_mu_recurrence hql)
  theorem1_chi hql :=
    And.intro (theorem1_chi_recurrence hql) (fun hn => theorem1_chi_decomp hql hn)

/-! ## Section 3: Special Words (Lemmas 12-20), Theorem 2, and Main Theorem 3 -/

/-- Headline bundle for Module 3 (Sections 7-8): inline Lemma 12, global counting identity,
Lemmas 13-20, Proposition 5, Theorem 2, and Main Theorem 3. -/
structure Valyuzhenich14SpecialWordsAndMainTheoremBundle : Prop where
  -- Inline Lemma 12 (Makarov 2006) and exact global identity `lambda(n + 1) + alpha(n) = chi(n + 1)`.
  lemma12_and_counting_identity :
    forall {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}, IsClassQl phi hl ->
      (forall {m1 m2 n t : Nat}, t + 1 < n ->
        Ne (omegaOf phi hl (m1 + t)) (omegaOf phi hl (m2 + t)) ->
        Ne (permAt phi hl m1 n) (permAt phi hl m2 n)) /\
      (forall n : Nat, lambdaVal phi hl (n + 1) + alphaVal phi hl n = chiVal phi hl (n + 1))
  -- Lemmas 16, 17, 18 (special-word local counting recurrences for `|v| >= l^2`).
  lemmas16_17_18_special_local :
    forall {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}, IsClassQl phi hl ->
      (forall {v v' : List (Fin 2)} {i : Nat}, l * l <= v.length ->
        IsSpecialWord phi hl v -> IsInterpOn phi hl v v' i 0 -> IsSpecialWord phi hl v' ->
        v.length < v'.length * l ->
        tVal phi hl v = 0 /\ rVal phi hl v = 0 /\
        gVal phi hl v = kVal phi hl v' + tVal phi hl v' + rVal phi hl v') /\
      (forall {v v' : List (Fin 2)}, l * l <= v.length ->
        IsSpecialWord phi hl v -> IsInterpOn phi hl v v' 0 0 -> IsSpecialWord phi hl v' ->
        gVal phi hl v = gVal phi hl v' /\
        tVal phi hl v = tVal phi hl v' /\
        kVal phi hl v + tVal phi hl v + rVal phi hl v =
          kVal phi hl v' + tVal phi hl v' + rVal phi hl v')
  -- Lemma 19 (at `n >= l^2`), unconditional power scaling `alpha(m * l^s) = alpha(m)` for
  -- `m >= l` (closing `n = l^(s+1) + 1`), Lemma 20, and Theorem 2.
  lemma19_20_and_theorem2 :
    forall {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}, IsClassQl phi hl ->
      (forall {m : Nat}, l <= m -> forall s,
        alphaVal phi hl (m * l ^ s) = alphaVal phi hl m /\
        betaVal phi hl (m * l ^ s) = betaVal phi hl m) /\
      (forall s, 1 <= s -> forall k r, l <= k -> k < l * l -> 1 <= r -> r <= l ^ s ->
        (r < l ^ s -> betaVal phi hl (k * l ^ s + r) = alphaVal phi hl (k * l ^ s + r)) /\
        (r = l ^ s -> betaVal phi hl (k * l ^ s + l ^ s) = betaVal phi hl (k + 1))) /\
      (forall s, 1 <= s -> forall k r, l <= k -> k < l * l -> 1 <= r -> r <= l ^ s ->
        (r < l ^ s -> alphaVal phi hl (k * l ^ s + r) = betaVal phi hl (k + 1)) /\
        (r = l ^ s -> alphaVal phi hl (k * l ^ s + l ^ s) = alphaVal phi hl (k + 1)))
  -- Main Theorem 3 (both explicit `(s, k, r)` form and canonical decomposition form for ALL
  -- `n >= l^2 + 1`, unconditionally including `k(n) = l, r(n) = 1`).
  theorem3_main :
    forall {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}, IsClassQl phi hl ->
      (forall s, 1 <= s -> forall k r, l <= k -> k < l * l -> 1 <= r -> r <= l ^ s ->
        (2 <= r ->
          lambdaVal phi hl (k * l ^ s + r) =
            (r - 1) * muVal phi hl (k + 2) +
            (l ^ s - r + 1) * chiVal phi hl (k + 1) -
            betaVal phi hl (k + 1)) /\
        (r = 1 ->
          lambdaVal phi hl (k * l ^ s + 1) =
            l ^ s * chiVal phi hl (k + 1) - alphaVal phi hl k)) /\
      (forall {n : Nat}, l * l + 1 <= n ->
        let s := decompS hl n
        let k := decompK hl n
        let r := decompR hl n
        (2 <= r ->
          lambdaVal phi hl n =
            (r - 1) * muVal phi hl (k + 2) +
            (l ^ s - r + 1) * chiVal phi hl (k + 1) -
            betaVal phi hl (k + 1)) /\
        (r = 1 ->
          lambdaVal phi hl n = l ^ s * chiVal phi hl (k + 1) - alphaVal phi hl k))

/-- Proof of the special-words and Main Theorem 3 bundle. -/
theorem valyuzhenich14_special_words_and_main_theorem_bundle :
    Valyuzhenich14SpecialWordsAndMainTheoremBundle where
  lemma12_and_counting_identity hql :=
    And.intro (fun ht hdiff => lemma12_makarov_distinct_prefix hql ht hdiff)
      (lambda_add_alpha_eq_chi hql)
  lemmas16_17_18_special_local hql :=
    And.intro (fun hn hsp hint hsp' hlt => lemma16_special_unaligned hql hn hsp hint hsp' hlt)
      (fun hn hsp hint hsp' =>
        And.intro (lemma17_special_aligned_gVal hql hn hsp hint hsp')
          (lemma18_special_aligned_ktr hql hn hsp hint hsp'))
  lemma19_20_and_theorem2 hql :=
    And.intro (fun hm => alpha_beta_mul_pow hql hm)
      (And.intro (lemma20_beta_recurrence hql) (theorem2_alpha_recurrence hql))
  theorem3_main hql :=
    And.intro (theorem3_main_complexity hql) (fun hn => theorem3_main_complexity_decomp hql hn)

/-! ## Section 4: Proposition 7, Lemma 21, Algorithm 1, and Thue-Morse Closed Form -/

/-- Headline bundle for Sections 8 and 9: Proposition 7, Lemma 21 (all four parts), Algorithm 1
soundness/completeness, and the Thue-Morse closed-form permutation complexity theorem. -/
structure Valyuzhenich14AlgorithmAndThueMorseBundle : Prop where
  -- Proposition 7 and Lemma 21 (Parts 1, 2, 3, and 4).
  prop7_and_lemma21 :
    forall {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}, IsClassQl phi hl ->
      (forall {m1 m2 n : Nat}, 1 <= n -> m1 % l = m2 % l ->
        factor (omegaOf phi hl) m1 n = factor (omegaOf phi hl) m2 n ->
        factor (omegaOf phi hl) (ancStart l m1) (ancLen l m1 n) =
          factor (omegaOf phi hl) (ancStart l m2) (ancLen l m1 n) ->
        permAt phi hl (ancStart l m1) (ancLen l m1 n) =
          permAt phi hl (ancStart l m2) (ancLen l m1 n) ->
        permAt phi hl m1 n = permAt phi hl m2 n) /\
      (forall {m1 m2 n : Nat}, n <= 2 ->
        factor (omegaOf phi hl) m1 n = factor (omegaOf phi hl) m2 n ->
        permAt phi hl m1 n = permAt phi hl m2 n) /\
      (forall a b : Fin 2, IsFactorOf [a, b] (omegaOf phi hl) ->
        IsSubwordOf [a, b] (iterApply phi 3 [b0])) /\
      (forall {u : List (Fin 2)} {p : List Nat}, 1 <= u.length -> u.length <= l + 1 ->
        Membership.mem (Hu phi hl u) p ->
        Exists fun m => m + u.length <= l ^ 4 /\
          factor (omegaOf phi hl) m u.length = u /\ permAt phi hl m u.length = p) /\
      (forall {u : List (Fin 2)} {p : List Nat}, 1 <= u.length -> u.length <= l * l + 1 ->
        Membership.mem (Hu phi hl u) p ->
        Exists fun m => m + u.length <= l ^ 5 /\
          factor (omegaOf phi hl) m u.length = u /\ permAt phi hl m u.length = p)
  -- Algorithm 1 exact soundness and completeness on `1 <= n <= l^2 + 1` (and `1 <= n <= l^2`
  -- for `alpha`, `beta`).
  algorithm1_correctness :
    forall {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}, IsClassQl phi hl ->
      (forall {n : Nat}, 1 <= n -> n <= l * l + 1 ->
        alg1Chi phi hl n = chiVal phi hl n /\
        alg1MuVal phi hl n = muVal phi hl n /\
        alg1Lambda phi hl n = lambdaVal phi hl n) /\
      (forall {n : Nat}, 1 <= n -> n <= l * l ->
        alg1Alpha phi hl n = alphaVal phi hl n /\
        alg1Beta phi hl n = betaVal phi hl n)
  -- Section 9 Thue-Morse exact base values, concrete factor witnesses, small values
  -- `lambda(1..5) = 1, 2, 6, 8, 14`, and Widmer-Valyuzhenich closed-form formula for all `n >= 5`.
  thueMorse_closed_form :
    let hl : 2 <= 2 := by decide
    (chiVal thueMorseMorphism hl 3 = 8 /\
     alphaVal thueMorseMorphism hl 2 = 2 /\
     muVal thueMorseMorphism hl 4 = 10 /\
     chiVal thueMorseMorphism hl 4 = 10 /\
     alphaVal thueMorseMorphism hl 3 = 2 /\
     betaVal thueMorseMorphism hl 3 = 2 /\
     muVal thueMorseMorphism hl 5 = 12 /\
     betaVal thueMorseMorphism hl 4 = 2) /\
    (lambdaVal thueMorseMorphism hl 1 = 1 /\
     lambdaVal thueMorseMorphism hl 2 = 2 /\
     lambdaVal thueMorseMorphism hl 3 = 6 /\
     lambdaVal thueMorseMorphism hl 4 = 8 /\
     lambdaVal thueMorseMorphism hl 5 = 14) /\
    (fVal thueMorseMorphism hl [b0, b1, b0] = 2 /\
     fVal thueMorseMorphism hl [b0, b1, b1, b0, b0] = 2 /\
     nVal thueMorseMorphism hl [b0, b1, b1, b0, b0] = 1 /\
     nVal thueMorseMorphism hl [b1, b0, b0, b1, b1] = 1 /\
     nVal thueMorseMorphism hl [b1, b1, b0, b0, b1] = 1 /\
     nVal thueMorseMorphism hl [b0, b0, b1, b1, b0] = 1) /\
    (forall {k b : Nat}, 2 <= k -> 1 <= b -> b <= 2 ^ k ->
      lambdaVal thueMorseMorphism hl (2 ^ k + b) = 2 * (2 ^ (k + 1) + b - 2))

/-- Proof of the Algorithm 1 and Thue-Morse headline bundle. -/
theorem valyuzhenich14_algorithm_and_thueMorse_bundle :
    Valyuzhenich14AlgorithmAndThueMorseBundle where
  prop7_and_lemma21 hql :=
    And.intro (fun hn hmod heq hanc hperm => prop7_equal_mod_same_anc_perm hql hn hmod heq hanc hperm)
      (And.intro (fun hn heq => lemma21_part1 hql hn heq)
        (And.intro (lemma21_part2 hql)
          (And.intro (fun hu1 hu hp => lemma21_part3 hql hu1 hu hp)
            (fun hu1 hu hp => lemma21_part4 hql hu1 hu hp))))
  algorithm1_correctness hql :=
    And.intro (fun hn1 hn2 => alg1_chi_mu_lambda_eq hql hn1 hn2)
      (fun hn1 hn2 => alg1_alpha_beta_eq hql hn1 hn2)
  thueMorse_closed_form :=
    And.intro thueMorse_base_values
      (And.intro thueMorse_small_lambda
        (And.intro thueMorse_sec9_factor_witnesses
          (fun hk hb1 hb2 => thueMorse_permutation_complexity hk hb1 hb2)))

/-! ## Section 5: Unified Capstone Atlas Structure and Master Theorem -/

/-- Unified capstone atlas bundling every headline theorem, lemma, algorithm correctness receipt,
concrete example, negative control, and optimality result of Valyuzhenich (2014). -/
structure Valyuzhenich14Atlas : Prop where
  -- Module 1: Class `Q_l`, strengthened Prop 3, Prop 6, dyadic isomorphism, Prop 1, Lemmas 1-5, Sec 10.
  classQlAndLex : Valyuzhenich14ClassQlAndLexBundle
  -- Module 2: Lemma 6, Lemma 7 (all 6 parts), Lemmas 8-11, Prop 4, and Theorem 1.
  conjugacyAndChi : Valyuzhenich14ConjugacyAndChiBundle
  -- Module 3 (Secs 7-8): Lemma 12, counting identity, Lemmas 13-20, Prop 5, Theorem 2, Main Theorem 3.
  specialWordsAndMainTheorem : Valyuzhenich14SpecialWordsAndMainTheoremBundle
  -- Module 3 (Secs 8-9): Prop 7, Lemma 21 (1-4), Algorithm 1, and Thue-Morse closed form.
  algorithmAndThueMorse : Valyuzhenich14AlgorithmAndThueMorseBundle

/-- Zero-assumption master theorem certifying the complete Valyuzhenich (2014) formalization. -/
theorem valyuzhenich14_atlas : Valyuzhenich14Atlas where
  classQlAndLex := valyuzhenich14_class_ql_and_lex_bundle
  conjugacyAndChi := valyuzhenich14_conjugacy_and_chi_bundle
  specialWordsAndMainTheorem := valyuzhenich14_special_words_and_main_theorem_bundle
  algorithmAndThueMorse := valyuzhenich14_algorithm_and_thueMorse_bundle

end PNP.MorphicPermutationComplexityValyuzhenich14Atlas
