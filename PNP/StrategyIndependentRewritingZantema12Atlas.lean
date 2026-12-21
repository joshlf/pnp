/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80AbstractRewritingCore
import PNP.SaitoHirokawa24TermsAndSemLabCore
import PNP.Zantema12DistinctDiamondCore
import PNP.Zantema12OrthogonalTRSCore
import PNP.Zantema12BinaryArithmeticTheorem

/-!
# Zantema (2012) Capstone Atlas: Strategy Independent Reduction Lengths in Rewriting and Binary Arithmetic

This module assembles the complete, self-contained formalization of Hans Zantema,
*"Strategy Independent Reduction Lengths in Rewriting and Binary Arithmetic"*
(*WRS 2011 / EPTCS* Vol. 82, pp. 69-76, 2012, `doi:10.4204/EPTCS.82.5`,
`arXiv:1204.5545`) across its three companion core modules:

1. `PNP.Zantema12DistinctDiamondCore`: exact-length reductions `StepsN`, distinct-peak
   diamond (`DistinctDiamond`, Zantema's `WCR^1`), **Lemma 1** (unique normal forms,
   confluence, uniform reduction length, exact reduct distances, and `WN -> SN`), closed-subset
   localization, and separation witnesses contrasting `DistinctDiamond` against reflexive-target
   `Diamond`, convergent non-uniform ARS (`ForkARS`), and weakly normalizing non-terminating ARS
   (`CycleExitARS`).
2. `PNP.Zantema12OrthogonalTRSCore`: two-hole context peak decomposition, standard orthogonal
   TRSs (`IsOrthogonal`), variable-preserving rules (`IsVarPreserving`), **Lemma 2**,
   **Theorem 3** (basic-term strategy independence via `SigmaPrimeSeparated` and the closed
   invariant `SigmaPrimeArgsClean`), kernel-reducible constructor-TRS checkers, pure-`Nat`
   positive strictly monotone termination algebras, unary `plus`/`mult`/`fib`/`fact`, the p. 73
   converse counterexample, and hypothesis-sharpness witnesses.
3. `PNP.Zantema12BinaryArithmeticTheorem`: positive binary integers `PosBin` in bijection with
   `n >= 1`, Zantema's Binary System 1 (`13` rules) and symmetric Binary System 2 (`19` rules),
   value preservation, exact ground normal-form characterization and ground evaluation correctness,
   certified orthogonality and Theorem 3 separation with `S' = {mult}`, unified pure-`Nat`
   exponential termination on all open and ground terms, self-contained carry-potential linear
   addition (`L_plus(a, b) + tz1(a + b) <= |a| + |b|`) and quadratic multiplication bounds
   (`<= |a| * (|a| + 2 * |b| + 1)`), exact `2^n * m` / `m * 2^n` step counts (`<= n + 1` in
   System 2 vs. `49` for `31 * 2^10` in System 1), and binary non-basic separation witnesses.
-/

set_option autoImplicit false

namespace PNP.StrategyIndependentRewritingZantema12Atlas

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.Zantema12DistinctDiamondCore
open PNP.Zantema12OrthogonalTRSCore
open PNP.Zantema12BinaryArithmeticTheorem

/-! ## Section 1: Abstract Rewriting and Lemma 1 Bundle -/

/-- Headline bundle for Section 2 (abstract rewriting): Lemma 1, `DistinctDiamond` vs.
reflexive `Diamond`, and negative ARS controls. -/
structure Zantema12AbstractRewritingBundle : Prop where
  -- Exact reduct distance under `DistinctDiamond`: every `p`-step reduct lies at distance `k - p`.
  lemma1_reduct_distance_all :
    forall {alpha : Type} {R : ARS alpha}, DistinctDiamond R ->
      forall k t n, HasNormalFormOfLen R t n k ->
        forall p u, StepsN R p t u -> exists q, StepsN R q u n /\ p + q = k
  -- Full Lemma 1 (Zantema 2012, p. 70): `DistinctDiamond` implies `UNR`, `Confluent`,
  -- uniform reduction lengths, and `WeaklyNormalizing -> Noetherian`.
  lemma1_headline :
    forall {alpha : Type} {R : ARS alpha}, DistinctDiamond R ->
      UNR R /\ Confluent R /\ UniformReductionLengthAll R /\
        (WeaklyNormalizing R -> Noetherian R)
  -- Reflexive-target `Diamond` fails whenever any 1-step reduction reaches a normal form.
  reflexive_diamond_impossible_with_nf :
    forall {alpha : Type} {R : ARS alpha} {s nf : alpha},
      R s nf -> IsNormalForm R nf -> Not (Diamond R)
  -- Concrete 2-element witness separating `DistinctDiamond` from reflexive-target `Diamond`.
  twoStep_separation :
    DistinctDiamond TwoStepARS /\ Not (Diamond TwoStepARS) /\
      HasNormalFormOfLen TwoStepARS .a .b 1
  -- Convergent ARS without uniform reduction lengths (`a -> c` in 1 and 2 steps).
  fork_negative_control :
    Convergent ForkARS /\
      HasNormalFormOfLen ForkARS .a .c 1 /\
      HasNormalFormOfLen ForkARS .a .c 2 /\
      Not (UniformReductionLength ForkARS .a) /\
      Not (DistinctDiamond ForkARS)
  -- Weakly normalizing ARS that is not terminating (`Noetherian`).
  cycleExit_negative_control :
    WeaklyNormalizing CycleExitARS /\ Not (Noetherian CycleExitARS) /\
      Not (DistinctDiamond CycleExitARS)

/-- Proof of the abstract rewriting and Lemma 1 bundle. -/
theorem zantema12_abstract_rewriting_bundle : Zantema12AbstractRewritingBundle where
  lemma1_reduct_distance_all hd := lemma1_reduct_distance hd
  lemma1_headline hd := lemma1_zantema12 hd
  reflexive_diamond_impossible_with_nf hstep hnf := huet80_diamond_fails_with_normalForm hstep hnf
  twoStep_separation := twoStep_separates_distinctDiamond_from_huet80_diamond
  fork_negative_control := fork_convergent_not_uniform
  cycleExit_negative_control := cycleExit_wn_not_noetherian

/-! ## Section 2: Orthogonal TRSs, Lemma 2, Theorem 3, and Unary Arithmetic Bundle -/

/-- Headline bundle for Section 2 (term rewriting): Lemma 2, Theorem 3, unary arithmetic
(`plus`, `mult`, `fib`, `fact`), p. 73 converse counterexample, and hypothesis sharpness. -/
structure Zantema12OrthogonalTRSBundle : Prop where
  -- Lemma 2 (Zantema 2012, p. 70): orthogonal variable-preserving TRSs satisfy `DistinctDiamond`
  -- and uniform reduction lengths on all terms.
  lemma2_headline :
    forall {F V : Type} {R : TRS F V}, IsOrthogonal R -> IsVarPreserving R ->
      DistinctDiamond (Step R) /\ UniformReductionLengthAll (Step R) /\
        Confluent (Step R) /\ UNR (Step R)
  -- Theorem 3 Claim (Zantema 2012, p. 71): every reduct of a basic term stays `SigmaPrimeArgsClean`.
  theorem3_claim_headline :
    forall {F V : Type} {R : TRS F V} {S' : F -> Prop},
      R.IsValid -> SigmaPrimeSeparated R S' ->
      forall (t u : Term F V), IsBasic R t -> RedStar (Step R) t u ->
        SigmaPrimeArgsClean R S' u
  -- Theorem 3 (Zantema 2012, pp. 71-72): every open or ground basic term has unique normal forms,
  -- strategy-independent reduction length, and local strong normalization when normalizing.
  theorem3_headline :
    forall {F V : Type} {R : TRS F V} {S' : F -> Prop},
      IsOrthogonal R -> SigmaPrimeSeparated R S' ->
      forall (t : Term F V), IsBasic R t ->
        (forall n1 n2 k1 k2,
          HasNormalFormOfLen (Step R) t n1 k1 ->
          HasNormalFormOfLen (Step R) t n2 k2 -> n1 = n2 /\ k1 = k2) /\
        UniformReductionLength (Step R) t /\
        (forall n k, HasNormalFormOfLen (Step R) t n k -> Acc (fun b a => Step R a b) t)
  -- Unary `plus` satisfies Lemma 2 (`DistinctDiamond` + uniform length everywhere).
  unary_plus_lemma2 :
    IsOrthogonal unaryPlusTRS /\ IsVarPreserving unaryPlusTRS /\
      DistinctDiamond (Step unaryPlusTRS) /\ UniformReductionLengthAll (Step unaryPlusTRS)
  -- Unary `plus + mult`: Theorem 3 (`S' = {mult}`), termination, exact closed-form step count
  -- `1 + 2*m + n*(m*(m-1)/2)` across all strategies, and non-basic witness `mult(0, plus(0, 0))`.
  unary_plus_mult_theorem3 :
    IsOrthogonal unaryPlusMultTRS /\
      SigmaPrimeSeparated unaryPlusMultTRS (fun f => decide (f = UnaryArithSym.mult) = true) /\
      Noetherian (Step unaryPlusMultTRS) /\
      (forall m n, IsBasic unaryPlusMultTRS (.app .mult [uNat m, uNat n]) /\
        forall nf k,
          HasNormalFormOfLen (Step unaryPlusMultTRS) (.app .mult [uNat m, uNat n]) nf k ->
            nf = uNat (m * n) /\ k = unaryMultStepCount m n) /\
      (let t : Term UnaryArithSym Nat :=
        .app .mult [.app .zero [], .app .plus [.app .zero [], .app .zero []]]
       Not (IsBasic unaryPlusMultTRS t) /\
         HasNormalFormOfLen (Step unaryPlusMultTRS) t (.app .zero []) 1 /\
         HasNormalFormOfLen (Step unaryPlusMultTRS) t (.app .zero []) 2 /\
         Not (UniformReductionLength (Step unaryPlusMultTRS) t))
  -- Unary Fibonacci: Theorem 3 (`S' = {fib}`), termination, correctness, and uniform length.
  unary_fib_theorem3 :
    IsOrthogonal unaryFibTRS /\
      SigmaPrimeSeparated unaryFibTRS (fun f => decide (f = UnaryFibSym.fib) = true) /\
      Noetherian (Step unaryFibTRS) /\
      (forall k, HasNormalForm (Step unaryFibTRS) (.app .fib [uFibNat k]) (uFibNat (natFib k)) /\
        UniformReductionLength (Step unaryFibTRS) (.app .fib [uFibNat k]))
  -- Unary factorial negative witness: basic `fact(s(0))` has lengths 5 and 6, and no `S'` exists.
  unary_fact_negative_witness :
    let t0 : Term UnaryFactSym Nat := .app .fact [.app .succ [.app .zero []]]
    let nf : Term UnaryFactSym Nat := .app .succ [.app .zero []]
    IsOrthogonal unaryFactTRS /\
      IsBasic unaryFactTRS t0 /\
      HasNormalFormOfLen (Step unaryFactTRS) t0 nf 5 /\
      HasNormalFormOfLen (Step unaryFactTRS) t0 nf 6 /\
      Not (UniformReductionLength (Step unaryFactTRS) t0) /\
      Not (exists S', SigmaPrimeSeparated unaryFactTRS S')
  -- Converse counterexample (Zantema 2012, p. 73): all basic terms normalize uniquely in `<= 3`
  -- steps yet no subset `S'` satisfies Theorem 3.
  converse_counterexample :
    IsOrthogonal converseTRS /\
      Noetherian (Step converseTRS) /\
      (forall t, t.Ground -> t.WellArity converseArity ->
        IsNormalForm (Step converseTRS) t -> termNoDefinedSym converseTRS t) /\
      (forall t, IsBasic converseTRS t ->
        (exists nf k, k <= 3 /\ HasNormalFormOfLen (Step converseTRS) t nf k) /\
        UniformReductionLength (Step converseTRS) t) /\
      Not (exists S', SigmaPrimeSeparated converseTRS S')
  -- Sharpness witnesses: extra RHS variables violate `Rule.IsValid`; non-root self-overlap
  -- `f(f(x)) -> g(x)` is excluded by `IsNonOverlapping`.
  hypothesis_sharpness :
    let rlExtra : Rule ConverseSym Nat := Rule.mk (.app .f [.var 0]) (.app .g [.var 0, .var 1])
    let rlSelf : Rule ConverseSym Nat := Rule.mk (.app .f [.app .f [.var 0]]) (.app .g [.var 0])
    let trsSelf : TRS ConverseSym Nat := trsOfList [rlSelf]
    Not rlExtra.IsValid /\ Not (IsVarPreservingRule rlExtra) /\
      trsSelf.IsValid /\ IsLeftLinear trsSelf /\ Not (IsNonOverlapping trsSelf) /\
      Not (IsOrthogonal trsSelf)

/-- Proof of the orthogonal TRS, Lemma 2, Theorem 3, and unary arithmetic bundle. -/
theorem zantema12_orthogonal_trs_bundle : Zantema12OrthogonalTRSBundle where
  lemma2_headline horth hvp :=
    And.intro (lemma2_variable_preserving_diamond horth hvp)
      (lemma2_uniform_reduction_length horth hvp)
  theorem3_claim_headline hval hsep _ _ hbas hred := theorem3_claim hval hsep hbas hred
  theorem3_headline horth hsep _ hbas := theorem3_strategy_independent_basic horth hsep hbas
  unary_plus_lemma2 := unaryPlus_distinctDiamond_and_uniform
  unary_plus_mult_theorem3 :=
    And.intro unaryPlusMult_theorem3_hypotheses.1
      (And.intro unaryPlusMult_theorem3_hypotheses.2
        (And.intro unaryPlusMult_terminating
          (And.intro unaryPlusMult_mult_exact_all_strategies unaryPlusMult_nonbasic_separation)))
  unary_fib_theorem3 := unaryFib_theorem3_and_correctness
  unary_fact_negative_witness := unaryFact_basic_two_lengths_and_no_sigmaPrime
  converse_counterexample := converse_counterexample_zantema12
  hypothesis_sharpness := hypothesis_sharpness_extraVar_and_selfOverlap

/-! ## Section 3: Binary Arithmetic Systems 1 & 2, Complexity, and Separations Bundle -/

/-- Headline bundle for Section 3 (binary arithmetic): `PosBin` bijection, Systems 1 (`13` rules)
and 2 (`19` rules), termination, value preservation, ground evaluation, carry-potential linear
addition, quadratic multiplication, `2^n * m` vs. `m * 2^n`, and non-basic separations. -/
structure Zantema12BinaryArithmeticBundle : Prop where
  -- Exact bijection between `PosBin` and positive integers `n >= 1`, plus Zantema's example `29`.
  posBin_bijection_and_29 :
    (forall n, 1 <= n -> (PosBin.ofNatPos n).val = n) /\
      (forall b : PosBin, PosBin.ofNatPos b.val = b) /\
      (PosBin.d1 (.d0 (.d1 (.d1 .one)))).val = 29 /\
      PosBin.ofNatPos 29 = PosBin.d1 (.d0 (.d1 (.d1 .one)))
  -- Exact rule counts: `13` rules in System 1 and `19` rules in System 2.
  rule_counts : binSys1Rules.length = 13 /\ binSys2Rules.length = 19
  -- Binary System 1: orthogonality, Theorem 3 (`S' = {mult}`), termination, value preservation,
  -- exact ground normal-form characterization, and ground evaluation correctness.
  binSys1_foundations :
    IsOrthogonal binSys1TRS /\
      SigmaPrimeSeparated binSys1TRS (fun f => decide (f = BinSym.mult) = true) /\
      Noetherian (Step binSys1TRS) /\
      (forall alpha s t, RedStar (Step binSys1TRS) s t -> evalBinVal alpha s = evalBinVal alpha t) /\
      (forall t, t.Ground -> t.WellArity binArity ->
        (IsNormalForm (Step binSys1TRS) t <-> exists b : PosBin, t = b.toTerm)) /\
      (forall t, t.Ground -> t.WellArity binArity ->
        exists b : PosBin, HasNormalForm (Step binSys1TRS) t b.toTerm /\
          b.val = evalBinVal (fun _ => 1) t /\
          (forall b' : PosBin, HasNormalForm (Step binSys1TRS) t b'.toTerm -> b' = b))
  -- Binary System 2: orthogonality, Theorem 3 (`S' = {mult}`), termination, value preservation,
  -- exact ground normal-form characterization, and ground evaluation correctness.
  binSys2_foundations :
    IsOrthogonal binSys2TRS /\
      SigmaPrimeSeparated binSys2TRS (fun f => decide (f = BinSym.mult) = true) /\
      Noetherian (Step binSys2TRS) /\
      (forall alpha s t, RedStar (Step binSys2TRS) s t -> evalBinVal alpha s = evalBinVal alpha t) /\
      (forall t, t.Ground -> t.WellArity binArity ->
        (IsNormalForm (Step binSys2TRS) t <-> exists b : PosBin, t = b.toTerm)) /\
      (forall t, t.Ground -> t.WellArity binArity ->
        exists b : PosBin, HasNormalForm (Step binSys2TRS) t b.toTerm /\
          b.val = evalBinVal (fun _ => 1) t /\
          (forall b' : PosBin, HasNormalForm (Step binSys2TRS) t b'.toTerm -> b' = b))
  -- Self-contained carry-potential linear addition and quadratic multiplication bounds.
  complexity_bounds :
    (forall a : PosBin, succStepLen a <= a.bitLen) /\
      (forall a b : PosBin, plusStepLen a b + (a.add b).tz1 <= a.bitLen + b.bitLen) /\
      (forall a b : PosBin, plusStepLen a b <= a.bitLen + b.bitLen) /\
      plusStepLen .one .one = PosBin.one.bitLen + PosBin.one.bitLen /\
      (forall a b : PosBin, mult1StepLen a b <= a.bitLen * (a.bitLen + 2 * b.bitLen + 1)) /\
      (forall a b : PosBin, mult2StepLen a b <= a.bitLen * (a.bitLen + 2 * b.bitLen + 1))
  -- Strategy-independent exact arithmetic on all `succ(a)`, `plus(a, b)`, `mult(a, b)` in System 1.
  binSys1_all_ops_strategy_independent :
    forall a b : PosBin,
      (forall nf k, HasNormalFormOfLen (Step binSys1TRS) (.app .succ [a.toTerm]) nf k ->
        nf = a.succ.toTerm /\ k = succStepLen a /\ k <= a.bitLen) /\
      (forall nf k, HasNormalFormOfLen (Step binSys1TRS) (.app .plus [a.toTerm, b.toTerm]) nf k ->
        nf = (a.add b).toTerm /\ k = plusStepLen a b /\ k <= a.bitLen + b.bitLen) /\
      (forall nf k, HasNormalFormOfLen (Step binSys1TRS) (.app .mult [a.toTerm, b.toTerm]) nf k ->
        nf = (a.mul b).toTerm /\ k = mult1StepLen a b /\
          k <= a.bitLen * (a.bitLen + 2 * b.bitLen + 1))
  -- Strategy-independent exact arithmetic on all `succ(a)`, `plus(a, b)`, `mult(a, b)` in System 2.
  binSys2_all_ops_strategy_independent :
    forall a b : PosBin,
      (forall nf k, HasNormalFormOfLen (Step binSys2TRS) (.app .succ [a.toTerm]) nf k ->
        nf = a.succ.toTerm /\ k = succStepLen a /\ k <= a.bitLen) /\
      (forall nf k, HasNormalFormOfLen (Step binSys2TRS) (.app .plus [a.toTerm, b.toTerm]) nf k ->
        nf = (a.add b).toTerm /\ k = plusStepLen a b /\ k <= a.bitLen + b.bitLen) /\
      (forall nf k, HasNormalFormOfLen (Step binSys2TRS) (.app .mult [a.toTerm, b.toTerm]) nf k ->
        nf = (a.mul b).toTerm /\ k = mult2StepLen a b /\
          k <= a.bitLen * (a.bitLen + 2 * b.bitLen + 1))
  -- Powers-of-two asymmetry (System 1) vs. exact `O(n)` symmetry (System 2) and `31 * 2^10`.
  pow2_symmetry_and_asymmetry :
    (forall n m, mult1StepLen (PosBin.pow2 n) m = n + 1) /\
      (forall n m,
        mult2StepLen (PosBin.pow2 n) m = mult2StepLen m (PosBin.pow2 n) /\
        mult2StepLen (PosBin.pow2 n) m <= n + 1 /\
        mult2StepLen m (PosBin.pow2 n) <= n + 1) /\
      mult1StepLen (.d1 (.d1 (.d1 (.d1 .one)))) (PosBin.pow2 10) = 49 /\
      mult2StepLen (.d1 (.d1 (.d1 (.d1 .one)))) (PosBin.pow2 10) = 11 /\
      (PosBin.d1 (.d1 (.d1 (.d1 .one)))).val = 31
  -- Non-basic binary separation witnesses (`mult(3, plus(1, 1))` and `mult(3, .1(plus(1, 1)))`).
  nonbasic_separations :
    let t1 : Term BinSym Nat :=
      .app .mult [.app .d1 [.app .one []], .app .plus [.app .one [], .app .one []]]
    let nf6 : Term BinSym Nat := (PosBin.d0 (.d1 .one)).toTerm
    let t2 : Term BinSym Nat :=
      .app .mult [.app .d1 [.app .one []], .app .d1 [.app .plus [.app .one [], .app .one []]]]
    let nf15 : Term BinSym Nat := (PosBin.d1 (.d1 (.d1 .one))).toTerm
    Not (IsBasic binSys1TRS t1) /\
      HasNormalFormOfLen (Step binSys1TRS) t1 nf6 6 /\
      HasNormalFormOfLen (Step binSys1TRS) t1 nf6 8 /\
      Not (UniformReductionLength (Step binSys1TRS) t1) /\
      Not (IsBasic binSys2TRS t1) /\
      (forall nf k, HasNormalFormOfLen (Step binSys2TRS) t1 nf k -> nf = nf6 /\ k = 4) /\
      UniformReductionLength (Step binSys2TRS) t1 /\
      Not (IsBasic binSys2TRS t2) /\
      HasNormalFormOfLen (Step binSys2TRS) t2 nf15 7 /\
      HasNormalFormOfLen (Step binSys2TRS) t2 nf15 9 /\
      Not (UniformReductionLength (Step binSys2TRS) t2)

/-- Proof of the binary arithmetic Systems 1 & 2, complexity, and separations bundle. -/
theorem zantema12_binary_arithmetic_bundle : Zantema12BinaryArithmeticBundle where
  posBin_bijection_and_29 :=
    And.intro PosBin.val_ofNatPos
      (And.intro PosBin.ofNatPos_val zantema12_example_29)
  rule_counts := binSys_rule_counts
  binSys1_foundations :=
    And.intro binSys1_theorem3_hypotheses.1
      (And.intro binSys1_theorem3_hypotheses.2
        (And.intro binSys1_terminating
          (And.intro (fun alpha _ _ h => binSys1_redStar_preserves_val alpha h)
            (And.intro (fun _ hg hwa => binSys1_ground_nf_iff hg hwa) binSys1_ground_evaluation))))
  binSys2_foundations :=
    And.intro binSys2_theorem3_hypotheses.1
      (And.intro binSys2_theorem3_hypotheses.2
        (And.intro binSys2_terminating
          (And.intro (fun alpha _ _ h => binSys2_redStar_preserves_val alpha h)
            (And.intro (fun _ hg hwa => binSys2_ground_nf_iff hg hwa) binSys2_ground_evaluation))))
  complexity_bounds :=
    And.intro succStepLen_le_bitLen
      (And.intro plusStepLen_carry_potential
        (And.intro (fun a b => (plusStepLen_le_linear a b).1)
          (And.intro (plusStepLen_le_linear .one .one).2
            (And.intro mult1StepLen_quadratic mult2StepLen_quadratic))))
  binSys1_all_ops_strategy_independent := binSys1_strategy_independent_all_ops
  binSys2_all_ops_strategy_independent := binSys2_strategy_independent_all_ops
  pow2_symmetry_and_asymmetry := binSys_pow2_symmetry_and_asymmetry
  nonbasic_separations := binary_nonbasic_separation_witnesses

/-! ## Section 4: Unified Capstone Atlas -/

/-- Unified capstone atlas bundling all main theorems, complexity bounds, examples, and
separation witnesses of Zantema (2012). -/
structure Zantema12Atlas : Prop where
  -- Section 2 (abstract rewriting): Lemma 1, `DistinctDiamond` vs. `Diamond`, negative controls.
  abstractRewriting : Zantema12AbstractRewritingBundle
  -- Section 2 (term rewriting): Lemma 2, Theorem 3, unary arithmetic, converse, sharpness.
  orthogonalTRS : Zantema12OrthogonalTRSBundle
  -- Section 3 (binary arithmetic): Systems 1 & 2, complexity bounds, `2^n` symmetry, separations.
  binaryArithmetic : Zantema12BinaryArithmeticBundle

/-- **Main Capstone Theorem (Zantema 2012, WRS 2011 / EPTCS 82, pp. 69-76):**
Complete zero-external-library formalization of Lemma 1, Lemma 2, Theorem 3, unary arithmetic
(`plus`, `mult`, `fib`, `fact`), converse and hypothesis-sharpness witnesses, and Binary
Arithmetic Systems 1 (`13` rules) and 2 (`19` rules) with self-contained termination, linear
addition, quadratic multiplication, `2^n * m` / `m * 2^n` bounds, and non-basic separations. -/
theorem zantema12_atlas : Zantema12Atlas where
  abstractRewriting := zantema12_abstract_rewriting_bundle
  orthogonalTRS := zantema12_orthogonal_trs_bundle
  binaryArithmetic := zantema12_binary_arithmetic_bundle

end PNP.StrategyIndependentRewritingZantema12Atlas
