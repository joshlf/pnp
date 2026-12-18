/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Minamide16StackSignatureAndIndexedSemiringCore
import PNP.Minamide16WeightStructureCore
import PNP.Minamide16IndexedWPDSSaturationTheorem
import PNP.Minamide16PushdownApplicationsCore
import PNP.Minamide16PushdownApplicationsTheorem

/-!
# Indexed Weight Domains and Weighted Pushdown Systems Atlas (Minamide 2016)

Zero-Mathlib, zero-black-box atlas unifying the complete formalization of Yasuhiko Minamide,
*"Weighted Pushdown Systems with Indexed Weight Domains"* (*Logical Methods in Computer Science*,
Vol. 12(2:9):1-27, 2016, `doi:10.2168/lmcs-12(2:9)2016`, `arXiv:1603.07790`) across five
companions (`Minamide16StackSignatureAndIndexedSemiringCore`, `Minamide16WeightStructureCore`,
`Minamide16IndexedWPDSSaturationTheorem`, `Minamide16PushdownApplicationsCore`, and
`Minamide16PushdownApplicationsTheorem`):

1. **Stack Signatures and Weight Structures (`Sections 3, 4, 5.4, 6`, `Appendix A`):**
   Monoid `M_Gamma` (`Prop 3.2`, `Lemmas 3.4-3.5`, `Prop 3.6`, `Lemmas A.1-A.5`), submonoid
   restriction (`Prop 4.3`), the `WeightStructure -> ConvIndexedSemiring` functor (`Def 6.1`,
   `Theorem 6.2`, `Lemmas 6.3-6.4`), the stack-height weight structure (`Examples 5.3, 6.5`), and
   the flat graded semiring (`Theorem 5.10`) alongside explicit non-distributivity witnesses
   (`FiveOM` and `suwimonteerabuthAdd`).
2. **Indexed WPDS Saturation (`Sections 4-5`):**
   `IndexedWAut` (`Def 4.4`), `IndexedWPDS` (`Def 5.1`), configuration/signature equivalence
   (`Prop 5.4`), local boundedness (`Def 5.5`), well-founded guarded `pre*` saturation (`Thm 5.6`,
   `Lemmas 5.8-5.9`), total-weight corollary (`repaired_min16_e1_total_weight_corollary`) paired
   with the 4-state `Bool x Bool` single-path counterexample, regular target reachability
   (`Section 5.3`), and Figure 1 `P_ex` height-6 certification (`Example 5.7`).
3. **Pushdown Extensions (`Section 7.1-7.4`, `Appendices B-C`):**
   Local-variable relational weight structure (`Section 7.1`), conditional PDS left-quotient closure
   (`Section 7.2`, `Def 7.1`), well-structured PDS with upward-closed domain guard and 2-element
   counterexample (`Section 7.3`, `Def 7.2`, `Lem 7.3`, `Prop 7.4`, coverability `(p', #^m, p)`),
   and transducer stack-manipulation PDS (`Section 7.4`, `Def 7.5`, `Prop 7.6`).
4. **Concrete Kernel Witnesses & Master Package:**
   Concrete stack signature arithmetic, `P_ex` height `6`, negative controls, concrete Section
   7.1-7.4 system witnesses, and the master package `Minamide16Atlas`.
-/

set_option autoImplicit false

namespace PNP.Minamide16

open PNP.Baudru21

/-! ## Section 1: Stack Signature Algebra, Graded Semirings, and Weight Structures -/

/-- Unified statement packaging the stack-signature algebra `M_Gamma` (`Prop 3.2`, `Lemmas 3.4-3.5`,
`Prop 3.6`, `Lemmas A.1-A.5`), submonoid restriction (`Prop 4.3`), `WeightStructure` functor
(`Def 6.1`, `Theorem 6.2`, `Lemmas 6.3-6.4`), stack-height domain (`Examples 5.3, 6.5`), and
flat graded semiring (`Theorem 5.10`) with its non-distributivity controls. -/
theorem minamide16_stackSig_and_weight_foundations :
    -- (1) Associative monoid M_Gamma, word embedding, strict compatibility, and distributivity
    ((forall (Gamma : Type) [DecidableEq Gamma] (s1 s2 s3 : StackSig Gamma),
        sigMul (sigMul s1 s2) s3 = sigMul s1 (sigMul s2 s3)) /\
      (forall (Gamma : Type) (u v : List Gamma), wordToSig u = wordToSig v -> u = v) /\
      (forall (Gamma : Type) [DecidableEq Gamma] (s1 s1' s2 : StackSig Gamma),
        sigLe s1 s1' -> StrictCompat s1' s2 -> sigMul s1 s2 = sigMul s1' s2) /\
      (forall (Gamma : Type) [DecidableEq Gamma] (s1 s2 s2' : StackSig Gamma),
        sigLe s2 s2' -> StrictCompat s1 s2' -> sigMul s1 s2 = sigMul s1 s2') /\
      (forall (Gamma : Type) [DecidableEq Gamma] (s1 s2 s3 : StackSig Gamma),
        Not (sigMul (sigMul s1 s2) s3 = .top) ->
        (Exists fun s1' => Exists fun s3' =>
          sigLe s1 s1' /\ sigLe s3 s3' /\ StrictCompat s1' s2 /\ StrictCompat s2 s3') \/
        (Exists fun s1' => Exists fun s2' =>
          sigLe s1 s1' /\ sigLe s2 s2' /\ StrictCompat s1' s2 /\ StrictCompat s2' s3) \/
        (Exists fun s3' => Exists fun s2' =>
          sigLe s3 s3' /\ sigLe s2 s2' /\ StrictCompat s2 s3' /\ StrictCompat s1 s2') \/
        (Exists fun s2' => Exists fun s2'' =>
          sigLe s2 s2' /\ sigLe s2' s2'' /\ StrictCompat s1 s2' /\ StrictCompat s2'' s3) \/
        (Exists fun s2' => Exists fun s2'' =>
          sigLe s2 s2' /\ sigLe s2' s2'' /\ StrictCompat s1 s2'' /\ StrictCompat s2' s3)) /\
      (forall (Gamma : Type) [DecidableEq Gamma] (s1 s1' s2 s2' : StackSig Gamma),
        sigLe s1 s1' -> sigLe s2 s2' -> sigLe (sigMul s1 s2) (sigMul s1' s2')) /\
      (forall (Gamma : Type) (s s1 s2 : StackSig Gamma),
        Not (s = .top) -> sigLe s1 s -> sigLe s2 s -> sigLe s1 s2 \/ sigLe s2 s1) /\
      (forall (Gamma : Type) [DecidableEq Gamma] (s1 s2 s3 : StackSig Gamma),
        sigMul (sigJoin s1 s2) s3 = sigJoin (sigMul s1 s3) (sigMul s2 s3)) /\
      (forall (Gamma : Type) [DecidableEq Gamma] (s3 s1 s2 : StackSig Gamma),
        sigMul s3 (sigJoin s1 s2) = sigJoin (sigMul s3 s1) (sigMul s3 s2)) /\
      (forall (Gamma : Type) [DecidableEq Gamma] (x : StackSigBot Gamma),
        StackSigBot.add x x = x) /\
      (forall (Gamma : Type) [DecidableEq Gamma] (g : Gamma),
        let chain : Nat -> StackSigBot Gamma :=
          fun n => .ofSig (.proper (List.replicate n g) (List.replicate n g))
        forall n : Nat,
          StackSigBot.add (chain n) (chain (n + 1)) = chain (n + 1) /\
          Not (chain n = chain (n + 1)))) /\
    -- (2) Submonoid restriction (Prop 4.3) and WeightStructure functor (Thm 6.2, Lems 6.3-6.4)
    ((forall (M : Type) [MonoidStr M] (S : IndexedSemiring M) (H : Submonoid M),
        (restrictSubmonoid S H).D = fun m => S.D m.1) /\
      (forall (Gamma : Type) [DecidableEq Gamma] (W : WeightStructure Gamma),
        (W.toConvIndexedSemiring).D = W.toD /\
        (forall {s1 s2 s3 : StackSig Gamma} (a : W.toD s1) (b : W.toD s2) (c : W.toD s3),
          castD W.toD (sigMul_assoc s1 s2 s3) (W.toTensor (W.toTensor a b) c) =
            W.toTensor a (W.toTensor b c)) /\
        (forall {s1 s1' s2 s2' : StackSig Gamma} (h1 : sigLe s1 s1') (h2 : sigLe s2 s2')
            (a : W.toD s1) (b : W.toD s2),
          W.toExt (sigMul_le_sigMul h1 h2) (W.toTensor a b) =
            W.toTensor (W.toExt h1 a) (W.toExt h2 b)))) /\
    -- (3) Height semiring local boundedness and flat graded semiring (Thm 5.10) + controls
    ((forall (Gamma : Type) [DecidableEq Gamma],
        LocallyBounded (heightIndexedSemiring Gamma).toIdempotentIndexedSemiring) /\
      (forall (M : Type) [JoinOrderedMonoid M] (S : ConvIndexedSemiring M),
        Nonempty (SemiringStr (GradedElem M S.D))) /\
      (forall (Gamma : Type) [DecidableEq Gamma] (S : ConvIndexedSemiring (StackSig Gamma)) (g : Gamma),
        let chain : Nat -> GradedElem (StackSig Gamma) S.D := fun n =>
          .elem (StackSig.proper (List.replicate n g) (List.replicate n g))
            (S.ext (Exists.intro (List.replicate n g) (And.intro rfl rfl)) S.one)
        forall n : Nat,
          GradedElem.add S (chain n) (chain (n + 1)) = chain (n + 1) /\
          Not (chain n = chain (n + 1))) /\
      (let addFive : GradedElem FiveOM (fun _ => Unit) -> GradedElem FiveOM (fun _ => Unit) ->
          GradedElem FiveOM (fun _ => Unit) := fun x y =>
        match x, y with
        | .bot, _ => y
        | _, .bot => x
        | .elem m1 _, .elem m2 _ => .elem (FiveOM.join m1 m2) ()
      let mulFive := GradedElem.mul fiveOMConvSemiring
      Not (mulFive (addFive (.elem .a ()) (.elem .b ())) (.elem .c ()) =
        addFive (mulFive (.elem .a ()) (.elem .c ())) (mulFive (.elem .b ()) (.elem .c ())))) /\
      (forall (S : IdempotentIndexedSemiring (StackSig Unit)) (topEl : S.D .top)
          (a : S.D (.proper [] [])) (b c : S.D (.proper [()] [()])),
        let mulE : GradedElem (StackSig Unit) S.D -> GradedElem (StackSig Unit) S.D ->
            GradedElem (StackSig Unit) S.D := fun x y =>
          match x, y with
          | .bot, _ => .bot
          | _, .bot => .bot
          | .elem s1 u, .elem s2 v => .elem (sigMul s1 s2) (S.mul u v)
        let addS := suwimonteerabuthAdd S topEl
        Not (mulE (addS (.elem (.proper [] []) a) (.elem (.proper [()] [()]) b))
            (.elem (.proper [()] [()]) c) =
          addS (mulE (.elem (.proper [] []) a) (.elem (.proper [()] [()]) c))
            (mulE (.elem (.proper [()] [()]) b) (.elem (.proper [()] [()]) c))))) := by
  refine And.intro (And.intro (fun _ _ => sigMul_assoc)
    (And.intro (fun _ _ _ => wordToSig_injective)
      (And.intro (fun _ _ _ _ _ hle hsc => sigMul_eq_of_le_strict_left hle hsc)
        (And.intro (fun _ _ _ _ _ hle hsc => sigMul_eq_of_le_strict_right hle hsc)
          (And.intro (fun _ _ _ _ _ hne => sigMul_assoc_cases hne)
          (And.intro (fun _ _ _ _ _ _ h1 h2 => sigMul_le_sigMul h1 h2)
            (And.intro (fun _ _ _ _ hne h1 h2 => sigLe_comparable_of_le_proper hne h1 h2)
              (And.intro (fun _ _ => sigMul_join_right)
                (And.intro (fun _ _ => sigMul_join_left)
                  (And.intro (fun _ _ x => stackSigBot_add_idem x)
                    (fun _ _ g => stackSigBot_not_bounded g)))))))))))
    (And.intro (And.intro (fun _ _ S H => rfl)
      (fun _ _ W => And.intro rfl
        (And.intro (fun a b c => W.toTensor_assoc a b c)
          (fun h1 h2 a b => W.toExt_mul h1 h2 a b))))
      (And.intro (fun Gamma _ => heightIndexedSemiring_locallyBounded Gamma)
        (And.intro (fun _ _ S => Nonempty.intro (gradedSemiring S))
          (And.intro (fun _ _ S g => gradedElem_not_bounded S g)
            (And.intro fiveOM_non_distributive_counterexample suwimonteerabuth_not_right_distrib)))))

/-! ## Section 2: Indexed WPDS Saturation, Termination, and Regular Reachability -/

/-- Unified statement packaging `IndexedWAut` LUB semantics (`Def 4.4`), `Prop 5.4`, well-founded
guarded saturation (`Def 5.5`), `Lemmas 5.8-5.9`, `Theorem 5.6`, total-weight corollary with its
4-state `Bool x Bool` single-path counterexample, and regular target reachability (`Section 5.3`). -/
theorem minamide16_wpds_saturation_theorems :
    -- (1) IndexedWAut LUB semantics (Def 4.4) and Proposition 5.4
    ((forall (Gamma : Type) (S : IdempotentIndexedSemiring (List Gamma)) (Q : Type)
        [FinAlpha Q] [DecidableEq Q] (A : IndexedWAut S Q) (q q' : Q) (w : List Gamma),
        IsIndexedLUB S w (AutTrans A q w q') (evalAut A q w q')) /\
      (forall (Gamma : Type) [DecidableEq Gamma] (S : ConvIndexedSemiring (StackSig Gamma))
          (P : IndexedWPDS S.toIndexedSemiring) (p p' : P.P) (w w' : List Gamma)
          (a : S.D (.proper w w')),
        WPDSConfigStep P p w p' w' a ->
        Exists fun s : StackSig Gamma => Exists fun hle : sigLe s (.proper w w') =>
          Exists fun a' : S.D s => WPDSStep P p s a' p' /\ a = S.ext hle a') /\
      (forall (Gamma : Type) [DecidableEq Gamma] (S : ConvIndexedSemiring (StackSig Gamma))
          (P : IndexedWPDS S.toIndexedSemiring) (p p' : P.P) (s : StackSig Gamma)
          (a' : S.D s), WPDSStep P p s a' p' -> forall {w w' : List Gamma}
          (hle : sigLe s (.proper w w')),
        WPDSConfigStep P p w p' w' (S.ext hle a')) /\
      (forall (Gamma : Type) [DecidableEq Gamma] (S : ConvIndexedSemiring (StackSig Gamma))
          (P : IndexedWPDS S.toIndexedSemiring) (p p' : P.P) (w : List Gamma)
          (a : S.D (.proper w [])),
        WPDSConfigStep P p w p' [] a <-> WPDSStep P p (.proper w []) a p')) /\
    -- (2) Well-founded saturation, Lemmas 5.8-5.9, Theorem 5.6, and total-weight corollary
    ((forall (Gamma : Type) [DecidableEq Gamma] (S : IdempotentIndexedSemiring (StackSig Gamma)),
        LocallyBounded S -> forall P : IndexedWPDS S.toIndexedSemiring,
        WellFounded (fun A' A : WAut S P.P => SatStep P A A')) /\
      (forall (Gamma : Type) [DecidableEq Gamma] (S : IdempotentIndexedSemiring (StackSig Gamma))
          (P : IndexedWPDS S.toIndexedSemiring) (A : WAut S P.P),
        SatReach P A -> EdgeSubWPDSSum P A) /\
      (forall (Gamma : Type) [DecidableEq Gamma] (S : IdempotentIndexedSemiring (StackSig Gamma))
          (P : IndexedWPDS S.toIndexedSemiring) (A : WAut S P.P),
        SatReach P A -> forall (p p' : P.P) (g : Gamma) (u : S.D (.proper [g] [])),
        (forall a, WPDSStep P p (.proper [g] []) a p' -> ile S a u) ->
        ile S (A.edge p g p') u) /\
      (forall (Gamma : Type) [DecidableEq Gamma] (S : IdempotentIndexedSemiring (StackSig Gamma))
          (P : IndexedWPDS S.toIndexedSemiring) (A : WAut S P.P),
        Saturated P A -> forall {p p' : P.P} {w : List Gamma} {a : S.D (.proper w [])},
        WPDSStepWord P p w a p' ->
        Exists fun a' : S.D (.proper w []) => AutTrans A p w p' a' /\ ile S a a') /\
      (forall (Gamma : Type) [DecidableEq Gamma] (S : IdempotentIndexedSemiring (StackSig Gamma))
          (P : IndexedWPDS S.toIndexedSemiring) (A : WAut S P.P),
        Saturated P A -> forall {p p' : P.P} {w : List Gamma} {a : S.D (.proper w [])},
        WPDSStep P p (.proper w []) a p' -> ile S a (evalAut A p w p')) /\
      (forall (Gamma : Type) [DecidableEq Gamma] (S : IdempotentIndexedSemiring (StackSig Gamma))
          (P : IndexedWPDS S.toIndexedSemiring) (A : WAut S P.P),
        EdgeSubWPDSSum P A -> Saturated P A -> forall (p p' : P.P) (g : Gamma),
        AutTrans A p [g] p' (A.edge p g p') /\
        IsIndexedLUB S (.proper [g] []) (fun a => WPDSStep P p (.proper [g] []) a p')
          (A.edge p g p')) /\
      (forall (Gamma : Type) [DecidableEq Gamma] (S : IdempotentIndexedSemiring (StackSig Gamma))
          (P : IndexedWPDS S.toIndexedSemiring) (A : WAut S P.P),
        EdgeSubWPDSSum P A -> Saturated P A -> forall (p p' : P.P) (w : List Gamma),
        IsIndexedLUB S (.proper w []) (fun a => WPDSStep P p (.proper w []) a p')
          (evalAut A p w p') /\
        IsIndexedLUB (restrictToWords S) w (AutTrans A p w p') (evalAut A p w p')) /\
      (forall (Gamma : Type) [DecidableEq Gamma] (S : IdempotentIndexedSemiring (StackSig Gamma))
          (P : IndexedWPDS S.toIndexedSemiring)
          (dec : forall g : Gamma, DecidableEq (S.D (.proper [g] []))) (hlb : LocallyBounded S),
        EdgeSubWPDSSum P (satRun P dec hlb) /\ Saturated P (satRun P dec hlb)) /\
      (forall (Gamma : Type) [DecidableEq Gamma] (S : IdempotentIndexedSemiring (StackSig Gamma))
          (P : IndexedWPDS S.toIndexedSemiring)
          (dec : forall g : Gamma, DecidableEq (S.D (.proper [g] []))) (fuel : Nat)
          (A : WAut S P.P), satFuel P dec fuel = some A -> EdgeSubWPDSSum P A /\ Saturated P A)) /\
    -- (3) Section 5.3 regular target reachability
    ((forall (Gamma : Type) [DecidableEq Gamma] (S : ConvIndexedSemiring (StackSig Gamma))
        (Q_A : Type) (P : IndexedWPDS S.toIndexedSemiring)
        (A : IndexedWAut (restrictToWords S.toIdempotentIndexedSemiring) Q_A)
        (q0 : Q_A) (isFinal : Q_A -> Bool) (p : P.P) (w : List Gamma) (p' : P.P)
        (c : S.D (.proper w [])),
        RegTargetTerm P A q0 isFinal p w p' c <->
          Exists fun q : Q_A => Exists fun w' : List Gamma =>
            Exists fun b : S.D (.proper w w') => Exists fun a' : S.D (.proper w' []) =>
              isFinal q = true /\ WPDSConfigStep P p w p' w' b /\ AutTrans A q0 w' q a' /\
              c = castD S.D (sigMul_proper_strict w w' []) (S.mul b a')) /\
      (forall (Gamma : Type) [DecidableEq Gamma] [FinAlpha Gamma]
          (S : IdempotentIndexedSemiring (StackSig Gamma)) (P : IndexedWPDS S.toIndexedSemiring)
          (p' : P.P) (Q_A : Type) [FinAlpha Q_A] [DecidableEq Q_A]
          (A : IndexedWAut (restrictToWords S) Q_A) (q0 : Q_A) (isFinal : Q_A -> Bool),
        (forall q g, A.edge q g q0 = S.zero (.proper [g] [])) ->
        forall {A_comb : WAut S (Sum P.P Q_A)},
        EdgeSubWPDSSum (combinedWPDS P p' A q0) A_comb ->
        Saturated (combinedWPDS P p' A q0) A_comb ->
        forall (p : P.P) (w : List Gamma),
        IsIndexedLUB S (.proper w []) (RegTargetTerm P A q0 isFinal p w p')
          (finSum S.toIndexedSemiring (.proper w []) (FinAlpha.univ : List Q_A)
            (fun q => if isFinal q then evalAut A_comb (Sum.inl p) w (combState p' q0 q)
                      else S.zero (.proper w []))))) := by
  refine And.intro (And.intro (fun _ S _ _ _ A q q' w => evalAut_isLUB A q q' w)
    (And.intro (fun _ _ _ _ _ _ _ _ _ hc => prop_5_4_forward hc)
      (And.intro (fun _ _ _ _ _ _ _ _ hs _ _ hle => prop_5_4_backward hs hle)
        (fun _ _ _ _ _ _ _ _ => prop_5_4_empty_stack))))
    (And.intro (And.intro (fun _ _ S hlb P => satStep_wf hlb P)
      (And.intro (fun _ _ _ _ _ hreach => lemma_5_9_finJoinOf hreach)
        (And.intro (fun _ _ _ _ _ hreach p p' g u hub => lemma_5_9_ub hreach p p' g u hub)
          (And.intro (fun _ _ _ _ _ hsat _ _ _ _ hs => lemma_5_8_autTrans hsat hs)
            (And.intro (fun _ _ _ _ _ hsat _ _ _ _ hs => lemma_5_8_evalAut hsat hs)
              (And.intro (fun _ _ _ _ _ hed hsat p p' g => theorem_5_6_of_edgeSub hed hsat p p' g)
                (And.intro (fun _ _ _ _ _ hed hsat p p' w =>
                    repaired_min16_e1_total_weight_corollary hed hsat p p' w)
                  (And.intro (fun _ _ _ P dec hlb => satRun_spec P dec hlb)
                    (fun _ _ _ _ _ _ _ h => satFuel_spec h)))))))))
      (And.intro (fun _ _ _ _ P A q0 isFinal p w p' c =>
          regTargetTerm_iff_config P A q0 isFinal p w p' c)
        (fun _ _ _ _ P p' _ _ _ A q0 isFinal hno_in _ hed hsat p w =>
          section_5_3_regular_reachability P p' A q0 isFinal hno_in hed hsat p w)))

/-! ## Section 3: Pushdown Applications (`Section 7.1-7.4`, `Appendices B-C`) -/

/-- Unified statement packaging all four Section 7 pushdown instantiations:
7.1 local-variable singleton-stack simulation, 7.2 conditional PDS closure finiteness and simulation,
7.3 well-structured PDS WQO/ideal ACC (`Lemma 7.3`), `Proposition 7.4`, and `(p', #^m, p)`
coverability, and 7.4 letter-to-letter transducer PDS `Proposition 7.6`. -/
theorem minamide16_pushdown_applications :
    -- (7.1) Local-variable relational weight domain and exact PDS equivalence
    ((forall (Gamma : Type) [FinAlpha Gamma],
        LocallyBounded (localVarSemiring Gamma).toIdempotentIndexedSemiring) /\
      (forall (Gamma : Type) [DecidableEq Gamma] (P : PDS Gamma) (p p' : P.P) (w w' : List Gamma),
        PDSSigStep P p (.proper w w') p' <->
          Exists fun a : (localVarSemiring Gamma).D (.proper (List.replicate w.length ())
              (List.replicate w'.length ())) =>
            WPDSStep (pdsToLocalVarWPDS P) p (.proper (List.replicate w.length ())
              (List.replicate w'.length ())) a p' /\
            a (.mk w (List.length_replicate ..).symm) (.mk w' (List.length_replicate ..).symm)) /\
      (forall (Gamma : Type) [DecidableEq Gamma] (P : PDS Gamma) (p p' : P.P) (w w' : List Gamma),
        PDSConfigStep P p w p' w' <->
          Exists fun a : (localVarSemiring Gamma).D (.proper (List.replicate w.length ())
              (List.replicate w'.length ())) =>
            WPDSConfigStep (pdsToLocalVarWPDS P) p (List.replicate w.length ()) p'
              (List.replicate w'.length ()) a /\
            a (.mk w (List.length_replicate ..).symm) (.mk w' (List.length_replicate ..).symm))) /\
    -- (7.2) Conditional PDS finite closure, local boundedness, and forward/backward correspondence
    ((forall (Gamma : Type) (ds : List (FinDFA Gamma)),
        Exists fun K : Nat => Exists fun enc : CondClosureLang ds -> BoolVec K =>
          forall x y : CondClosureLang ds, enc x = enc y -> x = y) /\
      (forall (Gamma : Type) [DecidableEq Gamma] (ds : List (FinDFA Gamma)),
        LocallyBounded (condClosureSemiring ds).toIdempotentIndexedSemiring) /\
      (forall (Gamma : Type) [DecidableEq Gamma] (P : CondPDS Gamma) {p1 p2 : P.P}
          {w1 w2 : List Gamma},
        CondPDSStep P p1 w1 p2 w2 ->
        Exists fun w : List Gamma => Exists fun w1' : List Gamma => Exists fun w2' : List Gamma =>
          Exists fun a : (condClosureSemiring (P.rules.map CondRule.condDFA)).D (.proper w1' w2') =>
            WPDSStep (condPDSToWPDS P) p1 (.proper w1' w2') a p2 /\ a.1 w /\
            w1 = w1' ++ w /\ w2 = w2' ++ w) /\
      (forall (Gamma : Type) [DecidableEq Gamma] (P : CondPDS Gamma) {p1 p2 : P.P}
          {w1 w2 w : List Gamma}
          {a : (condClosureSemiring (P.rules.map CondRule.condDFA)).D (.proper w1 w2)},
        WPDSStep (condPDSToWPDS P) p1 (.proper w1 w2) a p2 -> a.1 w ->
        CondPDSStep P p1 (w1 ++ w) p2 (w2 ++ w))) /\
    -- (7.3) WSPDS: WQO closure, Lemma 7.3 ACC, Proposition 7.4, and coverability
    ((forall (Gamma : Type) (qo : QuasiOrder Gamma), IsWQO qo ->
        forall k : Nat, IsWQO (wordNQuasiOrder qo k)) /\
      (forall (Q : Type) (qo : QuasiOrder Q), IsWQO qo ->
        forall (I : Nat -> Q -> Prop), (forall n : Nat, IsIdeal qo.le (I n)) ->
        (forall n : Nat, forall x : Q, I n x -> I (n + 1) x) ->
        Exists fun N : Nat => forall m : Nat, N <= m -> forall x : Q, I m x <-> I N x) /\
      (forall (Gamma : Type) (qo : QuasiOrder Gamma), IsWQO qo ->
        LocallyBounded (wspdsSemiring qo).toIdempotentIndexedSemiring) /\
      (forall (Gamma : Type) (qo : QuasiOrder Gamma) (P : WSPDS Gamma qo)
          {p1 p2 : P.P} {w1 w2 w2' : List Gamma},
        WSPDSConfigStep P p1 w1 p2 w2' -> WordLe qo.le w2 w2' ->
        Exists fun a : (wspdsSemiring qo).D (.proper (List.replicate w1.length ())
            (List.replicate w2.length ())) =>
          WPDSConfigStep (wspdsToWPDS qo P) p1 (List.replicate w1.length ()) p2
            (List.replicate w2.length ()) a /\
          a.rel (.mk w1 (List.length_replicate ..).symm) (.mk w2 (List.length_replicate ..).symm)) /\
      (forall (Gamma : Type) (qo : QuasiOrder Gamma) (P : WSPDS Gamma qo)
          {p1 p2 : P.P} {w1 w2 : List Gamma}
          {a : (wspdsSemiring qo).D (.proper (List.replicate w1.length ())
            (List.replicate w2.length ()))},
        WPDSConfigStep (wspdsToWPDS qo P) p1 (List.replicate w1.length ()) p2
          (List.replicate w2.length ()) a ->
        a.rel (.mk w1 (List.length_replicate (n := w1.length) (a := ())).symm)
          (.mk w2 (List.length_replicate (n := w2.length) (a := ())).symm) ->
        Exists fun w2' : List Gamma => WSPDSConfigStep P p1 w1 p2 w2' /\ WordLe qo.le w2 w2') /\
      (forall (Gamma : Type) (qo : QuasiOrder Gamma) (hqo : IsWQO qo) (P : WSPDS Gamma qo)
          (p p' : P.P) (w_init w_tgt : List Gamma)
          (dec : (u : Unit) -> DecidableEq ((wspdsSemiring qo).D (.proper [u] []))),
        (Exists fun w2' : List Gamma =>
          WSPDSConfigStep P p w_init p' w2' /\ WordLe qo.le w_tgt w2') <->
          (evalAut (satRun (combinedWPDS (wspdsToWPDS qo P) p' (wspdsCoverTargetAut qo w_tgt)
            (.mk 0 (Nat.zero_lt_succ w_tgt.length))) dec (wspdsSemiring_locallyBounded qo hqo))
            (Sum.inl p) (List.replicate w_init.length ())
            (combState p' (.mk 0 (Nat.zero_lt_succ w_tgt.length))
              (.mk w_tgt.length (Nat.lt_succ_self w_tgt.length)))).rel
            (.mk w_init (List.length_replicate (n := w_init.length) (a := ())).symm)
            (.mk [] rfl))) /\
    -- (7.4) Transducer PDS local boundedness and Proposition 7.6
    ((forall (Gamma : Type) [DecidableEq Gamma] [FinAlpha Gamma] (T : ClosedTransductionSet Gamma),
        LocallyBounded (trpdsSemiring T).toIdempotentIndexedSemiring) /\
      (forall (Gamma : Type) [DecidableEq Gamma] [FinAlpha Gamma] (T : ClosedTransductionSet Gamma)
          (P : TrPDS Gamma T) {p1 p2 : P.P} {w1 w2 : List Gamma},
        TrPDSStep P p1 w1 p2 w2 ->
        Exists fun a : (trpdsSemiring T).D (.proper (List.replicate w1.length ())
            (List.replicate w2.length ())) =>
          WPDSConfigStep (trpdsToWPDS T P) p1 (List.replicate w1.length ()) p2
            (List.replicate w2.length ()) a /\
          T.eval (a (.mk w1 (List.length_replicate ..).symm)
            (.mk w2 (List.length_replicate ..).symm)) []) /\
      (forall (Gamma : Type) [DecidableEq Gamma] [FinAlpha Gamma] (T : ClosedTransductionSet Gamma)
          (P : TrPDS Gamma T) {p1 p2 : P.P} {w1 w2 : List Gamma}
          {a : (trpdsSemiring T).D (.proper (List.replicate w1.length ())
            (List.replicate w2.length ()))},
        WPDSConfigStep (trpdsToWPDS T P) p1 (List.replicate w1.length ()) p2
          (List.replicate w2.length ()) a ->
        T.eval (a (.mk w1 (List.length_replicate ..).symm)
          (.mk w2 (List.length_replicate ..).symm)) [] ->
        TrPDSStep P p1 w1 p2 w2)) := by
  refine And.intro (And.intro (fun Gamma _ => localVarSemiring_locallyBounded Gamma)
    (And.intro (fun _ _ P p p' w w' => sec_7_1_sig_equiv P p p' w w')
      (fun _ _ P p p' w w' => sec_7_1_config_equiv P p p' w w')))
    (And.intro (And.intro (fun _ ds => condClosure_finite ds)
      (And.intro (fun _ _ ds => condClosureSemiring_locallyBounded ds)
        (And.intro (fun _ _ P _ _ _ _ hc => sec_7_2_forward P hc)
          (fun _ _ P _ _ _ _ _ _ hs ha => sec_7_2_backward P hs ha))))
      (And.intro (And.intro (fun _ qo hqo k => wqo_wordN qo hqo k)
        (And.intro (fun _ _ hqo I hideal hchain => lemma_7_3_wqo_ideal_acc hqo I hideal hchain)
          (And.intro (fun _ qo hqo => wspdsSemiring_locallyBounded qo hqo)
            (And.intro (fun _ _ P _ _ _ _ _ hc hle => prop_7_4_forward P hc hle)
              (And.intro (fun _ _ P _ _ _ _ _ hc ha => prop_7_4_backward P hc ha)
                (fun _ qo hqo P p p' wi wt dec => sec_7_3_coverability_iff qo hqo P p p' wi wt dec))))))
        (And.intro (fun _ _ _ T => trpdsSemiring_locallyBounded T)
          (And.intro (fun _ _ _ T P _ _ _ _ hc => prop_7_6_forward T P hc)
            (fun _ _ _ T P _ _ _ _ _ hc ha => prop_7_6_backward T P hc ha)))))

/-! ## Section 4: Concrete Kernel-Checked Witnesses & Negative Controls -/

/-- Concrete `Bool`-stack arithmetic checks for `sigMul`, `sigJoin`, and distributivity (`rfl`). -/
theorem sig_concrete_witness :
    sigMul (.proper [true, false] [true]) (.proper [true, false] [false]) =
      .proper [true, false, false] [false] /\
    sigMul (.proper [true] [true]) (.proper [false] [false]) = .top /\
    sigJoin (.proper [true] [false]) (.proper [true, true] [false, true]) =
      .proper [true, true] [false, true] /\
    sigMul (sigJoin (.proper [true] [true]) (.proper [true, false] [true, false]))
      (.proper [true] [false]) =
      sigJoin (sigMul (.proper [true] [true]) (.proper [true] [false]))
        (sigMul (.proper [true, false] [true, false]) (.proper [true] [false])) :=
  And.intro rfl (And.intro rfl (And.intro rfl rfl))

/-- Sample unweighted pushdown rule over `Bool` (`Section 7.1`). -/
def samplePDSRule : PDSRule (Fin 2) Bool :=
  PDSRule.mk 0 true 1 [false, true]

/-- Sample 2-state unweighted pushdown system over `Bool` (`Section 7.1`). -/
def samplePDS : PDS Bool where
  P := Fin 2
  rules := [samplePDSRule]

/-- Concrete `Section 7.1` witness: `samplePDS` steps from `(0, [true, false])` to
`(1, [false, true, false])` and yields the exact `WPDSConfigStep` witness in `pdsToLocalVarWPDS`. -/
theorem sec_7_1_concrete_witness :
    PDSConfigStep samplePDS (0 : Fin 2) [true, false] (1 : Fin 2) [false, true, false] /\
    Exists fun a : (localVarSemiring Bool).D (.proper [(), ()] [(), (), ()]) =>
      WPDSConfigStep (pdsToLocalVarWPDS samplePDS) (0 : Fin 2) [(), ()] (1 : Fin 2) [(), (), ()] a /\
      a (.mk [true, false] rfl) (.mk [false, true, false] rfl) := by
  have hc : PDSConfigStep samplePDS (0 : Fin 2) [true, false] (1 : Fin 2) [false, true, false] :=
    @PDSConfigStep.step _ samplePDS samplePDSRule
      (by dsimp [samplePDS]; exact List.mem_cons_self ..) [false]
  exact And.intro hc
    ((sec_7_1_config_equiv samplePDS (0 : Fin 2) (1 : Fin 2) [true, false] [false, true, false]).mp hc)

/-- Two-state `FinDFA Bool` accepting all-`true` stack tails (`Section 7.2`). -/
def condAllTrueDFA : FinDFA Bool where
  Q := Bool
  start := true
  step q b := q && b
  accept q := q

/-- Sample conditional pushdown rule gated by `condAllTrueDFA` (`Section 7.2`). -/
def sampleCondRule : CondRule (Fin 2) Bool :=
  CondRule.mk 0 false 1 [true] condAllTrueDFA

/-- Sample 2-state conditional pushdown system gated by `condAllTrueDFA` (`Section 7.2`). -/
def sampleCondPDS : CondPDS Bool where
  P := Fin 2
  rules := [sampleCondRule]

/-- Concrete `Section 7.2` witness: `sampleCondPDS` fires on tail `[true]`, fails on `[false]`,
and transfers to a `WPDSStep` in `condPDSToWPDS sampleCondPDS`. -/
theorem sec_7_2_concrete_witness :
    CondPDSStep sampleCondPDS (0 : Fin 2) [false, true] (1 : Fin 2) [true, true] /\
    Not (condAllTrueDFA.Accepts [false]) /\
    Exists fun w : List Bool => Exists fun w1' : List Bool => Exists fun w2' : List Bool =>
      Exists fun a : (condClosureSemiring (sampleCondPDS.rules.map CondRule.condDFA)).D
          (.proper w1' w2') =>
        WPDSStep (condPDSToWPDS sampleCondPDS) (0 : Fin 2) (.proper w1' w2') a (1 : Fin 2) /\
        a.1 w /\ [false, true] = w1' ++ w /\ [true, true] = w2' ++ w := by
  have hc : CondPDSStep sampleCondPDS (0 : Fin 2) [false, true] (1 : Fin 2) [true, true] :=
    @CondPDSStep.step _ sampleCondPDS sampleCondRule
      (by dsimp [sampleCondPDS]; exact List.mem_cons_self ..) [true] rfl
  refine And.intro hc (And.intro (fun h => by cases h) (sec_7_2_forward sampleCondPDS hc))

/-- Monotone Boolean quasi-order `false <= true` (`Section 7.3`). -/
def boolQuasiOrder : QuasiOrder Bool where
  le a b := a = false \/ b = true
  refl b := by cases b with | false => exact Or.inl rfl | true => exact Or.inr rfl
  trans a b c h1 h2 := by
    cases a with
    | false => exact Or.inl rfl
    | true =>
      cases h1 with
      | inl hf => cases hf
      | inr hb =>
        subst hb
        cases h2 with
        | inl hf => cases hf
        | inr hc => exact Or.inr hc

/-- Pigeonhole proof that `boolQuasiOrder` is a well-quasi-order (`0`-black-box). -/
theorem boolQuasiOrder_wqo : IsWQO boolQuasiOrder := by
  intro f
  cases h0 : f 0 with
  | false => exact Exists.intro 0 (Exists.intro 1 (And.intro (by decide) (Or.inl h0)))
  | true =>
    cases h1 : f 1 with
    | true => exact Exists.intro 0 (Exists.intro 1 (And.intro (by decide) (Or.inr h1)))
    | false => exact Exists.intro 1 (Exists.intro 2 (And.intro (by decide) (Or.inl h1)))

/-- Sample monotone WSPDS rule over `boolQuasiOrder` (`Section 7.3`). -/
def sampleWSRule : WSPDSRule (Fin 2) boolQuasiOrder where
  src := 0
  dst := 1
  pushLen := 2
  step := fun b => if b then some (.mk [true, false] rfl) else none
  step_monotone := fun a b u hab h => by
    cases a with
    | false => simp at h
    | true =>
      have hb : b = true := by
        cases hab with
        | inl hf => cases hf
        | inr ht => exact ht
      subst hb
      have hu : u = .mk [true, false] rfl := Option.some.inj h.symm
      subst hu
      exact Exists.intro (.mk [true, false] rfl)
        (And.intro rfl (.cons (Or.inr rfl) (.cons (Or.inl rfl) .nil)))

/-- Sample 2-state WSPDS over `boolQuasiOrder` (`Section 7.3`). -/
def sampleWSPDS : WSPDS Bool boolQuasiOrder where
  P := Fin 2
  rules := [sampleWSRule]

/-- Concrete `Section 7.3` coverability witness certifying both the operational run and its
`sec_7_3_coverability_iff` `satRun` translation. -/
theorem sec_7_3_concrete_coverability_witness
    (dec : (u : Unit) -> DecidableEq ((wspdsSemiring boolQuasiOrder).D (.proper [u] []))) :
    (Exists fun w2' : List Bool =>
      WSPDSConfigStep sampleWSPDS (0 : Fin 2) [true, false] (1 : Fin 2) w2' /\
      WordLe boolQuasiOrder.le [false, false, false] w2') /\
    (evalAut (satRun (combinedWPDS (wspdsToWPDS boolQuasiOrder sampleWSPDS) (1 : Fin 2)
        (wspdsCoverTargetAut boolQuasiOrder [false, false, false]) (.mk 0 (by decide)))
        dec (wspdsSemiring_locallyBounded boolQuasiOrder boolQuasiOrder_wqo))
      (Sum.inl (0 : Fin 2)) [(), ()]
      (combState (1 : Fin 2) (.mk 0 (by decide)) (.mk 3 (by decide)))).rel
      (.mk [true, false] rfl) (.mk [] rfl) := by
  have hcfg : WSPDSConfigStep sampleWSPDS (0 : Fin 2) [true, false] (1 : Fin 2) [true, false, false] :=
    @WSPDSConfigStep.step _ _ sampleWSPDS sampleWSRule
      (by dsimp [sampleWSPDS]; exact List.mem_cons_self ..) true (.mk [true, false] rfl) [false] rfl
  have hcov : Exists fun w2' : List Bool =>
      WSPDSConfigStep sampleWSPDS (0 : Fin 2) [true, false] (1 : Fin 2) w2' /\
      WordLe boolQuasiOrder.le [false, false, false] w2' :=
    Exists.intro [true, false, false]
      (And.intro hcfg (.cons (Or.inl rfl) (.cons (Or.inl rfl) (.cons (Or.inl rfl) .nil))))
  refine And.intro hcov ?_
  exact (sec_7_3_coverability_iff boolQuasiOrder boolQuasiOrder_wqo sampleWSPDS
    (0 : Fin 2) (1 : Fin 2) [true, false] [false, false, false] dec).mp hcov

/-- Concrete two-element closed letter-to-letter transduction set over `Unit` (`false = tZero`,
`true = tOne`, `Section 7.4`). -/
def unitTransSet : ClosedTransductionSet Unit where
  Carrier := Bool
  eval b _ := b = true
  tZero := false
  tOne := true
  union := Bool.or
  comp := Bool.and
  leftQuot _ b := b
  bound := 2
  enc b := if b then 1 else 0
  enc_inj {t1 t2} h := by cases t1 <;> cases t2 <;> first | rfl | cases h
  union_assoc := Bool.or_assoc
  tZero_union := Bool.false_or
  union_tZero := Bool.or_false
  union_comm := Bool.or_comm
  union_idem := Bool.or_self
  comp_assoc := Bool.and_assoc
  tOne_comp := Bool.true_and
  comp_tOne := Bool.and_true
  left_distrib := Bool.and_or_distrib_left
  right_distrib := Bool.and_or_distrib_right
  tZero_comp := Bool.false_and
  comp_tZero := Bool.and_false
  leftQuot_tZero _ := rfl
  leftQuot_union _ _ _ := rfl
  leftQuot_tOne_eq _ := rfl
  leftQuot_tOne_ne h := False.elim (h rfl)
  leftQuot_comp a b t1 t2 := by
    have hfold_false : forall xs : List Unit,
        List.foldr (fun (_ : Unit) (acc : Bool) => false || acc) false xs = false := by
      intro xs
      induction xs with
      | nil => rfl
      | cons _ _ ih => exact ih
    cases t1 <;> cases t2
    . exact (hfold_false _).symm
    . exact (hfold_false _).symm
    . exact (hfold_false _).symm
    . cases hu : (FinAlpha.univ : List Unit) with
      | nil =>
        have hm := FinAlpha.mem_univ ()
        rw [hu] at hm
        cases hm
      | cons _ _ => rfl
  eval_tZero _ h := Bool.noConfusion h
  eval_tOne _ := Iff.intro (fun _ _ _ => rfl) (fun _ => rfl)
  eval_union t1 t2 _ := iff_of_eq (Bool.or_eq_true t1 t2)
  eval_comp t1 t2 ps := Iff.intro
    (fun h =>
      let h12 := (iff_of_eq (Bool.and_eq_true t1 t2)).mp h
      Exists.intro (List.replicate ps.length ())
        (And.intro (List.length_replicate ..) (And.intro h12.1 h12.2)))
    (fun h => match h with
      | .intro _ (.intro _ (.intro h1 h2)) =>
        (iff_of_eq (Bool.and_eq_true t1 t2)).mpr (And.intro h1 h2))
  eval_leftQuot _ _ _ := Iff.rfl

/-- Sample transducer pushdown rule over `unitTransSet` (`Section 7.4`). -/
def sampleTrRule : TrPDSRule (Fin 2) Unit unitTransSet :=
  TrPDSRule.mk 0 () 1 [(), ()] unitTransSet.tOne

/-- Sample 2-state transducer pushdown system over `unitTransSet` (`Section 7.4`). -/
def sampleTrPDS : TrPDS Unit unitTransSet where
  P := Fin 2
  rules := [sampleTrRule]

/-- Concrete `Section 7.4` witness: `sampleTrPDS` steps from `(0, [(), ()])` to `(1, [(), (), ()])`
and lifts via `prop_7_6_forward` into `trpdsToWPDS`. -/
theorem sec_7_4_concrete_witness :
    TrPDSStep sampleTrPDS (0 : Fin 2) [(), ()] (1 : Fin 2) [(), (), ()] /\
    Exists fun a : (trpdsSemiring unitTransSet).D (.proper [(), ()] [(), (), ()]) =>
      WPDSConfigStep (trpdsToWPDS unitTransSet sampleTrPDS) (0 : Fin 2) [(), ()] (1 : Fin 2)
        [(), (), ()] a /\
      unitTransSet.eval (a (.mk [(), ()] rfl) (.mk [(), (), ()] rfl)) [] := by
  have hc : TrPDSStep sampleTrPDS (0 : Fin 2) [(), ()] (1 : Fin 2) [(), (), ()] :=
    @TrPDSStep.step _ _ sampleTrPDS sampleTrRule
      (by dsimp [sampleTrPDS]; exact List.mem_cons_self ..) [()] [()] rfl
      ((unitTransSet.eval_tOne _).mpr (fun _ _ => rfl))
  exact And.intro hc (prop_7_6_forward unitTransSet sampleTrPDS hc)

/-- Combined negative-control and kernel-witness suite certifying: Figure 1 `P_ex` exact height `6`,
`FiveOM` and Suwimonteerabuth non-distributivity, `Bool x Bool` single-path insufficiency,
partial-monotone non-ideal counterexample, `StackSig` arithmetic, and `Section 7.1-7.4` witnesses. -/
theorem minamide16_witness_and_control_suite :
    (satFuel pexWPDS (fun _ x y =>
        if h : x.1 = y.1 then isTrue (HeightDom.ext_val h)
        else isFalse (fun heq => h (congrArg Subtype.val heq))) 8 = some pexAut /\
      (pexAut.edge (0 : Fin 4) () (3 : Fin 4)).1 = some 6 /\
      IsIndexedLUB (heightIndexedSemiring Unit).toIdempotentIndexedSemiring (.proper [()] [])
        (fun a => WPDSStep pexWPDS (0 : Fin 4) (.proper [()] []) a (3 : Fin 4))
        (pexAut.edge (0 : Fin 4) () (3 : Fin 4))) /\
    (evalAut ceAut (0 : Fin 4) [(), ()] (3 : Fin 4) = (true, true) /\
      (forall a, AutTrans ceAut (0 : Fin 4) [(), ()] (3 : Fin 4) a -> Not (a = (true, true)))) /\
    (let qo : QuasiOrder Bool :=
        { le := fun a b => a = false \/ b = true
          refl := fun b => by cases b <;> simp
          trans := fun a b c _ _ => by cases a <;> cases b <;> cases c <;> simp_all }
      let phi : Bool -> Option Bool := fun b => if b then none else some false
      let X : Bool -> Prop := fun _ => True
      let pre : Bool -> Prop := fun a => Exists fun u : Bool => phi a = some u /\ X u
      (forall a b u v : Bool, qo.le a b -> phi a = some u -> phi b = some v -> qo.le u v) /\
      IsIdeal qo.le X /\ Not (IsIdeal qo.le pre)) /\
    (sigMul (.proper [true, false] [true]) (.proper [true, false] [false]) =
        .proper [true, false, false] [false] /\
      PDSConfigStep samplePDS (0 : Fin 2) [true, false] (1 : Fin 2) [false, true, false] /\
      CondPDSStep sampleCondPDS (0 : Fin 2) [false, true] (1 : Fin 2) [true, true] /\
      WSPDSConfigStep sampleWSPDS (0 : Fin 2) [true, false] (1 : Fin 2) [true, false, false] /\
      TrPDSStep sampleTrPDS (0 : Fin 2) [(), ()] (1 : Fin 2) [(), (), ()]) := by
  have hpex := example_5_7_pex_height_6_witness
  have hce := min16_e1_single_path_counterexample
  have hpm := partial_monotone_not_ideal
  refine And.intro (And.intro rfl (And.intro hpex.2.2.2.2.2.2.1 hpex.2.2.2.2.2.2.2.1))
    (And.intro (And.intro hce.2.1 hce.2.2.2)
      (And.intro hpm (And.intro sig_concrete_witness.1
        (And.intro sec_7_1_concrete_witness.1
          (And.intro sec_7_2_concrete_witness.1
            (And.intro (@WSPDSConfigStep.step _ _ sampleWSPDS sampleWSRule
              (by dsimp [sampleWSPDS]; exact List.mem_cons_self ..) true (.mk [true, false] rfl) [false] rfl)
              sec_7_4_concrete_witness.1))))))

/-! ## Section 5: Master Minamide (2016) Atlas Package and Theorem -/

/-- Master package bundling every main theorem, counterexample, and application of Minamide
(2016) across Sections 3-7 and Appendices A-C. -/
structure Minamide16Atlas : Prop where
  -- Sections 3, 4, 5.4, 6 and Appendix A: M_Gamma, WeightStructure functor, height & graded semiring.
  foundations :
    (forall (Gamma : Type) [DecidableEq Gamma] (s1 s2 s3 : StackSig Gamma),
      sigMul (sigMul s1 s2) s3 = sigMul s1 (sigMul s2 s3)) /\
    (forall (Gamma : Type) [DecidableEq Gamma] (s1 s2 s3 : StackSig Gamma),
      sigMul (sigJoin s1 s2) s3 = sigJoin (sigMul s1 s3) (sigMul s2 s3)) /\
    (forall (Gamma : Type) [DecidableEq Gamma] (s3 s1 s2 : StackSig Gamma),
      sigMul s3 (sigJoin s1 s2) = sigJoin (sigMul s3 s1) (sigMul s3 s2)) /\
    (forall (Gamma : Type) [DecidableEq Gamma] (W : WeightStructure Gamma),
      (W.toConvIndexedSemiring).D = W.toD) /\
    (forall (Gamma : Type) [DecidableEq Gamma],
      LocallyBounded (heightIndexedSemiring Gamma).toIdempotentIndexedSemiring) /\
    (forall (M : Type) [JoinOrderedMonoid M] (S : ConvIndexedSemiring M),
      Nonempty (SemiringStr (GradedElem M S.D)))
  -- Sections 4-5: Prop 5.4, Thm 5.6, Lems 5.8-5.9, repaired total-weight cor, Sec 5.3 reachability.
  wpds_saturation :
    (forall (Gamma : Type) [DecidableEq Gamma] (S : ConvIndexedSemiring (StackSig Gamma))
        (P : IndexedWPDS S.toIndexedSemiring) (p p' : P.P) (w : List Gamma)
        (a : S.D (.proper w [])),
      WPDSConfigStep P p w p' [] a <-> WPDSStep P p (.proper w []) a p') /\
    (forall (Gamma : Type) [DecidableEq Gamma] (S : IdempotentIndexedSemiring (StackSig Gamma))
        (P : IndexedWPDS S.toIndexedSemiring)
        (dec : forall g : Gamma, DecidableEq (S.D (.proper [g] []))) (hlb : LocallyBounded S),
      EdgeSubWPDSSum P (satRun P dec hlb) /\ Saturated P (satRun P dec hlb)) /\
    (forall (Gamma : Type) [DecidableEq Gamma] (S : IdempotentIndexedSemiring (StackSig Gamma))
        (P : IndexedWPDS S.toIndexedSemiring) (A : WAut S P.P),
      EdgeSubWPDSSum P A -> Saturated P A -> forall (p p' : P.P) (w : List Gamma),
      IsIndexedLUB S (.proper w []) (fun a => WPDSStep P p (.proper w []) a p')
        (evalAut A p w p') /\
      IsIndexedLUB (restrictToWords S) w (AutTrans A p w p') (evalAut A p w p')) /\
    (forall (Gamma : Type) [DecidableEq Gamma] [FinAlpha Gamma]
        (S : IdempotentIndexedSemiring (StackSig Gamma)) (P : IndexedWPDS S.toIndexedSemiring)
        (p' : P.P) (Q_A : Type) [FinAlpha Q_A] [DecidableEq Q_A]
        (A : IndexedWAut (restrictToWords S) Q_A) (q0 : Q_A) (isFinal : Q_A -> Bool),
      (forall q g, A.edge q g q0 = S.zero (.proper [g] [])) ->
      forall {A_comb : WAut S (Sum P.P Q_A)},
      EdgeSubWPDSSum (combinedWPDS P p' A q0) A_comb ->
      Saturated (combinedWPDS P p' A q0) A_comb ->
      forall (p : P.P) (w : List Gamma),
      IsIndexedLUB S (.proper w []) (RegTargetTerm P A q0 isFinal p w p')
        (finSum S.toIndexedSemiring (.proper w []) (FinAlpha.univ : List Q_A)
          (fun q => if isFinal q then evalAut A_comb (Sum.inl p) w (combState p' q0 q)
                    else S.zero (.proper w []))))
  -- Sections 7.1-7.4 and Appendices B-C pushdown extensions.
  applications :
    (forall (Gamma : Type) [FinAlpha Gamma],
      LocallyBounded (localVarSemiring Gamma).toIdempotentIndexedSemiring) /\
    (forall (Gamma : Type) [DecidableEq Gamma] (P : PDS Gamma) (p p' : P.P) (w w' : List Gamma),
      PDSConfigStep P p w p' w' <->
        Exists fun a : (localVarSemiring Gamma).D (.proper (List.replicate w.length ())
            (List.replicate w'.length ())) =>
          WPDSConfigStep (pdsToLocalVarWPDS P) p (List.replicate w.length ()) p'
            (List.replicate w'.length ()) a /\
          a (.mk w (List.length_replicate ..).symm) (.mk w' (List.length_replicate ..).symm)) /\
    (forall (Gamma : Type) [DecidableEq Gamma] (ds : List (FinDFA Gamma)),
      LocallyBounded (condClosureSemiring ds).toIdempotentIndexedSemiring) /\
    (forall (Gamma : Type) [DecidableEq Gamma] (P : CondPDS Gamma) {p1 p2 : P.P}
        {w1 w2 : List Gamma},
      CondPDSStep P p1 w1 p2 w2 ->
      Exists fun w : List Gamma => Exists fun w1' : List Gamma => Exists fun w2' : List Gamma =>
        Exists fun a : (condClosureSemiring (P.rules.map CondRule.condDFA)).D (.proper w1' w2') =>
          WPDSStep (condPDSToWPDS P) p1 (.proper w1' w2') a p2 /\ a.1 w /\
          w1 = w1' ++ w /\ w2 = w2' ++ w) /\
    (forall (Gamma : Type) (qo : QuasiOrder Gamma) (hqo : IsWQO qo) (P : WSPDS Gamma qo)
        (p p' : P.P) (w_init w_tgt : List Gamma)
        (dec : (u : Unit) -> DecidableEq ((wspdsSemiring qo).D (.proper [u] []))),
      (Exists fun w2' : List Gamma =>
        WSPDSConfigStep P p w_init p' w2' /\ WordLe qo.le w_tgt w2') <->
        (evalAut (satRun (combinedWPDS (wspdsToWPDS qo P) p' (wspdsCoverTargetAut qo w_tgt)
          (.mk 0 (Nat.zero_lt_succ w_tgt.length))) dec (wspdsSemiring_locallyBounded qo hqo))
          (Sum.inl p) (List.replicate w_init.length ())
          (combState p' (.mk 0 (Nat.zero_lt_succ w_tgt.length))
            (.mk w_tgt.length (Nat.lt_succ_self w_tgt.length)))).rel
          (.mk w_init (List.length_replicate (n := w_init.length) (a := ())).symm)
          (.mk [] rfl)) /\
    (forall (Gamma : Type) [DecidableEq Gamma] [FinAlpha Gamma] (T : ClosedTransductionSet Gamma)
        (P : TrPDS Gamma T) {p1 p2 : P.P} {w1 w2 : List Gamma},
      TrPDSStep P p1 w1 p2 w2 ->
      Exists fun a : (trpdsSemiring T).D (.proper (List.replicate w1.length ())
          (List.replicate w2.length ())) =>
        WPDSConfigStep (trpdsToWPDS T P) p1 (List.replicate w1.length ()) p2
          (List.replicate w2.length ()) a /\
        T.eval (a (.mk w1 (List.length_replicate ..).symm)
          (.mk w2 (List.length_replicate ..).symm)) [])
  -- Explicit negative controls and kernel-verified concrete witnesses (incl. Ex 5.7 P_ex).
  controls_and_witnesses :
    (evalAut ceAut (0 : Fin 4) [(), ()] (3 : Fin 4) = (true, true) /\
      (forall a, AutTrans ceAut (0 : Fin 4) [(), ()] (3 : Fin 4) a -> Not (a = (true, true)))) /\
    ((pexAut.edge (0 : Fin 4) () (3 : Fin 4)).1 = some 6 /\
      IsIndexedLUB (heightIndexedSemiring Unit).toIdempotentIndexedSemiring (.proper [()] [])
        (fun a => WPDSStep pexWPDS (0 : Fin 4) (.proper [()] []) a (3 : Fin 4))
        (pexAut.edge (0 : Fin 4) () (3 : Fin 4))) /\
    (let addFive : GradedElem FiveOM (fun _ => Unit) -> GradedElem FiveOM (fun _ => Unit) ->
        GradedElem FiveOM (fun _ => Unit) := fun x y =>
      match x, y with
      | .bot, _ => y
      | _, .bot => x
      | .elem m1 _, .elem m2 _ => .elem (FiveOM.join m1 m2) ()
    let mulFive := GradedElem.mul fiveOMConvSemiring
    Not (mulFive (addFive (.elem .a ()) (.elem .b ())) (.elem .c ()) =
      addFive (mulFive (.elem .a ()) (.elem .c ())) (mulFive (.elem .b ()) (.elem .c ())))) /\
    (sigMul (.proper [true, false] [true]) (.proper [true, false] [false]) =
        .proper [true, false, false] [false] /\
      PDSConfigStep samplePDS (0 : Fin 2) [true, false] (1 : Fin 2) [false, true, false] /\
      CondPDSStep sampleCondPDS (0 : Fin 2) [false, true] (1 : Fin 2) [true, true] /\
      WSPDSConfigStep sampleWSPDS (0 : Fin 2) [true, false] (1 : Fin 2) [true, false, false] /\
      TrPDSStep sampleTrPDS (0 : Fin 2) [(), ()] (1 : Fin 2) [(), (), ()])

/-- **Master Atlas Theorem (`minamide16_indexed_wpds_atlas`):** Certifies the full Minamide (2016)
indexed weighted pushdown system framework across `M1a`, `M1b`, `M2`, `M3 Core`, and `M3 Theorem`
inside `{propext, Classical.choice, Quot.sound}` with zero Mathlib and zero black-box rules. -/
theorem minamide16_indexed_wpds_atlas : Minamide16Atlas where
  foundations :=
    let hf := minamide16_stackSig_and_weight_foundations
    And.intro hf.1.1
      (And.intro hf.1.2.2.2.2.2.2.2.1
        (And.intro hf.1.2.2.2.2.2.2.2.2.1
          (And.intro (fun Gamma _ W => (hf.2.1.2 Gamma W).1)
            (And.intro hf.2.2.1 hf.2.2.2.1))))
  wpds_saturation :=
    let hs := minamide16_wpds_saturation_theorems
    And.intro hs.1.2.2.2
      (And.intro hs.2.1.2.2.2.2.2.2.2.1
        (And.intro hs.2.1.2.2.2.2.2.2.1 hs.2.2.2))
  applications :=
    let ha := minamide16_pushdown_applications
    And.intro ha.1.1
      (And.intro ha.1.2.2
        (And.intro ha.2.1.2.1
          (And.intro ha.2.1.2.2.1
            (And.intro ha.2.2.1.2.2.2.2.2 ha.2.2.2.2.1))))
  controls_and_witnesses :=
    let hw := minamide16_witness_and_control_suite
    let hf := minamide16_stackSig_and_weight_foundations
    And.intro hw.2.1
      (And.intro hw.1.2
        (And.intro hf.2.2.2.2.2.1 hw.2.2.2))

end PNP.Minamide16
