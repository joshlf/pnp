/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Picantin19MealyAndQuadNormCore
import PNP.Picantin19AutomaticonBridgeTheorem
import PNP.Picantin19AutomaticonExamplesCore

/-!
# Automatic Semigroups vs Automaton Semigroups: Master Atlas (Picantin 2019)

Pure Core Lean 4 (`0` external libraries, completely self-contained) master atlas
unifying and certifying the formalization of Matthieu Picantin,
*"Automatic Semigroups vs Automaton Semigroups"* (*ICALP 2019*, LIPIcs Vol. 132,
Article No. 124, pp. 124:1-124:15, `doi:10.4230/LIPIcs.ICALP.2019.124`; full version
`arXiv:1609.09364v5`, `doi:10.48550/arXiv.1609.09364`), across all four modules:

1. **Module 1 (`PNP.Picantin19MealyAndQuadNormCore`):**
   - Complete Mealy automata `MealyAuto Q Sigma`, involutive duality
     `A.dual.dual = A`, left-to-right actions `sigmaWord` (`End(Sigma^*)^{op}`),
     cross-diagram input decomposition, and constructive residual finiteness of every
     automaton semigroup `<A>^+` and monoid `<A>_+^1` via `EndLen Sigma L`.
   - Normalisations `Normalisation Q`, quadratic normalisations `QuadNorm Q`, breadth
     `(d, p)`, two-cycle closure (`two_cycle_normal_of_n121_eq_n2121`), constructive
     RTL extension `QuadNorm.ofCondDiamond`, and quotient congruences `EqN` / `EqN1`.
2. **Module 2 (`PNP.Picantin19AutomaticonBridgeTheorem`):**
   - Automaticon `M_{Q,N}`, dual Thurston transducer `T_{Q,N} = d(M_{Q,N})`,
     cross-diagram congruence (`eqN_cross_diagram`), and iterated transducer
     evaluation (`thurston_computes_norm`).
   - Top-approximation (`lemma10_eqN1_of_actionEq`), bidirectional
     bottom-approximation (`prop11_iff`), main monoid/semigroup isomorphism
     (`theorem12_monoidIso`, `theorem12_semigroupIso`), and residual finiteness
     (`corollary13_quotMonoid_residuallyFinite`).
   - Right-automaticity (`cor15_rightAutomatic`) via pure Init-only `Baudru21.FinDFA`
     recognizers under Epstein-Thurston max-padding and the two-unit drop bound,
     paired with the Myhill-Nerode refutation (`free1_rawPad_not_regular_fwd` and
     `free1_rawPad_not_regular_rev`) of raw product-length padding on `{a}^*`.
3. **Module 3 (`PNP.Picantin19AutomaticonExamplesCore`):**
   - Certified positive structures and negative controls for `Example 16` (arbitrary
     monoids `M` and `J = Z / 3 Z`, breadth `(3, 2)`), `Example 17` (bicyclic monoid
     `B`: breadth `(3, 4)`, failure of `CondDiamond` and residual finiteness, and proof
     that `B` is isomorphic to no `AutomatonMonoid A`), `Example 18` (`BS^+(1, 0)`,
     breadth `(3, 3)`), `Example 21` (Malcev's monoid `T` with adjoined unit, breadth
     `(3, 3)`), `Example 22` (rank-2 plactic monoid `P_2`: refutation of raw
     `n(1 x) = x 1` and certification of fixed `n(x 1) = 1 x`, breadth `(3, 3)`),
     `Example 23` (`B_3^+` on 6 simple elements, breadth `(3, 3)`), and `Example 24`
     (`W` with tight `(11, 10)` breadth and non-extendability to any `QuadNorm`).
4. **Module 4 (`PNP.Picantin19AutomaticonSemigroupAtlas`):**
   - Concrete `cor15_rightAutomatic` instantiations for `Z3Gen`, `BS10Gen`,
     `MalcevGen`, `P2Gen`, and `B3Gen`, section-level certificates, and the unified
     `Picantin19Atlas` / `picantin19_master_atlas` theorem.
-/

set_option autoImplicit false

namespace PNP.Picantin19

/-! ## Section 1: Mealy Automaton Duality and `EndLen` Residual Finiteness -/

/-- Bundles Mealy automaton duality (`d(d(A)) = A`), left-to-right `sigmaWord` / `tauWord`
    cross-diagram composition laws, and constructive residual finiteness of `<A>^+` and
    `<A>_+^1` via the finite length-preserving endomorphism semigroups `EndLen Sigma L`. -/
theorem mealy_duality_and_residual_finiteness :
    (forall {Q Sigma : Type} (A : MealyAuto Q Sigma), A.dual.dual = A) /\
      (forall {Q Sigma : Type} (A : MealyAuto Q Sigma) (u v : List Q) (s : List Sigma),
        sigmaWord A (u ++ v) s = sigmaWord A v (sigmaWord A u s) /\
          (sigmaWord A u s).length = s.length) /\
      (forall {Q Sigma : Type} (A : MealyAuto Q Sigma) (u v : List Sigma) (w : List Q),
        sigmaWord A w (u ++ v) = sigmaWord A w u ++ sigmaWord A (tauWord A u w) v /\
          tauWord A (u ++ v) w = tauWord A v (tauWord A u w) /\
          (tauWord A u w).length = w.length /\
          Exists fun z : List Sigma => sigmaWord A w (u ++ v) = sigmaWord A w u ++ z) /\
      (forall {Q Sigma : Type} [DecidableEq Sigma] [LhoteMS19.FinType Sigma]
        (A : MealyAuto Q Sigma) (L : Nat) (u v : List Q),
        endLenAction A L (u ++ v) =
          (EndLen Sigma L).mul (endLenAction A L u) (endLenAction A L v) /\
        (ActionEq A u v -> endLenAction A L u = endLenAction A L v)) /\
      (forall {Q Sigma : Type} [DecidableEq Sigma] [LhoteMS19.FinType Sigma]
        (A : MealyAuto Q Sigma) (u v : List Q) (s : List Sigma),
        Not (sigmaWord A u s = sigmaWord A v s) ->
          Not (endLenAction A s.length u = endLenAction A s.length v)) /\
      (forall {Q Sigma : Type} [DecidableEq Sigma] [LhoteMS19.FinType Sigma]
        (A : MealyAuto Q Sigma),
        ResiduallyFiniteSemigroup (AutomatonSemigroup A) (automatonSemigroupMul A) /\
          ResiduallyFiniteMonoid (AutomatonMonoid A)) :=
  And.intro (fun A => MealyAuto.dual_dual A)
    (And.intro (fun A u v s => And.intro (sigmaWord_append A u v s) (sigmaWord_length A u s))
      (And.intro (fun A u v w => And.intro (sigmaWord_input_append A u v w)
          (And.intro (tauWord_append A u v w)
            (And.intro (tauWord_length A u w) (sigmaWord_prefix A w u v))))
        (And.intro (fun A L u v => And.intro (endLenAction_append A L u v)
            (fun h => endLenAction_of_actionEq A L h))
          (And.intro (fun A _ _ _ hne => endLenAction_ne_of_action_ne A hne)
            (fun A => And.intro (automatonSemigroup_residuallyFinite A)
              (automatonMonoid_residuallyFinite A))))))

/-! ## Section 2: Quadratic Normalisations, Two-Cycle Lemma, and Extension -/

/-- Bundles constructive RTL extension (`QuadNorm.ofCondDiamond`), the two-cycle closure
    lemma (`two_cycle_normal_of_n121_eq_n2121`), and unit-commutation laws under `CondOne`. -/
theorem quadNorm_extension_and_two_cycle :
    (forall {Q : Type} (n2 : Q -> Q -> Prod Q Q) (hd : CondDiamond n2),
      let N := QuadNorm.ofCondDiamond n2 hd
      n2Pair N.toNormalisation = n2 /\
        (forall w : List Q, N.n w = normRTL n2 w) /\
        (forall w : List Q, AdjNormal n2 (N.n w)) /\
        (forall (pos : List Nat) (w : List Q),
          normRTL n2 (applySeq n2 pos w) = normRTL n2 w)) /\
      (forall {Q : Type} (N : QuadNorm Q),
        (forall a b c : Q,
          n121 (n2Pair N.toNormalisation) a b c = n2121 (n2Pair N.toNormalisation) a b c) ->
        (forall a b c : Q,
          N.n [a, b, c] =
            [(n121 (n2Pair N.toNormalisation) a b c).1,
             (n121 (n2Pair N.toNormalisation) a b c).2.1,
             (n121 (n2Pair N.toNormalisation) a b c).2.2]) /\
          CondDiamond (n2Pair N.toNormalisation) /\ HasBreadth N 4 3) /\
      (forall {Q : Type} (N : QuadNorm Q) (u1 : Q),
        CondOneN N.toNormalisation u1 ->
        (forall w : List Q, N.n (u1 :: w) = u1 :: N.n w) /\
        (forall w : List Q, N.n (w ++ [u1]) = u1 :: N.n w) /\
        (forall (r : Nat) (x : List Q),
          N.n (List.replicate r u1 ++ x) = N.n (x ++ List.replicate r u1)) /\
        (forall {u v : List Q},
          EqN1 N.toNormalisation u1 u v -> u.length = v.length -> EqN N.toNormalisation u v)) :=
  And.intro (fun n2 hd =>
      And.intro rfl
        (And.intro (fun w => (QuadNorm.ofCondDiamond n2 hd).n_eq_normRTL hd w)
          (And.intro (fun w => normRTL_adjNormal n2 hd w)
            (fun pos w => normRTL_applySeq_eq n2 hd pos w))))
    (And.intro (fun N heq => two_cycle_normal_of_n121_eq_n2121 N heq)
      (fun N u1 h1 => And.intro (N.n_cons_one u1 h1)
        (And.intro (N.n_append_one u1 h1)
          (And.intro (N.n_replicate_one_comm u1 h1)
            (fun h hlen => eqN_of_eqN1_eq_len N u1 h1 h hlen)))))

/-! ## Section 3: Automaticon Bridge (`Lem 10`, `Prop 11`, `Thm 12`, `Cor 13`) -/

/-- Bundles the core automatic-vs-automaton semigroup bridge (`Lemma 10`, `Proposition 11`,
    `Theorem 12`, and `Corollary 13`), dual Thurston transducer `T_{Q,N} = d(M_{Q,N})`,
    and cross-diagram congruence `eqN_cross_diagram`. -/
theorem automaticon_bridge_lem10_prop11_thm12_cor13 :
    (forall {Q : Type} (n2 : Q -> Q -> Prod Q Q), (thurstonOfN2 n2).dual = mealyOfN2 n2) /\
      (forall {Q : Type} (N : Normalisation Q) (w s : List Q),
        EqN N (s.reverse ++ w)
          (tauWord (mealyOfNorm N) s w ++ (sigmaWord (mealyOfNorm N) w s).reverse)) /\
      (forall {Q : Type} (N : QuadNorm Q),
        CondDiamond (n2Pair N.toNormalisation) ->
        forall w : List Q, normLTR (n2Pair N.toNormalisation) w = N.n w) /\
      (forall {Q : Type} (N : QuadNorm Q) (u1 : Q) (h1 : CondOneN N.toNormalisation u1),
        (forall {u v : List Q},
          ActionEq (mealyOfNorm N.toNormalisation) u v -> EqN1 N.toNormalisation u1 u v) /\
        (forall {u v : List Q},
          ActionEq (mealyOfNorm N.toNormalisation) u v -> u.length = v.length ->
          EqN N.toNormalisation u v) /\
        (ActionEq (mealyOfNorm N.toNormalisation) [u1, u1] [u1] /\
          Not (EqN N.toNormalisation [u1, u1] [u1])) /\
        ((forall u v : List Q, EqN N.toNormalisation u v ->
          ActionEq (mealyOfNorm N.toNormalisation) u v) <->
          CondDiamond (n2Pair N.toNormalisation)) /\
        (CondDiamond (n2Pair N.toNormalisation) ->
          Nonempty (SemigroupHom (QuotSemigroup N.toNormalisation)
            (AutomatonSemigroup (mealyOfNorm N.toNormalisation))
            (quotSemigroupMul N.toNormalisation)
            (automatonSemigroupMul (mealyOfNorm N.toNormalisation))) /\
          (forall u v : List Q,
            ActionEq (mealyOfNorm N.toNormalisation) u v <-> EqN1 N.toNormalisation u1 u v) /\
          Nonempty (MonoidIso (AutomatonMonoid (mealyOfNorm N.toNormalisation))
            (QuotMonoid N u1 h1)) /\
          Nonempty (SemigroupIso (AutomatonSemigroup (mealyOfNorm N.toNormalisation))
            (QuotSemigroup1 N u1 h1)
            (automatonSemigroupMul (mealyOfNorm N.toNormalisation))
            (quotSemigroup1Mul N u1 h1)))) /\
      (forall {Q : Type} [DecidableEq Q] [LhoteMS19.FinType Q]
        (N : QuadNorm Q) (u1 : Q) (h1 : CondOneN N.toNormalisation u1),
        CondDiamond (n2Pair N.toNormalisation) ->
        ResiduallyFiniteMonoid (QuotMonoid N u1 h1) /\
          ResiduallyFiniteSemigroup (QuotSemigroup1 N u1 h1) (quotSemigroup1Mul N u1 h1)) :=
  And.intro (fun n2 => thurston_dual_eq_mealy n2)
    (And.intro (fun N w s => eqN_cross_diagram N w s)
      (And.intro (fun N hd w => thurston_computes_norm N hd w)
        (And.intro (fun N u1 h1 => And.intro (lemma10_eqN1_of_actionEq N u1 h1)
            (And.intro (lemma10_eqN_of_actionEq_eq_len N u1 h1)
              (And.intro (actionEq_unit_pair_not_eqN N.toNormalisation u1 h1)
                (And.intro (prop11_iff N u1 h1) (fun hd =>
                  And.intro (Nonempty.intro (prop11_quotient_hom N hd))
                    (And.intro (actionEq_iff_eqN1 N u1 h1 hd)
                      (And.intro (Nonempty.intro (theorem12_monoidIso N u1 h1 hd))
                        (Nonempty.intro (theorem12_semigroupIso N u1 h1 hd)))))))))
          (fun N u1 h1 hd =>
            And.intro (corollary13_quotMonoid_residuallyFinite N u1 h1 hd)
              (corollary13_quotSemigroup1_residuallyFinite N u1 h1 hd)))))

/-! ## Section 4: Right-Automaticity (`Corollary 15`) and Padding Separation -/

/-- Specification predicate for `Corollary 15` right-automaticity via `Baudru21.FinDFA` under
    Epstein-Thurston max-padding plus iterated dual Thurston normalization `normLTR`. -/
def RightAutomaticSpec {Q : Type} [DecidableEq Q] [LhoteMS19.FinType Q] [Baudru21.FinAlpha Q]
    (N : QuadNorm Q) (u1 : Q) : Prop :=
  Baudru21.IsRegular (fun w : List Q => IsNormalFormWord N u1 w.reverse) /\
    Baudru21.IsRegular (EqMaxPadRev N u1) /\
    Baudru21.IsRegular (fun w : List (Prod (Option Q) (Option Q)) =>
      w = maxPadRev ([] : List Q) []) /\
    (forall q : Q, Baudru21.IsRegular (RightMulMaxPadRev N u1 q)) /\
    (forall w : List Q, normLTR (n2Pair N.toNormalisation) w = N.n w)

/-- Concrete `Corollary 15` right-automaticity instantiation for `Z / 3 Z` (`Z3Gen`). -/
theorem cor15_rightAutomatic_z3 : RightAutomaticSpec normZ3 .one :=
  cor15_rightAutomatic normZ3 .one condOneN_z3 condDiamondN_z3

/-- Concrete `Corollary 15` right-automaticity instantiation for `BS^+(1, 0)` (`BS10Gen`). -/
theorem cor15_rightAutomatic_bs10 : RightAutomaticSpec normBS10 .one :=
  cor15_rightAutomatic normBS10 .one condOneN_bs10 condDiamondN_bs10

/-- Concrete `Corollary 15` right-automaticity instantiation for Malcev `T` (`MalcevGen`). -/
theorem cor15_rightAutomatic_malcev : RightAutomaticSpec normMalcev .one :=
  cor15_rightAutomatic normMalcev .one condOneN_malcev condDiamondN_malcev

/-- Concrete `Corollary 15` right-automaticity instantiation for plactic `P_2` (`P2Gen`). -/
theorem cor15_rightAutomatic_p2 : RightAutomaticSpec normP2Fixed .one :=
  cor15_rightAutomatic normP2Fixed .one condOneN_p2Fixed condDiamondN_p2Fixed

/-- Concrete `Corollary 15` right-automaticity instantiation for braid `B_3^+` (`B3Gen`). -/
theorem cor15_rightAutomatic_b3 : RightAutomaticSpec normB3 .one :=
  cor15_rightAutomatic normB3 .one condOneN_b3 condDiamondN_b3

/-- Concrete `Corollary 15` right-automaticity instantiation for `{a}^*` (`Free1Gen`). -/
theorem cor15_rightAutomatic_free1 : RightAutomaticSpec normFree1 .one :=
  cor15_rightAutomatic normFree1 .one condOne_free1 condDiamond_free1

/-- Bundled `cor15_rightAutomatic` instantiations for all certified positive monoid families
    (`Z3Gen`, `BS10Gen`, `MalcevGen`, `P2Gen`, `B3Gen`) plus `{a}^*` (`Free1Gen`). -/
theorem cor15_examples_rightAutomatic :
    RightAutomaticSpec normZ3 .one /\
      RightAutomaticSpec normBS10 .one /\
      RightAutomaticSpec normMalcev .one /\
      RightAutomaticSpec normP2Fixed .one /\
      RightAutomaticSpec normB3 .one /\
      RightAutomaticSpec normFree1 .one :=
  And.intro cor15_rightAutomatic_z3
    (And.intro cor15_rightAutomatic_bs10
      (And.intro cor15_rightAutomatic_malcev
        (And.intro cor15_rightAutomatic_p2
          (And.intro cor15_rightAutomatic_b3 cor15_rightAutomatic_free1))))

/-- Bundles the at-most-two leading units bound, explicit `Baudru21.FinDFA` max-padding
    right-automaticity (`Corollary 15`), and the Myhill-Nerode refutation of raw
    product-length padding on `{a}^*` (both forward and reversed orientations). -/
theorem right_automaticity_and_raw_padding_nc :
    (forall {Q : Type} {n2 : Q -> Q -> Prod Q Q} {u1 : Q},
      CondOne n2 u1 -> CondDiamond n2 ->
      forall (u : List Q) (q : Q),
        AdjNormal n2 u -> AllNonUnit u1 u -> AllNonUnit u1 ((rtlInsert n2 u q).drop 2)) /\
      (forall {Q : Type} [DecidableEq Q] [F : LhoteMS19.FinType Q]
        (N : QuadNorm Q) (u1 : Q),
        CondOneN N.toNormalisation u1 -> CondDiamond (n2Pair N.toNormalisation) ->
        let _ : Baudru21.FinAlpha Q := finAlphaOfFinType F
        RightAutomaticSpec N u1) /\
      Not (Baudru21.IsRegular RawPadMulLangFwd) /\
      Not (Baudru21.IsRegular RawPadMulLangRev) /\
      Baudru21.IsRegular (RightMulMaxPadRev normFree1 .one .genA) /\
      (RightAutomaticSpec normZ3 .one /\
        RightAutomaticSpec normBS10 .one /\
        RightAutomaticSpec normMalcev .one /\
        RightAutomaticSpec normP2Fixed .one /\
        RightAutomaticSpec normB3 .one) :=
  And.intro (fun h1 hd u q hadj hnon => rtlInsert_drop2_allNonUnit h1 hd u q hadj hnon)
    (And.intro (fun N u1 h1 hd => cor15_rightAutomatic N u1 h1 hd)
      (And.intro free1_rawPad_not_regular_fwd
        (And.intro free1_rawPad_not_regular_rev
          (And.intro free1_maxPad_regular
            (And.intro cor15_rightAutomatic_z3
              (And.intro cor15_rightAutomatic_bs10
                (And.intro cor15_rightAutomatic_malcev
                  (And.intro cor15_rightAutomatic_p2 cor15_rightAutomatic_b3))))))))

/-! ## Section 5: Certified Benchmark Families (`Examples 16-24`) and Negative Controls -/

/-- Bundles all certified positive monoid specs and negative controls for `Examples 16-23`:
    generic finite monoids and `Z / 3 Z` (`Ex 16`), bicyclic monoid `B` non-automaticity and
    non-residual-finiteness (`Ex 17`), `BS^+(1, 0)` (`Ex 18`), Malcev `T` (`Ex 21`), raw and
    fixed rank-2 plactic `P_2` (`Ex 22`), and 3-strand braid `B_3^+` (`Ex 23`). -/
theorem examples_16_to_23_specs_and_controls :
    (forall (M : Type) [Baudru21.MonoidStr M],
      CondOneN (normFinite M).toNormalisation Baudru21.MonoidStr.one /\
        CondDiamond (n2Pair (normFinite M).toNormalisation) /\
        HasBreadth (normFinite M) 3 2 /\
        Nonempty (MonoidIso (QuotMonoid (normFinite M) Baudru21.MonoidStr.one
          (condOneN_finite M)) M) /\
        Nonempty (MonoidIso (AutomatonMonoid (mealyOfNorm (normFinite M).toNormalisation)) M)) /\
      (CondOneN normZ3.toNormalisation .one /\
        CondDiamond (n2Pair normZ3.toNormalisation) /\
        HasBreadth normZ3 3 2 /\
        Nonempty (MonoidIso (AutomatonMonoid (mealyOfNorm normZ3.toNormalisation)) Z3Gen) /\
        ResiduallyFiniteMonoid (QuotMonoid normZ3 .one condOneN_z3)) /\
      (CondOneN normBicyclic.toNormalisation .one /\
        Not (CondDiamond n2Bicyclic) /\
        Not (n121 n2Bicyclic .genA .genA .genB = n2121 n2Bicyclic .genA .genA .genB) /\
        Not (n121 n2Bicyclic .genB .genA .genB = n2121 n2Bicyclic .genB .genA .genB) /\
        HasBreadth normBicyclic 3 4 /\
        sigmaWord (mealyOfNorm normBicyclic.toNormalisation) [.genA, .genB] [.genA] = [.one] /\
        sigmaWord (mealyOfNorm normBicyclic.toNormalisation) [.one, .one] [.genA] = [.genA] /\
        Not (ResiduallyFiniteMonoid (QuotMonoid normBicyclic .one condOneN_bicyclic)) /\
        Not (Exists fun Q : Type => Exists fun Sigma : Type =>
          Exists fun _ : DecidableEq Sigma => Exists fun _ : LhoteMS19.FinType Sigma =>
          Exists fun A : MealyAuto Q Sigma =>
            Nonempty (MonoidIso (QuotMonoid normBicyclic .one condOneN_bicyclic)
              (AutomatonMonoid A)))) /\
      (CondOneN normBS10.toNormalisation .one /\
        CondDiamond (n2Pair normBS10.toNormalisation) /\
        HasBreadth normBS10 3 3 /\
        Quotient.mk (eqN1Setoid normBS10 .one condOneN_bs10) [.genA, .genB] =
          Quotient.mk (eqN1Setoid normBS10 .one condOneN_bs10) [.genA] /\
        Not (Quotient.mk (eqN1Setoid normBS10 .one condOneN_bs10) [.genB, .genA] =
          Quotient.mk (eqN1Setoid normBS10 .one condOneN_bs10) [.genA]) /\
        Nonempty (MonoidIso (AutomatonMonoid (mealyOfNorm normBS10.toNormalisation))
          (QuotMonoid normBS10 .one condOneN_bs10)) /\
        ResiduallyFiniteMonoid (QuotMonoid normBS10 .one condOneN_bs10)) /\
      (CondOneN normMalcev.toNormalisation .one /\
        CondDiamond (n2Pair normMalcev.toNormalisation) /\
        HasBreadth normMalcev 3 3 /\
        Quotient.mk (eqN1Setoid normMalcev .one condOneN_malcev) [.a, .b] =
          Quotient.mk (eqN1Setoid normMalcev .one condOneN_malcev) [.c, .d] /\
        Quotient.mk (eqN1Setoid normMalcev .one condOneN_malcev) [.a', .b'] =
          Quotient.mk (eqN1Setoid normMalcev .one condOneN_malcev) [.c', .d'] /\
        Quotient.mk (eqN1Setoid normMalcev .one condOneN_malcev) [.a', .d] =
          Quotient.mk (eqN1Setoid normMalcev .one condOneN_malcev) [.c', .b] /\
        Not (Quotient.mk (eqN1Setoid normMalcev .one condOneN_malcev) [.a, .d'] =
          Quotient.mk (eqN1Setoid normMalcev .one condOneN_malcev) [.c, .b']) /\
        Nonempty (MonoidIso (AutomatonMonoid (mealyOfNorm normMalcev.toNormalisation))
          (QuotMonoid normMalcev .one condOneN_malcev)) /\
        ResiduallyFiniteMonoid (QuotMonoid normMalcev .one condOneN_malcev)) /\
      ((Not (n2P2Raw (n2P2Raw .b .a).1 (n2P2Raw .b .a).2 = n2P2Raw .b .a) /\
          Not (CondOne n2P2Raw .one) /\
          Not (CondDiamond n2P2Raw) /\
          Not (Exists fun N : QuadNorm P2Gen => n2Pair N.toNormalisation = n2P2Raw)) /\
        (CondOneN normP2Fixed.toNormalisation .one /\
          CondDiamond (n2Pair normP2Fixed.toNormalisation) /\
          HasBreadth normP2Fixed 3 3 /\
          Quotient.mk (eqN1Setoid normP2Fixed .one condOneN_p2Fixed) [.a, .b, .a] =
            Quotient.mk (eqN1Setoid normP2Fixed .one condOneN_p2Fixed) [.b, .a, .a] /\
          Quotient.mk (eqN1Setoid normP2Fixed .one condOneN_p2Fixed) [.b, .a, .b] =
            Quotient.mk (eqN1Setoid normP2Fixed .one condOneN_p2Fixed) [.b, .b, .a] /\
          Not (Quotient.mk (eqN1Setoid normP2Fixed .one condOneN_p2Fixed) [.a, .b] =
            Quotient.mk (eqN1Setoid normP2Fixed .one condOneN_p2Fixed) [.b, .a]) /\
          Nonempty (MonoidIso (AutomatonMonoid (mealyOfNorm normP2Fixed.toNormalisation))
            (QuotMonoid normP2Fixed .one condOneN_p2Fixed)) /\
          ResiduallyFiniteMonoid (QuotMonoid normP2Fixed .one condOneN_p2Fixed))) /\
      (CondOneN normB3.toNormalisation .one /\
        CondDiamond (n2Pair normB3.toNormalisation) /\
        HasBreadth normB3 3 3 /\
        Quotient.mk (eqN1Setoid normB3 .one condOneN_b3) [.s1, .s2, .s1] =
          Quotient.mk (eqN1Setoid normB3 .one condOneN_b3) [.s2, .s1, .s2] /\
        Quotient.mk (eqN1Setoid normB3 .one condOneN_b3) [.s1, .s2, .s1] =
          Quotient.mk (eqN1Setoid normB3 .one condOneN_b3) [.delta] /\
        Not (Quotient.mk (eqN1Setoid normB3 .one condOneN_b3) [.s1, .s2] =
          Quotient.mk (eqN1Setoid normB3 .one condOneN_b3) [.s2, .s1]) /\
        ((thurstonOfN2 n2B3).tau .s1 .s12 = .delta /\
          (thurstonOfN2 n2B3).sigma .s12 .s1 = .one /\
          (thurstonOfN2 n2B3).tau .s2 .s12 = .s2 /\
          (thurstonOfN2 n2B3).sigma .s12 .s2 = .s12 /\
          (thurstonOfN2 n2B3).tau .s1 .delta = .delta /\
          (thurstonOfN2 n2B3).sigma .delta .s1 = .s2 /\
          (thurstonOfN2 n2B3).tau .s2 .delta = .delta /\
          (thurstonOfN2 n2B3).sigma .delta .s2 = .s1) /\
        Nonempty (MonoidIso (AutomatonMonoid (mealyOfNorm normB3.toNormalisation))
          (QuotMonoid normB3 .one condOneN_b3)) /\
        ResiduallyFiniteMonoid (QuotMonoid normB3 .one condOneN_b3)) := by
  have hz := ex16_z3_spec
  have hb := ex17_bicyclic_spec
  have hbs := ex18_bs10_spec
  have hm := ex21_malcev_spec
  have hp_raw := ex22_p2_raw_falsification
  have hp_fix := ex22_p2_fixed_spec
  have hb3 := ex23_b3_spec
  refine And.intro (fun M => And.intro (condOneN_finite M) (And.intro (condDiamondN_finite M)
      (And.intro (breadth_finite M) (And.intro (Nonempty.intro (quotMonoidFiniteIso M))
        (Nonempty.intro (automatonMonoidFiniteIso M))))))
    (And.intro (And.intro hz.1 (And.intro hz.2.1 (And.intro hz.2.2.1 hz.2.2.2.2.2)))
      (And.intro (And.intro hb.1 (And.intro hb.2.1 (And.intro hb.2.2.1 (And.intro hb.2.2.2.1
          (And.intro hb.2.2.2.2.1 (And.intro hb.2.2.2.2.2.2.2.2.1
            (And.intro hb.2.2.2.2.2.2.2.2.2.1
              (And.intro hb.2.2.2.2.2.2.2.2.2.2.2 ex17_bicyclic_not_automatonMonoid))))))))
        (And.intro (And.intro hbs.1 (And.intro hbs.2.1 (And.intro hbs.2.2.1
            hbs.2.2.2.2.2)))
          (And.intro (And.intro hm.1 (And.intro hm.2.1 (And.intro hm.2.2.1
              hm.2.2.2.2.2)))
            (And.intro (And.intro (And.intro hp_raw.1
                  (And.intro hp_raw.2.2.2.2.1 hp_raw.2.2.2.2.2))
                (And.intro hp_fix.1 (And.intro hp_fix.2.1 (And.intro hp_fix.2.2.1
                  hp_fix.2.2.2.2.2))))
              (And.intro hb3.1 (And.intro hb3.2.1 (And.intro hb3.2.2.1
                hb3.2.2.2.2.2))))))))

/-- Bundles `Example 24` (`W` on `{a, b, c}`): pairwise idempotence, uniqueness of
    `[.a, .b, .c]` among length-3 `AdjNormal` words, tight breadth `(11, 10)` on `Q^3`
    witnessed by `[.c, .b, .a]`, failure of `CondDiamond`, absence of any `AdjNormal`
    word of length `4`, and non-extendability to any `QuadNorm WGen`. -/
theorem example_24_w_breadth_and_refutation :
    (forall x y : WGen, n2W (n2W x y).1 (n2W x y).2 = n2W x y) /\
      AdjNormal n2W [.a, .b, .c] /\
      (forall w : List WGen, w.length = 3 -> AdjNormal n2W w -> w = [.a, .b, .c]) /\
      (forall x y z : WGen,
        applySeq n2W (alt212Pos 11) [x, y, z] = [.a, .b, .c] /\
          applySeq n2W (alt121Pos 10) [x, y, z] = [.a, .b, .c]) /\
      (forall l : Nat, l <= 10 -> Not (AdjNormal n2W (applySeq n2W (alt212Pos l) [.c, .b, .a]))) /\
      (forall l : Nat, l <= 9 -> Not (AdjNormal n2W (applySeq n2W (alt121Pos l) [.c, .b, .a]))) /\
      Not (CondDiamond n2W) /\
      (forall w : List WGen, w.length = 4 -> Not (AdjNormal n2W w)) /\
      Not (Exists fun N : QuadNorm WGen => n2Pair N.toNormalisation = n2W) :=
  And.intro ex24_w_idem_and_normal3.1
    (And.intro ex24_w_idem_and_normal3.2.1
      (And.intro ex24_w_idem_and_normal3.2.2
        (And.intro ex24_w_breadth_11_10.1
          (And.intro ex24_w_breadth_11_10.2.1
            (And.intro ex24_w_breadth_11_10.2.2.1
              (And.intro ex24_w_breadth_11_10.2.2.2.1
                (And.intro ex24_w_no_adjNormal_len4 ex24_w_no_quadNorm)))))))

/-! ## Section 6: Master Atlas Record and Top-Level Certificate -/

/-- Master certification record unifying the complete formalization of Picantin (2019):
    Mealy duality and `EndLen` residual finiteness (`M1`), `QuadNorm.ofCondDiamond` and the
    two-cycle lemma (`M1`), `Lemma 10`, `Proposition 11`, `Theorem 12`, and `Corollary 13`
    (`M2`), Epstein-Thurston `Baudru21.FinDFA` right-automaticity (`Corollary 15`) paired
    with raw-padding Myhill-Nerode refutation (`M2`), all certified `Examples 16-24` specs
    and negative controls (`M3`), and concrete `Corollary 15` instantiations (`M4`). -/
structure Picantin19Atlas : Prop where
  -- Mealy automaton duality (`d(d(A)) = A`), cross-diagram laws, and `EndLen` residual
  -- finiteness of every automaton semigroup and monoid.
  mealy_duality_and_rf :
    (forall {Q Sigma : Type} (A : MealyAuto Q Sigma), A.dual.dual = A) /\
      (forall {Q Sigma : Type} (A : MealyAuto Q Sigma) (u v : List Q) (s : List Sigma),
        sigmaWord A (u ++ v) s = sigmaWord A v (sigmaWord A u s)) /\
      (forall {Q Sigma : Type} [DecidableEq Sigma] [LhoteMS19.FinType Sigma]
        (A : MealyAuto Q Sigma),
        ResiduallyFiniteSemigroup (AutomatonSemigroup A) (automatonSemigroupMul A) /\
          ResiduallyFiniteMonoid (AutomatonMonoid A))
  -- Constructive `QuadNorm.ofCondDiamond` extension and the two-cycle lemma
  -- (`n121 = n2121 -> CondDiamond /\ HasBreadth N 4 3`).
  quadNorm_ext_and_two_cycle :
    (forall {Q : Type} (n2 : Q -> Q -> Prod Q Q) (hd : CondDiamond n2),
      let N := QuadNorm.ofCondDiamond n2 hd
      n2Pair N.toNormalisation = n2 /\ (forall w : List Q, N.n w = normRTL n2 w)) /\
      (forall {Q : Type} (N : QuadNorm Q),
        (forall a b c : Q,
          n121 (n2Pair N.toNormalisation) a b c = n2121 (n2Pair N.toNormalisation) a b c) ->
        CondDiamond (n2Pair N.toNormalisation) /\ HasBreadth N 4 3)
  -- Automaticon bridge (`Lemma 10`, `Proposition 11`, `Theorem 12`, `Corollary 13`),
  -- dual Thurston transducer `T_{Q,N} = d(M_{Q,N})`, and `normLTR` evaluation.
  bridge_duality_iso_rf :
    (forall {Q : Type} (n2 : Q -> Q -> Prod Q Q), (thurstonOfN2 n2).dual = mealyOfN2 n2) /\
      (forall {Q : Type} (N : QuadNorm Q) (u1 : Q) (h1 : CondOneN N.toNormalisation u1),
        (forall {u v : List Q},
          ActionEq (mealyOfNorm N.toNormalisation) u v -> EqN1 N.toNormalisation u1 u v) /\
        ((forall u v : List Q, EqN N.toNormalisation u v ->
          ActionEq (mealyOfNorm N.toNormalisation) u v) <->
          CondDiamond (n2Pair N.toNormalisation)) /\
        (CondDiamond (n2Pair N.toNormalisation) ->
          Nonempty (MonoidIso (AutomatonMonoid (mealyOfNorm N.toNormalisation))
            (QuotMonoid N u1 h1)) /\
          Nonempty (SemigroupIso (AutomatonSemigroup (mealyOfNorm N.toNormalisation))
            (QuotSemigroup1 N u1 h1)
            (automatonSemigroupMul (mealyOfNorm N.toNormalisation))
            (quotSemigroup1Mul N u1 h1)) /\
          (forall w : List Q, normLTR (n2Pair N.toNormalisation) w = N.n w))) /\
      (forall {Q : Type} [DecidableEq Q] [LhoteMS19.FinType Q]
        (N : QuadNorm Q) (u1 : Q) (h1 : CondOneN N.toNormalisation u1),
        CondDiamond (n2Pair N.toNormalisation) ->
        ResiduallyFiniteMonoid (QuotMonoid N u1 h1) /\
          ResiduallyFiniteSemigroup (QuotSemigroup1 N u1 h1) (quotSemigroup1Mul N u1 h1))
  -- Epstein-Thurston max-padding right-automaticity (`Corollary 15`), raw-padding
  -- Myhill-Nerode refutation on `{a}^*`, and instantiations for all five concrete
  -- positive monoid families (`Z3Gen`, `BS10Gen`, `MalcevGen`, `P2Gen`, `B3Gen`).
  right_automaticity_and_controls :
    (forall {Q : Type} [DecidableEq Q] [F : LhoteMS19.FinType Q]
      (N : QuadNorm Q) (u1 : Q),
      CondOneN N.toNormalisation u1 -> CondDiamond (n2Pair N.toNormalisation) ->
      let _ : Baudru21.FinAlpha Q := finAlphaOfFinType F
      RightAutomaticSpec N u1) /\
      Not (Baudru21.IsRegular RawPadMulLangFwd) /\
      Not (Baudru21.IsRegular RawPadMulLangRev) /\
      Baudru21.IsRegular (RightMulMaxPadRev normFree1 .one .genA) /\
      (RightAutomaticSpec normZ3 .one /\
        RightAutomaticSpec normBS10 .one /\
        RightAutomaticSpec normMalcev .one /\
        RightAutomaticSpec normP2Fixed .one /\
        RightAutomaticSpec normB3 .one)
  -- Full certified benchmark suite (`Examples 16-24`), including bicyclic
  -- non-automaticity (`ex17_bicyclic_not_automatonMonoid`), raw `P_2` refutation
  -- (`ex22_p2_raw_falsification`), and `W` non-extendability (`ex24_w_no_quadNorm`).
  certified_examples_and_ncs :
    (forall (M : Type) [Baudru21.MonoidStr M],
      HasBreadth (normFinite M) 3 2 /\
        Nonempty (MonoidIso (AutomatonMonoid (mealyOfNorm (normFinite M).toNormalisation)) M)) /\
      (HasBreadth normZ3 3 2 /\
        Nonempty (MonoidIso (AutomatonMonoid (mealyOfNorm normZ3.toNormalisation)) Z3Gen) /\
        ResiduallyFiniteMonoid (QuotMonoid normZ3 .one condOneN_z3)) /\
      (Not (CondDiamond n2Bicyclic) /\ HasBreadth normBicyclic 3 4 /\
        Not (ResiduallyFiniteMonoid (QuotMonoid normBicyclic .one condOneN_bicyclic)) /\
        Not (Exists fun Q : Type => Exists fun Sigma : Type =>
          Exists fun _ : DecidableEq Sigma => Exists fun _ : LhoteMS19.FinType Sigma =>
          Exists fun A : MealyAuto Q Sigma =>
            Nonempty (MonoidIso (QuotMonoid normBicyclic .one condOneN_bicyclic)
              (AutomatonMonoid A)))) /\
      (HasBreadth normBS10 3 3 /\
        ResiduallyFiniteMonoid (QuotMonoid normBS10 .one condOneN_bs10)) /\
      (HasBreadth normMalcev 3 3 /\
        ResiduallyFiniteMonoid (QuotMonoid normMalcev .one condOneN_malcev)) /\
      (Not (Exists fun N : QuadNorm P2Gen => n2Pair N.toNormalisation = n2P2Raw) /\
        HasBreadth normP2Fixed 3 3 /\
        ResiduallyFiniteMonoid (QuotMonoid normP2Fixed .one condOneN_p2Fixed)) /\
      (HasBreadth normB3 3 3 /\
        ResiduallyFiniteMonoid (QuotMonoid normB3 .one condOneN_b3)) /\
      ((forall x y z : WGen,
          applySeq n2W (alt212Pos 11) [x, y, z] = [.a, .b, .c] /\
            applySeq n2W (alt121Pos 10) [x, y, z] = [.a, .b, .c]) /\
          Not (CondDiamond n2W) /\
          Not (Exists fun N : QuadNorm WGen => n2Pair N.toNormalisation = n2W))

/-- **Master Atlas Certificate (`picantin19_master_atlas`):** certifies all four modules of
    Picantin (2019), unifying Mealy automaton duality, `EndLen` residual finiteness,
    constructive `QuadNorm` extension, `Lemma 10` / `Proposition 11` / `Theorem 12` /
    `Corollary 13`, Epstein-Thurston `Baudru21.FinDFA` max-padding right-automaticity
    (`Corollary 15`) and raw-padding refutation, and all `Examples 16-24` certifications and
    negative controls. -/
theorem picantin19_master_atlas : Picantin19Atlas where
  mealy_duality_and_rf :=
    And.intro mealy_duality_and_residual_finiteness.1
      (And.intro (fun A u v s => (mealy_duality_and_residual_finiteness.2.1 A u v s).1)
        mealy_duality_and_residual_finiteness.2.2.2.2.2)
  quadNorm_ext_and_two_cycle :=
    And.intro (fun n2 hd =>
      And.intro (quadNorm_extension_and_two_cycle.1 n2 hd).1
        (quadNorm_extension_and_two_cycle.1 n2 hd).2.1)
      (fun N heq => (quadNorm_extension_and_two_cycle.2.1 N heq).2)
  bridge_duality_iso_rf :=
    And.intro automaticon_bridge_lem10_prop11_thm12_cor13.1
      (And.intro (fun N u1 h1 =>
          And.intro (automaticon_bridge_lem10_prop11_thm12_cor13.2.2.2.1 N u1 h1).1
            (And.intro (automaticon_bridge_lem10_prop11_thm12_cor13.2.2.2.1 N u1 h1).2.2.2.1
              (fun hd =>
                And.intro
                  ((automaticon_bridge_lem10_prop11_thm12_cor13.2.2.2.1 N u1 h1).2.2.2.2 hd).2.2.1
                  (And.intro
                    ((automaticon_bridge_lem10_prop11_thm12_cor13.2.2.2.1 N u1 h1).2.2.2.2 hd).2.2.2
                    (automaticon_bridge_lem10_prop11_thm12_cor13.2.2.1 N hd)))))
        automaticon_bridge_lem10_prop11_thm12_cor13.2.2.2.2)
  right_automaticity_and_controls :=
    And.intro right_automaticity_and_raw_padding_nc.2.1
      (And.intro right_automaticity_and_raw_padding_nc.2.2.1
        (And.intro right_automaticity_and_raw_padding_nc.2.2.2.1
          (And.intro right_automaticity_and_raw_padding_nc.2.2.2.2.1
            right_automaticity_and_raw_padding_nc.2.2.2.2.2)))
  certified_examples_and_ncs :=
    And.intro (fun M =>
      And.intro (examples_16_to_23_specs_and_controls.1 M).2.2.1
        (examples_16_to_23_specs_and_controls.1 M).2.2.2.2)
      (And.intro (And.intro examples_16_to_23_specs_and_controls.2.1.2.2.1
          examples_16_to_23_specs_and_controls.2.1.2.2.2)
        (And.intro (And.intro examples_16_to_23_specs_and_controls.2.2.1.2.1
            (And.intro examples_16_to_23_specs_and_controls.2.2.1.2.2.2.2.1
              examples_16_to_23_specs_and_controls.2.2.1.2.2.2.2.2.2.2))
          (And.intro (And.intro examples_16_to_23_specs_and_controls.2.2.2.1.2.2.1
              examples_16_to_23_specs_and_controls.2.2.2.1.2.2.2.2.2.2)
            (And.intro (And.intro examples_16_to_23_specs_and_controls.2.2.2.2.1.2.2.1
                examples_16_to_23_specs_and_controls.2.2.2.2.1.2.2.2.2.2.2.2.2)
              (And.intro (And.intro examples_16_to_23_specs_and_controls.2.2.2.2.2.1.1.2.2.2
                  (And.intro examples_16_to_23_specs_and_controls.2.2.2.2.2.1.2.2.2.1
                    examples_16_to_23_specs_and_controls.2.2.2.2.2.1.2.2.2.2.2.2.2.2))
                (And.intro (And.intro examples_16_to_23_specs_and_controls.2.2.2.2.2.2.2.2.1
                    examples_16_to_23_specs_and_controls.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
                  (And.intro example_24_w_breadth_and_refutation.2.2.2.1
                    (And.intro example_24_w_breadth_and_refutation.2.2.2.2.2.2.1
                      example_24_w_breadth_and_refutation.2.2.2.2.2.2.2.2))))))))

end PNP.Picantin19
