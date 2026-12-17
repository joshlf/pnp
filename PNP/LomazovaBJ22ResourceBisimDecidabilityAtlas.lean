/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LomazovaBJ22MultisetOrderCore
import PNP.LomazovaBJ22PetriBisimCore
import PNP.LomazovaBJ22BasisTreeAlgCore

/-!
# Decidability of Resource Bisimilarity in Petri Nets: Master Atlas

This top-level atlas integrates and certifies the zero-Mathlib (`ml = 0`, `R = 0`) formalization
of Irina A. Lomazova, Vladimir A. Bashkin, and Petr Jancar, *"Resource Bisimilarity in Petri Nets
is Decidable"* (*Fundamenta Informaticae* **186**(1-4):175-194, 2022, `doi:10.46298/fi.8781`,
`doi:10.3233/FI-222125`, `arXiv:2101.07711v8`) across three core modules:

1. `PNP.LomazovaBJ22MultisetOrderCore`: multiset cardinality-lexicographic well-order `msLtCL`,
   constructive Dickson's lemma (`dickson_msPairLe_wf`), constructive tree depth bounds
   (`acc_implies_boundedDepth`), and finite-basis generation (`Proposition 2.2`).
2. `PNP.LomazovaBJ22PetriBisimCore`: labeled Petri nets, bisimilarity `~`, resource similarity
   `approx` (`Proposition 3.2`), resource bisimilarity `simeq` (`Proposition 3.5`), stratified
   approximations `simeq_i` and equivalence level `eqLev` (`Proposition 3.7`), hierarchy and
   communication-free collapse (`Theorem 3.8`), and `Fig. 1-4` concrete net witnesses.
3. `PNP.LomazovaBJ22BasisTreeAlgCore`: contextual children, `EXPAND` and `REDUCE` (`Claims 4.1-4.3`),
   constructive `WellFounded` termination via `Prod.lex`, soundness, completeness, guarded
   computable `decideResourceBisim` (`d = 0 \/ k = 0`), kernel evaluator `algDecideFuel`, and
   `resource_bisimilarity_decidable` (`Theorem 4.4`).
-/

set_option autoImplicit false

namespace PNP.LomazovaBJ22ResourceBisimDecidabilityAtlas

open PNP.LomazovaBJ22

/-! ## Section 1: Concrete `Fig. 1-4` Witnesses, Base-Case Guards, and Negative Controls -/

/-- Empty-place (`d = 0`) test Petri net with `2` transitions (`P = empty`, `[LomazovaBJ22-P2-1]`). -/
def zeroPlaceNet : PetriNet 0 2 Nat where
  pre := fun _ => msZero 0
  post := fun _ => msZero 0
  label := fun t => t.val

/-- Empty-transition (`k = 0`) test Petri net with `2` places (`T = empty`, `[LomazovaBJ22-P2-1]`). -/
def zeroTransNet : PetriNet 2 0 Nat where
  pre := fun t => Fin.elim0 t
  post := fun t => Fin.elim0 t
  label := fun t => Fin.elim0 t

/-- Concrete `Fig. 1` witness (`[LomazovaBJ22-P2-3]`): `{10c} simeq {5c, 5c}`, together with kernel
    `rfl` execution of `algDecideFuel` exercising `EXPAND`, `REDUCE`, and `leafSuccess`. -/
theorem witness_fig1_rbisim_and_kernel_alg :
    ResourceBisimilar fig1BuyingNet (vec4 1 0 0 0) (vec4 0 0 2 0) /\
    decideResourceBisim fig1BuyingNet (vec4 1 0 0 0) (vec4 0 0 2 0) = true /\
    algDecideFuel fig1BuyingNet 8 (rootALGState (vec4 1 0 0 0) (vec4 0 0 2 0)) = some true := by
  have hrb := fig1_resourceBisimilar_10cent_two5cent
  have hdec := (decideResourceBisim_eq_true_iff fig1BuyingNet (vec4 1 0 0 0) (vec4 0 0 2 0)).mpr hrb
  exact And.intro hrb (And.intro hdec (by decide))

/-- Concrete `Fig. 2` witness (`[LomazovaBJ22-P2-3]`): `{X} ~ {Y}` holds, while both `approx` and
    `simeq` fail and kernel `algDecideFuel` certifies `some false`. -/
theorem witness_fig2_bisim_not_rsim_and_kernel_alg :
    Bisimilar fig2RSimNotBisimNet (vec2 1 0) (vec2 0 1) /\
    Not (ResourceSimilar fig2RSimNotBisimNet (vec2 1 0) (vec2 0 1)) /\
    Not (ResourceBisimilar fig2RSimNotBisimNet (vec2 1 0) (vec2 0 1)) /\
    algDecideFuel fig2RSimNotBisimNet 4 (rootALGState (vec2 1 0) (vec2 0 1)) = some false := by
  refine And.intro fig2_bisimilar_X_Y (And.intro fig2_not_resourceSimilar_X_Y ?_)
  have hnot_rb : Not (ResourceBisimilar fig2RSimNotBisimNet (vec2 1 0) (vec2 0 1)) :=
    fun h => fig2_not_resourceSimilar_X_Y ((thm3_8_1_hierarchy fig2RSimNotBisimNet).1 _ _ h)
  have hev : algDecideFuel fig2RSimNotBisimNet 4 (rootALGState (vec2 1 0) (vec2 0 1)) = some false := by
    decide
  exact And.intro hnot_rb hev

/-- Concrete `Fig. 3` witness (`[LomazovaBJ22-P2-3]`): `{X1} approx {Y1}` and `{X1} simeq_1 {Y1}`,
    while `simeq_2` and `simeq` fail and kernel `algDecideFuel` detects non-bisimilarity (`some false`). -/
theorem witness_fig3_rsim_not_rbisim_and_kernel_alg :
    ResourceSimilar fig3RSimNotResBisimNet (vec6 1 0 0 0 0 0) (vec6 0 0 0 0 1 0) /\
    StratResBisim fig3RSimNotResBisimNet 1 (vec6 1 0 0 0 0 0) (vec6 0 0 0 0 1 0) /\
    Not (StratResBisim fig3RSimNotResBisimNet 2 (vec6 1 0 0 0 0 0) (vec6 0 0 0 0 1 0)) /\
    Not (ResourceBisimilar fig3RSimNotResBisimNet (vec6 1 0 0 0 0 0) (vec6 0 0 0 0 1 0)) /\
    algDecideFuel fig3RSimNotResBisimNet 4
      (rootALGState (vec6 1 0 0 0 0 0) (vec6 0 0 0 0 1 0)) = some false := by
  refine And.intro fig3_resourceSimilar_X1_Y1
    (And.intro fig3_stratResBisim1_X1_Y1
      (And.intro fig3_not_stratResBisim2_X1_Y1 (And.intro fig3_not_resourceBisimilar_X1_Y1 ?_)))
  decide

/-- Concrete `Fig. 4` witness (`[LomazovaBJ22-P2-3]`): communication-free net separating `simeq_1`
    from `simeq_2` on `{Z}` vs `{Z, Z}`, together with kernel `algDecideFuel = some false`. -/
theorem witness_fig4_commFree_contrast_and_kernel_alg :
    IsCommFree fig4CommFreeNet /\
    StratResBisim fig4CommFreeNet 1 (vec3 0 0 1) (vec3 0 0 2) /\
    Not (StratResBisim fig4CommFreeNet 2 (vec3 0 0 1) (vec3 0 0 2)) /\
    Not (ResourceBisimilar fig4CommFreeNet (vec3 0 0 1) (vec3 0 0 2)) /\
    algDecideFuel fig4CommFreeNet 4 (rootALGState (vec3 0 0 1) (vec3 0 0 2)) = some false := by
  have hc := fig4_stratResBisim1_vs_2_contrast
  have hnot : Not (ResourceBisimilar fig4CommFreeNet (vec3 0 0 1) (vec3 0 0 2)) :=
    fun h => hc.2 ((prop3_7_resourceBisimilar_iff_forall_strat fig4CommFreeNet _ _).mp h 2)
  exact And.intro fig4_isCommFree (And.intro hc.1 (And.intro hc.2 (And.intro hnot (by decide))))

/-- Base-case guard witness (`P = empty`, `d = 0`, `[LomazovaBJ22-P2-1]`): `zeroPlaceNet` decides
    `true` immediately on `msZero 0` even when `k > 0`. -/
theorem witness_zero_places_guard :
    decideResourceBisim zeroPlaceNet (msZero 0) (msZero 0) = true /\
    algDecideFuel zeroPlaceNet 1 (rootALGState (msZero 0) (msZero 0)) = some true /\
    ResourceBisimilar zeroPlaceNet (msZero 0) (msZero 0) :=
  And.intro rfl (And.intro rfl (places_empty_resourceBisimilar zeroPlaceNet (msZero 0) (msZero 0)))

/-- Base-case guard witness (`T = empty`, `k = 0`, `[LomazovaBJ22-P2-1]`): `zeroTransNet` holds
    between distinct markings `vec2 1 0 != vec2 0 1` and returns `true` at depth `0`. -/
theorem witness_zero_trans_guard :
    Ne (vec2 1 0) (vec2 0 1) /\
    decideResourceBisim zeroTransNet (vec2 1 0) (vec2 0 1) = true /\
    algDecideFuel zeroTransNet 1 (rootALGState (vec2 1 0) (vec2 0 1)) = some true /\
    ResourceBisimilar zeroTransNet (vec2 1 0) (vec2 0 1) := by
  have hne : Ne (vec2 1 0) (vec2 0 1) := by
    intro h
    have h0 := congrFun h 0
    simp [vec2] at h0
  exact And.intro hne (And.intro rfl (And.intro rfl (trans_empty_resourceBisimilar zeroTransNet _ _)))

/-- Negative control showing why `Claim 4.3(1)` requires lexicographic tie-breaking (`msLtCL`) rather
    than cardinality-only decrease: equal-cardinality anchor `(vec2 1 0, vec2 0 1)` preserves total
    cardinality (`2 = 2`) while strictly dropping in `msLtCL`. -/
theorem nc_equal_card_lex_tiebreak_necessary :
    let anc : Prod (MS 2) (MS 2) := (vec2 1 0, vec2 0 1)
    let cur : Prod (MS 2) (MS 2) := (vec2 1 0, vec2 0 1)
    msCard anc.1 = msCard anc.2 /\
    msCard (msAdd (reducePair anc cur).1 (reducePair anc cur).2) = msCard (msAdd cur.1 cur.2) /\
    msLtCL (msAdd (reducePair anc cur).1 (reducePair anc cur).2) (msAdd cur.1 cur.2) := by
  let anc : Prod (MS 2) (MS 2) := (vec2 1 0, vec2 0 1)
  let cur : Prod (MS 2) (MS 2) := (vec2 1 0, vec2 0 1)
  have hne : Ne anc.1 anc.2 := by
    intro h; have h0 := congrFun h 0; simp [anc, vec2] at h0
  have hle : msPairLe anc cur :=
    And.intro (ms2_le_of (Nat.le_refl _) (Nat.le_refl _))
      (ms2_le_of (Nat.le_refl _) (Nat.le_refl _))
  have hc1 : msCard anc.1 = msCard anc.2 := by decide
  have hc2 : msCard (msAdd (reducePair anc cur).1 (reducePair anc cur).2) =
      msCard (msAdd cur.1 cur.2) := by decide
  exact And.intro hc1 (And.intro hc2 (claim4_3_1_reduce_lt_cl hne hle))

/-- Negative control showing directionality of `REDUCE`: swapping `anc` to rewrite the smaller side by
    the larger side strictly increases total cardinality (`6 > 5`), whereas `reducePair` shrinks it (`4 < 5`). -/
theorem nc_wrong_direction_reduce_increases_card :
    let anc : Prod (MS 2) (MS 2) := (vec2 0 2, vec2 1 0)
    let cur : Prod (MS 2) (MS 2) := (vec2 1 2, vec2 2 0)
    let swapped : Prod (MS 2) (MS 2) := (cur.1, msAdd (msSub cur.2 anc.2) anc.1)
    msCard (msAdd cur.1 cur.2) = 5 /\
    msCard (msAdd (reducePair anc cur).1 (reducePair anc cur).2) = 4 /\
    msCard (msAdd swapped.1 swapped.2) = 6 := by
  decide


/-! ## Section 2: Verification Suites, Master Atlas Certificate, and Direct Headline Exports -/

/-- Suite 1: Multiset cardinality-lexicographic order `msLtCL`, constructive Dickson's lemma,
    constructive finite-branching tree bounds, and finite-basis generation (`Section 2`). -/
structure MultisetOrderAndDicksonSuite : Prop where
  msLtCL_wellFounded : forall {d : Nat}, WellFounded (msLtCL (d := d))
  dickson_msPairLe_wellFounded : forall d : Nat, WellFounded (BadStep (msPairLe (d := d)))
  dickson_msPairLe_sequence : forall {d : Nat} (f : Nat -> Prod (MS d) (MS d)),
    Exists fun i => Exists fun j => i < j /\ msPairLe (f i) (f j)
  constructive_boundedDepth : forall {A : Type} (children : A -> List A) {root : A},
    Acc (fun c p => Membership.mem (children p) c) root ->
    Exists fun D : Nat => BoundedDepth children root D
  constructive_no_infinite_branch : forall {A : Type} (children : A -> List A) {root : A},
    Acc (fun c p => Membership.mem (children p) c) root ->
    Not (Exists fun f : Nat -> A =>
      f 0 = root /\ forall n : Nat, Membership.mem (children (f n)) (f (n + 1)))
  congClosure_isCongruence : forall (d : Nat) (B : MS d -> MS d -> Prop),
    IsMSCongruence (CongClosure B)
  prop2_2_generates : forall {d : Nat} {rho : MS d -> MS d -> Prop},
    IsMSCongruence rho -> forall r s : MS d, rho r s ->
      CongClosure (fun a b => IsMinimalBasisPair rho (a, b)) r s
  prop2_2_finite_basis : forall (d : Nat) (rho : MS d -> MS d -> Prop),
    Not (Exists fun f : Nat -> Prod (MS d) (MS d) =>
      (forall i : Nat, IsMinimalBasisPair rho (f i)) /\
      (forall i j : Nat, i < j -> Ne (f i) (f j)))

/-- Certificate for `MultisetOrderAndDicksonSuite`. -/
theorem multisetOrderAndDicksonSuite_cert : MultisetOrderAndDicksonSuite where
  msLtCL_wellFounded := @msLtCL_wf
  dickson_msPairLe_wellFounded := @dickson_msPairLe_wf
  dickson_msPairLe_sequence := @dickson_msPairLe_seq
  constructive_boundedDepth := @acc_implies_boundedDepth
  constructive_no_infinite_branch := @no_infinite_branch_of_acc
  congClosure_isCongruence := @congClosure_isMSCongruence
  prop2_2_generates := @prop2_2_minimal_basis_generates
  prop2_2_finite_basis := @prop2_2_minimal_basis_no_infinite_seq

/-- Suite 2: Petri net bisimilarity hierarchy (`simeq`, `approx`, `~`), largest-congruence results,
    stratified equivalence levels `eqLev`, and communication-free collapse (`Section 3`). -/
structure PetriBisimAndSeparationsSuite : Prop where
  prop3_2_largest : forall {d k : Nat} {Act : Type} (N : PetriNet d k Act),
    (forall r s : MS d, ResourceSimilar N r s -> Bisimilar N r s) /\
    (forall rho : MS d -> MS d -> Prop, IsMSCongruence rho ->
      (forall r s : MS d, rho r s -> Bisimilar N r s) ->
      forall r s : MS d, rho r s -> ResourceSimilar N r s)
  prop3_5_largest : forall {d k : Nat} {Act : Type} (N : PetriNet d k Act),
    (forall r s : MS d, ResourceBisimilar N r s -> ResourceSimilar N r s) /\
    (forall rho : MS d -> MS d -> Prop, IsMSCongruence rho -> IsBisimulation N rho ->
      forall r s : MS d, rho r s -> ResourceBisimilar N r s)
  prop3_7_strat_congruence : forall {d k : Nat} {Act : Type} (N : PetriNet d k Act) (i : Nat),
    IsMSCongruence (StratResBisim N i)
  prop3_7_iff_forall_strat : forall {d k : Nat} {Act : Type} (N : PetriNet d k Act) (r s : MS d),
    ResourceBisimilar N r s <-> forall i : Nat, StratResBisim N i r s
  prop3_7_eqLev_tri : forall {d k : Nat} {Act : Type} (N : PetriNet d k Act) {r s s' : MS d},
    EqLevVal.lt (eqLev N r s) (eqLev N s s') -> eqLev N r s' = eqLev N r s
  thm3_8_1_incl : forall {d k : Nat} {Act : Type} (N : PetriNet d k Act),
    (forall r s : MS d, ResourceBisimilar N r s -> ResourceSimilar N r s) /\
    (forall r s : MS d, ResourceSimilar N r s -> Bisimilar N r s)
  thm3_8_2_sep : Exists fun d : Nat => Exists fun k : Nat => Exists fun N : PetriNet d k Nat =>
    Exists fun r : MS d => Exists fun s : MS d => Bisimilar N r s /\ Not (ResourceSimilar N r s)
  thm3_8_3_sep : Exists fun d : Nat => Exists fun k : Nat => Exists fun N : PetriNet d k Nat =>
    Exists fun r : MS d => Exists fun s : MS d => ResourceSimilar N r s /\ Not (ResourceBisimilar N r s)
  thm3_8_4_commFree_equiv : forall {d k : Nat} {Act : Type} {N : PetriNet d k Act},
    IsCommFree N -> forall r s : MS d,
      (ResourceBisimilar N r s <-> ResourceSimilar N r s) /\
      (ResourceSimilar N r s <-> Bisimilar N r s)

/-- Certificate for `PetriBisimAndSeparationsSuite`. -/
theorem petriBisimAndSeparationsSuite_cert : PetriBisimAndSeparationsSuite where
  prop3_2_largest := @prop3_2_resourceSimilar_largest_congruence
  prop3_5_largest := @prop3_5_resourceBisimilar_largest
  prop3_7_strat_congruence := @prop3_7_stratResBisim_isCongruence
  prop3_7_iff_forall_strat := @prop3_7_resourceBisimilar_iff_forall_strat
  prop3_7_eqLev_tri := @prop3_7_eqLev_triangle
  thm3_8_1_incl := @thm3_8_1_hierarchy
  thm3_8_2_sep := thm3_8_2_exists_rsim_ne_bisim
  thm3_8_3_sep := thm3_8_3_exists_rbisim_ne_rsim
  thm3_8_4_commFree_equiv := @thm3_8_4_commFree_all_equiv

/-- Suite 3: `ALG` tableau rules (`Claims 4.1-4.3`), constructive termination, soundness, completeness,
    guarded decision procedure, and fueled kernel evaluator (`Section 4`). -/
structure BasisTreeAlgAndDecidabilitySuite : Prop where
  claim4_1_fail1_iff : forall {d k : Nat} {Act : Type} [DecidableEq Act]
      (N : PetriNet d k Act) (r s : MS d),
    Not (StratResBisim N 1 r s) <->
      Exists fun t : Fin k => nextChildren N t r s = [] \/ nextChildren N t s r = []
  claim4_2_1_expand_rbisim : forall {d k : Nat} {Act : Type} [DecidableEq Act]
      (N : PetriNet d k Act) {r s : MS d}, ResourceBisimilar N r s ->
    Exists fun c : ExpandChoice N r s =>
      forall p : Prod (MS d) (MS d), Membership.mem c.children p -> ResourceBisimilar N p.1 p.2
  claim4_2_2_expand_eqLev : forall {d k : Nat} {Act : Type} [DecidableEq Act]
      (N : PetriNet d k Act) {m : Nat} {r s : MS d},
    eqLev N r s = EqLevVal.finite (m + 1) -> forall c : ExpandChoice N r s,
    Exists fun p : Prod (MS d) (MS d) =>
      Membership.mem c.children p /\ EqLevVal.lt (eqLev N p.1 p.2) (eqLev N r s)
  claim4_3_1_reduce_lt : forall {d : Nat} {anc cur : Prod (MS d) (MS d)},
    Ne anc.1 anc.2 -> msPairLe anc cur ->
    msLtCL (msAdd (reducePair anc cur).1 (reducePair anc cur).2) (msAdd cur.1 cur.2)
  claim4_3_3_reduce_rbisim : forall {d k : Nat} {Act : Type} (N : PetriNet d k Act)
      {anc cur : Prod (MS d) (MS d)}, msPairLe anc cur ->
    ResourceBisimilar N anc.1 anc.2 -> ResourceBisimilar N cur.1 cur.2 ->
    ResourceBisimilar N (reducePair anc cur).1 (reducePair anc cur).2
  claim4_3_4_reduce_eqLev : forall {d k : Nat} {Act : Type} (N : PetriNet d k Act)
      {anc cur : Prod (MS d) (MS d)}, msPairLe anc cur ->
    EqLevVal.lt (eqLev N cur.1 cur.2) (eqLev N anc.1 anc.2) ->
    eqLev N (reducePair anc cur).1 (reducePair anc cur).2 = eqLev N cur.1 cur.2
  algStateRel_wellFounded : forall d : Nat, WellFounded (algStateRel d)
  thm4_4_1_no_inf_branch : forall {d k : Nat} {Act : Type} [DecidableEq Act]
      (N : PetriNet d k Act) (r0 s0 : MS d),
    Not (Exists fun f : Nat -> ALGState d =>
      f 0 = rootALGState r0 s0 /\ forall n : Nat, ValidALGStateStep N (f n) (f (n + 1)))
  thm4_4_1_bounded : forall {d k : Nat} {Act : Type} [DecidableEq Act]
      (N : PetriNet d k Act) (r0 s0 : MS d),
    Exists fun D : Nat =>
      BoundedDepth (algSubtypeChildren N)
        (Subtype.mk (rootALGState r0 s0) (rootALGState_pathInv r0 s0)) D
  thm4_4_1_dichotomy : forall {d : Nat} (T : ALGTree d), T.isSuccessful = true \/ T.HasFailLeaf
  thm4_4_2_complete : forall {d k : Nat} {Act : Type} [DecidableEq Act]
      (N : PetriNet d k Act) {r0 s0 : MS d}, ResourceBisimilar N r0 s0 ->
    Exists fun T : ALGTree d => ValidALGTree N (rootALGState r0 s0) T /\ T.isSuccessful = true
  thm4_4_2_sound : forall {d k : Nat} {Act : Type} [DecidableEq Act]
      (N : PetriNet d k Act) {r0 s0 : MS d} {T : ALGTree d},
    ValidALGTree N (rootALGState r0 s0) T -> T.isSuccessful = true -> ResourceBisimilar N r0 s0
  decide_iff : forall {d k : Nat} {Act : Type} [DecidableEq Act]
      (N : PetriNet d k Act) (r0 s0 : MS d),
    decideResourceBisim N r0 s0 = true <-> ResourceBisimilar N r0 s0
  fuel_eval_iff : forall {d k : Nat} {Act : Type} [DecidableEq Act]
      (N : PetriNet d k Act) (fuel : Nat) (r0 s0 : MS d) (b : Bool),
    algDecideFuel N fuel (rootALGState r0 s0) = some b -> (b = true <-> ResourceBisimilar N r0 s0)

/-- Certificate for `BasisTreeAlgAndDecidabilitySuite`. -/
theorem basisTreeAlgAndDecidabilitySuite_cert : BasisTreeAlgAndDecidabilitySuite where
  claim4_1_fail1_iff := @claim4_1_not_stratResBisim1_iff
  claim4_2_1_expand_rbisim := @claim4_2_1_expand_preserves_rbisim
  claim4_2_2_expand_eqLev := @claim4_2_2_expand_drops_eqLev
  claim4_3_1_reduce_lt := @claim4_3_1_reduce_lt_cl
  claim4_3_3_reduce_rbisim := @claim4_3_3_reduce_preserves_rbisim
  claim4_3_4_reduce_eqLev := @claim4_3_4_reduce_preserves_eqLev
  algStateRel_wellFounded := @algStateRel_wf
  thm4_4_1_no_inf_branch := @thm4_4_1_no_infinite_branch
  thm4_4_1_bounded := @thm4_4_1_bounded_depth
  thm4_4_1_dichotomy := @thm4_4_1_tree_dichotomy
  thm4_4_2_complete := @thm4_4_2_completeness
  thm4_4_2_sound := @thm4_4_2_soundness
  decide_iff := @decideResourceBisim_eq_true_iff
  fuel_eval_iff := @algDecideFuel_eq_some_iff

/-- Suite 4: Concrete `Fig. 1-4` witnesses, empty-place / empty-transition guards, and
    negative controls for `REDUCE` tie-breaking and directionality. -/
structure ConcreteWitnessesAndGuardsSuite : Prop where
  fig1_rbisim : ResourceBisimilar fig1BuyingNet (vec4 1 0 0 0) (vec4 0 0 2 0) /\
    decideResourceBisim fig1BuyingNet (vec4 1 0 0 0) (vec4 0 0 2 0) = true /\
    algDecideFuel fig1BuyingNet 8 (rootALGState (vec4 1 0 0 0) (vec4 0 0 2 0)) = some true
  fig2_bisim_not_rsim : Bisimilar fig2RSimNotBisimNet (vec2 1 0) (vec2 0 1) /\
    Not (ResourceSimilar fig2RSimNotBisimNet (vec2 1 0) (vec2 0 1)) /\
    Not (ResourceBisimilar fig2RSimNotBisimNet (vec2 1 0) (vec2 0 1)) /\
    algDecideFuel fig2RSimNotBisimNet 4 (rootALGState (vec2 1 0) (vec2 0 1)) = some false
  fig3_rsim_not_rbisim :
    ResourceSimilar fig3RSimNotResBisimNet (vec6 1 0 0 0 0 0) (vec6 0 0 0 0 1 0) /\
    StratResBisim fig3RSimNotResBisimNet 1 (vec6 1 0 0 0 0 0) (vec6 0 0 0 0 1 0) /\
    Not (StratResBisim fig3RSimNotResBisimNet 2 (vec6 1 0 0 0 0 0) (vec6 0 0 0 0 1 0)) /\
    Not (ResourceBisimilar fig3RSimNotResBisimNet (vec6 1 0 0 0 0 0) (vec6 0 0 0 0 1 0)) /\
    algDecideFuel fig3RSimNotResBisimNet 4
      (rootALGState (vec6 1 0 0 0 0 0) (vec6 0 0 0 0 1 0)) = some false
  fig4_commFree : IsCommFree fig4CommFreeNet /\
    StratResBisim fig4CommFreeNet 1 (vec3 0 0 1) (vec3 0 0 2) /\
    Not (StratResBisim fig4CommFreeNet 2 (vec3 0 0 1) (vec3 0 0 2)) /\
    Not (ResourceBisimilar fig4CommFreeNet (vec3 0 0 1) (vec3 0 0 2)) /\
    algDecideFuel fig4CommFreeNet 4 (rootALGState (vec3 0 0 1) (vec3 0 0 2)) = some false
  guard_d0 : decideResourceBisim zeroPlaceNet (msZero 0) (msZero 0) = true /\
    algDecideFuel zeroPlaceNet 1 (rootALGState (msZero 0) (msZero 0)) = some true /\
    ResourceBisimilar zeroPlaceNet (msZero 0) (msZero 0)
  guard_k0 : Ne (vec2 1 0) (vec2 0 1) /\
    decideResourceBisim zeroTransNet (vec2 1 0) (vec2 0 1) = true /\
    algDecideFuel zeroTransNet 1 (rootALGState (vec2 1 0) (vec2 0 1)) = some true /\
    ResourceBisimilar zeroTransNet (vec2 1 0) (vec2 0 1)
  nc_lex_tiebreak :
    let anc : Prod (MS 2) (MS 2) := (vec2 1 0, vec2 0 1)
    let cur : Prod (MS 2) (MS 2) := (vec2 1 0, vec2 0 1)
    msCard anc.1 = msCard anc.2 /\
    msCard (msAdd (reducePair anc cur).1 (reducePair anc cur).2) = msCard (msAdd cur.1 cur.2) /\
    msLtCL (msAdd (reducePair anc cur).1 (reducePair anc cur).2) (msAdd cur.1 cur.2)
  nc_wrong_dir :
    let anc : Prod (MS 2) (MS 2) := (vec2 0 2, vec2 1 0)
    let cur : Prod (MS 2) (MS 2) := (vec2 1 2, vec2 2 0)
    let swapped : Prod (MS 2) (MS 2) := (cur.1, msAdd (msSub cur.2 anc.2) anc.1)
    msCard (msAdd cur.1 cur.2) = 5 /\
    msCard (msAdd (reducePair anc cur).1 (reducePair anc cur).2) = 4 /\
    msCard (msAdd swapped.1 swapped.2) = 6

/-- Certificate for `ConcreteWitnessesAndGuardsSuite`. -/
theorem concreteWitnessesAndGuardsSuite_cert : ConcreteWitnessesAndGuardsSuite where
  fig1_rbisim := witness_fig1_rbisim_and_kernel_alg
  fig2_bisim_not_rsim := witness_fig2_bisim_not_rsim_and_kernel_alg
  fig3_rsim_not_rbisim := witness_fig3_rsim_not_rbisim_and_kernel_alg
  fig4_commFree := witness_fig4_commFree_contrast_and_kernel_alg
  guard_d0 := witness_zero_places_guard
  guard_k0 := witness_zero_trans_guard
  nc_lex_tiebreak := nc_equal_card_lex_tiebreak_necessary
  nc_wrong_dir := nc_wrong_direction_reduce_increases_card

/-- Master bundled certificate combining all four suites for Lomazova, Bashkin, and Jancar (2022). -/
structure LomazovaBJ22MasterAtlas : Prop where
  multisetOrder : MultisetOrderAndDicksonSuite
  petriBisim : PetriBisimAndSeparationsSuite
  basisTreeAlg : BasisTreeAlgAndDecidabilitySuite
  concreteWitnesses : ConcreteWitnessesAndGuardsSuite

/-- **Master Atlas Certificate (`lomazovaBJ22_resource_bisimilarity_atlas`):** certifies the
    complete zero-Mathlib (`ml = 0`, `R = 0`) formalization of Lomazova, Bashkin, and Jancar (2022). -/
theorem lomazovaBJ22_resource_bisimilarity_atlas : LomazovaBJ22MasterAtlas where
  multisetOrder := multisetOrderAndDicksonSuite_cert
  petriBisim := petriBisimAndSeparationsSuite_cert
  basisTreeAlg := basisTreeAlgAndDecidabilitySuite_cert
  concreteWitnesses := concreteWitnessesAndGuardsSuite_cert

/-- Direct standalone headline export of **Theorem 4.4** (`Theorem 2`): resource bisimilarity
    in labeled Petri nets is constructively decidable (`Nonempty (Decidable ...)` + iff). -/
theorem lomazovaBJ22_thm4_4_decidable {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) (r0 s0 : MS d) :
    Nonempty (Decidable (ResourceBisimilar N r0 s0)) /\
    (decideResourceBisim N r0 s0 = true <-> ResourceBisimilar N r0 s0) :=
  And.intro (Nonempty.intro (resource_bisimilarity_decidable N r0 s0))
    (decideResourceBisim_eq_true_iff N r0 s0)

/-- Direct standalone headline export of **Theorem 3.8** (`Theorem 1`): strict behavioral
    inclusion hierarchy (`simeq subsetneq approx subsetneq ~`) and communication-free collapse. -/
theorem lomazovaBJ22_hierarchy_and_commFree :
    (forall {d k : Nat} {Act : Type} (N : PetriNet d k Act) (r s : MS d),
      (ResourceBisimilar N r s -> ResourceSimilar N r s) /\
      (ResourceSimilar N r s -> Bisimilar N r s)) /\
    (Exists fun d : Nat => Exists fun k : Nat => Exists fun N : PetriNet d k Nat =>
      Exists fun r : MS d => Exists fun s : MS d => Bisimilar N r s /\ Not (ResourceSimilar N r s)) /\
    (Exists fun d : Nat => Exists fun k : Nat => Exists fun N : PetriNet d k Nat =>
      Exists fun r : MS d => Exists fun s : MS d => ResourceSimilar N r s /\ Not (ResourceBisimilar N r s)) /\
    (forall {d k : Nat} {Act : Type} (N : PetriNet d k Act), IsCommFree N ->
      forall r s : MS d, (ResourceBisimilar N r s <-> ResourceSimilar N r s) /\
        (ResourceSimilar N r s <-> Bisimilar N r s)) :=
  And.intro (fun N r s => And.intro ((thm3_8_1_hierarchy N).1 r s) ((thm3_8_1_hierarchy N).2 r s))
    (And.intro thm3_8_2_exists_rsim_ne_bisim
      (And.intro thm3_8_3_exists_rbisim_ne_rsim (fun _ hcf r s => thm3_8_4_commFree_all_equiv hcf r s)))

/-- Direct standalone headline export certifying all concrete `Fig. 1-4` witnesses, empty-place /
    empty-transition guards, and negative controls. -/
theorem lomazovaBJ22_concrete_figures_verified : ConcreteWitnessesAndGuardsSuite :=
  concreteWitnessesAndGuardsSuite_cert

end PNP.LomazovaBJ22ResourceBisimDecidabilityAtlas
