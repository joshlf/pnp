/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AlmagorBHT20ParamOCNCore
import PNP.AlmagorBHT20UndecidabilityCore
import PNP.AlmagorBHT20UnaryLinearFormsCore
import PNP.AlmagorBHT20UnaryUnivCore
import PNP.AlmagorBHT20UnaryBoundedUnivCore
import PNP.AlmagorBHT20DetOCNCore
import PNP.AlmagorBHT20UnambOCNCore

/-!
# Parametrized Universality Problems for One-Counter Nets: Capstone Theorem Suite

This capstone module unifies the complete formalization of:

- Shaull Almagor, Udi Boker, Piotr Hofman, and Patrick Totzke,
  *"Parametrized Universality Problems for One-Counter Nets"*,
  *31st International Conference on Concurrency Theory (CONCUR 2020)*,
  LIPIcs Vol. 171, Article 47 (`doi:10.4230/LIPIcs.CONCUR.2020.47`, full version `arXiv:2005.03435v2`).

## Unified Results

1. **Core Semantics, Bridges, and Undecidability (`Section 3`, `Observation 3`, `Theorems 1, 2`):**
   - Exact semantic bridges connecting `CounterNet alpha Q 1`, one-way/two-way OCN embeddings
     (`oneWayToTwoWayOCN_accepts_iff`), and nadir-rotation cycle algebra (`obs3_shiftedCycle_nadir`,
     `obs3_shiftedCycle_good`, `obs3_shiftedCycle_neg_depth`).
   - Full Minsky two-counter machine (`Minsky2CM`) halting reductions proving undecidability of
     both Initial-Value Universality (`Theorem 1`) and Bounded Universality (`Theorem 2`),
     paired with halting and non-halting concrete witnesses (`almagorBHT20_undecidability_suite`).
2. **Singleton-Alphabet General One-Counter Nets (`Section 4`, `Lemmas 5, 7-9, 11, 13-14, 17-18, 20-21`,
   `Theorems 10, 12, 15, 19, 22`):**
   - Repaired linear-form path reshaping (`|Q|^3 + 3*|Q|^2` underlying edges, `Lemma 5`), linear-pass
     executability verification (`Lemma 11`), unary universality witness bounds and certificate
     theorems (`Lemma 9`, `Theorems 10, 12`), initial-value universality characterization and witness
     bound (`Lemma 13`, `Theorem 15`), and bounded universality ceiling, lasso-DFA characterization,
     and unary/binary certificate theorems (`Theorem 19`, `Lemma 21`, `Theorem 22`).
3. **Deterministic One-Counter Nets (`Section 5`, `Lemmas 23-25, 27`, `Theorems 26, 28`):**
   - Balanced-tree summation (`Lemma 23`), min-plus matrix powering and step-bounded coverability
     reductions (`Lemma 24`), three-problem structural characterizations (`Lemma 25`, `Theorem 26`),
     and singleton-alphabet lasso characterizations (`Lemma 27`, `Theorem 28`).
4. **Unambiguous One-Counter Nets (`Section 6`, `Lemmas 29-30, 32-33, 35`, `Theorems 31, 34, 36`):**
   - Self-contained pure-integer Gaussian elimination (`exists_int_lin_dep_list`) and Colcombet's
     `0 <= k <= |Q|` unary UFA bound (`Lemma 29`), repaired unique positive simple-cycle lemma
     (`Lemma 30`), unary UOCN universality via repaired `B_0 = c_0 + 2*|Q|*||delta||` capped UFA
     (`Theorem 31`), structural unambiguity equivalence (`Lemma 32`), trim initial-value universality
     characterization and decision reductions (`Lemma 33`, `Theorem 34`), and bounded universality
     characterizations over general and singleton alphabets (`Lemma 35`, `Theorem 36`).
5. **Published Errata Refutations and Sharpness Atlas:**
   - Machine-checked existential refutation and sharpness witnesses for every repaired bound,
     exponent, ceiling, and trimness hypothesis across Sections 3-6
     (`almagorBHT20_errata_and_sharpness_atlas`).
-/

set_option autoImplicit false

namespace PNP.AlmagorBHT20ParamOCNTheorem

open PNP.Almagor24CounterNetDimensionCore
open PNP.AlmagorCY25TwoWayOneCounterNetsCore
open PNP.Minsky61
open PNP.RS59FiniteAutomataCore
open PNP.AlmagorBHT20ParamOCNCore hiding ite_eq_left ite_eq_right
open PNP.AlmagorBHT20UndecidabilityCore
open PNP.AlmagorBHT20UnaryLinearFormsCore
open PNP.AlmagorBHT20UnaryUnivCore
open PNP.AlmagorBHT20UnaryBoundedUnivCore
open PNP.AlmagorBHT20DetOCNCore
open PNP.AlmagorBHT20UnambOCNCore

/-! ## Section 1: Core Semantic Bridges and Undecidability Suite (Observation 3, Theorems 1-2) -/

/-- **Core Bridge and Cycle-Rotation Suite (`Observation 3`):**
Packages the zero-counter bridge to `CounterNet.language`, the well-formedness and language
equivalence of the right-moving `TwoWayOCN` embedding, and both cases of `Observation 3`
(non-negative nadir rotation to a good cycle and negative nadir rotation with `effect = -depth`). -/
theorem almagorBHT20_core_bridge_suite {alpha Q : Type} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (s0 : Q) :
    (A.init = {s0} -> forall w : List alpha, LangFrom A s0 0 w <-> Membership.mem A.language w) /\
    (oneWayToTwoWayOCN A s0).IsWellFormed /\
    (forall w : List alpha, (oneWayToTwoWayOCN A s0).accepts w <-> LangFrom A s0 0 w) /\
    (forall (q : Q) (gamma : List (OCNEdge alpha Q)), IsSimpleCycle A q gamma ->
      (0 <= pathEffect gamma ->
        Exists fun r => Exists fun gamma' =>
          IsGoodCycle A r gamma' /\ gamma'.length = gamma.length /\
          pathEffect gamma' = pathEffect gamma /\ Membership.mem (pathVerts q gamma) r) /\
      (pathEffect gamma < 0 ->
        Exists fun r => Exists fun gamma' =>
          IsNadirCycle A r gamma' /\ pathEffect gamma' = -(pathDepth gamma' : Int) /\
          gamma'.length = gamma.length /\ pathEffect gamma' = pathEffect gamma /\
          Membership.mem (pathVerts q gamma) r)) := by
  refine And.intro (fun hinit w => langFrom_zero_eq_language A s0 hinit w)
    (And.intro (oneWayToTwoWayOCN_isWellFormed A s0)
      (And.intro (fun w => oneWayToTwoWayOCN_accepts_iff A s0 w) ?_))
  intro q gamma hsimp
  exact And.intro (obs3_shiftedCycle_good hsimp) (obs3_shiftedCycle_neg_depth hsimp)

/-- **Undecidability Suite (`Theorems 1 and 2`):**
Both Initial-Value Universality and Bounded Universality for general one-counter nets are
undecidable via faithful reductions from halting of Minsky two-counter machines (`Minsky2CM`),
complemented by concrete halting and non-halting witness instances. -/
theorem almagorBHT20_undecidability_suite :
    (forall M : Minsky2CM,
      MinskyHaltsFrom M (zeroConfig 2) <-> IsInitialValUniversal (thm1OCN M) ParamUndecState.q0) /\
    (forall M : Minsky2CM,
      MinskyHaltsFrom M (zeroConfig 2) <-> IsBoundedUniversal (thm2OCN M) ParamUndecState.q0p 0) /\
    (Exists fun M : Minsky2CM =>
      IsInitialValUniversal (thm1OCN M) ParamUndecState.q0 /\
      IsBoundedUniversal (thm2OCN M) ParamUndecState.q0p 0) /\
    (Exists fun M : Minsky2CM =>
      Not (IsInitialValUniversal (thm1OCN M) ParamUndecState.q0) /\
      Not (IsBoundedUniversal (thm2OCN M) ParamUndecState.q0p 0)) :=
  And.intro thm1_minsky2CM_halts_iff_initialValUniversal
    (And.intro thm2_minsky2CM_halts_iff_boundedUniversal
      (And.intro (Exists.intro _ thm1_thm2_immediate_halt_witness)
        (Exists.intro _ thm1_thm2_nonhalting_witness)))

/-! ## Section 2: Singleton-Alphabet General OCNs Suite (Theorems 10, 12, 15, 19, 22) -/

/-- **Singleton-Alphabet General OCN Universality Suite (`Lemmas 5, 9, 11`, `Theorems 10, 12`):**
Combines linear-form path reshaping (`|Q|^3 + 3*|Q|^2` underlying edges), linear-pass executability
checking, the `boundB2`/`boundB3` non-universality witness bound, the `coNP` unary-weight
DP+lasso certificate (`Theorem 10`), and the `coNP^NP` binary-weight linear-form certificate
(`Theorem 12`). -/
theorem almagorBHT20_unary_univ_suite {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1)
    {edges : List (OCNEdge Unit Q)} {hasE : OCNEdge Unit Q -> Bool}
    {isFinal : Q -> Bool} {states : List Q}
    (hEdges : forall e, Membership.mem edges e <-> HasEdge A e)
    (hE : forall e, hasE e = true <-> HasEdge A e)
    (hFinal : forall q, isFinal q = true <-> Membership.mem A.final q)
    (hStates : forall q, Membership.mem states q)
    (s0 : Q) (c0 : Nat) :
    let nQ := Fintype.card Q
    let M := maxAbsEffect A
    let pref := pumpPrefixBound nQ M
    (forall (p q : Q) (c : Nat) (pi : List (OCNEdge Unit Q)),
      ValidPath A p pi q -> ExecutableFrom c pi ->
      Exists fun lf : LinearForm Unit Q =>
        lf.IsValid A p q /\ lf.AllNadir A /\ lf.expand.length = pi.length /\
        ExecutableFrom c lf.expand /\ pathEffect pi <= pathEffect lf.expand /\
        lf.blocks.length <= 2 * nQ * nQ /\ lf.underlyingLength <= nQ ^ 3 + 3 * nQ ^ 2) /\
    (forall (c : Nat) (lf : LinearForm Unit Q),
      (checkLinearFormExec c lf = true <-> ExecutableFrom c lf.expand) /\
      checkLinearFormEdgeVisits lf = lf.underlyingLength) /\
    (Not (IsUniversalFrom A s0 c0) <->
      (Exists fun n => n < boundB2 nQ M /\ Not (UnaryLangFrom A s0 c0 n)) \/
      (Exists fun n => boundB3 nQ M <= n /\ n < 2 * boundB3 nQ M /\
        Not (PumpLangFrom A s0 c0 n))) /\
    (Exists fun k : Nat => Exists fun pers : Fin k -> Nat =>
      Exists fun hperPos : forall i, 0 < pers i =>
      Exists fun accs : forall i : Fin k, Fin (pref + pers i) -> Bool =>
        k <= nQ /\
        (forall i : Fin k, pref + pers i <= boundB2 nQ M) /\
        (Not (IsUniversalFrom A s0 c0) <->
          (Exists fun n => n < boundB2 nQ M /\ dpAcceptsUnary edges isFinal states s0 c0 n = false) \/
          (Exists fun n => boundB3 nQ M <= n /\ n < 2 * boundB3 nQ M /\
            forall i : Fin k, lassoAcceptsFast pref (pers i) (hperPos i) (accs i) n = false))) /\
    (Not (IsUniversalFrom A s0 c0) <->
      (Exists fun n => n < boundB2 nQ M /\
        forall qf lf, verifyLinearFormCert hasE isFinal s0 c0 n qf lf = false) \/
      (Exists fun n => boundB3 nQ M <= n /\ n < 2 * boundB3 nQ M /\
        forall r : Q, IsPumpState A r ->
          forall qf lf,
            verifyLinearFormCert (visitHasEdgeBool hasE r) (fun qb => isFinal qb.1 && qb.2)
              (s0, decide (s0 = r)) c0 n qf lf = false)) :=
  And.intro (fun _ _ _ _ hv hex => lem5_linear_form_of_path A hv hex)
    (And.intro (fun c lf => And.intro (lem11_checkLinearFormExec_iff c lf) (lem11_checkLinearFormEdgeVisits_eq lf))
      (And.intro (lem9_unary_witness_bound A s0 c0)
        (And.intro (thm10_unary_univ_cert A hEdges hFinal hStates s0 c0)
          (thm12_unary_binary_nonuniv_sigma2_cert A hE hFinal s0 c0))))

/-- **Singleton-Alphabet General OCN Initial-Value Universality Suite (`Lemma 13`, `Theorem 15`):**
Characterizes unary initial-value universality via underlying NFA universality plus eventual
pump-state coverage and establishes the weight-independent `boundM4` witness window (`Theorem 15`). -/
theorem almagorBHT20_unary_init_univ_suite {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) (s0 : Q) :
    let nQ := Fintype.card Q
    (IsInitialValUniversal A s0 <->
      (forall n, UnaryNFALang A s0 n) /\
      (Exists fun N0 => forall n, N0 <= n -> PumpNFALang A s0 n)) /\
    (IsInitialValUniversal A s0 <->
      (forall n, UnaryNFALang A s0 n) /\
      Not (Exists fun n => boundM4 nQ < n /\ n <= 2 * boundM4 nQ /\ Not (PumpNFALang A s0 n))) :=
  And.intro (lem13_init_univ_char A s0) (thm15_init_univ_witness_bound A s0)

/-- **Singleton-Alphabet General OCN Bounded Universality Suite (`Theorems 19, 22`, `Lemma 21`):**
Unifies the repaired stable-language counter ceiling `stableCounterBound` (`Theorem 19`),
the repaired bounded-universality characterizations (`Lemma 21`), the `coNP` unary-weight
certificate (`Theorem 22`), and the `coNP^NP` binary-weight linear-form certificate (`Theorem 22`). -/
theorem almagorBHT20_unary_bounded_univ_suite {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1)
    {edges : List (OCNEdge Unit Q)} {hasE : OCNEdge Unit Q -> Bool}
    {isFinal : Q -> Bool} {states : List Q}
    (hEdges : forall e, Membership.mem edges e <-> HasEdge A e)
    (hE : forall e, hasE e = true <-> HasEdge A e)
    (hFinal : forall q, isFinal q = true <-> Membership.mem A.final q)
    (hStates : forall q, Membership.mem states q)
    (s0 : Q) (c0 : Nat) :
    let nQ := Fintype.card Q
    let M := maxAbsEffect A
    let pref := stablePrefixBound nQ M
    (forall n, StableLangFrom A s0 c0 n ->
      BoundedLangFrom A s0 c0 (stableCounterBound nQ M c0) (unaryWord n)) /\
    (IsBoundedUniversal A s0 c0 <->
      IsUniversalFrom A s0 c0 /\
      Exists fun N0 => forall n, N0 <= n -> StableLangFrom A s0 c0 n) /\
    (IsBoundedUniversal A s0 c0 <->
      (forall n, n < pref -> UnaryLangFrom A s0 c0 n) /\
      Exists fun N0 => forall n, N0 <= n -> StableLangFrom A s0 c0 n) /\
    (Not (IsBoundedUniversal A s0 c0) <->
      (Exists fun n => n < pref /\ Not (UnaryLangFrom A s0 c0 n)) \/
      (Exists fun n => boundM7 nQ M <= n /\ n < 2 * boundM7 nQ M /\
        Not (StableLangFrom A s0 c0 n))) /\
    (Exists fun k : Nat => Exists fun pers : Fin k -> Nat =>
      Exists fun hperPos : forall i, 0 < pers i =>
      Exists fun accs : forall i : Fin k, Fin (pref + pers i) -> Bool =>
        k <= nQ /\
        (forall i : Fin k, pref + pers i <= boundB7 nQ M) /\
        (Not (IsBoundedUniversal A s0 c0) <->
          (Exists fun n => n < pref /\ dpAcceptsUnary edges isFinal states s0 c0 n = false) \/
          (Exists fun n => boundM7 nQ M <= n /\ n < 2 * boundM7 nQ M /\
            forall i : Fin k, lassoAcceptsFast pref (pers i) (hperPos i) (accs i) n = false))) /\
    (Not (IsBoundedUniversal A s0 c0) <->
      (Exists fun n => n < pref /\
        forall qf lf, verifyLinearFormCert hasE isFinal s0 c0 n qf lf = false) \/
      (Exists fun n => boundM7 nQ M <= n /\ n < 2 * boundM7 nQ M /\
        forall r : Q, IsStableState A r ->
          forall qf lf,
            verifyLinearFormCert (visitHasEdgeBool hasE r) (fun qb => isFinal qb.1 && qb.2)
              (s0, decide (s0 = r)) c0 n qf lf = false)) :=
  And.intro (fun _ hs => thm19_stable_lang_bounded A hs)
    (And.intro (lem21_bounded_univ_char A s0 c0)
      (And.intro (lem21_bounded_univ_prefix_char A s0 c0)
        (And.intro (lem21_bounded_univ_witness_bound A s0 c0)
          (And.intro (thm22_unary_bounded_univ_cert A hEdges hFinal hStates s0 c0)
            (thm22_binary_bounded_univ_sigma2_cert A hE hFinal s0 c0)))))

/-! ## Section 3: Deterministic OCNs Suite (Lemmas 23-25, 27 and Theorems 26, 28) -/

/-- **Deterministic OCN General-Alphabet Suite (`Lemmas 23-25`, `Theorem 26`):**
Packages exact logarithmic-depth `balancedSum`, structural three-problem characterizations with the
repaired `docnBoundedCeiling` (`Lemma 25`), and the unified min-plus matrix-powering and
step-bounded coverability decision reduction (`Theorem 26`). -/
theorem almagorBHT20_docn_general_suite {alpha Q : Type} [Finite alpha] [Fintype Q]
    [DecidableEq alpha] [DecidableEq Q]
    {A : CounterNet alpha Q 1} {edges : List (OCNEdge alpha Q)} {states : List Q}
    (hdet : IsDeterministicOCN A)
    (hEdges : forall e, Membership.mem edges e <-> HasEdge A e)
    (hStates : forall q, Membership.mem states q) (s0 : Q) (c0 : Nat) :
    let nQ := Fintype.card Q
    let B := nQ * maxAbsEffect A
    let start : Prod Q (Fin (nQ + 1)) := (s0, Fin.mk 0 (Nat.zero_lt_succ nQ))
    let nnDiag := forall (q : Q) (k : Nat), IsReachableFrom A s0 q -> 1 <= k -> k <= nQ ->
      forall z : Int, minPlusPowSq states (minPlusAdj edges) k q q = some z -> 0 <= z
    let invDiag := forall (q : Q) (k : Nat), IsReachableFrom (invertOCN A) s0 q -> 1 <= k -> k <= nQ ->
      forall z : Int, minPlusPowSq states (minPlusAdj (edges.map invertEdge)) k q q = some z -> 0 <= z
    let shortFinal := forall (q : Q) (pi : List (OCNEdge alpha Q)),
      ValidPath A s0 pi q -> pi.length <= nQ -> Membership.mem A.final q
    let noNegCov := Not (Exists fun qs => Exists fun piB =>
      ValidPath (invertOCN (stepBoundedOCN A nQ)) start piB qs /\
      ExecutableFrom B piB /\ (B + c0 + 1 : Int) <= (B : Int) + pathEffect piB)
    (forall (r : Nat) (xs : List Int), xs.length <= 2 ^ r ->
      balancedSum r xs = xs.sum /\ (0 <= balancedSum r xs <-> 0 <= xs.sum)) /\
    (IsUniversalFrom A s0 c0 <-> CondNNSimpleCycles A s0 /\ CondAllShortAccepting A s0 c0) /\
    (IsInitialValUniversal A s0 <-> CondNNSimpleCycles A s0 /\ CondAutUniversal A s0) /\
    (IsBoundedUniversal A s0 c0 <->
      CondAllCyclesZero A s0 /\ CondAllShortBAccepting A s0 c0 (docnBoundedCeiling A c0)) /\
    (IsUniversalFrom A s0 c0 <-> nnDiag /\ shortFinal /\ noNegCov) /\
    (IsInitialValUniversal A s0 <-> nnDiag /\ CondAutUniversal A s0) /\
    (IsBoundedUniversal A s0 c0 <-> nnDiag /\ invDiag /\ shortFinal /\ noNegCov) := by
  have h26 := thm26_docn_decision_char hdet hEdges hStates s0 c0
  exact And.intro (fun r xs hle => lem23_balanced_sum_nonneg_iff r xs hle)
    (And.intro (lem25_docn_universality_char hdet s0 c0)
      (And.intro (lem25_docn_init_univ_char hdet s0)
        (And.intro (lem25_docn_bounded_univ_char hdet s0 c0) h26)))

/-- **Deterministic OCN Singleton-Alphabet Suite (`Lemma 27`, `Theorem 28`):**
Every singleton-alphabet complete DOCN decomposes into a lasso `stem ++ cyc` of length `<= |Q|`
whose finality, cycle sum, and executability characterize all three universality problems. -/
theorem almagorBHT20_docn_unary_suite {Q : Type} [Fintype Q]
    {A : CounterNet Unit Q 1} (hdet : IsDeterministicOCN A) (s0 : Q) (c0 : Nat) :
    Exists fun r : Q => Exists fun stem : List (OCNEdge Unit Q) => Exists fun cyc : List (OCNEdge Unit Q) =>
      ValidPath A s0 stem r /\
      IsSimpleCycle A r cyc /\
      stem.length + cyc.length <= Fintype.card Q /\
      (IsUniversalFrom A s0 c0 <->
        (forall q, Membership.mem (pathVerts s0 (stem ++ cyc)) q -> Membership.mem A.final q) /\
        0 <= pathEffect cyc /\
        ExecutableFrom c0 (stem ++ cyc)) /\
      (IsInitialValUniversal A s0 <->
        (forall q, Membership.mem (pathVerts s0 (stem ++ cyc)) q -> Membership.mem A.final q) /\
        0 <= pathEffect cyc) /\
      (IsBoundedUniversal A s0 c0 <->
        (forall q, Membership.mem (pathVerts s0 (stem ++ cyc)) q -> Membership.mem A.final q) /\
        pathEffect cyc = 0 /\
        ExecutableFrom c0 (stem ++ cyc)) :=
  thm28_unary_docn_char hdet s0 c0

/-! ## Section 4: Unambiguous OCNs Suite (Lemmas 29-30, 32-33, 35 and Theorems 31, 34, 36) -/

/-- **Unambiguous OCN Universality Suite (`Lemmas 29, 30`, `Theorem 31`):**
Combines Colcombet's `0 <= k <= |Q|` unary UFA universality bound (proved inline from pure-`Int`
linear dependence), the repaired single-positive-cycle lemma (`Lemma 30`), and the repaired
`B_0 = c_0 + 2 * |Q| * ||delta||` capped UFA reduction for unary UOCN universality (`Theorem 31`). -/
theorem almagorBHT20_unamb_unary_univ_suite {Q : Type} [Fintype Q] [DecidableEq Q]
    {A : CounterNet Unit Q 1} {s0 : Q} {c0 : Nat}
    (hU : IsUnambiguousFrom A s0 c0) :
    let B0 := unambCapBound A c0
    let N := capUFA A s0 c0 B0 (Nat.le_add_right c0 _)
    (forall (N0 : RS59NFA Q Unit), IsUnambiguousNFA N0 ->
      ((forall w : List Unit, N0.accepts w) <->
        forall k : Nat, k <= Fintype.card Q -> N0.accepts (unaryWord k))) /\
    (forall (p qf : Q) (pi1 pi2 pi3 : List (OCNEdge Unit Q)),
      ValidPath A s0 pi1 p -> IsSimpleCycle A p pi2 -> 0 < pathEffect pi2 ->
      ValidPath A p pi3 qf -> Membership.mem A.final qf -> ExecutableFrom c0 (pi1 ++ pi2 ++ pi3) ->
      Exists fun k : Nat => Exists fun pi4 : List (OCNEdge Unit Q) =>
        pi3 = repeatPath k pi2 ++ pi4 /\ ValidPath A p pi4 qf /\
        (pathVerts p pi4).Nodup /\ pi4.length < Fintype.card Q) /\
    IsUnambiguousNFA N /\
    Fintype.card (CapState Q B0) = Fintype.card Q * (B0 + 2) /\
    (IsUniversalFrom A s0 c0 <-> forall w : List Unit, N.accepts w) /\
    (IsUniversalFrom A s0 c0 <->
      forall k : Nat, k <= Fintype.card Q * (B0 + 2) -> UnaryLangFrom A s0 c0 k) :=
  And.intro (fun N0 hUN0 => lem29_unary_ufa_univ_iff N0 hUN0)
    (And.intro (fun _ _ _ _ _ hv1 hs2 hp2 hv3 hf hex =>
        lem30_unamb_single_positive_cycle hU hv1 hs2 hp2 hv3 hf hex)
      (thm31_unary_unamb_univ_iff hU))

/-- **Structurally Unambiguous OCN Initial-Value Universality Suite (`Lemmas 32, 33`, `Theorem 34`):**
Packages structural unambiguity equivalence (`Lemma 32`), the trim initial-value universality
characterization (`Lemma 33`), and both the general-alphabet (`NC^2`) and singleton-alphabet (`NL`)
min-plus + Colcombet decision characterizations (`Theorem 34`). -/
theorem almagorBHT20_unamb_init_univ_suite {alpha Q : Type} [Finite alpha] [Fintype Q]
    [DecidableEq Q] {A : CounterNet alpha Q 1}
    {edges : List (OCNEdge alpha Q)} {states : List Q}
    (hEdges : forall e, Membership.mem edges e <-> HasEdge A e)
    (hStates : forall q, Membership.mem states q)
    {s0 : Q} (hsu : IsStructurallyUnambiguous A s0) (htrim : IsTrimFrom A s0) :
    (IsStructurallyUnambiguous A s0 <-> IsUnderlyingUnambiguous A s0) /\
    (IsInitialValUniversal A s0 <-> CondAutUniversal A s0 /\ CondNNSimpleCycles A s0) /\
    (IsInitialValUniversal A s0 <->
      CondAutUniversal A s0 /\
      (forall (q : Q) (k : Nat), IsReachableFrom A s0 q -> 1 <= k -> k <= Fintype.card Q ->
        forall z : Int, minPlusPowSq states (minPlusAdj edges) k q q = some z -> 0 <= z)) :=
  And.intro (lem32_structural_unamb_iff_underlying A s0)
    (And.intro (lem33_struct_unamb_init_univ_char hsu htrim)
      (thm34_struct_unamb_init_univ_decision hEdges hStates hsu htrim))

/-- **Unambiguous OCN Bounded Universality Suite (`Lemma 35`, `Theorem 36`):**
Packages absence of positive cycles on accepting runs (`Lemma 35`) and the exact reduction to
`boundedUFA` at ceiling `b_1 = c_0 + |Q| * ||delta||` over general alphabets (`Theorem 36`),
together with its Colcombet specialization over singleton alphabets. -/
theorem almagorBHT20_unamb_bounded_univ_suite {alpha Q : Type} [Finite alpha] [Fintype Q]
    [DecidableEq alpha] [DecidableEq Q]
    {A : CounterNet alpha Q 1} {s0 : Q} {c0 : Nat}
    (hU : IsUnambiguousFrom A s0 c0) :
    let b1 := unambBoundedCeiling A c0
    let N := boundedUFA A s0 c0 b1 (Nat.le_add_right c0 _)
    (IsBoundedUniversal A s0 c0 ->
      forall (q qf : Q) (pi1 pi2 pi3 : List (OCNEdge alpha Q)),
        ValidPath A s0 pi1 q -> ValidPath A q pi2 q -> ValidPath A q pi3 qf ->
        Membership.mem A.final qf -> ExecutableFrom c0 (pi1 ++ pi2 ++ pi3) ->
        pathEffect pi2 <= 0) /\
    IsUnambiguousNFA N /\
    Fintype.card (Prod Q (Fin (b1 + 1))) = Fintype.card Q * (b1 + 1) /\
    (IsBoundedUniversal A s0 c0 <-> forall w : List alpha, BoundedLangFrom A s0 c0 b1 w) /\
    (IsBoundedUniversal A s0 c0 <-> forall w : List alpha, N.accepts w) :=
  And.intro (fun hbu _ _ _ _ _ hv1 hv2 hv3 hf hex =>
      lem35_unamb_bounded_univ_no_pos_cycle hU hbu hv1 hv2 hv3 hf hex)
    (thm36_unamb_bounded_univ_char hU)

/-- **Unary Unambiguous OCN Initial-Value and Bounded Universality Specialization (`Theorems 34, 36`):**
Combines the Colcombet-bounded singleton-alphabet decision theorems for both initial-value
universality (`Theorem 34`) and bounded universality (`Theorem 36`). -/
theorem almagorBHT20_unary_unamb_param_suite {Q : Type} [Fintype Q] [DecidableEq Q]
    {A : CounterNet Unit Q 1} {edges : List (OCNEdge Unit Q)} {states : List Q}
    (hEdges : forall e, Membership.mem edges e <-> HasEdge A e)
    (hStates : forall q, Membership.mem states q)
    {s0 : Q} (c0 : Nat) :
    (IsStructurallyUnambiguous A s0 -> IsTrimFrom A s0 ->
      (IsInitialValUniversal A s0 <->
        (forall k : Nat, k <= Fintype.card Q -> UnaryNFALang A s0 k) /\
        (forall (q : Q) (k : Nat), IsReachableFrom A s0 q -> 1 <= k -> k <= Fintype.card Q ->
          forall z : Int, minPlusPowSq states (minPlusAdj edges) k q q = some z -> 0 <= z))) /\
    (IsUnambiguousFrom A s0 c0 ->
      let b1 := unambBoundedCeiling A c0
      IsBoundedUniversal A s0 c0 <->
        forall k : Nat, k <= Fintype.card Q * (b1 + 1) ->
          BoundedLangFrom A s0 c0 b1 (unaryWord k)) :=
  And.intro (fun hsu htrim => thm34_unary_struct_unamb_init_univ_decision hEdges hStates hsu htrim)
    (fun hU => thm36_unary_unamb_bounded_univ_iff hU)

/-! ## Section 5: Published Errata Refutations and Sharpness Atlas -/

/-- **Master Atlas of Machine-Checked Published Errata Refutations and Sharpness Witnesses:**
Collects all eleven concrete negative-control and sharpness theorems established across Sections 4-6:
1. `Lemma 5`: `|Q| = 3` refutation of the published `2 * |Q|^2` underlying edge bound (`36 > 18`).
2. `Lemma 17`: `|Q| = 3, ||delta|| = 10` refutation of the published `4 * |Q|^2 * ||delta||` `B_5`
   bound (`840 > 360`).
3. `Theorem 19`: `||delta|| = 2` refutation of the published `2 * B_6 + c_0` ceiling omitting `||delta||`.
4. `Lemma 20`: `3`-state (`depth = 4`) refutation of naive periodicity starting from `0`.
5. `Lemma 21`: `3`-state refutation of the published `L_N(s_0) = N /\ N \ S finite` wording.
6. `Lemma 24`: `|Q| = 1` refutation of the published strict `0 < k < |Q|` matrix-power check.
7. `Lemma 25(3)`: `|Q| = 1, ||delta|| = 0, c_0 = 1` refutation of the published `b' = |Q| * ||delta||` ceiling.
8. `Lemma 29`: `|Q| = 1` sharpness witness proving Colcombet's `0 <= k <= |Q|` bound cannot be
   tightened to `< |Q|`.
9. `Lemma 30`: published `pi_4^|pi_2|` length mismatch (`|pi_4|` short) vs repaired `pi_4^(|pi_2| + 1)`.
10. `Theorem 31`: `|Q| = 2, ||delta|| = 1, c_0 = 2` refutation of the published `B_0 = |Q| * ||delta||` cap.
11. `Lemma 33`: `|Q| = 2` untrimmed structurally unambiguous OCN violating `CondNNSimpleCycles`,
    plus concrete refutation of the published `c_0 + k * |pi_2| * ||delta||` lifting counter. -/
theorem almagorBHT20_errata_and_sharpness_atlas :
    -- 1. Lemma 5 published `2 * |Q|^2` edge-bound refutation (`|Q| = 3: 36 > 18`).
    (let nQ := 3
     let phase2CycleEdges := 2 * nQ * (List.range (nQ + 1)).sum
     phase2CycleEdges = 36 /\ 2 * nQ ^ 2 = 18 /\ 2 * nQ ^ 2 < phase2CycleEdges /\
     phase2CycleEdges = nQ ^ 3 + nQ ^ 2 /\ phase2CycleEdges <= nQ ^ 3 + 3 * nQ ^ 2) /\
    -- 2. Lemma 17 published `4 * |Q|^2 * ||delta||` bound refutation (`|Q| = 3, M = 10: 840 > 360`).
    (Exists fun A : CounterNet Unit (Fin 3) 1 =>
      let q0 : Fin 3 := Fin.mk 0 (by decide)
      Exists fun zeta : List (OCNEdge Unit (Fin 3)) =>
        Fintype.card (Fin 3) = 3 /\ maxAbsEffect A = 10 /\ IsStableState A q0 /\
        ValidPath A q0 zeta q0 /\ pathEffect zeta = 0 /\ zeta.length = 840 /\
        4 * Fintype.card (Fin 3) ^ 2 * maxAbsEffect A = 360 /\
        4 * Fintype.card (Fin 3) ^ 2 * maxAbsEffect A < zeta.length /\
        zeta.length <= boundB5 (Fintype.card (Fin 3)) (maxAbsEffect A)) /\
    -- 3. Theorem 19 published `2 * B_6 + c_0` ceiling refutation (`M = 2: 4 > 2`).
    (Exists fun A : CounterNet Unit (Fin 3) 1 =>
      let q0 : Fin 3 := Fin.mk 0 (by decide)
      let q1 : Fin 3 := Fin.mk 1 (by decide)
      maxAbsEffect A = 2 /\ IsStableState A q1 /\ StableLangFrom A q0 0 2 /\
      Not (BoundedLangFrom A q0 0 (2 * 1 + 0) (unaryWord 2)) /\
      BoundedLangFrom A q0 0 (0 + (2 * 1 + 1) * 2) (unaryWord 2)) /\
    -- 4. Lemma 20 naive periodicity refutation (`3`-state, `depth = 4`).
    (Exists fun A : CounterNet Unit (Fin 3) 1 =>
      let q0 : Fin 3 := Fin.mk 0 (by decide)
      Exists fun zeta : List (OCNEdge Unit (Fin 3)) =>
        Fintype.card (Fin 3) = 3 /\ IsStableState A q0 /\ ValidPath A q0 zeta q0 /\
        zeta.length = 5 /\ pathEffect zeta = 0 /\ pathDepth zeta = 4 /\
        UnaryLangVia A q0 0 q0 0 /\ Not (UnaryLangVia A q0 0 q0 (0 + zeta.length))) /\
    -- 5. Lemma 21 published NFA-universality characterization refutation (`3`-state).
    (Exists fun A : CounterNet Unit (Fin 3) 1 =>
      let q0 : Fin 3 := Fin.mk 0 (by decide)
      (forall n, UnaryNFALang A q0 n) /\
      (forall n, 2 <= n -> StableLangFrom A q0 0 n) /\
      Not (UnaryLangFrom A q0 0 1) /\ Not (IsBoundedUniversal A q0 0)) /\
    -- 6. Lemma 24 strict `0 < k < |Q|` matrix-power refutation (`|Q| = 1`).
    (Exists fun A : CounterNet Unit (Fin 1) 1 =>
      let q0 : Fin 1 := Fin.mk 0 (by decide)
      let e0 : OCNEdge Unit (Fin 1) := { src := q0, sym := (), eff := -1, dst := q0 }
      Fintype.card (Fin 1) = 1 /\
      (forall k : Nat, 0 < k -> k < Fintype.card (Fin 1) ->
        forall z : Int, minPlusPow [q0] (minPlusAdj [e0]) k q0 q0 = some z -> 0 <= z) /\
      Not (CondNNSimpleCycles A q0) /\
      minPlusPow [q0] (minPlusAdj [e0]) 1 q0 q0 = some (-1)) /\
    -- 7. Lemma 25(3) published `b' = |Q| * ||delta||` ceiling refutation (`|Q| = 1, M = 0, c_0 = 1`).
    (Exists fun A : CounterNet Unit (Fin 1) 1 =>
      let q0 : Fin 1 := Fin.mk 0 (by decide)
      IsDeterministicOCN A /\ Fintype.card (Fin 1) * maxAbsEffect A = 0 /\
      IsBoundedUniversal A q0 1 /\
      Not (CondAllShortBAccepting A q0 1 (Fintype.card (Fin 1) * maxAbsEffect A)) /\
      CondAllShortBAccepting A q0 1 (docnBoundedCeiling A 1)) /\
    -- 8. Lemma 29 Colcombet `0 <= k <= |Q|` sharpness (`|Q| = 1`).
    (Fintype.card (Fin 1) = 1 /\ IsUnambiguousNFA sharpOneStateUFA /\
      (forall k : Nat, k < Fintype.card (Fin 1) -> sharpOneStateUFA.accepts (unaryWord k)) /\
      Not (sharpOneStateUFA.accepts (unaryWord (Fintype.card (Fin 1))))) /\
    -- 9. Lemma 30 published `pi_4^|pi_2|` exponent-length mismatch vs repaired `pi_4^(|pi_2| + 1)`.
    (forall l1 l2 l3 l4 l5 c : Nat, 0 < l4 ->
      let pubLen1 := l1 + (l4 + c * l2) * l2 + l3 + l4 + l5
      let pubLen2 := l1 + (c * l2) * l2 + l3 + l2 * l4 + l5
      let repLen2 := l1 + (c * l2) * l2 + l3 + (l2 + 1) * l4 + l5
      pubLen2 < pubLen1 /\ pubLen1 - pubLen2 = l4 /\ pubLen1 = repLen2) /\
    -- 10. Theorem 31 published `B_0 = |Q| * ||delta||` threshold refutation (`|Q| = 2, M = 1, c_0 = 2`).
    (Exists fun A : CounterNet Unit (Fin 2) 1 =>
      let q0 : Fin 2 := Fin.mk 0 (by decide)
      Fintype.card (Fin 2) * maxAbsEffect A = 2 /\ IsUnambiguousFrom A q0 2 /\
      (capUFA A q0 2 2 (Nat.le_refl 2)).accepts (unaryWord 5) /\
      Not (UnaryLangFrom A q0 2 5) /\
      Not ((capUFA A q0 2 (unambCapBound A 2) (Nat.le_add_right 2 _)).accepts (unaryWord 5))) /\
    -- 11. Lemma 33 trimness necessity (`|Q| = 2`) and lifting-counter `c_1` refutation.
    (Exists fun A : CounterNet Unit (Fin 2) 1 =>
      let q0 : Fin 2 := Fin.mk 0 (by decide)
      IsStructurallyUnambiguous A q0 /\ Not (IsTrimFrom A q0) /\
      IsInitialValUniversal A q0 /\ Not (CondNNSimpleCycles A q0)) /\
    (let q0 : Fin 2 := Fin.mk 0 (by decide)
     let q1 : Fin 2 := Fin.mk 1 (by decide)
     let pi1 : List (OCNEdge Unit (Fin 2)) := [{ src := q0, sym := (), eff := -1, dst := q1 }]
     let pi2 : List (OCNEdge Unit (Fin 2)) := [{ src := q1, sym := (), eff := -1, dst := q1 }]
     let pi3 : List (OCNEdge Unit (Fin 2)) := []
     Not (ExecutableFrom (0 + 1 * pi2.length * 1) (pi1 ++ repeatPath 1 pi2 ++ pi3)) /\
     ExecutableFrom (0 + (pi1.length + 1 * pi2.length + pi3.length) * 1)
       (pi1 ++ repeatPath 1 pi2 ++ pi3)) :=
  And.intro lem5_published_2Q2_refutation
    (And.intro (Exists.intro _ (Exists.intro _ lem17_published_B5_refutation))
      (And.intro (Exists.intro _ thm19_published_2B6_refutation)
        (And.intro (Exists.intro _ (Exists.intro _ lem20_naive_periodicity_refutation))
          (And.intro (Exists.intro _ lem21_published_nfa_refutation)
            (And.intro (Exists.intro _ lem24_published_strict_lt_Q_refutation)
              (And.intro (Exists.intro _ lem25_published_bprime_refutation)
                (And.intro lem29_unary_ufa_sharpness
                  (And.intro lem30_published_exponent_length_refutation
                    (And.intro (Exists.intro _ thm31_published_B0_refutation)
                      (And.intro (Exists.intro _ lem33_untrimmed_refutation)
                        lem33_published_c1_refutation))))))))))

end PNP.AlmagorBHT20ParamOCNTheorem
