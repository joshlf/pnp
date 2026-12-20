/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClementePSW15FlattenAndHORSTheorem
import PNP.ClementePSW15OMPDSEncodingCore
import PNP.ClementePSW15PushdownEncodingsCore
import PNP.ClementePSW15KrivineReachabilityTheorem

/-!
# Ordered Tree-Pushdown Systems and Pushdown Encodings Atlas (Clemente et al. 2015)

Self-contained pure Lean 4 master atlas unifying all 20 modules of the formalization of:
- Lorenzo Clemente, Pawel Parys, Sylvain Salvati, and Igor Walukiewicz,
  *"Ordered Tree-Pushdown Systems"*, *FSTTCS 2015* (`doi:10.4230/LIPIcs.FSTTCS.2015.163`,
  full version `arXiv:1510.03278v1`).

## Formalized Coverage

1. **Section 3 AOTPS Saturation, Preservation, and Complexity (`AOTPSSaturationAndComplexitySuite`):**
   - Ordered alternating tree-automaton saturation (`lem2_saturation_correct`) with nonempty
     universal fallback for empty variable collections, unconditional order-splitting preservation
     of recognizability (`thm1_preservation_of_recognizability`, `thm1_preservation_exists`),
     general `n`-EXPTIME / `(n - 1)`-EXPTIME state and transition bounds (`thm3_*`), tightened
     non-`n`-alternating `(n - 2)`/`(n - 1)`-EXPTIME bounds (`thm15_*`, `thm4_*`), linear
     non-deterministic `2`-EXPTIME bounds (`thm5_*`), and shallow/unary `EXPTIME`/`PTIME` bounds
     (`thm6_*`, `thm7_*`), together with concrete positive/counterexample saturation witnesses
     (`wit_*`) and the shallow non-linear alternation negative control
     (`thm7_shallow_nonlinear_alternates_nc`).
2. **Appendix E Steps 1-3 Flattening and Alternating HORS (`AOTPSFlatteningAndHORSSuite`):**
   - Pattern-bracketed flattening (`thm16_flattening`, `thm16_flat_preStar_iff`), deep-variable
     elimination (`elimDeepVarSys_preStar_iff`), control-location elimination
     (`locFreeSys_preStar_iff`, `step2_elimDeepVar_and_locFree`), and compilation of positive-order
     AOTPS into order-`n` alternating HORS (`step3_locFree_to_ahors`, `thm16_aotps_to_ahors_equiv`).
3. **Section 4.1 Ordered Multi-Pushdown Systems (`OMPDSEncodingSuite`):**
   - Step-exact encoding `ompToAOTPS` (`omp_preStar_iff`), alternating `n`-EXPTIME (`omp_n_exptime_thm3`),
     non-deterministic `2`-EXPTIME (`omp_nondet_2exptime_thm5`), and a verified 2-pushdown
     prefix-discard witness (`witOMP_reachability_verified`).
4. **Section 4.2 Annotated Higher-Order Pushdown Systems (`AnnHOPDSEncodingSuite`):**
   - `AnnHOPDS` encoding `annToAOTPS` enforcing the `ValidHigherOrd n k` (`2 <= k <= n`) guard on
     `pushCopy`/`popHigher`, order-`n` validity preservation (`applyAnnOp_valid`), reachability
     equivalences (`ann_preStar_iff`, `ann_preStar_ctrl_iff`), `n`-EXPTIME (`ann_n_exptime_thm3`)
     and `(n - 1)`-EXPTIME (`ann_nondet_n_minus_1_exptime_thm4`) upper bounds, plus negative controls
     for `k = 1` and `k > n` alongside the `n = 2` positive contrast (`ann_hopds_guard_controls`).
5. **Section 4.3 Krivine Machines and `Krivine07` Bridge (`KrivineEncodingSuite`):**
   - Typed `lambda Y` Krivine machines `KM` compiled to flat order-`l` AOTPS `krivToAOTPS`,
     reachability equivalences (`kriv_preStar_iff`, `kriv_preStar_ctrl_iff`), alternating
     `l`-EXPTIME (`kriv_l_exptime_thm3`) and non-deterministic `(l - 1)`-EXPTIME
     (`kriv_nondet_l_minus_1_exptime_thm4`) upper bounds, the pure-lambda bridge to
     `PNP.Krivine07MachineStateCore` (`kriv_aotps_pure_to_kamStepStar`), and verified witnesses
     (`witAlt_reachability_verified`, `witNonDet2_reachability_verified`).

Scope exclusions: HORS-to-Krivine equivalence, ordered annotated multi-pushdown encoding, and
hardness / complexity lower bounds are outside the scope of this formalization.
-/

set_option autoImplicit false

namespace PNP.ClementePSW15

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.Baudru21
open PNP.Krivine07MachineStateCore

/-! ## Section 1: Section 3 Saturation, Preservation, and Complexity Upper Bounds -/

section Sec1SaturationAndTower

/- Prioritize the `PreservationTheorem` `FinAlpha` instances over downstream split-position
   helpers so `splitSys` / `splitAut` types unify directly with `thm1_*`. -/
local instance (priority := high) instFinAlphaFinPresAtlas {n : Nat} : FinAlpha (Fin n) :=
  PNP.ClementePSW15.instFinAlphaFin n
local instance (priority := high) instFinAlphaProdPresAtlas {alpha beta : Type}
    [FinAlpha alpha] [FinAlpha beta] : FinAlpha (Prod alpha beta) :=
  PNP.ClementePSW15.instFinAlphaProd
local instance (priority := high) instFinAlphaSumPresAtlas {alpha beta : Type}
    [FinAlpha alpha] [FinAlpha beta] : FinAlpha (Sum alpha beta) :=
  PNP.ClementePSW15.instFinAlphaSum

/-- Core Section 3 saturation (`Lemma 2`), unconditional order-splitting preservation
    (`Theorem 1`), and general tower-exponential upper bounds (`Theorem 3`). -/
structure AOTPSSaturationAndTowerSuite : Prop where
  -- Lemma 2: under `SaturationReady`, `satAutB` recognizes exact `PreStar` backward reachability.
  lem2_saturation :
    forall {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
      {sys : AOTPS Sigma P} {A : AltTreeAutomaton sys.sym Q} {embed : P -> Q} {Ps : List P}
      (hready : SaturationReady sys A embed Ps) (p : P) (t : GTree sys.sym),
      LangState (satAutB sys A embed hready.rule_ord_match) [origSat sys A (embed p)] t <->
      PreStar sys (LangConfig A embed Ps) (p, t)
  -- Theorem 1: unconditional preservation of recognizability via order-splitting `splitSys`.
  thm1_preservation :
    forall {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha P] [FinAlpha Q]
      [DecidableEq Sigma] [DecidableEq P] [DecidableEq Q]
      (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q) (Ps : List P)
      (p : P) (t : GTree sys.sym),
      LangState (satAutB (splitSys sys) (splitAut sys A embed Ps) splitEmbed
          (split_saturationReady sys A embed Ps).rule_ord_match)
        [origSat (splitSys sys) (splitAut sys A embed Ps)
          (splitEmbed (p, Fin.mk t.order (Nat.lt_succ_of_le (gtree_order_le sys t))))] t <->
      PreStar sys (LangConfig A embed Ps) (p, t)
  -- Theorem 1 existential order-coordinate corollary over `Fin (sys.orderBound + 1)`.
  thm1_preservation_ex :
    forall {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha P] [FinAlpha Q]
      [DecidableEq Sigma] [DecidableEq P] [DecidableEq Q]
      (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q) (Ps : List P)
      (p : P) (t : GTree sys.sym),
      Exists (fun k : Fin (sys.orderBound + 1) =>
        LangState (satAutB (splitSys sys) (splitAut sys A embed Ps) splitEmbed
            (split_saturationReady sys A embed Ps).rule_ord_match)
          [origSat (splitSys sys) (splitAut sys A embed Ps) (splitEmbed (p, k))] t) <->
      PreStar sys (LangConfig A embed Ps) (p, t)
  -- Theorem 3 state bound: `(n - 1)`-fold exponential state count under `OrderPositive`.
  thm3_states :
    forall {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
      (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q),
      OrderPositive sys A -> 1 <= satMaxOrd sys A ->
      (satStateAllList sys A).length <= nexp (satMaxOrd sys A - 1) (thm3Seed sys A) + 1
  -- Theorem 3 transition bound: `n`-fold exponential transition count under `OrderPositive`.
  thm3_trans :
    forall {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
      (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
      (hordMatch : forall rl, Membership.mem sys.rules rl ->
        A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym),
      OrderPositive sys A -> 1 <= satMaxOrd sys A ->
      (satAutB sys A embed hordMatch).trans.length <=
        (satAut0 sys A).trans.length +
          nexp (satMaxOrd sys A)
            (thm3Seed sys A + (FinAlpha.univ : List Sigma).length + maxSymbolRank sys + 4)

/-- Certification of `AOTPSSaturationAndTowerSuite`. -/
theorem aotps_saturation_and_tower_suite : AOTPSSaturationAndTowerSuite where
  lem2_saturation := lem2_saturation_correct
  thm1_preservation := thm1_preservation_of_recognizability
  thm1_preservation_ex := thm1_preservation_exists
  thm3_states := thm3_satState_tower_bound
  thm3_trans := thm3_satAutB_trans_tower_bound

end Sec1SaturationAndTower

/-- Linear (`Theorem 5`), shallow/unary (`Theorem 6`), and polynomial-time (`Theorem 7`)
    Section 3 complexity upper bounds. -/
structure AOTPSLinearShallowSuite : Prop where
  -- Theorem 5 state bound: doubly-exponential state confinement for linear non-deterministic systems.
  thm5_states :
    forall {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
      (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q),
      (linRawUniv sys A).length <=
        (layerBaseCount sys A + sys.rules.length + 1 + sys.rules.length + 2) ^
          ((maxSymbolRank sys - 1 + 2) ^ satMaxOrd sys A)
  -- Theorem 5 transition bound: doubly-exponential deduplicated transition bound.
  thm5_trans :
    forall {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
      (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
      (hordMatch : forall rl, Membership.mem sys.rules rl ->
        A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym),
      IsNonDet sys -> IsLinearRhs sys -> IsNonDetAut A ->
      (listDedup (satAutB sys A embed hordMatch).trans).length <=
        (linRawUniv sys A).length * (FinAlpha.univ : List Sigma).length *
          ((linRawUniv sys A).length + 1) ^ maxSymbolRank sys
  -- Theorem 6 shallow state bound: linear state universe for shallow AOTPSs.
  thm6_shallow_states :
    forall {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
      (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q),
      IsShallow sys ->
      (satStateAllList sys A).length <=
        (FinAlpha.univ : List Q).length + (sys.orderBound + 1) + (lhsPatSubterms sys).length
  -- Theorem 6 shallow transition bound: singly-exponential transition count for shallow AOTPSs.
  thm6_shallow_trans :
    forall {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
      (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
      (hordMatch : forall rl, Membership.mem sys.rules rl ->
        A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym),
      IsShallow sys ->
      let S := (FinAlpha.univ : List Q).length + (sys.orderBound + 1) + (lhsPatSubterms sys).length
      (satAutB sys A embed hordMatch).trans.length <=
        (satAut0 sys A).trans.length + S * (FinAlpha.univ : List Sigma).length * (2 ^ S) ^ maxSymbolRank sys
  -- Theorem 6 unary state bound: linear state universe for unary AOTPSs.
  thm6_unary_states :
    forall {Sigma P Q : Type} [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
      (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q),
      IsUnary sys ->
      (satStateAllList sys A).length <=
        (FinAlpha.univ : List Q).length + (sys.orderBound + 1) +
          (lhsPatSubterms sys).length + sys.rules.length
  -- Theorem 6 unary transition bound: singly-exponential transition count for unary AOTPSs.
  thm6_unary_trans :
    forall {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
      (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
      (hordMatch : forall rl, Membership.mem sys.rules rl ->
        A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym),
      IsUnary sys ->
      let S := (FinAlpha.univ : List Q).length + (sys.orderBound + 1) +
        (lhsPatSubterms sys).length + sys.rules.length
      (satAutB sys A embed hordMatch).trans.length <=
        (satAut0 sys A).trans.length + S * (FinAlpha.univ : List Sigma).length * 2 ^ S
  -- Theorem 7 unary case: unconditional PTIME saturation for unary non-deterministic systems.
  thm7_unary_poly :
    forall {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
      (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
      (hordMatch : forall rl, Membership.mem sys.rules rl ->
        A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym),
      IsUnary sys -> IsNonDet sys -> IsNonDetAut A ->
      let S := (FinAlpha.univ : List Q).length + (sys.orderBound + 1) +
        (lhsPatSubterms sys).length + sys.rules.length
      IsNonDetAut (satAutB sys A embed hordMatch) /\
      (satStateAllList sys A).length <= S /\
      (listDedup (satAutB sys A embed hordMatch).trans).length <=
        S * (FinAlpha.univ : List Sigma).length * (S + 1)
  -- Theorem 7 shallow case: fixed-rank PTIME saturation for shallow linear non-deterministic systems.
  thm7_shallow_linear_poly :
    forall {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
      (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
      (hordMatch : forall rl, Membership.mem sys.rules rl ->
        A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym),
      IsShallow sys -> IsLinearRhs sys -> IsNonDet sys -> IsNonDetAut A ->
      forall m : Nat, (forall a : Sigma, sys.sym.rank a <= m) ->
      let S := (FinAlpha.univ : List Q).length + (sys.orderBound + 1) + (lhsPatSubterms sys).length
      IsNonDetAut (satAutB sys A embed hordMatch) /\
      (satStateAllList sys A).length <= S /\
      (listDedup (satAutB sys A embed hordMatch).trans).length <=
        S * (FinAlpha.univ : List Sigma).length * (S + 1) ^ m

/-- Certification of `AOTPSLinearShallowSuite`. -/
theorem aotps_linear_shallow_suite : AOTPSLinearShallowSuite where
  thm5_states := thm5_linear_nondet_state_bound
  thm5_trans := thm5_linear_nondet_trans_bound
  thm6_shallow_states := thm6_shallow_state_bound
  thm6_shallow_trans := thm6_shallow_trans_bound
  thm6_unary_states := thm6_unary_state_bound
  thm6_unary_trans := thm6_unary_trans_bound
  thm7_unary_poly := thm7_unary_nondet_poly
  thm7_shallow_linear_poly := thm7_shallow_linear_nondet_poly

/-- Tightened non-`n`-alternating `(n - 2)`/`(n - 1)`-EXPTIME bounds (`Theorems 4 and 15`) and
    `NonNAltWithPN` universal-state semantics. -/
structure AOTPSNonNAltSuite : Prop where
  -- Theorem 4: `(n - 1)`-EXPTIME control-state reachability for flat non-deterministic AOTPS (`n >= 2`).
  thm4_control_reach :
    forall {Sigma P : Type} [FinAlpha Sigma] [FinAlpha P] [DecidableEq Sigma] [DecidableEq P]
      (sys : AOTPS Sigma P) (hpos : forall a : Sigma, 1 <= sys.sym.ord a)
      (hvarPos : forall rl, Membership.mem sys.rules rl ->
        forall x, rl.lhs.toTerm.hasVar x -> 1 <= x.order),
      2 <= sys.orderBound -> IsFlat sys -> IsNonDet sys ->
      forall T : List P,
        let sSys := splitPosSys sys hpos hvarPos
        let cAut := ctrlAut sys hpos T
        have hordM : forall rl, Membership.mem sSys.rules rl ->
            cAut.stateOrd rl.src = rl.lhs.rootOrder sSys.sym := by
          intro rl hrl; match List.mem_map.mp hrl with
          | Exists.intro pr (And.intro _ heq) =>
              subst heq; dsimp only [splitPosRule, ctrlAut]
              exact Nat.sub_add_cancel (hpos pr.1.lhs.rootSym)
        have activeTrans := listDedup (((satAutB sSys cAut (fun x => x) hordM).trans.filter
          (fun tr => isNonPatHead tr.state.1)).map (fun tr =>
            ({ state := tr.state.1
               sym := tr.sym
               children := tr.children.map (fun cs => (q2CanonUniv sSys cAut).filter
                 (fun r => (cs.map Subtype.val).contains r)) } :
              ATATrans Sigma (RawSatState Sigma (SplitPosP P sys.orderBound)
                (SplitPosP P sys.orderBound)))))
        (forall (p : P) (t : GTree sys.sym),
          have htPos : 1 <= t.order := by
            match GTree.cases_app t with
            | Exists.intro a (Exists.intro ts (Exists.intro hlen htEq)) =>
                rw [htEq, GTree.order_mkApp]; exact hpos a
          have htLe : t.order <= sys.orderBound := gtree_order_le sys t
          LangState (satAutB sSys cAut (fun x => x) hordM)
            [origSat sSys cAut (p, Fin.mk (t.order - 1) (sub_one_lt_of_pos_le htPos htLe))] t <->
          PreStar sys (fun c => Membership.mem T c.1) (p, t)) /\
        (q2CanonUniv sSys cAut).length <= nexp (sys.orderBound - 2) (thm15Seed sSys cAut) + 1 /\
        activeTrans.length <=
          nexp (sys.orderBound - 1)
            (thm15Seed sSys cAut + (FinAlpha.univ : List Sigma).length + maxSymbolRank sSys + 4)
  -- Theorem 15 confinement: non-pattern `satAutB` transitions remain inside `q2CanonUniv`.
  thm15_confinement :
    forall {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
      (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
      (hordMatch : forall rl, Membership.mem sys.rules rl ->
        A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym)
      (isPlus : Q -> Bool),
      IsFlat sys -> IsNonDet sys -> NonNAltBase A (satMaxOrd sys A) isPlus ->
      satMaxOrd sys A <= sys.orderBound -> (forall p : P, isPlus (embed p) = true) ->
      forall tr : ATATrans Sigma (SatState sys A),
        Membership.mem (satAutB sys A embed hordMatch).trans tr ->
        isNonPatHead tr.state.1 = true ->
        Membership.mem (q2CanonUniv sys A) tr.state.1 /\
        (forall cs : List (SatState sys A), Membership.mem tr.children cs ->
          forall s : SatState sys A, Membership.mem cs s ->
            Membership.mem (q2CanonUniv sys A) s.1)
  -- Theorem 15 state bound: `(n - 2)`-fold exponential canonical state bound (`n >= 2`).
  thm15_states :
    forall {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
      (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q),
      OrderPositive sys A -> 2 <= satMaxOrd sys A ->
      (q2CanonUniv sys A).length <= nexp (satMaxOrd sys A - 2) (thm15Seed sys A) + 1
  -- Theorem 15 transition bound: `(n - 1)`-fold exponential non-pattern transition bound (`n >= 2`).
  thm15_trans :
    forall {Sigma P Q : Type} [FinAlpha Sigma] [FinAlpha Q] [DecidableEq Sigma] [DecidableEq Q]
      (sys : AOTPS Sigma P) (A : AltTreeAutomaton sys.sym Q) (embed : P -> Q)
      (hordMatch : forall rl, Membership.mem sys.rules rl ->
        A.stateOrd (embed rl.src) = rl.lhs.rootOrder sys.sym)
      (isPlus : Q -> Bool),
      OrderPositive sys A -> 2 <= satMaxOrd sys A -> satMaxOrd sys A <= sys.orderBound ->
      IsFlat sys -> IsNonDet sys -> NonNAltBase A (satMaxOrd sys A) isPlus ->
      (forall p : P, isPlus (embed p) = true) ->
      have activeTrans := listDedup (((satAutB sys A embed hordMatch).trans.filter
        (fun tr => isNonPatHead tr.state.1)).map (fun tr =>
          ({ state := tr.state.1
             sym := tr.sym
             children := tr.children.map (fun cs => (q2CanonUniv sys A).filter
               (fun r => (cs.map Subtype.val).contains r)) } :
            ATATrans Sigma (RawSatState Sigma P Q))))
      activeTrans.length <=
        nexp (satMaxOrd sys A - 1)
          (thm15Seed sys A + (FinAlpha.univ : List Sigma).length + maxSymbolRank sys + 4)
  -- Explicit `p^n` universal state semantics in a `NonNAltWithPN` automaton.
  nonNAltWithPN_pN_iff :
    forall {Sigma Q : Type} [FinAlpha Q] [DecidableEq Q]
      {sym : OrdSym Sigma} {A : AltTreeAutomaton sym Q} {n : Nat} {isPlus : Q -> Bool} {pN : Q},
      NonNAltWithPN A n isPlus pN -> forall t : GTree sym, LangState A [pN] t <-> t.order = n

/-- Certification of `AOTPSNonNAltSuite`. -/
theorem aotps_non_n_alt_suite : AOTPSNonNAltSuite where
  thm4_control_reach := thm4_control_state_reachability_n_minus_1_exp
  thm15_confinement := thm15_q2_confinement
  thm15_states := thm15_q2_state_tower_bound
  thm15_trans := thm15_q2_trans_tower_bound
  nonNAltWithPN_pN_iff := nonNAltWithPN_pN_lang_iff

/-- Packaged Section 3 theorem suite unifying `AOTPSSaturationAndTowerSuite`,
    `AOTPSLinearShallowSuite`, and `AOTPSNonNAltSuite`. -/
structure AOTPSSaturationAndComplexitySuite : Prop where
  -- Lemma 2, Theorem 1, and Theorem 3 saturation and general tower bounds.
  satAndTower : AOTPSSaturationAndTowerSuite
  -- Theorems 5-7 linear, shallow, unary, and PTIME upper bounds.
  linearAndShallow : AOTPSLinearShallowSuite
  -- Theorems 4 and 15 non-`n`-alternating `(n - 2)`/`(n - 1)`-EXPTIME upper bounds.
  nonNAlt : AOTPSNonNAltSuite

/-- Certification of `AOTPSSaturationAndComplexitySuite`. -/
theorem aotps_saturation_and_complexity_suite : AOTPSSaturationAndComplexitySuite where
  satAndTower := aotps_saturation_and_tower_suite
  linearAndShallow := aotps_linear_shallow_suite
  nonNAlt := aotps_non_n_alt_suite

section Sec3Witnesses

/- Local instances matching the exact witness definitions from `PreservationTheorem` and
   `LinearShallowComplexity`. -/
local instance instFinAlphaUnitAtlas : FinAlpha Unit := instFinAlphaUnit
local instance instFinAlphaWitSymAtlas : FinAlpha WitSym := instFinAlphaWitSym
local instance instDecEqWitSatAtlas : DecidableEq (SatState witSys witAut) :=
  instDecidableEqWitSatState
local instance instFinAlphaNcSymAtlas : FinAlpha NcSym := instFinAlphaNcSym
local instance instFinAlphaNcStateAtlas : FinAlpha NcState := instFinAlphaNcState

/-- Statement bundling the Section 3 empty-variable repair witness (`wit_*`) and the shallow
    non-linear alternation negative control (`thm7_shallow_nonlinear_alternates_nc`). -/
def Sec3WitnessesProp : Prop :=
  (forall rl : AOTPSRule witOrdSym Unit,
    Membership.mem witSys.rules rl -> witAut.stateOrd rl.src = rl.lhs.rootOrder witOrdSym) /\
  SaturationReady witSys witAut (fun u => u) [()] /\
  PreStar witSys (LangConfig witAut (fun u => u) [()]) ((), witGoodTree) /\
  acceptsB witSatAut [origSat witSys witAut ()] witGoodTree = true /\
  Not (PreStar witSys (LangConfig witAut (fun u => u) [()]) ((), witBadTree)) /\
  acceptsB witSatAut [origSat witSys witAut ()] witBadTree = false /\
  (acceptsB witUnrepairedAut [origSat witSys witAut ()] witBadTree = true /\
    Not (PreStar witSys (LangConfig witAut (fun u => u) [()]) ((), witBadTree))) /\
  (IsShallow ncShallowNonLinSys /\ IsNonDet ncShallowNonLinSys /\ IsNonDetAut ncNonDetAut /\
    Not (IsNonDetAut (satAutB ncShallowNonLinSys ncNonDetAut (fun s => s) nc_ordMatch)))

/-- Consolidated Section 3 concrete saturation and complexity witnesses. -/
theorem aotps_preservation_and_complexity_witnesses : Sec3WitnessesProp :=
  And.intro wit_ordMatch (And.intro wit_ready (And.intro wit_good_preStar
    (And.intro wit_good_accepts (And.intro wit_bad_not_preStar
      (And.intro wit_bad_rejects (And.intro wit_unrepaired_unsound
        thm7_shallow_nonlinear_alternates_nc))))))

end Sec3Witnesses

/-! ## Section 2: Flattening, Location Elimination, and Alternating HORS (App. E Steps 1-3) -/

/-- Packaged Appendix E Steps 1-3 compilation suite (`Theorem 16`): flattening (`flatSys`),
    deep-variable elimination (`elimDeepVarSys`), control-location elimination (`locFreeSys`),
    and compilation into order-`n` alternating HORS (`aotpsToAHORS`). -/
structure AOTPSFlatteningAndHORSSuite : Prop where
  -- Theorem 16 (Appendix E Step 1): flattening to `IsFlat (flatSys sys)` with explicit bounds.
  thm16_step1_flattening :
    forall {Sigma P : Type} [FinAlpha Sigma] [DecidableEq Sigma] (sys : AOTPS Sigma P),
      let _ := instFinAlphaFlatSym sys
      (flatSys sys).orderBound = sys.orderBound /\
      IsFlat (flatSys sys) /\
      (IsNonDet sys -> IsNonDet (flatSys sys)) /\
      (FinAlpha.univ : List (FlatSym Sigma P sys)).length <=
        (FinAlpha.univ : List Sigma).length *
          (2 ^ (properLhsSubterms sys).length) ^ maxSymbolRank sys /\
      (flatSys sys).rules.length <=
        sys.rules.length * (2 ^ (properLhsSubterms sys).length) ^ (2 * maxSymbolRank sys + 1) /\
      (forall t : GTree sys.sym, (encFlatTree sys t).order = t.order) /\
      (forall (target : AOTPSConfig sys.sym P -> Prop) (p : P) (t : GTree sys.sym),
        PreStar (flatSys sys)
          (fun c' => Exists (fun c => c' = encFlatCfg sys c /\ target c))
          (encFlatCfg sys (p, t)) <->
        PreStar sys target (p, t))
  -- Standalone Step 1 `PreStar` equivalence without `FinAlpha` on `Sigma`.
  thm16_step1_preStar :
    forall {Sigma P : Type} [DecidableEq Sigma] (sys : AOTPS Sigma P)
      (target : AOTPSConfig sys.sym P -> Prop) (p : P) (t : GTree sys.sym),
      PreStar (flatSys sys)
        (fun c' => Exists (fun c => c' = encFlatCfg sys c /\ target c))
        (encFlatCfg sys (p, t)) <->
      PreStar sys target (p, t)
  -- Step 2a: deep-variable RHS elimination preserving `PreStar`.
  step2_deep_var_elim :
    forall {Sigma P : Type} (sys : AOTPS Sigma P) (minOrd : Nat)
      (hminVar : forall rl, Membership.mem sys.rules rl ->
        forall x, rl.lhs.toTerm.hasVar x -> minOrd <= x.order)
      (target : AOTPSConfig sys.sym P -> Prop) (p : P) (t : GTree sys.sym),
      PreStar (elimDeepVarSys sys minOrd hminVar)
        (fun c' => Exists (fun d => c' = encElimDeepVarCfg sys minOrd hminVar d /\ target d))
        (encElimDeepVarCfg sys minOrd hminVar (p, t)) <->
      PreStar sys target (p, t)
  -- Step 2b: control-location elimination into `LocFreeAOTPS`.
  step2_loc_free :
    forall {Sigma P : Type} [FinAlpha Sigma] (sys : AOTPS Sigma P)
      (minOrd : Nat) (hflat : IsFlat sys) (_hndv : NoDeepVarRhs sys)
      (_hminSym : forall a : Sigma, minOrd <= sys.sym.ord a)
      (target : AOTPSConfig sys.sym P -> Prop) (p : P) (t : GTree sys.sym),
      LocFreePreStar (locFreeSys sys minOrd hflat)
        (fun g => Exists (fun d => g = encLocFreeTree sys.sym d /\ target d))
        (encLocFreeTree sys.sym (p, t)) <->
      PreStar sys target (p, t)
  -- Combined Appendix E Step 2 equivalence for flat positive-order AOTPSs.
  step2_combined :
    forall {Sigma P : Type} [FinAlpha Sigma] (sys : AOTPS Sigma P)
      (hflat : IsFlat sys) (_hn : 1 <= sys.orderBound)
      (_hpos : forall a : Sigma, 1 <= sys.sym.ord a)
      (hvarPos : forall rl, Membership.mem sys.rules rl ->
        forall x, rl.lhs.toTerm.hasVar x -> 1 <= x.order),
      let eSys := elimDeepVarSys sys 1 hvarPos
      let lf := locFreeSys eSys 1 (elimDeepVarSys_isFlat sys 1 hvarPos hflat)
      lf.orderBound = sys.orderBound /\
      LocFreeIsFlat lf /\
      (IsNonDet sys -> LocFreeIsNonDet lf) /\
      LocFreeOrderPositive lf /\
      (forall (target : AOTPSConfig sys.sym P -> Prop) (p : P) (t : GTree sys.sym),
        LocFreePreStar lf
          (fun g => Exists (fun d =>
            g = encLocFreeTree eSys.sym (encElimDeepVarCfg sys 1 hvarPos d) /\ target d))
          (encLocFreeTree eSys.sym (encElimDeepVarCfg sys 1 hvarPos (p, t))) <->
        PreStar sys target (p, t))
  -- Appendix E Step 3: flat positive-order `LocFreeAOTPS` bisimulation with `aotpsToAHORS`.
  step3_ahors :
    forall {Sigma : Type} [FinAlpha Sigma] [DecidableEq Sigma]
      (lf : LocFreeAOTPS Sigma) (hflat : LocFreeIsFlat lf) (hpos : LocFreeOrderPositive lf)
      (target : GTree lf.sym -> Prop) (t : GTree lf.sym),
      HORSPreStar (aotpsToAHORS lf hflat hpos)
        (fun c => Exists (fun g : GTree lf.sym => c = ((), encHORS lf g) /\ target g))
        ((), encHORS lf t) <->
      LocFreePreStar lf target t
  -- End-to-end Appendix E Steps 1-3 equivalence (`Theorem 16`): AOTPS to order-`n` alternating HORS.
  thm16_steps1_to_3_ahors :
    forall {Sigma P : Type} [FinAlpha Sigma] [DecidableEq Sigma] [FinAlpha P] [DecidableEq P]
      (sys : AOTPS Sigma P) (hn : 1 <= sys.orderBound)
      (hpos : forall a : Sigma, 1 <= sys.sym.ord a)
      (hvarPos : forall rl, Membership.mem sys.rules rl ->
        forall x, rl.lhs.toTerm.hasVar x -> 1 <= x.order),
      let _ := instFinAlphaFlatSym sys
      let fSys := flatSys sys
      let hvarPosF := flatSys_var_minOrd sys 1 hpos hvarPos
      let eSys := elimDeepVarSys fSys 1 hvarPosF
      let hflatE := elimDeepVarSys_isFlat fSys 1 hvarPosF (flatSys_isFlat sys)
      let lf := locFreeSys eSys 1 hflatE
      let G := aotpsToAHORS lf (locFreeSys_isFlat eSys 1 hflatE)
        (locFreeSys_orderPositive eSys hflatE hn
          (elimDeepVarSys_ord_min fSys 1 hvarPosF (fun s => hpos s.root))
          (elimDeepVarSys_var_min fSys 1 hvarPosF))
      G.orderBound = sys.orderBound /\
      1 <= G.orderBound /\
      (forall nt, (G.ntTy nt).level <= sys.orderBound) /\
      (forall (target : AOTPSConfig sys.sym P -> Prop) (p : P) (t : GTree sys.sym),
        HORSPreStar G
          (fun c => Exists (fun d =>
            c = ((), encHORS lf (encLocFreeTree eSys.sym
              (encElimDeepVarCfg fSys 1 hvarPosF (encFlatCfg sys d)))) /\
            target d))
          ((), encHORS lf (encLocFreeTree eSys.sym
            (encElimDeepVarCfg fSys 1 hvarPosF (encFlatCfg sys (p, t))))) <->
        PreStar sys target (p, t))

/-- Certification of `AOTPSFlatteningAndHORSSuite`. -/
theorem aotps_flattening_and_hors_suite : AOTPSFlatteningAndHORSSuite where
  thm16_step1_flattening := thm16_flattening
  thm16_step1_preStar := thm16_flat_preStar_iff
  step2_deep_var_elim := elimDeepVarSys_preStar_iff
  step2_loc_free := locFreeSys_preStar_iff
  step2_combined := step2_elimDeepVar_and_locFree
  step3_ahors := step3_locFree_to_ahors
  thm16_steps1_to_3_ahors := thm16_aotps_to_ahors_equiv

/-! ## Section 3: Section 4.1 Ordered Multi-Pushdown Systems (`OMPDS`) -/

/-- Packaged Section 4.1 theorem suite for alternating and non-deterministic ordered
    multi-pushdown systems (`OMPDS`): exact `PreStar` preservation, alternating `n`-EXPTIME
    (`Theorem 3` / `Theorem 9`), and non-deterministic `2`-EXPTIME (`Theorem 5` / `Theorem 9`). -/
structure OMPDSEncodingSuite : Prop where
  -- Exact backward-reachability equivalence between `ompToAOTPS O` and `OMPPreStar O`.
  omp_preStar :
    forall {Gamma P : Type} [DecidableEq Gamma] (O : OMPDS Gamma P)
      (target : OMPConfig Gamma P O.order -> Prop) (c : OMPConfig Gamma P O.order),
      PreStar (ompToAOTPS O) (fun c' => Exists (fun d => c' = encOMPCfg O d /\ target d))
        (encOMPCfg O c) <->
      OMPPreStar O target c
  -- Alternating `n`-EXPTIME saturation upper bound for order-`n` `OMPDS`.
  omp_thm3_n_exptime :
    forall {Gamma P : Type} [FinAlpha Gamma] [FinAlpha P] [DecidableEq Gamma] [DecidableEq P]
      (O : OMPDS Gamma P) (T : List P),
      let sys := ompToAOTPS O
      let A := ompCtrlAut O T
      let B := satAutB sys A Sum.inl (ompCtrlAut_ready O T).rule_ord_match
      (forall (p : P) (w : Fin O.order -> List Gamma),
        LangState B [origSat sys A (.inl p)] (encOMPTree w) <->
        OMPPreStar O (fun c => Membership.mem T c.1) (p, w)) /\
      (satStateAllList sys A).length <= nexp (O.order - 1) (thm3Seed sys A) + 1 /\
      B.trans.length <=
        (satAut0 sys A).trans.length +
          nexp O.order (thm3Seed sys A + (FinAlpha.univ : List (OMPSym Gamma O.order)).length +
            maxSymbolRank sys + 4)
  -- Non-deterministic `2`-EXPTIME saturation upper bound via linear AOTPS encoding.
  omp_thm5_nondet_2exptime :
    forall {Gamma P : Type} [FinAlpha Gamma] [FinAlpha P] [DecidableEq Gamma] [DecidableEq P]
      (O : OMPDS Gamma P), O.IsNonDet ->
      forall T : List P,
        let sys := ompToAOTPS O
        let A := ompCtrlAut O T
        let B := satAutB sys A Sum.inl (ompCtrlAut_ready O T).rule_ord_match
        (forall (p : P) (w : Fin O.order -> List Gamma),
          LangState B [origSat sys A (.inl p)] (encOMPTree w) <->
          OMPPreStar O (fun c => Membership.mem T c.1) (p, w)) /\
        IsNonDetAut B /\
        (linRawUniv sys A).length <=
          (layerBaseCount sys A + sys.rules.length + 1 + sys.rules.length + 2) ^
            ((maxSymbolRank sys - 1 + 2) ^ O.order) /\
        (listDedup B.trans).length <=
          (linRawUniv sys A).length * (FinAlpha.univ : List (OMPSym Gamma O.order)).length *
            ((linRawUniv sys A).length + 1) ^ maxSymbolRank sys

/-- Certification of `OMPDSEncodingSuite`. -/
theorem ompds_encoding_suite : OMPDSEncodingSuite where
  omp_preStar := omp_preStar_iff
  omp_thm3_n_exptime := omp_n_exptime_thm3
  omp_thm5_nondet_2exptime := omp_nondet_2exptime_thm5

section Sec41Witness

/- Local `Bool` `FinAlpha` instance matching `KrivineReachabilityTheorem`. -/
local instance instFinAlphaBoolOmpAtlas : FinAlpha Bool := instFinAlphaBoolKriv

/-- Concrete non-deterministic 2-pushdown `OMPDS` (`Fin 3` states, `Bool` symbols) pushing
    onto stack `1`, pushing onto stack `2`, and popping stack `2` while discarding stack `1`. -/
def witOMP : OMPDS Bool (Fin 3) where
  order := 2
  order_pos := by decide
  rules :=
    [ { src := Fin.mk 0 (by decide), op := .push 1 true, dst := [Fin.mk 1 (by decide)] },
      { src := Fin.mk 1 (by decide), op := .push 2 false, dst := [Fin.mk 2 (by decide)] },
      { src := Fin.mk 2 (by decide), op := .pop 2 false, dst := [Fin.mk 2 (by decide)] } ]
  rules_wf rl hrl := by
    cases hrl with
    | head => exact And.intro (by decide) (by decide)
    | tail _ h1 =>
        cases h1 with
        | head => exact And.intro (by decide) (by decide)
        | tail _ h2 =>
            rw [List.mem_singleton.mp h2]; exact And.intro (by decide) (by decide)

/-- Statement of the verified 2-pushdown `OMPDS` prefix-discard witness. -/
def WitOMPProp : Prop :=
  witOMP.IsNonDet /\
  let w0 : Fin 2 -> List Bool := fun _ => []
  OMPPreStar witOMP (fun c => c.1 = Fin.mk 2 (by decide) /\ c.2 = w0)
    (Fin.mk 0 (by decide), w0) /\
  PreStar (ompToAOTPS witOMP)
    (fun c' => Exists (fun d => c' = encOMPCfg witOMP d /\
      d.1 = Fin.mk 2 (by decide) /\ d.2 = w0))
    (encOMPCfg witOMP (Fin.mk 0 (by decide), w0)) /\
  IsNonDetAut (satAutB (ompToAOTPS witOMP) (ompCtrlAut witOMP [Fin.mk 2 (by decide)]) Sum.inl
    (ompCtrlAut_ready witOMP [Fin.mk 2 (by decide)]).rule_ord_match)

/-- Verified 2-pushdown `OMPDS` witness exercising `push 1`, `push 2`, prefix-discarding
    `pop 2`, `omp_preStar_iff`, and `omp_nondet_2exptime_thm5`. -/
theorem witOMP_reachability_verified : WitOMPProp := by
  have hnd : witOMP.IsNonDet := fun rl hrl => by
    cases hrl with
    | head => rfl
    | tail _ h1 =>
        cases h1 with
        | head => rfl
        | tail _ h2 => rw [List.mem_singleton.mp h2]; rfl
  let w0 : Fin 2 -> List Bool := fun _ => []
  let w1 : Fin 2 -> List Bool := fun j => if j = Fin.mk 0 (by decide) then [true] else []
  let w2 : Fin 2 -> List Bool := fun j => if j = Fin.mk 1 (by decide) then [false] else w1 j
  let c0 : OMPConfig Bool (Fin 3) 2 := (Fin.mk 0 (by decide), w0)
  let c1 : OMPConfig Bool (Fin 3) 2 := (Fin.mk 1 (by decide), w1)
  let c2 : OMPConfig Bool (Fin 3) 2 := (Fin.mk 2 (by decide), w2)
  let c3 : OMPConfig Bool (Fin 3) 2 := (Fin.mk 2 (by decide), w0)
  have hap1 : applyOMPOp (.push 1 true) w0 = some w1 := by
    dsimp only [applyOMPOp]; rw [dite_eq_left_of_eq_true (eq_true (And.intro (by decide) (by decide)))]
  have hap2 : applyOMPOp (.push 2 false) w1 = some w2 := by
    dsimp only [applyOMPOp]; rw [dite_eq_left_of_eq_true (eq_true (And.intro (by decide) (by decide)))]
    exact congrArg some (funext fun j => match j with | Fin.mk 0 _ | Fin.mk 1 _ => rfl)
  have hap3 : applyOMPOp (.pop 2 false) w2 = some w0 := by
    dsimp only [applyOMPOp]; rw [dite_eq_left_of_eq_true (eq_true (And.intro (by decide) (by decide)))]
    have hw2 : w2 (Fin.mk 1 (by decide)) = [false] := rfl
    rw [hw2]; dsimp only
    exact congrArg some (funext fun j => match j with | Fin.mk 0 _ | Fin.mk 1 _ => rfl)
  have hs1 : OMPStep witOMP c0 [c1] :=
    Exists.intro { src := Fin.mk 0 (by decide), op := .push 1 true, dst := [Fin.mk 1 (by decide)] }
      (And.intro (List.mem_cons_self ..) (And.intro rfl (Exists.intro w1 (And.intro hap1 rfl))))
  have hs2 : OMPStep witOMP c1 [c2] :=
    Exists.intro { src := Fin.mk 1 (by decide), op := .push 2 false, dst := [Fin.mk 2 (by decide)] }
      (And.intro (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        (And.intro rfl (Exists.intro w2 (And.intro hap2 rfl))))
  have hs3 : OMPStep witOMP c2 [c3] :=
    Exists.intro { src := Fin.mk 2 (by decide), op := .pop 2 false, dst := [Fin.mk 2 (by decide)] }
      (And.intro (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        (And.intro rfl (Exists.intro w0 (And.intro hap3 rfl))))
  have hpre : OMPPreStar witOMP (fun c => c.1 = Fin.mk 2 (by decide) /\ c.2 = w0) c0 := by
    refine (genPreStar_iff_ind (step := OMPStep witOMP)
      (target := fun c : OMPConfig Bool (Fin 3) 2 => c.1 = Fin.mk 2 (by decide) /\ c.2 = w0)
      (c := c0)).mpr ?_
    refine GenIndPreStar.step hs1 (fun u1 hu1 => ?_); rw [List.mem_singleton.mp hu1]
    refine GenIndPreStar.step hs2 (fun u2 hu2 => ?_); rw [List.mem_singleton.mp hu2]
    refine GenIndPreStar.step hs3 (fun u3 hu3 => ?_); rw [List.mem_singleton.mp hu3]
    exact GenIndPreStar.base (And.intro rfl rfl)
  have hthm5 := omp_nondet_2exptime_thm5 witOMP hnd [Fin.mk 2 (by decide)]
  exact And.intro hnd (And.intro hpre (And.intro ((omp_preStar_iff witOMP _ c0).mpr hpre) hthm5.2.1))

end Sec41Witness

/-! ## Section 4: Section 4.2 Annotated Higher-Order Pushdown Systems (`Ann-HOPDS`) -/

/-- Packaged Section 4.2 theorem suite for alternating and non-deterministic annotated
    higher-order pushdown systems (`Ann-HOPDS`), including the `2 <= k <= n` guard
    (`ValidHigherOrd`), validity preservation, exact `PreStar` equivalence, and
    `n`-EXPTIME / `(n - 1)`-EXPTIME upper bounds. -/
structure AnnHOPDSEncodingSuite : Prop where
  -- Exact `2 <= k <= n` guard characterizing higher-order `pushCopy` / `popHigher`.
  ann_higher_ord_guard : forall n k : Nat, ValidHigherOrd n k <-> (2 <= k /\ k <= n)
  -- Every successful `applyAnnOp` step preserves order-`n` annotated stack validity.
  ann_op_valid_preserved :
    forall {Gamma : Type} {n : Nat} {op : AnnOp Gamma} {s s' : AnnStack Gamma},
      IsValidAnnStack n n s -> applyAnnOp n op s = some s' -> IsValidAnnStack n n s'
  -- Exact `PreStar` equivalence between `annToAOTPS H` and `AnnPreStar H`.
  ann_preStar :
    forall {Gamma P : Type} [FinAlpha Gamma] (H : AnnHOPDS Gamma P)
      (target : AnnConfig Gamma P -> Prop) (c : AnnConfig Gamma P),
      IsValidAnnStack H.order H.order c.2 ->
      (PreStar (annToAOTPS H) (fun c' => Exists (fun d : AnnConfig Gamma P =>
        IsValidAnnStack H.order H.order d.2 /\ c' = encAnnCfg H d /\ target d)) (encAnnCfg H c) <->
        AnnPreStar H target c)
  -- Control-state `PreStar` equivalence between `annToAOTPS H` and `AnnPreStar H`.
  ann_preStar_ctrl :
    forall {Gamma P : Type} [FinAlpha Gamma] (H : AnnHOPDS Gamma P) (T : List P)
      (c : AnnConfig Gamma P), IsValidAnnStack H.order H.order c.2 ->
      (PreStar (annToAOTPS H) (fun c' => Membership.mem T c'.1) (encAnnCfg H c) <->
        AnnPreStar H (fun d => Membership.mem T d.1) c)
  -- `SaturationReady` witness for `annCtrlAut H T`.
  ann_ctrl_ready :
    forall {Gamma P : Type} [FinAlpha Gamma] [DecidableEq P] (H : AnnHOPDS Gamma P) (T : List P),
      SaturationReady (annToAOTPS H) (annCtrlAut H T) Sum.inl T
  -- Exact language characterization of `annCtrlAut H T` on valid encoded annotated stacks.
  ann_ctrl_lang :
    forall {Gamma P : Type} [FinAlpha Gamma] [DecidableEq P] (H : AnnHOPDS Gamma P) (T : List P)
      (p : P) (s : AnnStack Gamma), IsValidAnnStack H.order H.order s ->
      (LangState (annCtrlAut H T) [Sum.inl p] (encAnnGTree H.order H.order_pos s) <->
        Membership.mem T p)
  -- Theorem 3 (`n`-EXPTIME) saturation bound for alternating order-`n` `AnnHOPDS`.
  ann_thm3_n_exptime :
    forall {Gamma P : Type} [FinAlpha Gamma] [FinAlpha P] [DecidableEq Gamma] [DecidableEq P]
      (H : AnnHOPDS Gamma P) (T : List P),
      let sys := annToAOTPS H
      let A := annCtrlAut H T
      let B := satAutB sys A Sum.inl (annCtrlAut_ready H T).rule_ord_match
      (forall (p : P) (s : AnnStack Gamma), IsValidAnnStack H.order H.order s ->
        (LangState B [origSat sys A (Sum.inl p)] (encAnnGTree H.order H.order_pos s) <->
          AnnPreStar H (fun c => Membership.mem T c.1) (p, s))) /\
      (satStateAllList sys A).length <= nexp (H.order - 1) (thm3Seed sys A) + 1 /\
      B.trans.length <= (satAut0 sys A).trans.length +
        nexp H.order (thm3Seed sys A + (FinAlpha.univ : List (AnnSym Gamma H.order)).length +
          maxSymbolRank sys + 4)
  -- Theorem 4 (`(n - 1)`-EXPTIME) saturation bound for non-deterministic order-`n` `AnnHOPDS` (`n >= 2`).
  ann_thm4_nondet_n_minus_1_exptime :
    forall {Gamma P : Type} [FinAlpha Gamma] [FinAlpha P] [DecidableEq Gamma] [DecidableEq P]
      (H : AnnHOPDS Gamma P), 2 <= H.order -> H.IsNonDet ->
      forall T : List P,
        let sys := annToAOTPS H
        let sSys := splitPosSys sys (annToAOTPS_sym_pos H) (annToAOTPS_var_pos H)
        let cAut := ctrlAut sys (annToAOTPS_sym_pos H) T
        have hordM : forall rl, Membership.mem sSys.rules rl ->
            cAut.stateOrd rl.src = rl.lhs.rootOrder sSys.sym := by
          intro rl hrl; match List.mem_map.mp hrl with
          | Exists.intro pr (And.intro _ heq) =>
              subst heq; dsimp only [splitPosRule, ctrlAut]
              exact Nat.sub_add_cancel (annToAOTPS_sym_pos H pr.1.lhs.rootSym)
        have activeTrans := listDedup (((satAutB sSys cAut (fun x => x) hordM).trans.filter
          (fun tr => isNonPatHead tr.state.1)).map (fun tr =>
            ({ state := tr.state.1
               sym := tr.sym
               children := tr.children.map (fun cs => (q2CanonUniv sSys cAut).filter
                 (fun r => (cs.map Subtype.val).contains r)) } :
              ATATrans (AnnSym Gamma H.order) (RawSatState (AnnSym Gamma H.order)
                (SplitPosP P H.order) (SplitPosP P H.order)))))
        (forall (p : P) (s : AnnStack Gamma), IsValidAnnStack H.order H.order s ->
          (LangState (satAutB sSys cAut (fun x => x) hordM)
            [origSat sSys cAut (p, Fin.mk (H.order - 1)
              (sub_one_lt_of_pos_le H.order_pos (Nat.le_refl H.order)))]
            (encAnnGTree H.order H.order_pos s) <->
          AnnPreStar H (fun c => Membership.mem T c.1) (p, s))) /\
        (q2CanonUniv sSys cAut).length <= nexp (H.order - 2) (thm15Seed sSys cAut) + 1 /\
        activeTrans.length <=
          nexp (H.order - 1)
            (thm15Seed sSys cAut + (FinAlpha.univ : List (AnnSym Gamma H.order)).length +
              maxSymbolRank sSys + 4)

/-- Certification of `AnnHOPDSEncodingSuite`. -/
theorem ann_hopds_encoding_suite : AnnHOPDSEncodingSuite where
  ann_higher_ord_guard := fun _ _ => Iff.rfl
  ann_op_valid_preserved := applyAnnOp_valid
  ann_preStar := ann_preStar_iff
  ann_preStar_ctrl := ann_preStar_ctrl_iff
  ann_ctrl_ready := annCtrlAut_ready
  ann_ctrl_lang := annCtrlAut_lang_enc_iff
  ann_thm3_n_exptime := ann_n_exptime_thm3
  ann_thm4_nondet_n_minus_1_exptime := ann_nondet_n_minus_1_exptime_thm4

/-- Statement bundling the `2 <= k <= n` higher-order guard negative controls (`k = 1`, `k > n`,
    `n = 2, k = 3`) and the `n = 2` positive contrast witness. -/
def AnnGuardControlsProp : Prop :=
  (forall n : Nat, Not (ValidHigherOrd n 1)) /\
  (forall {Gamma : Type} (n : Nat) (s : AnnStack Gamma),
    Not (AnnOp.WellFormed (Gamma := Gamma) n (.pushCopy 1)) /\
    Not (AnnOp.WellFormed (Gamma := Gamma) n (.popHigher 1)) /\
    applyAnnOp n (.pushCopy 1) s = none /\
    applyAnnOp n (.popHigher 1) s = none) /\
  (forall {Gamma : Type} {n k : Nat}, n < k -> forall (a : Gamma) (s : AnnStack Gamma),
    Not (ValidStackOrd n k) /\
    Not (ValidHigherOrd n k) /\
    Not (IsValidAnnStack (Gamma := Gamma) n k (.empty k)) /\
    applyAnnOp n (.pushLink k a) s = none /\
    applyAnnOp n (.pushCopy k) s = none /\
    applyAnnOp n (.popHigher k) s = none /\
    applyAnnOp n (.collapse k) s = none) /\
  (forall s : AnnStack Bool,
    Not (ValidHigherOrd 2 3) /\
    Not (ValidStackOrd 2 3) /\
    Not (IsValidAnnStack (Gamma := Bool) 2 3 (.empty 3)) /\
    Not (AnnOp.WellFormed (Gamma := Bool) 2 (.pushLink 3 true)) /\
    Not (AnnOp.WellFormed (Gamma := Bool) 2 (.pushCopy 3)) /\
    Not (AnnOp.WellFormed (Gamma := Bool) 2 (.popHigher 3)) /\
    Not (AnnOp.WellFormed (Gamma := Bool) 2 (.collapse 3)) /\
    applyAnnOp 2 (.pushLink 3 true) s = none /\
    applyAnnOp 2 (.pushCopy 3) s = none /\
    applyAnnOp 2 (.popHigher 3) s = none /\
    applyAnnOp 2 (.collapse 3) s = none) /\
  (let base1 : AnnStack Bool := .node true (.empty 1) [.empty 1]
   let s0 : AnnStack Bool := .node false base1 [.empty 1, .node true (.empty 1) [.empty 1, .empty 2]]
   ValidHigherOrd 2 2 /\
   AnnOp.WellFormed (Gamma := Bool) 2 (.push1 true) /\
   AnnOp.WellFormed (Gamma := Bool) 2 .pop1 /\
   AnnOp.WellFormed (Gamma := Bool) 2 (.pushCopy 2) /\
   AnnOp.WellFormed (Gamma := Bool) 2 (.popHigher 2) /\
   AnnOp.WellFormed (Gamma := Bool) 2 (.collapse 1) /\
   IsValidAnnStack 2 2 s0 /\
   Exists (fun s1 => applyAnnOp 2 (.push1 true) s0 = some s1 /\
     applyAnnOp 2 .pop1 s1 = some s0 /\ IsValidAnnStack 2 2 s1) /\
   Exists (fun s2 => applyAnnOp 2 (.pushCopy 2) s0 = some s2 /\
     applyAnnOp 2 (.popHigher 2) s2 = some s0 /\ IsValidAnnStack 2 2 s2) /\
   Exists (fun s3 => applyAnnOp 2 (.collapse 1) s0 = some s3 /\ IsValidAnnStack 2 2 s3))

/-- Consolidated `Ann-HOPDS` guard controls (`2 <= k <= n`). -/
theorem ann_hopds_guard_controls : AnnGuardControlsProp :=
  And.intro ann_k1_not_validHigherOrd
    (And.intro (fun n s => ann_k1_pushCopy_popHigher_rejected n s)
      (And.intro (fun hgt a s => ann_gt_order_rejected hgt a s)
        (And.intro ann_n2_k3_concrete_nc ann_positive_contrast_n2)))

/-! ## Section 5: Section 4.3 Simply-Typed Krivine Machines and `Krivine07` Bridge -/

section Sec43Krivine

/- Local instances matching `KrivineReachabilityTheorem`. -/
local instance instFinAlphaFinKrivAtlas (n : Nat) : FinAlpha (Fin n) := instFinAlphaFinKriv n
local instance instFinAlphaSumKrivAtlas {alpha beta : Type} [FinAlpha alpha] [FinAlpha beta] :
    FinAlpha (Sum alpha beta) := @instFinAlphaSumKriv alpha beta _ _
local instance instFinAlphaBoolKrivAtlas : FinAlpha Bool := instFinAlphaBoolKriv

/-- Packaged Section 4.3 theorem suite for simply-typed `lambda Y` alternating Krivine
    machines (`KM`) compiled to flat order-`l` AOTPSs (`krivToAOTPS`), including exact
    `PreStar` simulation, alternating `l`-EXPTIME and non-deterministic `(l - 1)`-EXPTIME
    upper bounds, and the pure-lambda bridge to `PNP.Krivine07MachineStateCore`. -/
structure KrivineEncodingSuite : Prop where
  -- Pure-lambda one-step bridge to `KAMStep` up to `KAMStateBisim`.
  kriv_pure_step :
    forall {Gamma Q : Type} (M : KM Gamma Q), M.prog.IsPureLam ->
      forall {c c' : AnnotatedKAMState M.prog Q}, c.WellFormed -> KMStep M c [c'] ->
      Exists (fun kam' : KAMState =>
        KAMStep c.toKAMState kam' /\ KAMStateBisim c'.toKAMState kam')
  -- Pure-lambda multi-step bridge from `GenIndPreStar (KMStep M)` to `KAMStepStar`.
  kriv_pure_preStar :
    forall {Gamma Q : Type} (M : KM Gamma Q), M.prog.IsPureLam ->
      forall (target : AnnotatedKAMState M.prog Q -> Prop) (c : AnnotatedKAMState M.prog Q),
      c.WellFormed -> GenIndPreStar (KMStep M) target c ->
      Exists (fun d : AnnotatedKAMState M.prog Q =>
        target d /\ d.WellFormed /\
        Exists (fun kam' : KAMState =>
          KAMStepStar c.toKAMState kam' /\ KAMStateBisim d.toKAMState kam' /\
          readbackState d.toKAMState = readbackState kam'))
  -- Exact `PreStar` equivalence between `krivToAOTPS M` and `KMPreStar M`.
  kriv_preStar :
    forall {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma]
      (M : KM Gamma Q) (target : AnnotatedKAMState M.prog Q -> Prop)
      {c : AnnotatedKAMState M.prog Q}, c.WellFormed ->
      (PreStar (krivToAOTPS M) (target' M target) (encKCfg M c) <-> KMPreStar M target c)
  -- Control-state `PreStar` equivalence between `krivToAOTPS M` and `KMPreStar M`.
  kriv_preStar_ctrl :
    forall {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma]
      (M : KM Gamma Q) (T : List Q) {c : AnnotatedKAMState M.prog Q}, c.WellFormed ->
      (PreStar (krivToAOTPS M) (fun c' => Membership.mem (krivTargetCtrls M T) c'.1)
        (encKCfg M c) <->
        KMPreStar M (fun d => Membership.mem T d.ctrl) c)
  -- Readiness, order positivity, and `satMaxOrd = l` witness for `krivCtrlAut M T`.
  kriv_ctrl_ready :
    forall {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma] [DecidableEq Q]
      (M : KM Gamma Q) (T : List Q),
      SaturationReady (krivToAOTPS M) (krivCtrlAut M T) Sum.inl (krivTargetCtrls M T) /\
      OrderPositive (krivToAOTPS M) (krivCtrlAut M T) /\
      satMaxOrd (krivToAOTPS M) (krivCtrlAut M T) = M.prog.levelBound
  -- Exact language characterization of `krivCtrlAut M T` on well-formed encoded Krivine trees.
  kriv_ctrl_lang :
    forall {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma] [DecidableEq Q]
      (M : KM Gamma Q) (T : List Q) (q : KCtrl Q M.ata.trans.length (kmMaxRank M))
      {c : AnnotatedKAMState M.prog Q}, c.WellFormed ->
      (LangState (krivCtrlAut M T) [Sum.inl q] (encKTree M c) <->
        Membership.mem (krivTargetCtrls M T) q)
  -- Theorem 3 (`l`-EXPTIME) control-state reachability for alternating Krivine machines.
  kriv_thm3_l_exptime :
    forall {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma] [DecidableEq Q]
      (M : KM Gamma Q) (T : List Q),
      let sys := krivToAOTPS M
      let A := krivCtrlAut M T
      have ready := krivCtrlAut_ready M T
      have B := satAutB sys A Sum.inl ready.1.rule_ord_match
      (forall (c : AnnotatedKAMState M.prog Q), c.WellFormed ->
        (LangState B [origSat sys A (Sum.inl (.ctrl c.ctrl))] (encKTree M c) <->
          KMPreStar M (fun d => Membership.mem T d.ctrl) c)) /\
      (satStateAllList sys A).length <= nexp (M.prog.levelBound - 1) (thm3Seed sys A) + 1 /\
      B.trans.length <= (satAut0 sys A).trans.length +
        nexp M.prog.levelBound
          (thm3Seed sys A + (FinAlpha.univ : List (KSym M.prog)).length + maxSymbolRank sys + 4)
  -- Theorem 4 (`(l - 1)`-EXPTIME) reachability for non-deterministic order-`l` Krivine machines (`l >= 2`).
  kriv_thm4_nondet_l_minus_1_exptime :
    forall {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma] [DecidableEq Q]
      (M : KM Gamma Q), 2 <= M.prog.levelBound -> M.IsNonDet ->
      forall T : List Q,
        let sys := krivToAOTPS M
        let sSys := splitPosSys sys (krivToAOTPS_sym_pos M) (krivToAOTPS_var_pos M)
        let cAut := ctrlAut sys (krivToAOTPS_sym_pos M) (krivTargetCtrls M T)
        have hordM : forall rl, Membership.mem sSys.rules rl ->
            cAut.stateOrd rl.src = RuleLHS.rootOrder sSys.sym rl.lhs := fun rl hrl =>
          match List.mem_map.mp hrl with
          | Exists.intro pr (And.intro _ heq) =>
              Eq.ndrec (motive := fun r => Membership.mem sSys.rules r ->
                  cAut.stateOrd r.src = RuleLHS.rootOrder sSys.sym r.lhs)
                (fun _ => by
                  dsimp only [cAut, ctrlAut, RuleLHS.rootOrder, sSys, splitPosSys]
                  exact Nat.sub_add_cancel (krivToAOTPS_sym_pos M pr.1.lhs.rootSym)) heq hrl
        have activeTrans := listDedup (((satAutB sSys cAut (fun x => x) hordM).trans.filter
          (fun tr => isNonPatHead tr.state.1)).map (fun tr =>
            ({ state := tr.state.1, sym := tr.sym,
               children := tr.children.map (fun cs => (q2CanonUniv sSys cAut).filter
                 (fun r => (cs.map Subtype.val).contains r)) } :
              ATATrans (KSym M.prog)
                (RawSatState (KSym M.prog)
                  (SplitPosP (KCtrl Q M.ata.trans.length (kmMaxRank M)) sys.orderBound)
                  (SplitPosP (KCtrl Q M.ata.trans.length (kmMaxRank M)) sys.orderBound)))))
        (forall (c : AnnotatedKAMState M.prog Q), c.WellFormed ->
          (LangState (satAutB sSys cAut (fun x => x) hordM)
              [origSat sSys cAut (.ctrl c.ctrl,
                { val := M.prog.levelBound - 1,
                  isLt := Nat.sub_lt M.prog.level_pos (Nat.zero_lt_succ 0) })]
              (encKTree M c) <->
            KMPreStar M (fun d => Membership.mem T d.ctrl) c)) /\
        (q2CanonUniv sSys cAut).length <= nexp (M.prog.levelBound - 2) (thm15Seed sSys cAut) + 1 /\
        activeTrans.length <= nexp (M.prog.levelBound - 1)
          (thm15Seed sSys cAut + (FinAlpha.univ : List (KSym M.prog)).length + maxSymbolRank sSys + 4)
  -- End-to-end AOTPS `PreStar` to `PNP.Krivine07MachineStateCore.KAMStepStar` bridge on `IsPureLam`.
  kriv_aotps_pure_bridge :
    forall {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma]
      (M : KM Gamma Q), M.prog.IsPureLam ->
      forall (target : AnnotatedKAMState M.prog Q -> Prop) (c : AnnotatedKAMState M.prog Q),
      c.WellFormed -> PreStar (krivToAOTPS M) (target' M target) (encKCfg M c) ->
      Exists (fun d : AnnotatedKAMState M.prog Q => target d /\ d.WellFormed /\
        Exists (fun kam' : KAMState => KAMStepStar c.toKAMState kam' /\
          KAMStateBisim d.toKAMState kam' /\ readbackState d.toKAMState = readbackState kam'))

/-- Certification of `KrivineEncodingSuite`. -/
theorem krivine_encoding_suite : KrivineEncodingSuite where
  kriv_pure_step := kmStep_pure_to_kamStep
  kriv_pure_preStar := kmPreStar_pure_to_kamStepStar
  kriv_preStar := kriv_preStar_iff
  kriv_preStar_ctrl := kriv_preStar_ctrl_iff
  kriv_ctrl_ready := krivCtrlAut_ready
  kriv_ctrl_lang := krivCtrlAut_lang_enc_iff
  kriv_thm3_l_exptime := kriv_l_exptime_thm3
  kriv_thm4_nondet_l_minus_1_exptime := kriv_nondet_l_minus_1_exptime_thm4
  kriv_aotps_pure_bridge := kriv_aotps_pure_to_kamStepStar

/-- Predicate capturing the alternating rank-2 constant Krivine witness (`const1 -> wait -> const2Look`). -/
def WitAltProp (Gamma : Type) [FinAlpha Gamma] [DecidableEq Gamma]
    (P : KProg Gamma) (gSym : OrdSym Gamma)
    (hr : forall a : Gamma, gSym.rank a = P.gammaRank a)
    (ho : forall a : Gamma, gSym.ord a = 1)
    (ata : AltTreeAutomaton gSym Bool) : Prop :=
  let M : KM Gamma Bool :=
    { prog := P, gammaSym := gSym, gammaRank_eq := hr, gammaOrd_eq := ho, ata := ata }
  let c0 := initAnnotatedKAM P false
  c0.WellFormed /\ KMPreStar M (fun d => Membership.mem [true] d.ctrl) c0 /\
  PreStar (krivToAOTPS M) (target' M (fun d => Membership.mem [true] d.ctrl)) (encKCfg M c0) /\
  LangState (satAutB (krivToAOTPS M) (krivCtrlAut M [true]) Sum.inl
      (krivCtrlAut_ready M [true]).1.rule_ord_match)
    [origSat (krivToAOTPS M) (krivCtrlAut M [true]) (Sum.inl (.ctrl c0.ctrl))]
    (encKTree M c0)

/-- Statement bundling the alternating rank-2 constant witness and the non-deterministic
    order-2 (`l = 2`) beta-reduction witness. -/
def Sec43WitnessesProp : Prop :=
  Exists (fun Gamma : Type => Exists (fun instG : FinAlpha Gamma =>
    Exists (fun instD : DecidableEq Gamma => Exists (fun P : KProg Gamma =>
      Exists (fun gSym : OrdSym Gamma =>
      Exists (fun hr : forall a : Gamma, gSym.rank a = P.gammaRank a =>
      Exists (fun ho : forall a : Gamma, gSym.ord a = 1 =>
      Exists (fun ata : AltTreeAutomaton gSym Bool =>
        @WitAltProp Gamma instG instD P gSym hr ho ata)))))))) /\
  Exists (fun M : KM Bool Bool =>
    M.IsNonDet /\ 2 <= M.prog.levelBound /\
    let c0 := initAnnotatedKAM M.prog true
    c0.WellFormed /\
    KMPreStar M (fun d => Membership.mem [true] d.ctrl /\ d.head.node.1 = 0) c0 /\
    PreStar (krivToAOTPS M)
      (target' M (fun d => Membership.mem [true] d.ctrl /\ d.head.node.1 = 0))
      (encKCfg M c0))

/-- Consolidated Section 4.3 verified witnesses. -/
theorem krivine_verified_witnesses : Sec43WitnessesProp := by
  have h1 := witAlt_reachability_verified
  dsimp only at h1
  refine And.intro (Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _
    (Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ h1))))))))
    (Exists.intro _ witNonDet2_reachability_verified)

end Sec43Krivine

/-! ## Section 6: Unified Master Atlas Package and Flagship Theorem -/

/-- Master package unifying all formalized theorems and witnesses for Clemente, Parys, Salvati,
    and Walukiewicz (2015) across Section 3, Appendix E Steps 1-3, and Sections 4.1-4.3. -/
structure ClementePSW15PushdownEncodingsAtlasPackage : Prop where
  -- Section 3 saturation, preservation of recognizability, and complexity upper bounds.
  sec3_saturation_and_complexity : AOTPSSaturationAndComplexitySuite
  -- Appendix E Steps 1-3 flattening, location elimination, and alternating HORS compilation.
  appE_flattening_and_ahors : AOTPSFlatteningAndHORSSuite
  -- Section 4.1 ordered multi-pushdown encoding and complexity bounds.
  sec4_1_ompds : OMPDSEncodingSuite
  -- Section 4.2 guarded annotated higher-order pushdown encoding and complexity bounds.
  sec4_2_ann_hopds : AnnHOPDSEncodingSuite
  -- Section 4.3 typed `lambda Y` Krivine encoding, complexity bounds, and `Krivine07` bridge.
  sec4_3_krivine : KrivineEncodingSuite
  -- Concrete Section 3 empty-variable repair and shallow non-linear alternation witnesses.
  sec3_witnesses : Sec3WitnessesProp
  -- Concrete Section 4.1 two-pushdown prefix-discard witness.
  sec4_1_witness : WitOMPProp
  -- Concrete Section 4.2 guard negative controls (`k = 1`, `k > n`) and `n = 2` positive contrast.
  sec4_2_guard_controls : AnnGuardControlsProp
  -- Concrete Section 4.3 alternating and non-deterministic `l = 2` Krivine witnesses.
  sec4_3_witnesses : Sec43WitnessesProp

/-- **Master Atlas Theorem (`clementepsw15_pushdown_encodings_atlas`):** certifies all verified
    AOTPS saturation, recognizability preservation, complexity upper bounds, Appendix E Steps 1-3
    flattening and alternating HORS compilation, Section 4.1-4.3 pushdown and Krivine machine
    encodings, and concrete witnesses/controls with zero custom axioms. -/
theorem clementepsw15_pushdown_encodings_atlas : ClementePSW15PushdownEncodingsAtlasPackage where
  sec3_saturation_and_complexity := aotps_saturation_and_complexity_suite
  appE_flattening_and_ahors := aotps_flattening_and_hors_suite
  sec4_1_ompds := ompds_encoding_suite
  sec4_2_ann_hopds := ann_hopds_encoding_suite
  sec4_3_krivine := krivine_encoding_suite
  sec3_witnesses := aotps_preservation_and_complexity_witnesses
  sec4_1_witness := witOMP_reachability_verified
  sec4_2_guard_controls := ann_hopds_guard_controls
  sec4_3_witnesses := krivine_verified_witnesses

end PNP.ClementePSW15
