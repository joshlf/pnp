/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Nanahji22BroadcastModelCore
import PNP.Nanahji22UpperBoundAlgorithmTheorem
import PNP.Nanahji22CollisionLowerBoundTheorem

/-!
# Nanahji (2022): Exactly Optimal Deterministic Radio Broadcasting with Collision Detection Atlas

Zero-Mathlib top-level certification atlas packaging the complete formalization of Koko Nanahji,
*"Exactly Optimal Deterministic Radio Broadcasting with Collision Detection"*, *SIROCCO 2022*,
LNCS 13298 (`doi:10.1007/978-3-031-09993-9_13` / `arXiv:2202.06375v1`), establishing the exact
worst-case deterministic broadcast round complexity `D + r(m)` across both the weak beeping model
(upper bound) and the strong collision-detection model (lower bound), with `0` additive gap.

## Packaged Suites
1. **`NarayanaCodeAndModelSuite`:** Narayana's cows sequence `w_i`, pure-`Nat` doubling bound
   `2 * w_i <= w_{i+2}` and logarithmic overhead bound `r(m) <= 2 * clog2 m + 2`, **Lemmas 4.5
   and 4.6** for the prefix-free weighted code `W_i`, round-trip encoding/decoding, beeping-to-CD
   channel collapse, `GayMP24CAMPBroadcastCore.BTrace` validity/delivery projection, and the
   Section 5.1 twin-symmetry reduction on `E_D`.
2. **`BeepingUpperBoundSuite`:** Deterministic pipelined beeping-model broadcast (Algorithms 1
   and 2): **Observation 4.1**, **Lemmas 4.2, 4.3, and 4.4** (with explicit `pre_{|s|-1}(s)` and
   `terminal_v` invariants), the single-node `D = 0` termination theorem at round `2`, and
   **Theorem 4.7** (`D + r(m) <= D + 2 * clog2 m + 2` rounds for all `m >= 2` and `D >= 0`).
3. **`CollisionLowerBoundSuite`:** Collision-detection lower bound on layered networks `E_D`
   (Section 5): **Lemma 5.4**, **Corollary 5.5**, repaired **Lemma 5.6** (with explicit
   `2 <= l <= D` hypothesis), **Lemmas 5.7, 5.9, 5.14, 5.17, 5.20, 5.24, 5.25, and 5.26**,
   strong induction refuting property `P(k)` for all `k >= 3`, and **Theorem 5.1** (`>= D + r(m)`
   rounds on some `E_D` with `D >= 12`).
4. **`ExactOptimalityAndGuardsSuite`:** Combined exact-optimality theorem (`D + r(m)` tight to
   `+0` rounds), explicit base cases `~P(3)`, `~P(4)`, `~P(5)`, necessity witness why Lemma 5.6
   fails at `l = 1`, `m >= 2` sharpness (`m = 1` exceeds `D + r(1)` on `K_2`), `D = 0` exact
   round-2 witness, all three protocol guard necessity witnesses (Algorithm 1 Line 4 `Idle`,
   Algorithm 2 Line 11 `Idle`, Algorithm 2 Line 12 `terminal_v`), and the non-bipartite
   mixed-`terminal` `TriTail` stress test.
-/

set_option autoImplicit false

namespace PNP.OptimalRadioBroadcastNanahji22Atlas

open PNP.GayMP24CAMPBroadcastCore
open PNP.Nanahji22

/-! ## Section 1: Packaged Verification Suites -/

/-- Suite 1: Narayana's cows sequence, pure-`Nat` log bound, weighted prefix-free code `W_i`
(Lemmas 4.5-4.6), broadcast channel models, `BTrace` projection, and `E_D` twin symmetry. -/
structure NarayanaCodeAndModelSuite : Prop where
  narayana_doubling : forall {i : Nat}, 2 <= i -> 2 * narayana i <= narayana (i + 2)
  round_overhead_log_bound : forall m : Nat, minNarayanaRounds m <= 2 * clog2 m + 2
  lemma4_5_prefix_free : forall i : Nat, PrefixFree (narayanaCode i)
  lemma4_6_prefix_cost :
    forall i : Nat, 3 <= i ->
      forall w : BitStr, Membership.mem (narayanaCode i) w ->
        bitCost (w.take (w.length - 1)) <= i - 3
  encode_decode_roundtrip : forall (m : Nat) (mu : Fin m), decodeMsg m (encodeMsg m mu) = some mu
  channel_collapse :
    forall {n : Nat} {Msg : Type} (G : RadioGraph n) (acts : Fin n -> RadioAction Msg)
      (v : Fin n), beepChannelObs G acts v = cdObsToBeep (cdChannelObs G acts v)
  btrace_projection :
    forall {n : Nat} (G : RadioGraph n) (payload : Nat),
      (forall t p s m,
        (radioBroadcastToBTrace G payload).steps t = some (BStep.mk p (.deliver s m)) ->
        Exists fun t' => t' < t /\
          (radioBroadcastToBTrace G payload).steps t' = some (BStep.mk s (.invoke m))) /\
      (forall v : Fin n,
        Exists fun t => (radioBroadcastToBTrace G payload).steps t =
          some (BStep.mk v (.deliver G.source (TaggedMsg.mk (encodeProcSeq n G.source 0) payload))))
  twin_symmetry_reduction :
    forall {M : Type} (A : CDAlgo M) {D : Nat}, 2 <= D ->
      forall (mu : M) (t : Nat) (v : Fin (2 * D + 1)),
        cdRun (edGraph D) A mu t v = levelExec A D mu t (edLevel v.val)

/-- Certificate for `NarayanaCodeAndModelSuite`. -/
theorem narayanaCodeAndModelSuite_cert : NarayanaCodeAndModelSuite where
  narayana_doubling := narayana_add_two_ge_double
  round_overhead_log_bound := minNarayanaRounds_le_two_clog2_add_two
  lemma4_5_prefix_free := lemma4_5_narayanaCode_prefixFree
  lemma4_6_prefix_cost := lemma4_6_narayanaCode_cost
  encode_decode_roundtrip := decodeMsg_encodeMsg
  channel_collapse := beepChannelObs_eq_cd_collapse
  btrace_projection := fun G payload =>
    And.intro (radioBroadcastToBTrace_validity G payload)
      (radioBroadcastToBTrace_all_deliver G payload)
  twin_symmetry_reduction := @cdRun_edGraph_eq_levelExec

/-- Suite 2: Deterministic beeping-model upper bound (Section 4: Observation 4.1, Lemmas 4.2-4.4,
`D = 0` termination, and Theorem 4.7). -/
structure BeepingUpperBoundSuite : Prop where
  observation4_1 :
    forall {n : Nat} {G : RadioGraph n}, Connected G -> 1 <= eccentricity G ->
      forall {S : List BitStr}, PrefixFree S -> forall {s : BitStr}, Membership.mem S s ->
        forall (hne : 0 < s.length),
        (forall (i : Nat) (hi : i < s.length),
          protoAction (beepingRun G (beepingStringAlgo S) s (3 + bitCost (s.take i)) G.source) =
            .transmit () <-> s[i]'hi = true) /\
        (forall t : Nat,
          protoIsTerminated (beepingRun G (beepingStringAlgo S) s t G.source) = true <->
            3 + bitCost (s.take (s.length - 1)) +
              (if s[s.length - 1]'(by omega) then 1 else 0) <= t)
  lemma4_2 :
    forall {n : Nat} {G : RadioGraph n}, Connected G -> 1 <= eccentricity G ->
      forall {S : List BitStr}, PrefixFree S -> forall {s : BitStr}, Membership.mem S s ->
        forall (hne : 0 < s.length) {v : Fin n}, 1 <= level G v ->
        protoAcc (beepingRun G (beepingStringAlgo S) s (level G v + 3) v) = [s[0]'hne]
  lemma4_3 :
    forall {n : Nat} {G : RadioGraph n}, Connected G -> 1 <= eccentricity G ->
      forall {S : List BitStr}, PrefixFree S -> forall {s : BitStr}, Membership.mem S s ->
        0 < s.length -> forall {v : Fin n}, 1 <= level G v -> forall {j : Nat}, j < s.length ->
        protoAcc (beepingRun G (beepingStringAlgo S) s (level G v + bitCost (s.take j) + 2) v) =
          s.take j /\
        protoAcc (beepingRun G (beepingStringAlgo S) s (level G v + bitCost (s.take j) + 3) v) =
          s.take (j + 1)
  lemma4_4 :
    forall {n : Nat} {G : RadioGraph n}, Connected G -> 1 <= eccentricity G ->
      forall {S : List BitStr}, PrefixFree S -> forall {s : BitStr}, Membership.mem S s ->
        forall (hne : 0 < s.length) {v : Fin n}, 1 <= level G v ->
        protoAcc (beepingRun G (beepingStringAlgo S) s
          (level G v + bitCost (s.take (s.length - 1)) + 3) v) = s /\
        (forall t : Nat,
          (beepingRun G (beepingStringAlgo S) s t v = .nsDone s) <->
            level G v + bitCost (s.take (s.length - 1)) + 3 +
              (if s[s.length - 1]'(by omega) && hasHigherNeighbor G v then 1 else 0) <= t)
  eccentricity_zero_round_2 :
    forall {n : Nat} {G : RadioGraph n}, Connected G -> eccentricity G = 0 ->
      forall (S : List BitStr) (s : BitStr) (t : Nat), 2 <= t ->
        BeepingSolvesIn G (beepingStringAlgo S) s t
  theorem4_7 :
    forall {n m : Nat}, 2 <= m -> forall {G : RadioGraph n}, Connected G -> forall mu : Fin m,
      BeepingSolvesIn G (nanahjiBeepingAlgo m) mu (eccentricity G + minNarayanaRounds m) /\
      eccentricity G + minNarayanaRounds m <= eccentricity G + 2 * clog2 m + 2

/-- Certificate for `BeepingUpperBoundSuite`. -/
theorem beepingUpperBoundSuite_cert : BeepingUpperBoundSuite where
  observation4_1 := @observation4_1_source_schedule
  lemma4_2 := @lemma4_2_first_bit
  lemma4_3 := @lemma4_3_jth_bit
  lemma4_4 := @lemma4_4_termination_round
  eccentricity_zero_round_2 := @alg_eccentricity_zero_terminates_round_2
  theorem4_7 := @theorem4_7_beeping_upper_bound

/-- Suite 3: Collision-detection lower bound on layered networks `E_D` (Section 5: Lemma 5.4,
Corollary 5.5, repaired Lemma 5.6, Lemmas 5.7, 5.9, 5.14, 5.17, 5.20, 5.24-5.26, `~P(k)`, and
Theorem 5.1). -/
structure CollisionLowerBoundSuite : Prop where
  lemma5_4_delay :
    forall {M : Type} (A : CDAlgo M) (D : Nat) (mu : M) {l t : Nat},
      1 <= l -> Not (AwakeAt A D mu l t) ->
      forall d : Nat, l + d <= D -> Not (AwakeAt A D mu (l + d) (t + d))
  corollary5_5_earliest :
    forall {M : Type} (A : CDAlgo M) (D : Nat) (mu : M) {l : Nat},
      1 <= l -> l <= D -> Not (AwakeAt A D mu l (l - 1))
  lemma5_6_wake :
    forall {M : Type} (A : CDAlgo M) (D : Nat) (mu : M) {l t : Nat},
      2 <= l -> l <= D -> WakesAt A D mu l t ->
      levelExec A D mu t l = some (A.wakeTrans l (decide (l = D)) .collision)
  lemma5_7_cascade :
    forall {M : Type} (A : CDAlgo M) (D : Nat) (mu : M) {l t : Nat},
      2 <= l ->
      (forall l', l <= l' -> l' < D -> isTxAct (A.action l' false (wakeState A l')) = true) ->
      WakesAt A D mu l t ->
      forall d : Nat, l + d <= D -> WakesAt A D mu (l + d) (t + d)
  lemma5_9_indist :
    forall {M : Type} (A : CDAlgo M) {D : Nat}, 2 <= D -> forall mu0 mu1 : M,
      (forall l, 1 <= l -> l <= D -> WakesAt A D mu0 l l) ->
      (forall l, 1 <= l -> l <= D -> WakesAt A D mu1 l l) ->
      forall {l t : Nat}, 2 <= l -> l <= D - 1 ->
      (forall t', t' <= t -> levelExec A D mu0 (l + t') l = levelExec A D mu1 (l + t') l) ->
      forall t', t' <= t -> forall l', l <= l' -> l' <= D ->
        levelExec A D mu0 (l' + t') l' = levelExec A D mu1 (l' + t') l'
  lemma5_14_prefix_indep :
    forall {M : Type} (A : CDAlgo M) {D D' l : Nat},
      2 <= l -> l <= D -> D < D' -> forall (mu : M) (t : Nat),
      Not (AwakeAt A D mu l t) ->
      (forall i : Nat, i < l -> levelExec A D mu t i = levelExec A D' mu t i) /\
      Not (AwakeAt A D' mu l t)
  lemma5_17_listen_bound :
    forall {M : Type} (B : CDAlgo M) (mu0 : M) {r : Nat}, 1 <= r ->
      (forall D, 12 <= D -> AwakeAt B D mu0 D (D + r - 1)) ->
      forall L : List Nat, IsListenChainFrom B 1 L -> L.length < r
  lemma5_20_propertyP :
    forall {r : Nat}, 3 <= r -> forall (B : CDAlgo (Fin (narayana (r - 1) + 1))),
      (forall D, 12 <= D -> forall mu, CDSolvesIn (edGraph D) B mu (D + r - 1)) ->
      HasPropertyP r
  lemma5_24_reduce :
    forall {k l0 t0 : Nat},
      2 <= l0 -> l0 <= 4 -> 3 <= t0 -> t0 <= 5 -> 3 <= k - t0 + 2 ->
      forall (A : CDAlgo (Fin (narayana (k - 1) + 1))), HasPropertyPAlg k A ->
      forall (embed : Fin (narayana (k - t0 + 2 - 1) + 1) -> Fin (narayana (k - 1) + 1)),
      (forall x y, embed x = embed y -> x = y) ->
      (forall x y t, t <= t0 ->
        levelExec A 12 (embed x) (l0 + t) l0 = levelExec A 12 (embed y) (l0 + t) l0) ->
      HasPropertyP (k - t0 + 2)
  lemma5_25_first_two :
    forall {k : Nat} (X : CDAlgo (Fin (narayana (k - 1) + 1))), HasPropertyPAlg k X ->
      forall {D l : Nat}, 12 <= D -> 2 <= l -> l <= D - 2 ->
      forall (mu : Fin (narayana (k - 1) + 1)) (t : Nat), t <= 2 ->
        levelExec X D mu (l + t) l = some (cXState X l t)
  lemma5_26_fiber_bound :
    forall {k : Nat}, 4 <= k -> Not (HasPropertyP (k - 1)) ->
      forall (X : CDAlgo (Fin (narayana (k - 1) + 1))), HasPropertyPAlg k X ->
      forall {l : Nat}, 2 <= l -> l <= 4 -> forall q : Option X.St,
        DistinctCountAtMost (fun mu => levelExec X 12 mu (l + 3) l = q) (narayana (k - 2))
  not_propertyP_all : forall k : Nat, 3 <= k -> Not (HasPropertyP k)
  theorem5_1 :
    forall {m : Nat}, 2 <= m -> forall B : CDAlgo (Fin m),
      Exists fun D : Nat => 12 <= D /\
        Exists fun mu : Fin m =>
          Not (CDSolvesIn (edGraph D) B mu (D + minNarayanaRounds m - 1))

/-- Certificate for `CollisionLowerBoundSuite`. -/
theorem collisionLowerBoundSuite_cert : CollisionLowerBoundSuite where
  lemma5_4_delay := @lemma5_4_multi_hop_delay
  corollary5_5_earliest := @corollary5_5_earliest_wake
  lemma5_6_wake := @lemma5_6_wake_state
  lemma5_7_cascade := @lemma5_7_cascade_wake
  lemma5_9_indist := @lemma5_9_indist_propagates
  lemma5_14_prefix_indep := @lemma5_14_prefix_indep_of_D
  lemma5_17_listen_bound := @lemma5_17_listen_levels_bound
  lemma5_20_propertyP := @lemma5_20_BPrime_hasPropertyP
  lemma5_24_reduce := @lemma5_24_reduce_propertyP
  lemma5_25_first_two := @lemma5_25_first_two_rounds
  lemma5_26_fiber_bound := @lemma5_26_round3_fiber_bound
  not_propertyP_all := not_hasPropertyP
  theorem5_1 := @theorem5_1_cd_lower_bound

/-- Suite 4: Combined exact optimality (`D + r(m)` with `0` additive gap), explicit `~P(3), ~P(4),
~P(5)` base cases, Lemma 5.6 `l = 1` counterexample, sharpness/edge-case controls, all three
protocol guard necessity witnesses, and the non-bipartite `TriTail` stress test. -/
structure ExactOptimalityAndGuardsSuite : Prop where
  exact_round_complexity :
    forall {m : Nat}, 2 <= m ->
      (minNarayanaRounds m <= 2 * clog2 m + 2) /\
      (forall {n : Nat} {G : RadioGraph n}, Connected G -> forall mu : Fin m,
        BeepingSolvesIn G (nanahjiBeepingAlgo m) mu (eccentricity G + minNarayanaRounds m)) /\
      (forall B : CDAlgo (Fin m),
        Exists fun D : Nat => 12 <= D /\
          Exists fun mu : Fin m =>
            Not (CDSolvesIn (edGraph D) B mu (D + minNarayanaRounds m - 1)))
  not_propertyP_3_4_5 : Not (HasPropertyP 3) /\ Not (HasPropertyP 4) /\ Not (HasPropertyP 5)
  lemma5_6_level1_counterexample :
    forall (D : Nat), 2 <= D ->
      let A : CDAlgo Bool := {
        St := Bool, Msg := Bool, initSource := fun mu => mu,
        wakeTrans := fun _ _ obs => match obs with | .single b => b | _ => false,
        action := fun l _ st => if l = 0 then .transmit st else .listen,
        stepTransmit := fun _ _ st => st, stepListen := fun _ _ st _ => st,
        output := fun _ _ st => some st }
      WakesAt A D false 1 1 /\ WakesAt A D true 1 1 /\
        Not (levelExec A D false 1 1 = levelExec A D true 1 1)
  m_eq_one_sharpness :
    eccentricity graphK2 = 1 /\ minNarayanaRounds 1 = 0 /\
    Not (BeepingSolvesIn graphK2 (nanahjiBeepingAlgo 1) (Fin.mk 0 (by omega))
      (eccentricity graphK2 + minNarayanaRounds 1)) /\
    BeepingSolvesIn graphK2 (nanahjiBeepingAlgo 1) (Fin.mk 0 (by omega)) 4
  d_eq_zero_round_2_witness :
    eccentricity graphK1 = 0 /\
    Not (BeepingSolvesIn graphK1 (nanahjiBeepingAlgo 2) (Fin.mk 0 (by omega)) 1) /\
    BeepingSolvesIn graphK1 (nanahjiBeepingAlgo 2) (Fin.mk 0 (by omega)) 2
  alg1_line4_idle_necessary :
    let badAlgo : BeepingAlgo BitStr :=
      { (beepingStringAlgo (narayanaCode 3)) with step := protoStepDropAlg1Idle (narayanaCode 3) }
    protoOutput (beepingRun graphK2 badAlgo [true] 5 (Fin.mk 1 (by omega))) = some [false]
  alg2_line11_idle_necessary :
    let S : List BitStr := [[false], [true, false], [true, true]]
    let badAlgo : BeepingAlgo BitStr :=
      { (beepingStringAlgo S) with step := protoStepDropAlg2Idle S }
    protoOutput (beepingRun graphP3 badAlgo [true, false] 8 (Fin.mk 1 (by omega))) =
      some [true, true]
  alg2_line12_terminal_necessary :
    let badAlgo : BeepingAlgo BitStr :=
      { (beepingStringAlgo (narayanaCode 3)) with
        step := protoStepDropAlg2FinalBeep (narayanaCode 3) }
    protoOutput (beepingRun graphP3 badAlgo [true] 6 (Fin.mk 2 (by omega))) = some [false]
  tritail_nonbipartite_control :
    eccentricity graphTriTail = 2 /\
    level graphTriTail (Fin.mk 1 (by omega)) = 1 /\
    level graphTriTail (Fin.mk 2 (by omega)) = 1 /\
    graphTriTail.adj (Fin.mk 1 (by omega)) (Fin.mk 2 (by omega)) = true /\
    hasHigherNeighbor graphTriTail (Fin.mk 1 (by omega)) = false /\
    hasHigherNeighbor graphTriTail (Fin.mk 2 (by omega)) = true /\
    forall mu : Fin 4, BeepingSolvesIn graphTriTail (nanahjiBeepingAlgo 4) mu 7

/-- Certificate for `ExactOptimalityAndGuardsSuite`. -/
theorem exactOptimalityAndGuardsSuite_cert : ExactOptimalityAndGuardsSuite where
  exact_round_complexity := @nanahji22_exact_round_complexity
  not_propertyP_3_4_5 := And.intro not_hasPropertyP_three
    (And.intro not_hasPropertyP_four not_hasPropertyP_five)
  lemma5_6_level1_counterexample := counterexample_lemma5_6_fails_at_level_1
  m_eq_one_sharpness := witness_m_eq_one_exceeds_D_plus_r1
  d_eq_zero_round_2_witness := witness_D_eq_zero_round_2
  alg1_line4_idle_necessary := witness_drop_alg1_line4_idle_corrupts
  alg2_line11_idle_necessary := witness_drop_alg2_line11_idle_echo_corrupts
  alg2_line12_terminal_necessary := witness_drop_alg2_line12_terminal_fails
  tritail_nonbipartite_control := witness_tritail_mixed_terminal

/-! ## Section 2: Master Atlas Certificate and Direct Headline Exports -/

/-- Master bundled certificate combining all four verification suites for Nanahji (2022). -/
structure Nanahji22OptimalBroadcastMaster : Prop where
  codeAndModel : NarayanaCodeAndModelSuite
  upperBound : BeepingUpperBoundSuite
  lowerBound : CollisionLowerBoundSuite
  exactAndGuards : ExactOptimalityAndGuardsSuite

/-- **Master Atlas Certificate (`nanahji22_optimal_radio_broadcast_atlas`):** certifies the
complete zero-Mathlib formalization of Koko Nanahji (SIROCCO 2022). -/
theorem nanahji22_optimal_radio_broadcast_atlas : Nanahji22OptimalBroadcastMaster where
  codeAndModel := narayanaCodeAndModelSuite_cert
  upperBound := beepingUpperBoundSuite_cert
  lowerBound := collisionLowerBoundSuite_cert
  exactAndGuards := exactOptimalityAndGuardsSuite_cert

/-- Direct headline export of **Lemma 4.5** (prefix-freeness of Narayana codebooks `W_i`). -/
theorem lemma4_5_export (i : Nat) : PrefixFree (narayanaCode i) :=
  lemma4_5_narayanaCode_prefixFree i

/-- Direct headline export of **Lemma 4.6** (proper-prefix cost bound `C(pre_{|w|-1}(w)) <= i - 3`).
-/
theorem lemma4_6_export (i : Nat) (hi : 3 <= i) (w : BitStr)
    (hw : Membership.mem (narayanaCode i) w) :
    bitCost (w.take (w.length - 1)) <= i - 3 :=
  lemma4_6_narayanaCode_cost i hi w hw

/-- Direct headline export of **Theorem 4.7** (deterministic beeping-model upper bound). -/
theorem theorem4_7_export {n m : Nat} (hm : 2 <= m) {G : RadioGraph n} (hC : Connected G)
    (mu : Fin m) :
    BeepingSolvesIn G (nanahjiBeepingAlgo m) mu (eccentricity G + minNarayanaRounds m) /\
    eccentricity G + minNarayanaRounds m <= eccentricity G + 2 * clog2 m + 2 :=
  theorem4_7_beeping_upper_bound hm hC mu

/-- Direct headline export of **Theorem 5.1** (collision-detection lower bound on `E_D`). -/
theorem theorem5_1_export {m : Nat} (hm : 2 <= m) (B : CDAlgo (Fin m)) :
    Exists fun D : Nat => 12 <= D /\
      Exists fun mu : Fin m =>
        Not (CDSolvesIn (edGraph D) B mu (D + minNarayanaRounds m - 1)) :=
  theorem5_1_cd_lower_bound hm B

/-- Direct headline export of the combined exact round complexity theorem (`D + r(m)` tight to
`+0` additive rounds across beeping and collision-detection models). -/
theorem nanahji22_exact_round_complexity_export {m : Nat} (hm : 2 <= m) :
    (minNarayanaRounds m <= 2 * clog2 m + 2) /\
    (forall {n : Nat} {G : RadioGraph n}, Connected G -> forall mu : Fin m,
      BeepingSolvesIn G (nanahjiBeepingAlgo m) mu (eccentricity G + minNarayanaRounds m)) /\
    (forall B : CDAlgo (Fin m),
      Exists fun D : Nat => 12 <= D /\
        Exists fun mu : Fin m =>
          Not (CDSolvesIn (edGraph D) B mu (D + minNarayanaRounds m - 1))) :=
  nanahji22_exact_round_complexity hm

/-- Direct headline export certifying all sharpness, edge-case, guard-necessity, and base-case
controls (`m = 1`, `D = 0`, `TriTail`, `~P(3)`, `~P(4)`, and `~P(5)`). -/
theorem all_sharpness_and_guard_controls_certified :
    (Not (HasPropertyP 3) /\ Not (HasPropertyP 4) /\ Not (HasPropertyP 5)) /\
    (eccentricity graphK2 = 1 /\ minNarayanaRounds 1 = 0 /\
      Not (BeepingSolvesIn graphK2 (nanahjiBeepingAlgo 1) (Fin.mk 0 (by omega))
        (eccentricity graphK2 + minNarayanaRounds 1)) /\
      BeepingSolvesIn graphK2 (nanahjiBeepingAlgo 1) (Fin.mk 0 (by omega)) 4) /\
    (eccentricity graphK1 = 0 /\
      Not (BeepingSolvesIn graphK1 (nanahjiBeepingAlgo 2) (Fin.mk 0 (by omega)) 1) /\
      BeepingSolvesIn graphK1 (nanahjiBeepingAlgo 2) (Fin.mk 0 (by omega)) 2) /\
    (forall mu : Fin 4, BeepingSolvesIn graphTriTail (nanahjiBeepingAlgo 4) mu 7) :=
  And.intro (And.intro not_hasPropertyP_three (And.intro not_hasPropertyP_four not_hasPropertyP_five))
    (And.intro witness_m_eq_one_exceeds_D_plus_r1
      (And.intro witness_D_eq_zero_round_2 witness_tritail_mixed_terminal.2.2.2.2.2.2))

end PNP.OptimalRadioBroadcastNanahji22Atlas
