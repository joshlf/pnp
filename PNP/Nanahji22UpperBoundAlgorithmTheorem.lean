/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Nanahji22BroadcastModelCore

/-!
# Optimal Deterministic Beeping Broadcast Algorithm (Nanahji 2022, Section 4)

Formalizes Algorithms 1 and 2 of Koko Nanahji (*"Exactly Optimal Deterministic Radio Broadcasting
with Collision Detection"*, SIROCCO 2022, LNCS 13298 / `arXiv:2202.06375v1`, Section 4) as exact
executable state machines in the anonymous, topology-oblivious beeping model, proves round-by-round
pipelining correctness and exact termination times across arbitrary connected networks (including
non-bipartite graphs with same-level edges and mixed `terminal` flags), and establishes matching
sharpness and guard-necessity witnesses.

## Main Contents

1. **Executable Algorithms 1 & 2 (`Section 1`):**
   - `ProtoState`, `protoAction`, `protoStep`, `beepingStringAlgo`, and `nanahjiBeepingAlgo`
     (composed with Narayana prefix-free code `W_{r(m)}`).
2. **Exact Global Schedule & Pipelining Proof (`Section 2`):**
   - `srcSimFrom`, `nsSimFrom`, `expectedPhase`, and exact synchronization `beepingRun_eq_expected`
     for all connected graphs with `eccentricity G >= 1`.
   - **Observation 4.1** (`observation4_1_source_schedule`), **Lemma 4.2** (`lemma4_2_first_bit`),
     **Lemma 4.3** (`lemma4_3_jth_bit`, with `acc_v` fix), **Lemma 4.4**
     (`lemma4_4_termination_round`, with `pre_{|s|-1}(s)` and `terminal_v` fixes), single-node
     `D = 0` termination (`alg_eccentricity_zero_terminates_round_2`), and **Theorem 4.7**
     (`theorem4_7_beeping_upper_bound`, `D + r(m) <= D + 2 * clog2 m + 2`).
3. **Sharpness, Guard-Necessity, and Non-Bipartite Controls (`Section 3`):**
   - `m >= 2` sharpness (`witness_m_eq_one_exceeds_D_plus_r1`: `m = 1` takes `D + 3 > D + 0`).
   - `D = 0` single-node termination witness (`witness_D_eq_zero_round_2`).
   - Algorithm 1 Line 4 `Idle` guard necessity (`witness_drop_alg1_line4_idle_corrupts`).
   - Algorithm 2 Line 11 `Idle` guard necessity (`witness_drop_alg2_line11_idle_echo_corrupts`).
   - Algorithm 2 Line 12 `terminal_v` guard necessity (`witness_drop_alg2_line12_terminal_fails`).
   - Non-bipartite mixed-`terminal` same-level-edge stress test (`witness_tritail_mixed_terminal`).
-/

set_option autoImplicit false

namespace PNP.Nanahji22

/-! ## Section 1: Executable State Machines for Algorithms 1 and 2 -/

section BeepingAlgorithms

/-- Combined local state space for Algorithm 1 (source node) and Algorithm 2 (non-source nodes)
broadcasting a binary string from a prefix-free codebook `S`. -/
inductive ProtoState where
  -- Algorithm 1 Line 1: source beeps in round 1.
  | srcR1Beep (s : BitStr)
  -- Algorithm 1 Lines 2-3: source listens in round 2; terminates if silent.
  | srcR2Listen (s : BitStr)
  -- Algorithm 1 Line 4: source idles in round 3.
  | srcR3Idle (s : BitStr)
  -- Algorithm 1 Lines 5-11: source ready to process 0-based bit `idx`.
  | srcBitStart (s : BitStr) (idx : Nat)
  -- Algorithm 1 Line 8: first idle round after beeping for `s[idx] = true` (`idx + 1 < |s|`).
  | srcBitIdle1 (s : BitStr) (idx : Nat)
  -- Algorithm 1 Line 9: second idle round after beeping for `s[idx] = true` (`idx + 1 < |s|`).
  | srcBitIdle2 (s : BitStr) (idx : Nat)
  -- Algorithm 1 Line 12: source terminated.
  | srcDone (s : BitStr)
  -- Algorithm 2 pre-wake: non-source listens until receiving its first beep.
  | nsAsleep
  -- Algorithm 2 Line 2: newly woken non-source beeps in round `l + 1`.
  | nsWakeBeep
  -- Algorithm 2 Lines 3-4: non-source listens in round `l + 2` to determine `terminal_v`.
  | nsWakeListen
  -- Algorithm 2 Line 6: non-source listens to learn the next bit of `s`.
  | nsLoopListen (acc : BitStr) (terminal : Bool)
  -- Algorithm 2 Line 10: non-source relays an interior `1`-bit via a beep.
  | nsRelayBeep (acc : BitStr) (terminal : Bool)
  -- Algorithm 2 Line 11: non-source idles one round after relaying an interior `1`-bit.
  | nsRelayIdle (acc : BitStr) (terminal : Bool)
  -- Algorithm 2 Line 12: non-terminal non-source relays final `1`-bit then terminates.
  | nsFinalBeep (acc : BitStr)
  -- Algorithm 2 Line 14: non-source terminated with decoded binary string `acc`.
  | nsDone (acc : BitStr)
  deriving DecidableEq, Repr

/-- Source helper selecting the next phase at 0-based bit index `nextIdx`, terminating immediately
if `nextIdx + 1 = |s|` and `s[nextIdx] = false` (matching Algorithm 1 Line 11). -/
def sourceNextAfterStep (s : BitStr) (nextIdx : Nat) : ProtoState :=
  if nextIdx + 1 < s.length then .srcBitStart s nextIdx
  else if nextIdx + 1 == s.length && s[nextIdx]? == some true then .srcBitStart s nextIdx
  else .srcDone s

/-- Channel action chosen by a node in `ProtoState`. -/
def protoAction : ProtoState -> RadioAction Unit
  | .srcR1Beep _ => .transmit ()
  | .srcR2Listen _ => .listen
  | .srcR3Idle _ => .idle
  | .srcBitStart s idx => if s[idx]? == some true then .transmit () else .idle
  | .srcBitIdle1 _ _ | .srcBitIdle2 _ _ | .srcDone _ => .idle
  | .nsAsleep | .nsWakeListen | .nsLoopListen _ _ => .listen
  | .nsWakeBeep | .nsRelayBeep _ _ | .nsFinalBeep _ => .transmit ()
  | .nsRelayIdle _ _ | .nsDone _ => .idle

/-- One-round deterministic state transition for Algorithms 1 and 2 parameterized by codebook `S`.
-/
def protoStep (S : List BitStr) (st : ProtoState) (obs : Bool) : ProtoState :=
  match st with
  | .srcR1Beep s => .srcR2Listen s
  | .srcR2Listen s => if obs then .srcR3Idle s else .srcDone s
  | .srcR3Idle s => sourceNextAfterStep s 0
  | .srcBitStart s idx =>
    if idx + 1 < s.length then
      if s[idx]? == some true then .srcBitIdle1 s idx
      else sourceNextAfterStep s (idx + 1)
    else .srcDone s
  | .srcBitIdle1 s idx => .srcBitIdle2 s idx
  | .srcBitIdle2 s idx => sourceNextAfterStep s (idx + 1)
  | .srcDone s => .srcDone s
  | .nsAsleep => if obs then .nsWakeBeep else .nsAsleep
  | .nsWakeBeep => .nsWakeListen
  | .nsWakeListen =>
    let term := !obs
    if decide (Membership.mem S []) then .nsDone [] else .nsLoopListen [] term
  | .nsLoopListen acc term =>
    let acc' := acc ++ [obs]
    if decide (Membership.mem S acc') then
      if obs && !term then .nsFinalBeep acc' else .nsDone acc'
    else
      if obs then .nsRelayBeep acc' term else .nsLoopListen acc' term
  | .nsRelayBeep acc term => .nsRelayIdle acc term
  | .nsRelayIdle acc term => .nsLoopListen acc term
  | .nsFinalBeep acc => .nsDone acc
  | .nsDone acc => .nsDone acc

/-- Termination indicator for `ProtoState`. -/
def protoIsTerminated : ProtoState -> Bool
  | .srcDone _ | .nsDone _ => true
  | _ => false

/-- Output binary string carried by a terminated `ProtoState`. -/
def protoOutput : ProtoState -> Option BitStr
  | .srcDone s | .nsDone s => some s
  | _ => none

/-- Extracted accumulated string `acc_v` for a non-source node (empty prior to entering the loop).
-/
def protoAcc : ProtoState -> BitStr
  | .nsLoopListen acc _ | .nsRelayBeep acc _ | .nsRelayIdle acc _
  | .nsFinalBeep acc | .nsDone acc => acc
  | _ => []

/-- Algorithms 1 and 2 packaged as a `BeepingAlgo BitStr` for any prefix-free codebook `S`. -/
def beepingStringAlgo (S : List BitStr) : BeepingAlgo BitStr where
  St := ProtoState
  initSource := ProtoState.srcR1Beep
  initNonSource := ProtoState.nsAsleep
  action := protoAction
  step := protoStep S
  isTerminated := protoIsTerminated
  output := protoOutput

/-- Full Nanahji (2022) beeping-model broadcast algorithm for messages in `Fin m`, encoding into
and decoding from the Narayana prefix-free code `W_{r(m)}`. -/
def nanahjiBeepingAlgo (m : Nat) : BeepingAlgo (Fin m) where
  St := ProtoState
  initSource := fun mu => ProtoState.srcR1Beep (encodeMsg m mu)
  initNonSource := ProtoState.nsAsleep
  action := protoAction
  step := protoStep (narayanaCode (minNarayanaRounds m))
  isTerminated := protoIsTerminated
  output := fun st =>
    match protoOutput st with
    | some bits => decodeMsg m bits
    | none => none

/-- Executing `nanahjiBeepingAlgo m` on `mu` produces the exact same `ProtoState` trace as
executing `beepingStringAlgo (narayanaCode (minNarayanaRounds m))` on `encodeMsg m mu`. -/
theorem nanahjiBeepingAlgo_run_eq {n m : Nat} (G : RadioGraph n) (mu : Fin m) :
    forall (t : Nat) (v : Fin n),
      beepingRun G (nanahjiBeepingAlgo m) mu t v =
        beepingRun G (beepingStringAlgo (narayanaCode (minNarayanaRounds m)))
          (encodeMsg m mu) t v := by
  intro t
  induction t with
  | zero => intro v; rfl
  | succ t ih =>
    intro v
    have hfun : beepingRun G (nanahjiBeepingAlgo m) mu t =
        beepingRun G (beepingStringAlgo (narayanaCode (minNarayanaRounds m)))
          (encodeMsg m mu) t := funext ih
    rw [beepingRun, beepingRun, hfun]
    rfl

end BeepingAlgorithms

/-! ## Section 2: Exact Global Schedule and Proofs of Observation 4.1 through Theorem 4.7 -/

section PipeliningProof

/-- Helper: `s.take (j + 1) = s.take j ++ [s[j]]` when `j < s.length`. -/
private theorem take_succ_eq_append {s : BitStr} {j : Nat} (hj : j < s.length) :
    s.take (j + 1) = s.take j ++ [s[j]'hj] := by
  induction s generalizing j with
  | nil => cases hj
  | cons b xs ih =>
    cases j with
    | zero => simp
    | succ j' =>
      have hj' : j' < xs.length := by simp at hj; omega
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append, ih hj']

/-- Helper: in a prefix-free codebook `S` containing `s`, `s.take k` belongs to `S` iff
`k = s.length` (for `k <= s.length`). -/
private theorem mem_prefixFree_take_iff {S : List BitStr} {s : BitStr} {k : Nat}
    (hpf : PrefixFree S) (hs : Membership.mem S s) (hk : k <= s.length) :
    Membership.mem S (s.take k) <-> k = s.length := by
  constructor
  . intro hmem
    have hpre : IsPrefix (s.take k) s := Exists.intro (s.drop k) (List.take_append_drop k s).symm
    have heq := hpf (s.take k) s hmem hs hpre
    have hlen := congrArg List.length heq
    simp only [List.length_take] at hlen
    omega
  . intro heq; subst heq; simpa [List.take_length] using hs

/-- Universal clock decomposition for any non-empty `s : BitStr` and offset `rem : Nat`: either
`rem` lies inside some interior bit `j < |s| - 1` at offset `off < bitWeight s[j]`, or `rem` has
reached the final bit `|s| - 1` (`rem >= C(pre_{|s|-1}(s))`). -/
private theorem decompose_bitCost_rem {s : BitStr} (hne : 0 < s.length) (rem : Nat) :
    (Exists fun j => Exists fun hj : j + 1 < s.length =>
      Exists fun off => off < bitWeight (s[j]'(by omega)) /\ rem = bitCost (s.take j) + off) \/
    bitCost (s.take (s.length - 1)) <= rem := by
  have haux : forall (k : Nat) (hk : k <= s.length - 1),
      (Exists fun j => Exists fun hj : j < k =>
        Exists fun off => off < bitWeight (s[j]'(by omega)) /\ rem = bitCost (s.take j) + off) \/
      bitCost (s.take k) <= rem := by
    intro k
    induction k with
    | zero => intro _; right; simp [bitCost]
    | succ k ih =>
      intro hk
      cases ih (by omega) with
      | inl hex =>
        match hex with
        | Exists.intro j (Exists.intro hj rest) =>
          exact Or.inl (Exists.intro j (Exists.intro (by omega) rest))
      | inr hle =>
        have hklt : k < s.length := by omega
        have hsucc := bitCost_take_succ hklt
        by_cases hlt : rem < bitCost (s.take (k + 1))
        . exact Or.inl (Exists.intro k (Exists.intro (Nat.lt_succ_self k)
            (Exists.intro (rem - bitCost (s.take k)) (And.intro (by omega) (by omega)))))
        . exact Or.inr (by omega)
  cases haux (s.length - 1) (Nat.le_refl _) with
  | inl hex =>
    match hex with
    | Exists.intro j (Exists.intro hj rest) =>
      exact Or.inl (Exists.intro j (Exists.intro (by omega) rest))
  | inr hle => exact Or.inr hle

/-- Expected source state at local offset `rem = t - 3` starting from bit index `idx`. -/
def srcSimFrom (s : BitStr) (idx : Nat) (rem : Nat) : ProtoState :=
  if h1 : idx + 1 < s.length then
    if s[idx]'(by omega) then
      match rem with
      | 0 => .srcBitStart s idx
      | 1 => .srcBitIdle1 s idx
      | 2 => .srcBitIdle2 s idx
      | rem' + 3 => srcSimFrom s (idx + 1) rem'
    else
      match rem with
      | 0 => .srcBitStart s idx
      | rem' + 1 => srcSimFrom s (idx + 1) rem'
  else if h2 : idx < s.length then
    if s[idx]'h2 then
      match rem with
      | 0 => .srcBitStart s idx
      | _ + 1 => .srcDone s
    else .srcDone s
  else .srcDone s
termination_by s.length - idx

/-- Base offset equality: `srcSimFrom s idx 0 = sourceNextAfterStep s idx`. -/
private theorem srcSimFrom_zero (s : BitStr) (idx : Nat) :
    srcSimFrom s idx 0 = sourceNextAfterStep s idx := by
  unfold srcSimFrom sourceNextAfterStep
  by_cases h1 : idx + 1 < s.length
  . simp only [h1, dite_true, ite_true]; cases s[idx]'(by omega) <;> rfl
  . simp only [h1, dite_false, ite_false]
    by_cases h2 : idx < s.length
    . have heq : (idx + 1 == s.length) = true := beq_iff_eq.2 (by omega)
      have hget : s[idx]? = some (s[idx]'h2) := List.getElem?_eq_getElem h2
      simp only [h2, dite_true, heq, Bool.true_and, hget]
      cases s[idx]'h2 <;> simp
    . have hne : (idx + 1 == s.length) = false := by
        cases hb : (idx + 1 == s.length) with
        | false => rfl
        | true => have := eq_of_beq hb; omega
      simp only [h2, dite_false, hne, Bool.false_and, Bool.false_eq_true, ite_false]

/-- Skipping past prefix `s.take j` shifts `srcSimFrom s 0` to `srcSimFrom s j`. -/
private theorem srcSimFrom_shift (s : BitStr) :
    forall (j rem : Nat), j <= s.length ->
      srcSimFrom s 0 (bitCost (s.take j) + rem) = srcSimFrom s j rem := by
  intro j
  induction j with
  | zero => intro rem _; simp [bitCost]
  | succ j ih =>
    intro rem hj
    have hjlt : j < s.length := by omega
    rw [bitCost_take_succ hjlt]
    have hassoc : bitCost (s.take j) + bitWeight s[j] + rem =
        bitCost (s.take j) + (bitWeight s[j] + rem) := by omega
    rw [hassoc, ih (bitWeight s[j] + rem) (by omega)]
    by_cases h1 : j + 1 < s.length
    . conv => lhs; unfold srcSimFrom
      simp only [h1, dite_true]
      cases hb : s[j]'hjlt with
      | true =>
        have hadd : bitWeight true + rem = rem + 3 := by simp [bitWeight]; omega
        simp only [ite_true, hadd]
      | false =>
        have hadd : bitWeight false + rem = rem + 1 := by simp [bitWeight]; omega
        simp only [Bool.false_eq_true, ite_false, hadd]
    . have hnot1 : Not (j + 1 + 1 < s.length) := by omega
      conv => lhs; unfold srcSimFrom
      conv => rhs; unfold srcSimFrom
      simp only [h1, dite_false, hjlt, dite_true, hnot1]
      cases hb : s[j]'hjlt with
      | true =>
        have hadd : bitWeight true + rem = (rem + 2) + 1 := by simp [bitWeight]; omega
        simp only [ite_true, hadd]
      | false => simp

/-- One-step advancement of `srcSimFrom s 0`: `protoStep S (srcSimFrom s 0 rem) obs = srcSimFrom s 0 (rem + 1)`. -/
private theorem protoStep_srcSimFrom (S : List BitStr) {s : BitStr} (hne : 0 < s.length)
    (obs : Bool) (rem : Nat) :
    protoStep S (srcSimFrom s 0 rem) obs = srcSimFrom s 0 (rem + 1) := by
  cases decompose_bitCost_rem hne rem with
  | inl hex =>
    match hex with
    | Exists.intro j (Exists.intro hj (Exists.intro off (And.intro hoff hrem))) =>
      have hjlt : j < s.length := by omega
      have hget : s[j]? = some (s[j]'hjlt) := List.getElem?_eq_getElem hjlt
      rw [hrem, Nat.add_assoc, srcSimFrom_shift s j off (by omega),
        srcSimFrom_shift s j (off + 1) (by omega)]
      unfold srcSimFrom
      simp only [hj, dite_true]
      cases hb : s[j]'hjlt with
      | true =>
        simp only [hb, bitWeight, ite_true] at hoff
        simp only [ite_true]
        match off with
        | 0 => simp [protoStep, hj, hget, hb]
        | 1 => simp [protoStep]
        | 2 => simp [protoStep, srcSimFrom_zero]
        | _ + 3 => omega
      | false =>
        simp only [hb, bitWeight, Bool.false_eq_true, ite_false] at hoff
        simp only [Bool.false_eq_true, ite_false]
        match off with
        | 0 => simp [protoStep, hj, hget, hb, srcSimFrom_zero]
        | _ + 1 => omega
  | inr hge =>
    have hlast : s.length - 1 < s.length := by omega
    have hnot1 : Not (s.length - 1 + 1 < s.length) := by omega
    let d := rem - bitCost (s.take (s.length - 1))
    have hrem : rem = bitCost (s.take (s.length - 1)) + d := by omega
    rw [hrem, Nat.add_assoc, srcSimFrom_shift s (s.length - 1) d (by omega),
      srcSimFrom_shift s (s.length - 1) (d + 1) (by omega)]
    unfold srcSimFrom
    simp only [hnot1, dite_false, hlast, dite_true]
    cases s[s.length - 1]'hlast with
    | true =>
      simp only [ite_true]
      cases d <;> simp [protoStep, hnot1]
    | false => simp [protoStep]

/-- Exact characterization of when `srcSimFrom s 0 rem` transmits a beep. -/
private theorem srcSimFrom_beeps_iff {s : BitStr} (hne : 0 < s.length) (rem : Nat) :
    protoAction (srcSimFrom s 0 rem) = .transmit () <->
      Exists fun j => Exists fun hj : j < s.length =>
        rem = bitCost (s.take j) /\ s[j]'hj = true := by
  cases decompose_bitCost_rem hne rem with
  | inl hex =>
    match hex with
    | Exists.intro j (Exists.intro hj (Exists.intro off (And.intro hoff hrem))) =>
      have hjlt : j < s.length := by omega
      have hget : s[j]? = some (s[j]'hjlt) := List.getElem?_eq_getElem hjlt
      rw [hrem, srcSimFrom_shift s j off (by omega)]
      unfold srcSimFrom
      simp only [hj, dite_true]
      cases hb : s[j]'hjlt with
      | true =>
        simp only [hb, bitWeight, ite_true] at hoff
        simp only [ite_true]
        match off with
        | 0 =>
          simp only [protoAction, hget, hb, beq_self_eq_true, ite_true]
          exact Iff.intro (fun _ => Exists.intro j (Exists.intro hjlt (And.intro (by omega) hb)))
            (fun _ => trivial)
        | 1 =>
          simp only [protoAction]
          refine Iff.intro (fun h => by cases h) (fun h => ?_)
          match h with
          | Exists.intro j' (Exists.intro hj' (And.intro hce _)) =>
            exact False.elim ((bitCost_take_gap_of_true (s := s) (j := j') (j' := j)
              (by omega) hjlt hb).1 hce.symm)
        | 2 =>
          simp only [protoAction]
          refine Iff.intro (fun h => by cases h) (fun h => ?_)
          match h with
          | Exists.intro j' (Exists.intro hj' (And.intro hce _)) =>
            exact False.elim ((bitCost_take_gap_of_true (s := s) (j := j') (j' := j)
              (by omega) hjlt hb).2 hce.symm)
        | _ + 3 => omega
      | false =>
        simp only [hb, bitWeight, Bool.false_eq_true, ite_false] at hoff
        simp only [Bool.false_eq_true, ite_false]
        match off with
        | 0 =>
          simp only [protoAction, hget, hb]
          refine Iff.intro (fun h => by cases h) (fun h => ?_)
          match h with
          | Exists.intro j' (Exists.intro hj' (And.intro hce hst)) =>
            have hjeq := bitCost_take_inj (s := s) (j1 := j) (j2 := j')
              (by omega) (by omega) (by omega)
            subst hjeq; rw [hb] at hst; cases hst
        | _ + 1 => omega
  | inr hge =>
    have hlast : s.length - 1 < s.length := by omega
    have hnot1 : Not (s.length - 1 + 1 < s.length) := by omega
    let d := rem - bitCost (s.take (s.length - 1))
    have hrem : rem = bitCost (s.take (s.length - 1)) + d := by omega
    rw [hrem, srcSimFrom_shift s (s.length - 1) d (by omega)]
    unfold srcSimFrom
    simp only [hnot1, dite_false, hlast, dite_true]
    have hget : s[s.length - 1]? = some (s[s.length - 1]'hlast) := List.getElem?_eq_getElem hlast
    cases hb : s[s.length - 1]'hlast with
    | true =>
      simp only [ite_true]
      cases d with
      | zero =>
        simp only [protoAction, hget, hb, beq_self_eq_true, ite_true]
        exact Iff.intro
          (fun _ => Exists.intro (s.length - 1) (Exists.intro hlast (And.intro (by omega) hb)))
          (fun _ => trivial)
      | succ d' =>
        simp only [protoAction]
        refine Iff.intro (fun h => by cases h) (fun h => ?_)
        match h with
        | Exists.intro j' (Exists.intro hj' (And.intro hce _)) =>
          have hle := bitCost_take_le_of_le (s := s) (j1 := j') (j2 := s.length - 1)
            (by omega) (by omega)
          omega
    | false =>
      simp only [Bool.false_eq_true, ite_false, protoAction]
      refine Iff.intro (fun h => by cases h) (fun h => ?_)
      match h with
      | Exists.intro j' (Exists.intro hj' (And.intro hce hst)) =>
        have hle := bitCost_take_le_of_le (s := s) (j1 := j') (j2 := s.length - 1)
          (by omega) (by omega)
        have hjeq := bitCost_take_inj (s := s) (j1 := j') (j2 := s.length - 1)
          (by omega) (by omega) (by omega)
        subst hjeq; rw [hb] at hst; cases hst

/-- Exact termination characterization of `srcSimFrom s 0 rem` for non-empty `s`. -/
private theorem srcSimFrom_terminated_iff {s : BitStr} (hne : 0 < s.length) (rem : Nat) :
    (protoIsTerminated (srcSimFrom s 0 rem) = true <->
      bitCost (s.take (s.length - 1)) + (if s[s.length - 1]'(by omega) then 1 else 0) <= rem) /\
    (protoIsTerminated (srcSimFrom s 0 rem) = true -> srcSimFrom s 0 rem = .srcDone s) := by
  cases decompose_bitCost_rem hne rem with
  | inl hex =>
    match hex with
    | Exists.intro j (Exists.intro hj (Exists.intro off (And.intro hoff hrem))) =>
      have hjlt : j < s.length := by omega
      have hsucc := bitCost_take_succ hjlt
      have hle := bitCost_take_le_of_le (s := s) (j1 := j + 1) (j2 := s.length - 1)
        (by omega) (by omega)
      have hltLast : rem < bitCost (s.take (s.length - 1)) := by omega
      rw [hrem, srcSimFrom_shift s j off (by omega)]
      unfold srcSimFrom
      simp only [hj, dite_true]
      cases hb : s[j]'hjlt with
      | true =>
        simp only [hb, bitWeight, ite_true] at hoff
        simp only [ite_true]
        match off with
        | 0 => exact And.intro (Iff.intro (fun h => by cases h) (fun h => by omega)) (fun h => by cases h)
        | 1 => exact And.intro (Iff.intro (fun h => by cases h) (fun h => by omega)) (fun h => by cases h)
        | 2 => exact And.intro (Iff.intro (fun h => by cases h) (fun h => by omega)) (fun h => by cases h)
        | _ + 3 => omega
      | false =>
        simp only [hb, bitWeight, Bool.false_eq_true, ite_false] at hoff
        simp only [Bool.false_eq_true, ite_false]
        match off with
        | 0 => exact And.intro (Iff.intro (fun h => by cases h) (fun h => by omega)) (fun h => by cases h)
        | _ + 1 => omega
  | inr hge =>
    have hlast : s.length - 1 < s.length := by omega
    have hnot1 : Not (s.length - 1 + 1 < s.length) := by omega
    let d := rem - bitCost (s.take (s.length - 1))
    have hrem : rem = bitCost (s.take (s.length - 1)) + d := by omega
    rw [hrem, srcSimFrom_shift s (s.length - 1) d (by omega)]
    unfold srcSimFrom
    simp only [hnot1, dite_false, hlast, dite_true]
    cases hb : s[s.length - 1]'hlast with
    | true =>
      simp only [ite_true]
      cases d with
      | zero => exact And.intro (Iff.intro (fun h => by cases h) (fun h => by omega)) (fun h => by cases h)
      | succ d' =>
        exact And.intro (Iff.intro (fun _ => by omega) (fun _ => rfl)) (fun _ => rfl)
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact And.intro (Iff.intro (fun _ => by omega) (fun _ => rfl)) (fun _ => trivial)

/-- Expected non-source state at local offset `rem = t - (l + 2)` starting from bit index `idx`. -/
def nsSimFrom (s : BitStr) (term : Bool) (idx : Nat) (rem : Nat) : ProtoState :=
  if h1 : idx + 1 < s.length then
    if s[idx]'(by omega) then
      match rem with
      | 0 => .nsLoopListen (s.take idx) term
      | 1 => .nsRelayBeep (s.take (idx + 1)) term
      | 2 => .nsRelayIdle (s.take (idx + 1)) term
      | rem' + 3 => nsSimFrom s term (idx + 1) rem'
    else
      match rem with
      | 0 => .nsLoopListen (s.take idx) term
      | rem' + 1 => nsSimFrom s term (idx + 1) rem'
  else if h2 : idx < s.length then
    if s[idx]'h2 then
      match rem with
      | 0 => .nsLoopListen (s.take idx) term
      | 1 => if term then .nsDone s else .nsFinalBeep s
      | _ + 2 => .nsDone s
    else
      match rem with
      | 0 => .nsLoopListen (s.take idx) term
      | _ + 1 => .nsDone s
  else .nsDone s
termination_by s.length - idx

/-- Base offset equality: for `idx < s.length`, `nsSimFrom s term idx 0 = nsLoopListen (s.take idx) term`. -/
private theorem nsSimFrom_zero {s : BitStr} (term : Bool) {idx : Nat} (hidx : idx < s.length) :
    nsSimFrom s term idx 0 = .nsLoopListen (s.take idx) term := by
  unfold nsSimFrom
  by_cases h1 : idx + 1 < s.length
  . simp only [h1, dite_true]; cases s[idx]'(by omega) <;> rfl
  . simp only [h1, dite_false, hidx, dite_true]; cases s[idx]'hidx <;> rfl

/-- Shifting `nsSimFrom s term 0` past prefix `s.take j`. -/
private theorem nsSimFrom_shift (s : BitStr) (term : Bool) :
    forall (j rem : Nat), j <= s.length ->
      nsSimFrom s term 0 (bitCost (s.take j) + rem) = nsSimFrom s term j rem := by
  intro j
  induction j with
  | zero => intro rem _; simp [bitCost]
  | succ j ih =>
    intro rem hj
    have hjlt : j < s.length := by omega
    rw [bitCost_take_succ hjlt]
    have hassoc : bitCost (s.take j) + bitWeight s[j] + rem =
        bitCost (s.take j) + (bitWeight s[j] + rem) := by omega
    rw [hassoc, ih (bitWeight s[j] + rem) (by omega)]
    by_cases h1 : j + 1 < s.length
    . conv => lhs; unfold nsSimFrom
      simp only [h1, dite_true]
      cases hb : s[j]'hjlt with
      | true =>
        have hadd : bitWeight true + rem = rem + 3 := by simp [bitWeight]; omega
        simp only [ite_true, hadd]
      | false =>
        have hadd : bitWeight false + rem = rem + 1 := by simp [bitWeight]; omega
        simp only [Bool.false_eq_true, ite_false, hadd]
    . have hnot1 : Not (j + 1 + 1 < s.length) := by omega
      conv => lhs; unfold nsSimFrom
      conv => rhs; unfold nsSimFrom
      simp only [h1, dite_false, hjlt, dite_true, hnot1]
      cases hb : s[j]'hjlt with
      | true =>
        have hadd : bitWeight true + rem = (rem + 1) + 2 := by simp [bitWeight]; omega
        simp only [ite_true, hadd]
      | false =>
        have hadd : bitWeight false + rem = rem + 1 := by simp [bitWeight]; omega
        simp only [Bool.false_eq_true, ite_false, hadd]

/-- Exact characterization of when `nsSimFrom s term 0 rem` transmits a beep. -/
private theorem nsSimFrom_beeps_iff {s : BitStr} (hne : 0 < s.length) (term : Bool) (rem : Nat) :
    protoAction (nsSimFrom s term 0 rem) = .transmit () <->
      Exists fun j => Exists fun hj : j < s.length =>
        rem = bitCost (s.take j) + 1 /\ s[j]'hj = true /\ (j + 1 < s.length \/ term = false) := by
  cases decompose_bitCost_rem hne rem with
  | inl hex =>
    match hex with
    | Exists.intro j (Exists.intro hj (Exists.intro off (And.intro hoff hrem))) =>
      have hjlt : j < s.length := by omega
      rw [hrem, nsSimFrom_shift s term j off (by omega)]
      unfold nsSimFrom
      simp only [hj, dite_true]
      cases hb : s[j]'hjlt with
      | true =>
        simp only [hb, bitWeight, ite_true] at hoff
        simp only [ite_true]
        match off with
        | 0 =>
          simp only [protoAction]
          refine Iff.intro (fun h => by cases h) (fun h => ?_)
          match h with
          | Exists.intro j' (Exists.intro hj' (And.intro hce (And.intro hst _))) =>
            exact False.elim ((bitCost_take_gap_of_true (s := s) (j := j) (j' := j')
              (by omega) hj' hst).1 (by omega))
        | 1 =>
          simp only [protoAction]
          exact Iff.intro (fun _ => Exists.intro j (Exists.intro hjlt
            (And.intro rfl (And.intro hb (Or.inl hj))))) (fun _ => trivial)
        | 2 =>
          simp only [protoAction]
          refine Iff.intro (fun h => by cases h) (fun h => ?_)
          match h with
          | Exists.intro j' (Exists.intro hj' (And.intro hce _)) =>
            exact False.elim ((bitCost_take_gap_of_true (s := s) (j := j') (j' := j)
              (by omega) hjlt hb).1 (by omega))
        | _ + 3 => omega
      | false =>
        simp only [hb, bitWeight, Bool.false_eq_true, ite_false] at hoff
        simp only [Bool.false_eq_true, ite_false]
        match off with
        | 0 =>
          simp only [protoAction]
          refine Iff.intro (fun h => by cases h) (fun h => ?_)
          match h with
          | Exists.intro j' (Exists.intro hj' (And.intro hce (And.intro hst _))) =>
            exact False.elim ((bitCost_take_gap_of_true (s := s) (j := j) (j' := j')
              (by omega) hj' hst).1 (by omega))
        | _ + 1 => omega
  | inr hge =>
    have hlast : s.length - 1 < s.length := by omega
    have hnot1 : Not (s.length - 1 + 1 < s.length) := by omega
    let d := rem - bitCost (s.take (s.length - 1))
    have hrem : rem = bitCost (s.take (s.length - 1)) + d := by omega
    rw [hrem, nsSimFrom_shift s term (s.length - 1) d (by omega)]
    unfold nsSimFrom
    simp only [hnot1, dite_false, hlast, dite_true]
    cases hb : s[s.length - 1]'hlast with
    | true =>
      simp only [ite_true]
      match d with
      | 0 =>
        simp only [protoAction]
        refine Iff.intro (fun h => by cases h) (fun h => ?_)
        match h with
        | Exists.intro j' (Exists.intro hj' (And.intro hce (And.intro hst _))) =>
          exact False.elim ((bitCost_take_gap_of_true (s := s) (j := s.length - 1) (j' := j')
            (by omega) hj' hst).1 (by omega))
      | 1 =>
        cases term with
        | true =>
          simp only [ite_true, protoAction]
          refine Iff.intro (fun h => by cases h) (fun h => ?_)
          match h with
          | Exists.intro j' (Exists.intro hj' (And.intro hce (And.intro _ hter))) =>
            have hle := bitCost_take_le_of_le (s := s) (j1 := j') (j2 := s.length - 1)
              (by omega) (by omega)
            have hjeq := bitCost_take_inj (s := s) (j1 := j') (j2 := s.length - 1)
              (by omega) (by omega) (by omega)
            subst hjeq
            cases hter with
            | inl hc => exact False.elim (hnot1 hc)
            | inr hc => cases hc
        | false =>
          simp only [Bool.false_eq_true, ite_false, protoAction]
          exact Iff.intro (fun _ => Exists.intro (s.length - 1) (Exists.intro hlast
            (And.intro rfl (And.intro hb (Or.inr trivial))))) (fun _ => trivial)
      | d' + 2 =>
        simp only [protoAction]
        refine Iff.intro (fun h => by cases h) (fun h => ?_)
        match h with
        | Exists.intro j' (Exists.intro hj' (And.intro hce _)) =>
          have hle := bitCost_take_le_of_le (s := s) (j1 := j') (j2 := s.length - 1)
            (by omega) (by omega)
          omega
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      match d with
      | 0 =>
        simp only [protoAction]
        refine Iff.intro (fun h => by cases h) (fun h => ?_)
        match h with
        | Exists.intro j' (Exists.intro hj' (And.intro hce (And.intro hst _))) =>
          exact False.elim ((bitCost_take_gap_of_true (s := s) (j := s.length - 1) (j' := j')
            (by omega) hj' hst).1 (by omega))
      | d' + 1 =>
        simp only [protoAction]
        refine Iff.intro (fun h => by cases h) (fun h => ?_)
        match h with
        | Exists.intro j' (Exists.intro hj' (And.intro hce (And.intro hst _))) =>
          have hle := bitCost_take_le_of_le (s := s) (j1 := j') (j2 := s.length - 1)
            (by omega) (by omega)
          have hjeq := bitCost_take_inj (s := s) (j1 := j') (j2 := s.length - 1)
            (by omega) (by omega) (by omega)
          subst hjeq; rw [hb] at hst; cases hst

/-- One-step advancement of `nsSimFrom s term 0` given accurate observations at listening offsets.
-/
private theorem protoStep_nsSimFrom {S : List BitStr} {s : BitStr}
    (hpf : PrefixFree S) (hs : Membership.mem S s) (hne : 0 < s.length) (term : Bool)
    (rem : Nat) (obs : Bool)
    (hobs : forall (j : Nat) (hj : j < s.length), rem = bitCost (s.take j) -> obs = s[j]'hj) :
    protoStep S (nsSimFrom s term 0 rem) obs = nsSimFrom s term 0 (rem + 1) := by
  cases decompose_bitCost_rem hne rem with
  | inl hex =>
    match hex with
    | Exists.intro j (Exists.intro hj (Exists.intro off (And.intro hoff hrem))) =>
      have hjlt : j < s.length := by omega
      have hnotMem : Not (Membership.mem S (s.take (j + 1))) := by
        intro hmem; have := (mem_prefixFree_take_iff hpf hs (by omega)).1 hmem; omega
      rw [hrem, Nat.add_assoc, nsSimFrom_shift s term j off (by omega),
        nsSimFrom_shift s term j (off + 1) (by omega)]
      unfold nsSimFrom
      simp only [hj, dite_true]
      cases hb : s[j]'hjlt with
      | true =>
        simp only [hb, bitWeight, ite_true] at hoff
        simp only [ite_true]
        match off with
        | 0 =>
          have ho : obs = true := by have := hobs j hjlt (by omega); rw [hb] at this; exact this
          subst ho
          have happ : s.take j ++ [true] = s.take (j + 1) := by rw [take_succ_eq_append hjlt, hb]
          simp only [protoStep, happ, decide_eq_false hnotMem, Bool.false_eq_true, ite_false, ite_true]
        | 1 => simp [protoStep]
        | 2 => simp [protoStep, nsSimFrom_zero term hj]
        | _ + 3 => omega
      | false =>
        simp only [hb, bitWeight, Bool.false_eq_true, ite_false] at hoff
        simp only [Bool.false_eq_true, ite_false]
        match off with
        | 0 =>
          have ho : obs = false := by have := hobs j hjlt (by omega); rw [hb] at this; exact this
          subst ho
          have happ : s.take j ++ [false] = s.take (j + 1) := by rw [take_succ_eq_append hjlt, hb]
          simp only [protoStep, happ, decide_eq_false hnotMem, Bool.false_eq_true, ite_false,
            nsSimFrom_zero term hj]
        | _ + 1 => omega
  | inr hge =>
    have hlast : s.length - 1 < s.length := by omega
    have hnot1 : Not (s.length - 1 + 1 < s.length) := by omega
    let d := rem - bitCost (s.take (s.length - 1))
    have hrem : rem = bitCost (s.take (s.length - 1)) + d := by omega
    rw [hrem, Nat.add_assoc, nsSimFrom_shift s term (s.length - 1) d (by omega),
      nsSimFrom_shift s term (s.length - 1) (d + 1) (by omega)]
    unfold nsSimFrom
    simp only [hnot1, dite_false, hlast, dite_true]
    have hlenEq : s.length - 1 + 1 = s.length := by omega
    cases hb : s[s.length - 1]'hlast with
    | true =>
      simp only [ite_true]
      match d with
      | 0 =>
        have ho : obs = true := by have := hobs (s.length - 1) hlast (by omega); rw [hb] at this; exact this
        subst ho
        have happ : s.take (s.length - 1) ++ [true] = s := by
          have h := take_succ_eq_append hlast; rw [hlenEq, List.take_length, hb] at h; exact h.symm
        simp only [protoStep, happ, decide_eq_true hs, ite_true, Bool.true_and]
        cases term <;> rfl
      | 1 => cases term <;> simp [protoStep]
      | _ + 2 => simp [protoStep]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      match d with
      | 0 =>
        have ho : obs = false := by have := hobs (s.length - 1) hlast (by omega); rw [hb] at this; exact this
        subst ho
        have happ : s.take (s.length - 1) ++ [false] = s := by
          have h := take_succ_eq_append hlast; rw [hlenEq, List.take_length, hb] at h; exact h.symm
        simp only [protoStep, happ, decide_eq_true hs, ite_true, Bool.false_and,
          Bool.false_eq_true, ite_false]
      | _ + 1 => simp [protoStep]

/-- Exact termination round characterization of `nsSimFrom s term 0 rem` for non-empty `s`. -/
private theorem nsSimFrom_done_iff {s : BitStr} (hne : 0 < s.length) (term : Bool) (rem : Nat) :
    nsSimFrom s term 0 rem = .nsDone s <->
      bitCost (s.take (s.length - 1)) + 1 +
        (if s[s.length - 1]'(by omega) && !term then 1 else 0) <= rem := by
  cases decompose_bitCost_rem hne rem with
  | inl hex =>
    match hex with
    | Exists.intro j (Exists.intro hj (Exists.intro off (And.intro hoff hrem))) =>
      have hjlt : j < s.length := by omega
      have hsucc := bitCost_take_succ hjlt
      have hle := bitCost_take_le_of_le (s := s) (j1 := j + 1) (j2 := s.length - 1)
        (by omega) (by omega)
      have hltLast : rem < bitCost (s.take (s.length - 1)) := by omega
      rw [hrem, nsSimFrom_shift s term j off (by omega)]
      unfold nsSimFrom
      simp only [hj, dite_true]
      cases hb : s[j]'hjlt with
      | true =>
        simp only [hb, bitWeight, ite_true] at hoff
        simp only [ite_true]
        match off with
        | 0 => exact Iff.intro (fun h => by cases h) (fun h => by omega)
        | 1 => exact Iff.intro (fun h => by cases h) (fun h => by omega)
        | 2 => exact Iff.intro (fun h => by cases h) (fun h => by omega)
        | _ + 3 => omega
      | false =>
        simp only [hb, bitWeight, Bool.false_eq_true, ite_false] at hoff
        simp only [Bool.false_eq_true, ite_false]
        match off with
        | 0 => exact Iff.intro (fun h => by cases h) (fun h => by omega)
        | _ + 1 => omega
  | inr hge =>
    have hlast : s.length - 1 < s.length := by omega
    have hnot1 : Not (s.length - 1 + 1 < s.length) := by omega
    let d := rem - bitCost (s.take (s.length - 1))
    have hrem : rem = bitCost (s.take (s.length - 1)) + d := by omega
    rw [hrem, nsSimFrom_shift s term (s.length - 1) d (by omega)]
    unfold nsSimFrom
    simp only [hnot1, dite_false, hlast, dite_true]
    cases hb : s[s.length - 1]'hlast with
    | true =>
      simp only [ite_true, Bool.true_and]
      match d with
      | 0 => exact Iff.intro (fun h => by cases h) (fun h => by omega)
      | 1 =>
        cases term with
        | true =>
          simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
          exact Iff.intro (fun _ => by omega) (fun _ => trivial)
        | false =>
          simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
          exact Iff.intro (fun h => by cases h) (fun h => by omega)
      | _ + 2 =>
        cases term with
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ite_false]
          exact Iff.intro (fun _ => by omega) (fun _ => trivial)
        | false =>
          simp only [Bool.not_false, ite_true]
          exact Iff.intro (fun _ => by omega) (fun _ => trivial)
    | false =>
      simp only [Bool.false_eq_true, ite_false, Bool.false_and]
      match d with
      | 0 => exact Iff.intro (fun h => by cases h) (fun h => by omega)
      | _ + 1 => exact Iff.intro (fun _ => by omega) (fun _ => rfl)

/-- Complete global schedule for every node `v` at round `t` on a connected graph `G` with
`eccentricity G >= 1`. -/
def expectedPhase {n : Nat} (G : RadioGraph n) (s : BitStr) (v : Fin n) (t : Nat) : ProtoState :=
  let lv := level G v
  if lv = 0 then
    match t with
    | 0 => .srcR1Beep s
    | 1 => .srcR2Listen s
    | 2 => .srcR3Idle s
    | t' + 3 => srcSimFrom s 0 t'
  else
    if t < lv then .nsAsleep
    else if t = lv then .nsWakeBeep
    else if t = lv + 1 then .nsWakeListen
    else nsSimFrom s (!hasHigherNeighbor G v) 0 (t - (lv + 2))

/-- Exact characterization of when `expectedPhase G s u t` transmits a beep. -/
private theorem expectedPhase_beeps_iff {n : Nat} (G : RadioGraph n) {s : BitStr}
    (hne : 0 < s.length) (u : Fin n) (t : Nat) :
    protoAction (expectedPhase G s u t) = .transmit () <->
      if level G u = 0 then
        t = 0 \/ Exists fun j => Exists fun hj : j < s.length =>
          t = bitCost (s.take j) + 3 /\ s[j]'hj = true
      else
        t = level G u \/ Exists fun j => Exists fun hj : j < s.length =>
          t = level G u + bitCost (s.take j) + 3 /\ s[j]'hj = true /\
          (j + 1 < s.length \/ hasHigherNeighbor G u = true) := by
  unfold expectedPhase; dsimp
  by_cases hl0 : level G u = 0
  . simp only [hl0, ite_true]
    match t with
    | 0 => exact Iff.intro (fun _ => Or.inl rfl) (fun _ => rfl)
    | 1 =>
      refine Iff.intro (fun h => by cases h) (fun h => ?_)
      cases h with
      | inl hc => omega
      | inr hex => match hex with | Exists.intro _ (Exists.intro _ (And.intro hc _)) => omega
    | 2 =>
      refine Iff.intro (fun h => by cases h) (fun h => ?_)
      cases h with
      | inl hc => omega
      | inr hex => match hex with | Exists.intro _ (Exists.intro _ (And.intro hc _)) => omega
    | t3 + 3 =>
      rw [srcSimFrom_beeps_iff hne]
      constructor
      . intro hex
        match hex with
        | Exists.intro j (Exists.intro hj (And.intro heq hst)) =>
          exact Or.inr (Exists.intro j (Exists.intro hj (And.intro (by omega) hst)))
      . intro h
        cases h with
        | inl hc => omega
        | inr hex =>
          match hex with
          | Exists.intro j (Exists.intro hj (And.intro heq hst)) =>
            exact Exists.intro j (Exists.intro hj (And.intro (by omega) hst))
  . simp only [hl0, ite_false]
    by_cases hlt : t < level G u
    . simp only [hlt, ite_true, protoAction]
      refine Iff.intro (fun h => by cases h) (fun h => ?_)
      cases h with
      | inl hc => omega
      | inr hex => match hex with | Exists.intro _ (Exists.intro _ (And.intro hc _)) => omega
    . simp only [hlt, ite_false]
      by_cases heq : t = level G u
      . simp only [heq, ite_true, protoAction]; exact Iff.intro (fun _ => Or.inl trivial) (fun _ => trivial)
      . simp only [heq, ite_false]
        by_cases heq1 : t = level G u + 1
        . simp only [heq1, ite_true, protoAction]
          refine Iff.intro (fun h => by cases h) (fun h => ?_)
          cases h with
          | inl hc => cases hc
          | inr hex => match hex with | Exists.intro _ (Exists.intro _ (And.intro hc _)) => omega
        . simp only [heq1, ite_false, nsSimFrom_beeps_iff hne]
          constructor
          . intro hex
            match hex with
            | Exists.intro j (Exists.intro hj (And.intro hce (And.intro hst hter))) =>
              refine Or.inr (Exists.intro j (Exists.intro hj (And.intro (by omega) (And.intro hst ?_))))
              cases hter with
              | inl hjl => exact Or.inl hjl
              | inr hnb => right; cases hh : hasHigherNeighbor G u <;> (try rfl); rw [hh] at hnb; cases hnb
          . intro h
            cases h with
            | inl hc => cases hc
            | inr hex =>
              match hex with
              | Exists.intro j (Exists.intro hj (And.intro hce (And.intro hst hter))) =>
                refine Exists.intro j (Exists.intro hj (And.intro (by omega) (And.intro hst ?_)))
                cases hter with
                | inl hjl => exact Or.inl hjl
                | inr hh => exact Or.inr (by simp [hh])

/-- Master synchronization theorem: on every connected graph `G` with `eccentricity G >= 1`, for
every prefix-free codebook `S` containing non-empty `s`, the execution of Algorithms 1 and 2 equals
`expectedPhase G s v t` at every node `v` and every round `t`. -/
theorem beepingRun_eq_expected {n : Nat} {G : RadioGraph n} (hC : Connected G)
    (hD : 1 <= eccentricity G) {S : List BitStr} (hpf : PrefixFree S) {s : BitStr}
    (hs : Membership.mem S s) (hne : 0 < s.length) :
    forall (t : Nat) (v : Fin n),
      beepingRun G (beepingStringAlgo S) s t v = expectedPhase G s v t := by
  have hnotEmptyMem : Not (Membership.mem S []) := by
    intro hmem; have heq := hpf [] s hmem hs (Exists.intro s rfl); subst heq; cases hne
  intro t
  induction t with
  | zero =>
    intro v
    unfold beepingRun beepingStringAlgo expectedPhase; dsimp
    by_cases hv : v = G.source
    . subst hv; simp [level_source hC]
    . have hlv : Not (level G v = 0) := fun h0 => hv ((level_eq_zero_iff hC v).1 h0)
      have hpos : 0 < level G v := by omega
      simp [hv, hlv, hpos]
  | succ t ih =>
    intro v
    have hprev : beepingRun G (beepingStringAlgo S) s t = fun u => expectedPhase G s u t :=
      funext ih
    rw [beepingRun, hprev]
    dsimp only [beepingStringAlgo]
    generalize hacts : (fun u : Fin n => protoAction (expectedPhase G s u t)) = acts
    have hact_eq : forall u : Fin n, acts u = protoAction (expectedPhase G s u t) := fun u => by
      rw [<- hacts]
    by_cases hlv0 : level G v = 0
    . cases t with
      | zero => simp [expectedPhase, hlv0, protoStep]
      | succ t1 =>
        cases t1 with
        | zero =>
          have hobs : beepChannelObs G acts v = true := by
            match exists_node_at_level hC hD with
            | Exists.intro u hu =>
              match exists_prev_level_neighbor hC hu with
              | Exists.intro w (And.intro hwu hlw) =>
                have hwv : w = v :=
                  ((level_eq_zero_iff hC w).1 hlw).trans ((level_eq_zero_iff hC v).1 hlv0).symm
                subst hwv
                refine (beepChannelObs_iff G acts w).2
                  (Exists.intro u (And.intro (by rw [G.symm]; exact hwu) (Exists.intro () ?_)))
                rw [hact_eq u, expectedPhase_beeps_iff G hne]
                simp [hu]
          simp only [expectedPhase, hlv0, ite_true, protoAction, hobs, protoStep]
        | succ t2 =>
          cases t2 with
          | zero => simp [expectedPhase, hlv0, protoStep, srcSimFrom_zero]
          | succ t3 =>
            simp only [expectedPhase, hlv0, ite_true]
            exact protoStep_srcSimFrom S hne _ t3
    . by_cases hlt : t + 1 < level G v
      . have htlt : t < level G v := by omega
        have hobs : beepChannelObs G acts v = false := by
          cases hb : beepChannelObs G acts v with
          | false => rfl
          | true =>
            match (beepChannelObs_iff G acts v).1 hb with
            | Exists.intro u (And.intro hadj (Exists.intro _ ha)) =>
              rw [hact_eq u] at ha
              have hlu : level G v <= level G u + 1 := adj_level_le hC hadj
              have hbp := (expectedPhase_beeps_iff G hne u t).1 ha
              by_cases hu0 : level G u = 0
              . omega
              . simp only [hu0, ite_false] at hbp
                cases hbp with
                | inl heq => omega
                | inr hex => match hex with | Exists.intro _ (Exists.intro _ (And.intro heq _)) => omega
        simp only [expectedPhase, hlv0, ite_false, htlt, hlt, ite_true, protoAction, hobs,
          protoStep, Bool.false_eq_true]
      . by_cases heq1 : t + 1 = level G v
        . have htlt : t < level G v := by omega
          have hobs : beepChannelObs G acts v = true := by
            match exists_prev_level_neighbor hC (v := v) (l := t) (by omega) with
            | Exists.intro u (And.intro hadj hlu) =>
              refine (beepChannelObs_iff G acts v).2
                (Exists.intro u (And.intro hadj (Exists.intro () ?_)))
              rw [hact_eq u, expectedPhase_beeps_iff G hne]
              by_cases hu0 : level G u = 0
              . simp [hu0]; omega
              . simp only [hu0, ite_false]; exact Or.inl hlu.symm
          have hnotlt : Not (t + 1 < level G v) := by omega
          simp only [expectedPhase, hlv0, ite_false, htlt, hnotlt, ite_true, protoAction, hobs,
            protoStep]
          simp [heq1]
        . by_cases heq2 : t = level G v
          . subst heq2
            have h1 : Not (level G v < level G v) := by omega
            have h2 : Not (level G v + 1 < level G v) := by omega
            have h3 : Not (level G v + 1 = level G v) := by omega
            simp only [expectedPhase, hlv0, ite_false, h1, ite_true, h2, h3, protoStep]
          . by_cases heq3 : t = level G v + 1
            . have hobs : beepChannelObs G acts v = hasHigherNeighbor G v := by
                cases hh : hasHigherNeighbor G v with
                | true =>
                  match (hasHigherNeighbor_iff G v).1 hh with
                  | Exists.intro u (And.intro hadj hlu) =>
                    refine (beepChannelObs_iff G acts v).2
                      (Exists.intro u (And.intro (by rw [G.symm]; exact hadj) (Exists.intro () ?_)))
                    rw [hact_eq u, expectedPhase_beeps_iff G hne]
                    have hu0 : Not (level G u = 0) := by omega
                    simp [hu0]; exact Or.inl (by omega)
                | false =>
                  cases hb : beepChannelObs G acts v with
                  | false => rfl
                  | true =>
                    match (beepChannelObs_iff G acts v).1 hb with
                    | Exists.intro u (And.intro hadj (Exists.intro _ ha)) =>
                      rw [hact_eq u] at ha
                      have hlu1 : level G u <= level G v + 1 := adj_level_le hC (by rw [G.symm]; exact hadj)
                      have hlu2 : level G v <= level G u + 1 := adj_level_le hC hadj
                      have hbp := (expectedPhase_beeps_iff G hne u t).1 ha
                      by_cases hu0 : level G u = 0
                      . simp only [hu0, ite_true] at hbp
                        cases hbp with
                        | inl hc => omega
                        | inr hex => match hex with | Exists.intro _ (Exists.intro _ (And.intro hc _)) => omega
                      . simp only [hu0, ite_false] at hbp
                        cases hbp with
                        | inl hteq =>
                          have ht := (hasHigherNeighbor_iff G v).2
                            (Exists.intro u (And.intro (by rw [G.symm]; exact hadj) (by omega)))
                          rw [ht] at hh; cases hh
                        | inr hex => match hex with | Exists.intro _ (Exists.intro _ (And.intro hc _)) => omega
              have hlt1 : Not (level G v + 1 < level G v) := by omega
              have hne1 : Not (level G v + 1 = level G v) := by omega
              have hlt2 : Not (level G v + 1 + 1 < level G v) := by omega
              have hne2 : Not (level G v + 1 + 1 = level G v) := by omega
              have hne3 : Not (level G v + 1 + 1 = level G v + 1) := by omega
              have hsub : level G v + 1 + 1 - (level G v + 2) = 0 := by omega
              rw [heq3]
              simp only [expectedPhase, hlv0, ite_false, hlt1, hne1, ite_true, hlt2, hne2, hne3,
                hsub, protoAction, protoStep, hobs, decide_eq_false hnotEmptyMem,
                Bool.false_eq_true, nsSimFrom_zero (!hasHigherNeighbor G v) hne]
              rfl
            . have hge : level G v + 2 <= t := by omega
              have hn1 : Not (t < level G v) := by omega
              have hn2 : Not (t = level G v) := by omega
              have hn3 : Not (t = level G v + 1) := by omega
              have hn4 : Not (t + 1 < level G v) := by omega
              have hn5 : Not (t + 1 = level G v) := by omega
              have hn6 : Not (t + 1 = level G v + 1) := by omega
              have hsub : t + 1 - (level G v + 2) = (t - (level G v + 2)) + 1 := by omega
              simp only [expectedPhase, hlv0, ite_false, hn1, hn2, hn3, hn4, hn5, hn6, hsub]
              apply protoStep_nsSimFrom hpf hs hne (!hasHigherNeighbor G v) (t - (level G v + 2))
              intro j hj hrem
              have htEq : t = level G v + bitCost (s.take j) + 2 := by omega
              have hact : protoAction (nsSimFrom s (!hasHigherNeighbor G v) 0 (t - (level G v + 2))) =
                  .listen := by
                rw [hrem]
                have hsft := nsSimFrom_shift s (!hasHigherNeighbor G v) j 0 (by omega)
                simp only [Nat.add_zero] at hsft
                rw [hsft, nsSimFrom_zero _ hj]; rfl
              simp only [hact]
              cases hsj : s[j]'hj with
              | true =>
                match exists_prev_level_neighbor hC (v := v) (l := level G v - 1) (by omega) with
                | Exists.intro u (And.intro hadj hlu) =>
                  refine (beepChannelObs_iff G acts v).2
                    (Exists.intro u (And.intro hadj (Exists.intro () ?_)))
                  rw [hact_eq u, expectedPhase_beeps_iff G hne]
                  by_cases hu0 : level G u = 0
                  . simp only [hu0, ite_true]
                    exact Or.inr (Exists.intro j (Exists.intro hj (And.intro (by omega) hsj)))
                  . simp only [hu0, ite_false]
                    have hhn : hasHigherNeighbor G u = true :=
                      (hasHigherNeighbor_iff G u).2 (Exists.intro v (And.intro hadj (by omega)))
                    exact Or.inr (Exists.intro j (Exists.intro hj
                      (And.intro (by omega) (And.intro hsj (Or.inr hhn)))))
              | false =>
                cases hb : beepChannelObs G acts v with
                | false => rfl
                | true =>
                  match (beepChannelObs_iff G acts v).1 hb with
                  | Exists.intro u (And.intro hadj (Exists.intro _ ha)) =>
                    rw [hact_eq u] at ha
                    have hlu1 : level G u <= level G v + 1 := adj_level_le hC (by rw [G.symm]; exact hadj)
                    have hlu2 : level G v <= level G u + 1 := adj_level_le hC hadj
                    have hbp := (expectedPhase_beeps_iff G hne u t).1 ha
                    by_cases hu0 : level G u = 0
                    . simp only [hu0, ite_true] at hbp
                      cases hbp with
                      | inl hc => omega
                      | inr hex =>
                        match hex with
                        | Exists.intro j' (Exists.intro hj' (And.intro hce hst)) =>
                          have hjeq := bitCost_take_inj (s := s) (j1 := j) (j2 := j')
                            (by omega) (by omega) (by omega)
                          subst hjeq; rw [hsj] at hst; cases hst
                    . simp only [hu0, ite_false] at hbp
                      cases hbp with
                      | inl hc => omega
                      | inr hex =>
                        match hex with
                        | Exists.intro j' (Exists.intro hj' (And.intro hce (And.intro hst _))) =>
                          by_cases hcase1 : level G u + 1 = level G v
                          . have hjeq := bitCost_take_inj (s := s) (j1 := j) (j2 := j')
                              (by omega) (by omega) (by omega)
                            subst hjeq; rw [hsj] at hst; cases hst
                          . by_cases hcase2 : level G u = level G v
                            . exact False.elim ((bitCost_take_gap_of_true (s := s) (j := j) (j' := j')
                                (by omega) hj' hst).1 (by omega))
                            . exact False.elim ((bitCost_take_gap_of_true (s := s) (j := j) (j' := j')
                                (by omega) hj' hst).2 (by omega))

/-- **Observation 4.1 (Nanahji 2022):** When `eccentricity G >= 1`, for every `0 <= i < |s|`, the
source node beeps at round `4 + C(pre_i(s))` iff `s[i] = true`, and terminates at exact round
`3 + C(pre_{|s|-1}(s)) + s_{|s|}`. -/
theorem observation4_1_source_schedule {n : Nat} {G : RadioGraph n} (hC : Connected G)
    (hD : 1 <= eccentricity G) {S : List BitStr} (hpf : PrefixFree S) {s : BitStr}
    (hs : Membership.mem S s) (hne : 0 < s.length) :
    (forall (i : Nat) (hi : i < s.length),
      protoAction (beepingRun G (beepingStringAlgo S) s (3 + bitCost (s.take i)) G.source) =
        .transmit () <-> s[i]'hi = true) /\
    (forall t : Nat,
      protoIsTerminated (beepingRun G (beepingStringAlgo S) s t G.source) = true <->
        3 + bitCost (s.take (s.length - 1)) + (if s[s.length - 1]'(by omega) then 1 else 0) <= t) := by
  constructor
  . intro i hi
    rw [beepingRun_eq_expected hC hD hpf hs hne, expectedPhase_beeps_iff G hne]
    simp only [level_source hC, ite_true]
    constructor
    . intro h
      cases h with
      | inl hc => omega
      | inr hex =>
        match hex with
        | Exists.intro j (Exists.intro hj (And.intro hce hst)) =>
          have hjeq := bitCost_take_inj (s := s) (j1 := i) (j2 := j)
            (by omega) (by omega) (by omega)
          subst hjeq; exact hst
    . intro hsi; exact Or.inr (Exists.intro i (Exists.intro hi (And.intro (by omega) hsi)))
  . intro t
    rw [beepingRun_eq_expected hC hD hpf hs hne]
    unfold expectedPhase
    simp only [level_source hC, ite_true]
    match t with
    | 0 => exact Iff.intro (fun h => by cases h) (fun h => by omega)
    | 1 => exact Iff.intro (fun h => by cases h) (fun h => by omega)
    | 2 => exact Iff.intro (fun h => by cases h) (fun h => by omega)
    | rem + 3 => rw [(srcSimFrom_terminated_iff hne rem).1]; omega

/-- **Lemma 4.3 (Nanahji 2022, with `acc_v` fix):** For every non-source node `v` at level
`1 <= l <= D` and every `0 <= j < |s|`, `v` has accumulated `pre_j(s)` at the end of round
`l + C(pre_j(s)) + 2` and appends `s[j]` at round `l + C(pre_j(s)) + 3` so `acc_v = pre_{j+1}(s)`.
-/
theorem lemma4_3_jth_bit {n : Nat} {G : RadioGraph n} (hC : Connected G)
    (hD : 1 <= eccentricity G) {S : List BitStr} (hpf : PrefixFree S) {s : BitStr}
    (hs : Membership.mem S s) (hne : 0 < s.length)
    {v : Fin n} (hlv : 1 <= level G v) {j : Nat} (hj : j < s.length) :
    protoAcc (beepingRun G (beepingStringAlgo S) s (level G v + bitCost (s.take j) + 2) v) =
      s.take j /\
    protoAcc (beepingRun G (beepingStringAlgo S) s (level G v + bitCost (s.take j) + 3) v) =
      s.take (j + 1) := by
  have hlv0 : Not (level G v = 0) := by omega
  have hbefore : beepingRun G (beepingStringAlgo S) s (level G v + bitCost (s.take j) + 2) v =
      .nsLoopListen (s.take j) (!hasHigherNeighbor G v) := by
    rw [beepingRun_eq_expected hC hD hpf hs hne]
    unfold expectedPhase; dsimp only
    have h1 : Not (level G v + bitCost (s.take j) + 2 < level G v) := by omega
    have h2 : Not (level G v + bitCost (s.take j) + 2 = level G v) := by omega
    have h3 : Not (level G v + bitCost (s.take j) + 2 = level G v + 1) := by omega
    have hsub : level G v + bitCost (s.take j) + 2 - (level G v + 2) = bitCost (s.take j) + 0 := by
      omega
    simp only [hlv0, ite_false, h1, h2, h3]
    rw [hsub, nsSimFrom_shift s _ j 0 (by omega), nsSimFrom_zero _ hj]
  have hafter : protoAcc (beepingRun G (beepingStringAlgo S) s
      (level G v + bitCost (s.take j) + 3) v) = s.take (j + 1) := by
    rw [beepingRun_eq_expected hC hD hpf hs hne]
    unfold expectedPhase; dsimp only
    have h1 : Not (level G v + bitCost (s.take j) + 3 < level G v) := by omega
    have h2 : Not (level G v + bitCost (s.take j) + 3 = level G v) := by omega
    have h3 : Not (level G v + bitCost (s.take j) + 3 = level G v + 1) := by omega
    have hsub : level G v + bitCost (s.take j) + 3 - (level G v + 2) = bitCost (s.take j) + 1 := by
      omega
    simp only [hlv0, ite_false, h1, h2, h3]
    rw [hsub, nsSimFrom_shift s _ j 1 (by omega)]
    unfold nsSimFrom
    by_cases h1j : j + 1 < s.length
    . simp only [h1j, dite_true]
      cases s[j]'hj <;> simp [protoAcc, nsSimFrom_zero _ h1j]
    . have hlenEq : j + 1 = s.length := by omega
      simp only [h1j, dite_false, hj, dite_true]
      rw [hlenEq, List.take_length]
      cases s[j]'hj with
      | true => cases !hasHigherNeighbor G v <;> rfl
      | false => rfl
  exact And.intro (by rw [hbefore]; rfl) hafter

/-- **Lemma 4.2 (Nanahji 2022):** Special case `j = 0` of Lemma 4.3: every non-source node `v` at
level `1 <= l <= D` appends `s[0]` at round `l + 3`. -/
theorem lemma4_2_first_bit {n : Nat} {G : RadioGraph n} (hC : Connected G)
    (hD : 1 <= eccentricity G) {S : List BitStr} (hpf : PrefixFree S) {s : BitStr}
    (hs : Membership.mem S s) (hne : 0 < s.length)
    {v : Fin n} (hlv : 1 <= level G v) :
    protoAcc (beepingRun G (beepingStringAlgo S) s (level G v + 3) v) = [s[0]'hne] := by
  have h := (lemma4_3_jth_bit hC hD hpf hs hne hlv (j := 0) hne).2
  simpa [bitCost, take_succ_eq_append hne] using h

/-- **Lemma 4.4 (Nanahji 2022, repaired `pre_{|s|-1}(s)` and `terminal_v`):** Every non-source node
`v` at level `1 <= l <= D` learns `s` at round `l + C(pre_{|s|-1}(s)) + 3`, terminates at round
`l + C(pre_{|s|-1}(s)) + 3` if `terminal_v = true` (`hasHigherNeighbor G v = false`), and
terminates at round `l + C(pre_{|s|-1}(s)) + 3 + s_{|s|}` if `terminal_v = false`. -/
theorem lemma4_4_termination_round {n : Nat} {G : RadioGraph n} (hC : Connected G)
    (hD : 1 <= eccentricity G) {S : List BitStr} (hpf : PrefixFree S) {s : BitStr}
    (hs : Membership.mem S s) (hne : 0 < s.length)
    {v : Fin n} (hlv : 1 <= level G v) :
    protoAcc (beepingRun G (beepingStringAlgo S) s
      (level G v + bitCost (s.take (s.length - 1)) + 3) v) = s /\
    (forall t : Nat,
      (beepingRun G (beepingStringAlgo S) s t v = .nsDone s) <->
        level G v + bitCost (s.take (s.length - 1)) + 3 +
          (if s[s.length - 1]'(by omega) && hasHigherNeighbor G v then 1 else 0) <= t) := by
  constructor
  . have h := (lemma4_3_jth_bit hC hD hpf hs hne hlv (j := s.length - 1) (by omega)).2
    have heq : s.length - 1 + 1 = s.length := by omega
    rw [heq, List.take_length] at h; exact h
  . intro t
    rw [beepingRun_eq_expected hC hD hpf hs hne]
    unfold expectedPhase; dsimp only
    have hlv0 : Not (level G v = 0) := by omega
    simp only [hlv0, ite_false]
    by_cases h1 : t < level G v
    . simp only [h1, ite_true]; exact Iff.intro (fun h => by cases h) (fun h => by omega)
    . simp only [h1, ite_false]
      by_cases h2 : t = level G v
      . simp only [h2, ite_true]; exact Iff.intro (fun h => by cases h) (fun h => by omega)
      . simp only [h2, ite_false]
        by_cases h3 : t = level G v + 1
        . simp only [h3, ite_true]; exact Iff.intro (fun h => by cases h) (fun h => by omega)
        . simp only [h3, ite_false]
          change (nsSimFrom s (!hasHigherNeighbor G v) 0 (t - (level G v + 2)) = .nsDone s) <-> _
          rw [nsSimFrom_done_iff hne, Bool.not_not]
          cases s[s.length - 1]'(by omega) && hasHigherNeighbor G v <;>
            (simp only [ite_true, Bool.false_eq_true, ite_false]; constructor <;> intro h <;> omega)

/-- Single-node edge case (`D = 0`): when `eccentricity G = 0`, the unique source node terminates
with output `s` at round `2`. -/
theorem alg_eccentricity_zero_terminates_round_2 {n : Nat} {G : RadioGraph n} (hC : Connected G)
    (hD0 : eccentricity G = 0) (S : List BitStr) (s : BitStr) :
    forall t : Nat, 2 <= t -> BeepingSolvesIn G (beepingStringAlgo S) s t := by
  have hall : forall v : Fin n, v = G.source := (eccentricity_eq_zero_iff hC).1 hD0
  have hobs1 : beepChannelObs G (fun u => protoAction (beepingRun G (beepingStringAlgo S) s 1 u))
      G.source = false := by
    cases hb : beepChannelObs G
        (fun u => protoAction (beepingRun G (beepingStringAlgo S) s 1 u)) G.source with
    | false => rfl
    | true =>
      match (beepChannelObs_iff _ _ _).1 hb with
      | Exists.intro u (And.intro hadj _) =>
        have hus := hall u; subst hus; rw [G.irrefl] at hadj; cases hadj
  have hr1 : beepingRun G (beepingStringAlgo S) s 1 G.source = .srcR2Listen s := by
    simp [beepingRun, beepingStringAlgo, protoAction, protoStep]
  have hr2 : beepingRun G (beepingStringAlgo S) s 2 G.source = .srcDone s := by
    rw [show (2 : Nat) = 1 + 1 from rfl, beepingRun]
    dsimp only
    rw [hr1]
    change protoStep S (.srcR2Listen s) (beepChannelObs G
      (fun u => protoAction (beepingRun G (beepingStringAlgo S) s 1 u)) G.source) = .srcDone s
    rw [hobs1]; rfl
  have hstay : forall k : Nat, beepingRun G (beepingStringAlgo S) s (2 + k) G.source = .srcDone s := by
    intro k
    induction k with
    | zero => exact hr2
    | succ k ih =>
      rw [show 2 + (k + 1) = (2 + k) + 1 by omega, beepingRun]
      dsimp only
      rw [ih]; rfl
  intro t ht v
  rw [hall v, show t = 2 + (t - 2) by omega, hstay (t - 2)]; exact And.intro rfl rfl

/-- String-level broadcast upper bound: for any connected `G` (`D >= 1`) and prefix-free `S` with
non-empty `s in S`, every node terminates with output `s` by round `D + C(pre_{|s|-1}(s)) + 3`. -/
theorem beepingStringAlgo_solves_in {n : Nat} {G : RadioGraph n} (hC : Connected G)
    (hD : 1 <= eccentricity G) {S : List BitStr} (hpf : PrefixFree S) {s : BitStr}
    (hs : Membership.mem S s) (hne : 0 < s.length) :
    BeepingSolvesIn G (beepingStringAlgo S) s
      (eccentricity G + bitCost (s.take (s.length - 1)) + 3) := by
  intro v
  by_cases hvs : v = G.source
  . subst hvs
    have hdone : beepingRun G (beepingStringAlgo S) s
        (eccentricity G + bitCost (s.take (s.length - 1)) + 3) G.source = .srcDone s := by
      rw [beepingRun_eq_expected hC hD hpf hs hne]
      unfold expectedPhase; dsimp only
      simp only [level_source hC, ite_true]
      apply (srcSimFrom_terminated_iff hne _).2
      apply (srcSimFrom_terminated_iff hne _).1.2
      cases s[s.length - 1]'(by omega) <;> simp <;> omega
    rw [hdone]; exact And.intro rfl rfl
  . have hlv : 1 <= level G v := by
      have hne0 : Not (level G v = 0) := fun h0 => hvs ((level_eq_zero_iff hC v).1 h0)
      omega
    have hleD : level G v <= eccentricity G := level_le_eccentricity G v
    have hge : level G v + bitCost (s.take (s.length - 1)) + 3 +
        (if s[s.length - 1]'(by omega) && hasHigherNeighbor G v then 1 else 0) <=
        eccentricity G + bitCost (s.take (s.length - 1)) + 3 := by
      by_cases hmax : level G v = eccentricity G
      . rw [hasHigherNeighbor_of_eccentricity G hmax]; simp [hmax]
      . cases s[s.length - 1]'(by omega) <;> cases hasHigherNeighbor G v <;> simp <;> omega
    have hdone := ((lemma4_4_termination_round hC hD hpf hs hne hlv).2 _).2 hge
    rw [hdone]; exact And.intro rfl rfl

/-- **Theorem 4.7 (Nanahji 2022):** For all `m >= 2`, `r = minNarayanaRounds m >= 3`, every
connected network `G` of source eccentricity `D = eccentricity G` (covering both `D >= 1` and
`D = 0`), and every message `mu : Fin m`, the deterministic beeping-model algorithm
`nanahjiBeepingAlgo m` broadcasts `mu` to all nodes within `D + r <= D + 2 * clog2 m + 2` rounds.
-/
theorem theorem4_7_beeping_upper_bound {n m : Nat} (hm : 2 <= m)
    {G : RadioGraph n} (hC : Connected G) (mu : Fin m) :
    BeepingSolvesIn G (nanahjiBeepingAlgo m) mu (eccentricity G + minNarayanaRounds m) /\
    eccentricity G + minNarayanaRounds m <= eccentricity G + 2 * clog2 m + 2 := by
  have hr3 : 3 <= minNarayanaRounds m := minNarayanaRounds_ge_three hm
  have hlog : minNarayanaRounds m <= 2 * clog2 m + 2 := minNarayanaRounds_le_two_clog2_add_two m
  refine And.intro ?_ (by omega)
  let r := minNarayanaRounds m
  let S := narayanaCode r
  let s := encodeMsg m mu
  have hpf : PrefixFree S := lemma4_5_narayanaCode_prefixFree r
  have hs : Membership.mem S s := encodeMsg_mem m mu
  have hne : 0 < s.length := narayanaCode_nonempty_words r s hs
  have hcost : bitCost (s.take (s.length - 1)) <= r - 3 := lemma4_6_narayanaCode_cost r hr3 s hs
  by_cases hD0 : eccentricity G = 0
  . have hsol := alg_eccentricity_zero_terminates_round_2 hC hD0 S s (eccentricity G + r) (by omega)
    intro v; rw [nanahjiBeepingAlgo_run_eq]; have hv := hsol v
    refine And.intro hv.1 ?_; simp only [nanahjiBeepingAlgo]
    have hout : protoOutput (beepingRun G (beepingStringAlgo S) s (eccentricity G + r) v) = some s := hv.2
    rw [hout]; exact decodeMsg_encodeMsg m mu
  . have hD1 : 1 <= eccentricity G := by omega
    have hsol0 := beepingStringAlgo_solves_in hC hD1 hpf hs hne
    let T0 := eccentricity G + bitCost (s.take (s.length - 1)) + 3
    have hdoneStay : forall (k : Nat) (v : Fin n),
        (beepingRun G (beepingStringAlgo S) s T0 v = .srcDone s \/
         beepingRun G (beepingStringAlgo S) s T0 v = .nsDone s) ->
        beepingRun G (beepingStringAlgo S) s (T0 + k) v =
          beepingRun G (beepingStringAlgo S) s T0 v := by
      intro k; induction k with
      | zero => intro v _; rfl
      | succ k ih =>
        intro v hd; have heq := ih v hd
        rw [show T0 + (k + 1) = (T0 + k) + 1 by omega, beepingRun]
        dsimp only
        rw [heq]
        cases hd with | inl h => rw [h]; rfl | inr h => rw [h]; rfl
    intro v; rw [nanahjiBeepingAlgo_run_eq]; have hv0 := hsol0 v
    have hdoneV : beepingRun G (beepingStringAlgo S) s T0 v = .srcDone s \/
        beepingRun G (beepingStringAlgo S) s T0 v = .nsDone s := by
      cases hst : beepingRun G (beepingStringAlgo S) s T0 v <;>
        (rw [hst] at hv0; simp [beepingStringAlgo, protoIsTerminated, protoOutput] at hv0)
      . left; subst hv0; rfl
      . right; subst hv0; rfl
    rw [show eccentricity G + r = T0 + (eccentricity G + r - T0) by dsimp [T0]; omega,
      hdoneStay _ v hdoneV]
    refine And.intro hv0.1 ?_; simp only [nanahjiBeepingAlgo]
    have hout : protoOutput (beepingRun G (beepingStringAlgo S) s T0 v) = some s := hv0.2
    rw [hout]; exact decodeMsg_encodeMsg m mu

end PipeliningProof

/-! ## Section 3: Sharpness, Guard-Necessity, and Non-Bipartite Controls -/

section ControlsAndWitnesses

/-- Concrete 1-node graph (`D = 0`). -/
def graphK1 : RadioGraph 1 where
  adj := fun _ _ => false
  source := Fin.mk 0 (by omega)
  symm := fun _ _ => rfl
  irrefl := fun _ => rfl

/-- Concrete 2-node edge graph `K_2` (`D = 1`). -/
def graphK2 : RadioGraph 2 where
  adj := fun u v => decide (Not (u = v))
  source := Fin.mk 0 (by omega)
  symm := by decide
  irrefl := by decide

/-- Concrete 3-node path `P_3` (`0 - 1 - 2`, `D = 2`). -/
def graphP3 : RadioGraph 3 where
  adj := fun u v =>
    (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 0) ||
    (u.val == 1 && v.val == 2) || (u.val == 2 && v.val == 1)
  source := Fin.mk 0 (by omega)
  symm := by decide
  irrefl := by decide

/-- Concrete 4-node non-bipartite graph `TriTail` (`0 - 1`, `0 - 2`, `1 - 2`, `2 - 3`, `D = 2`):
vertices `1` and `2` both lie at level `1`, are adjacent to each other, and have OPPOSITE
`terminal` flags (`terminal_1 = true`, `terminal_2 = false`). -/
def graphTriTail : RadioGraph 4 where
  adj := fun u v =>
    (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 0) ||
    (u.val == 0 && v.val == 2) || (u.val == 2 && v.val == 0) ||
    (u.val == 1 && v.val == 2) || (u.val == 2 && v.val == 1) ||
    (u.val == 2 && v.val == 3) || (u.val == 3 && v.val == 2)
  source := Fin.mk 0 (by omega)
  symm := by decide
  irrefl := by decide

/-- **Control `[NC-F1-1]` (`m >= 2` sharpness):** At `m = 1`, `r(1) = 0`, yet on `K_2` (`D = 1`),
`nanahjiBeepingAlgo 1` has NOT terminated at round `D + r(1) = 1` (requiring `D + 3 = 4 > D + 0`).
-/
theorem witness_m_eq_one_exceeds_D_plus_r1 :
    eccentricity graphK2 = 1 /\
    minNarayanaRounds 1 = 0 /\
    Not (BeepingSolvesIn graphK2 (nanahjiBeepingAlgo 1) (Fin.mk 0 (by omega))
      (eccentricity graphK2 + minNarayanaRounds 1)) /\
    BeepingSolvesIn graphK2 (nanahjiBeepingAlgo 1) (Fin.mk 0 (by omega)) 4 := by
  refine And.intro (by decide) (And.intro (by decide)
    (And.intro ?_ (by unfold BeepingSolvesIn; decide)))
  intro hsol
  have hv := (hsol (Fin.mk 1 (by omega))).1
  have hf : (nanahjiBeepingAlgo 1).isTerminated
      (beepingRun graphK2 (nanahjiBeepingAlgo 1) (Fin.mk 0 (by omega)) 1 (Fin.mk 1 (by omega))) =
      false := by decide
  change (nanahjiBeepingAlgo 1).isTerminated
      (beepingRun graphK2 (nanahjiBeepingAlgo 1) (Fin.mk 0 (by omega)) 1 (Fin.mk 1 (by omega))) =
      true at hv
  rw [hf] at hv; cases hv

/-- **Control `[NC-F1-2]` (`D = 0` witness):** On the 1-node graph `graphK1` (`D = 0`),
`nanahjiBeepingAlgo 2` is not yet terminated at round `1` and solves broadcast at exact round `2`
(`<= 0 + r(2) = 3`). -/
theorem witness_D_eq_zero_round_2 :
    eccentricity graphK1 = 0 /\
    Not (BeepingSolvesIn graphK1 (nanahjiBeepingAlgo 2) (Fin.mk 0 (by omega)) 1) /\
    BeepingSolvesIn graphK1 (nanahjiBeepingAlgo 2) (Fin.mk 0 (by omega)) 2 := by
  refine And.intro (by decide) (And.intro ?_ (by unfold BeepingSolvesIn; decide))
  intro hsol
  have hv := (hsol (Fin.mk 0 (by omega))).1
  have hf : (nanahjiBeepingAlgo 2).isTerminated
      (beepingRun graphK1 (nanahjiBeepingAlgo 2) (Fin.mk 0 (by omega)) 1 (Fin.mk 0 (by omega))) =
      false := by decide
  rw [hf] at hv; cases hv

/-- Mutated `protoStep` dropping Algorithm 1 Line 4's `Idle` round (jumps directly from
`srcR2Listen` to `sourceNextAfterStep s 0`). -/
def protoStepDropAlg1Idle (S : List BitStr) (st : ProtoState) (obs : Bool) : ProtoState :=
  match st with
  | .srcR2Listen s => if obs then sourceNextAfterStep s 0 else .srcDone s
  | other => protoStep S other obs

/-- **Control `[NC-F1-4]` (Algorithm 1 Line 4 `Idle` guard necessity):** Omitting Line 4's `Idle`
causes source's bit `1` beep on `s = [true]` to collide with level-1's `wakeListen` in round 3,
so vertex `1` in `K_2` decodes `[false]` instead of `[true]`. -/
theorem witness_drop_alg1_line4_idle_corrupts :
    let badAlgo : BeepingAlgo BitStr :=
      { (beepingStringAlgo (narayanaCode 3)) with step := protoStepDropAlg1Idle (narayanaCode 3) }
    protoOutput (beepingRun graphK2 badAlgo [true] 5 (Fin.mk 1 (by omega))) = some [false] := by
  decide

/-- Mutated `protoStep` dropping Algorithm 2 Line 11's `Idle` round (transitions directly from
`nsRelayBeep` to `nsLoopListen`). -/
def protoStepDropAlg2Idle (S : List BitStr) (st : ProtoState) (obs : Bool) : ProtoState :=
  match st with
  | .nsRelayBeep acc term => .nsLoopListen acc term
  | other => protoStep S other obs

/-- **Control `[NC-F1-3a]` (Algorithm 2 Line 11 `Idle` guard necessity):** Omitting Line 11's `Idle`
causes echo corruption on `P_3` with codebook `S = [[false], [true, false], [true, true]]`:
vertex `1` hears vertex `2`'s relay beep on round 6 and decodes `[true, true]` instead of
`[true, false]`. -/
theorem witness_drop_alg2_line11_idle_echo_corrupts :
    let S : List BitStr := [[false], [true, false], [true, true]]
    let badAlgo : BeepingAlgo BitStr :=
      { (beepingStringAlgo S) with step := protoStepDropAlg2Idle S }
    protoOutput (beepingRun graphP3 badAlgo [true, false] 8 (Fin.mk 1 (by omega))) =
      some [true, true] := by
  decide

/-- Mutated `protoStep` dropping Algorithm 2 Line 12's `terminal_v = false` final beep (terminates
immediately on final `1`-bit even when `terminal_v = false`). -/
def protoStepDropAlg2FinalBeep (S : List BitStr) (st : ProtoState) (obs : Bool) : ProtoState :=
  match st with
  | .nsLoopListen acc term =>
    let acc' := acc ++ [obs]
    if decide (Membership.mem S acc') then .nsDone acc'
    else if obs then .nsRelayBeep acc' term else .nsLoopListen acc' term
  | other => protoStep S other obs

/-- **Control `[NC-F1-3b]` (Algorithm 2 Line 12 `terminal_v` guard necessity):** Skipping the final
beep when `terminal_v = false` prevents level-2 vertex `2` in `P_3` from receiving `[true]`,
causing it to decode `[false]` instead. -/
theorem witness_drop_alg2_line12_terminal_fails :
    let badAlgo : BeepingAlgo BitStr :=
      { (beepingStringAlgo (narayanaCode 3)) with
        step := protoStepDropAlg2FinalBeep (narayanaCode 3) }
    protoOutput (beepingRun graphP3 badAlgo [true] 6 (Fin.mk 2 (by omega))) = some [false] := by
  decide

/-- **Non-bipartite mixed-`terminal` stress test (`TriTail`):** On `graphTriTail` (`D = 2`),
adjacent level-1 nodes `1` (`terminal = true`) and `2` (`terminal = false`) have opposite
`terminal` flags and share an edge, yet `nanahjiBeepingAlgo 4` (`r(4) = 5`) broadcasts every
message `mu : Fin 4` cleanly within `D + r(4) = 7` rounds. -/
theorem witness_tritail_mixed_terminal :
    eccentricity graphTriTail = 2 /\
    level graphTriTail (Fin.mk 1 (by omega)) = 1 /\
    level graphTriTail (Fin.mk 2 (by omega)) = 1 /\
    graphTriTail.adj (Fin.mk 1 (by omega)) (Fin.mk 2 (by omega)) = true /\
    hasHigherNeighbor graphTriTail (Fin.mk 1 (by omega)) = false /\
    hasHigherNeighbor graphTriTail (Fin.mk 2 (by omega)) = true /\
    forall mu : Fin 4, BeepingSolvesIn graphTriTail (nanahjiBeepingAlgo 4) mu 7 := by
  unfold BeepingSolvesIn
  decide

end ControlsAndWitnesses

end PNP.Nanahji22
