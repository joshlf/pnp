/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Nanahji22UpperBoundAlgorithmTheorem

/-!
# Exact Collision-Detection Broadcast Lower Bound (Nanahji 2022, Section 5)

Formalizes the complete Section 5 lower-bound proof of Koko Nanahji (*"Exactly Optimal
Deterministic Radio Broadcasting with Collision Detection"*, SIROCCO 2022, LNCS 13298 /
`arXiv:2202.06375v1`), proving that even in the strengthened radio broadcast model with collision
detection, arbitrary message payloads, and per-node knowledge of level and final-level status,
every deterministic broadcast algorithm for `m >= 2` messages requires at least `D + r(m)` rounds
on some layered bipartite network `E_D` (`D >= 12`), matching Theorem 4.7 to `+0` additive rounds.

## Main Contents

1. **Wake-Up Propagation, Independence, and Locality (`Section 1`, Section 5.1):**
   - Builds over `edGraph` / `levelExec` / `cdRun_edGraph_eq_levelExec` from
     `PNP.Nanahji22BroadcastModelCore`.
   - **Observations 5.2-5.3**, **Lemma 5.4**, **Corollary 5.5**, repaired **Lemma 5.6** (with
     explicit `2 <= l <= D` guard plus `counterexample_lemma5_6_fails_at_level_1`),
     **Lemma 5.7**, **Corollary 5.8**, **Lemma 5.9**, and **Lemmas 5.14-5.15**.
2. **Property `P(k)` and Quotient-Tuple Simulators `B'` & `A'` (`Section 2`, Sections 5.2-5.3):**
   - **Definition 5.16** (`HasPropertyPAlg`, `HasPropertyP`), constructive prefix/suffix
     simulators `stepPrefix` / `stepSuffix` (**Observations 5.10-5.13**), **Lemma 5.17**
     (`lemma5_17_listen_levels_bound`), `buildBPrime` with **Lemmas 5.18-5.20**, and
     `buildAPrime` with **Observation 5.21** and **Lemmas 5.22-5.24**.
3. **Strong Induction Refuting `P(k)` and Theorem 5.1 (`Section 3`, Section 5.4):**
   - **Lemma 5.25**, explicit `~P(3)` (`not_hasPropertyP_three`), **Lemma 5.26** via
     `GayMP24CAMPBroadcastCore.DistinctCountAtMost`, explicit `qColl != qSil` prerequisite,
     **Lemma 5.27**, explicit `~P(4)` (`not_hasPropertyP_four`), **Lemma 5.28** and explicit
     `~P(5)` (`not_hasPropertyP_five`), **Lemmas 5.29-5.30**, **Observation 5.31**,
     **Lemma 5.32**, `not_hasPropertyP`, **Theorem 5.1** (`theorem5_1_cd_lower_bound`), and
     the combined exact-optimality corollary `nanahji22_exact_round_complexity`.
-/

set_option autoImplicit false

namespace PNP.Nanahji22

open PNP.GayMP24CAMPBroadcastCore

/-! ## Section 1: Section 5.1 Wake-Up State, Cascades, and Locality Lemmas -/

section Section51

/-- **Lemma 5.6 (Nanahji 2022, repaired with explicit `2 <= l <= D` guard `[NC-F1-6]`):** When
level `l` (`2 <= l <= D`) wakes at round `t`, it wakes via `.collision` and enters
`A.wakeTrans l (decide (l = D)) .collision`, independently of `mu`. -/
theorem lemma5_6_wake_state {M : Type} (A : CDAlgo M) (D : Nat) (mu : M)
    {l t : Nat} (hl : 2 <= l) (hlD : l <= D) (hw : WakesAt A D mu l t) :
    levelExec A D mu t l = some (A.wakeTrans l (decide (l = D)) .collision) := by
  have htx := observation5_3_prev_transmits A D mu hl hlD hw
  rw [show t = (t - 1) + 1 by have := hw.1; omega]; unfold levelExec levelStepNode
  rw [eq_none_of_not_awake hw.2.1, levelObs_ge2 A D _ hl, htx]; simp

/-- Message-independence corollary of **Lemma 5.6** for `2 <= l <= D`. -/
theorem lemma5_6_wake_state_indep {M : Type} (A : CDAlgo M) (D : Nat) (mu0 mu1 : M)
    {l t0 t1 : Nat} (hl : 2 <= l) (hlD : l <= D)
    (hw0 : WakesAt A D mu0 l t0) (hw1 : WakesAt A D mu1 l t1) :
    levelExec A D mu0 t0 l = levelExec A D mu1 t1 l := by
  rw [lemma5_6_wake_state A D mu0 hl hlD hw0, lemma5_6_wake_state A D mu1 hl hlD hw1]

/-- **Control `[NC-F1-6]` (Necessity of `2 <= l` in Lemma 5.6):** At `l = 1`, nodes wake from the
unique source via `.single m`, so distinct messages produce distinct wake-up states at `l = 1`. -/
theorem counterexample_lemma5_6_fails_at_level_1 (D : Nat) (_hD : 2 <= D) :
    let A : CDAlgo Bool := {
      St := Bool, Msg := Bool, initSource := fun mu => mu,
      wakeTrans := fun _ _ obs => match obs with | .single b => b | _ => false,
      action := fun l _ st => if l = 0 then .transmit st else .listen,
      stepTransmit := fun _ _ st => st, stepListen := fun _ _ st _ => st,
      output := fun _ _ st => some st }
    WakesAt A D false 1 1 /\ WakesAt A D true 1 1 /\
      Not (levelExec A D false 1 1 = levelExec A D true 1 1) := by
  intro A; have h0 : levelExec A D false 1 1 = some false := by
    simp [A, levelExec, levelStepNode, levelObs, levelTxOpt, levelTxMsgOpt, txMsgOf]
  have h1 : levelExec A D true 1 1 = some true := by
    simp [A, levelExec, levelStepNode, levelObs, levelTxOpt, levelTxMsgOpt, txMsgOf]
  exact And.intro (And.intro (Nat.le_refl 1) (And.intro (not_awake_zero A D false (Nat.le_refl 1))
      (by unfold AwakeAt; rw [h0]; rfl)))
    (And.intro (And.intro (Nat.le_refl 1) (And.intro (not_awake_zero A D true (Nat.le_refl 1))
      (by unfold AwakeAt; rw [h1]; rfl))) (fun heq => by rw [h0, h1] at heq; cases heq))

/-- **Lemma 5.7 (Nanahji 2022):** Cascade of immediate wake-up transmissions from level `l` upward.
-/
theorem lemma5_7_cascade_wake {M : Type} (A : CDAlgo M) (D : Nat) (mu : M)
    {l t : Nat} (hl : 2 <= l)
    (htxAll : forall l', l <= l' -> l' < D -> isTxAct (A.action l' false (wakeState A l')) = true)
    (hw : WakesAt A D mu l t) :
    forall d : Nat, l + d <= D -> WakesAt A D mu (l + d) (t + d) := by
  intro d; induction d with
  | zero => intro _; simpa using hw
  | succ d ih =>
    intro hle; have hprev := ih (by omega); have hna : Not (AwakeAt A D mu (l + d + 1) (t + d)) := by
      have h0 := observation5_2_wake_delay A D mu (l := l + d) (l' := l + d + 1) (t := t + d - 1)
        (by omega) (by omega) (by omega) hprev.2.1
      rwa [show t + d - 1 + 1 = t + d by have := hprev.1; omega] at h0
    have hst : levelExec A D mu (t + d) (l + d) = some (wakeState A (l + d)) := by
      have h := lemma5_6_wake_state A D mu (by omega) (by omega) hprev
      rwa [show decide (l + d = D) = false by simp; omega] at h
    have ha : AwakeAt A D mu (l + d + 1) (t + d + 1) := by
      unfold AwakeAt levelExec levelStepNode
      rw [eq_none_of_not_awake hna, levelObs_ge2 A D _ (by omega), show l + d + 1 - 1 = l + d by omega, hst]
      simp [levelTxOpt, htxAll (l + d) (by omega) (by omega)]
    exact And.intro (by omega) (And.intro (by simpa [Nat.add_assoc] using hna) ha)

/-- **Corollary 5.8 (Nanahji 2022):** Unit-speed wake-up (`WakesAt l l`) for all `1 <= l <= D`. -/
theorem corollary5_8_unit_speed_wake {M : Type} (A : CDAlgo M) {D : Nat} (hD : 2 <= D) (mu : M)
    (htx0 : isTxAct (A.action 0 false (A.initSource mu)) = true)
    (htx1 : levelTxOpt A 1 false (levelExec A D mu 1 1) = true)
    (htxAll : forall l, 2 <= l -> l < D -> isTxAct (A.action l false (wakeState A l)) = true) :
    forall l : Nat, 1 <= l -> l <= D -> WakesAt A D mu l l := by
  have hw1 : WakesAt A D mu 1 1 := by
    refine And.intro (Nat.le_refl 1) (And.intro (not_awake_zero A D mu (Nat.le_refl 1)) ?_)
    have h10 : levelExec A D mu 0 1 = none := by simp [levelExec]
    have h20 : levelExec A D mu 0 2 = none := by simp [levelExec]
    have h00 : levelExec A D mu 0 0 = some (A.initSource mu) := by simp [levelExec]
    unfold AwakeAt; conv => lhs; unfold levelExec levelStepNode levelObs
    rw [h10, h20, h00]; simp only [levelTxOpt, Bool.false_eq_true, ite_false, levelTxMsgOpt]
    cases ha : A.action 0 false (A.initSource mu) with
    | listen => rw [ha] at htx0; cases htx0 | transmit _ => simp [txMsgOf]
  have hw2 : WakesAt A D mu 2 2 := by
    refine And.intro (by omega) (And.intro (corollary5_5_earliest_wake A D mu (by omega) hD) ?_)
    unfold AwakeAt levelExec levelStepNode
    rw [eq_none_of_not_awake (corollary5_5_earliest_wake A D mu (by omega) hD),
      levelObs_ge2 A D _ (Nat.le_refl 2)]; simp [htx1]
  intro l hl hlD
  by_cases h1 : l = 1
  . subst h1; exact hw1
  . simpa [show 2 + (l - 2) = l by omega] using
      lemma5_7_cascade_wake A D mu (l := 2) (t := 2) (Nat.le_refl 2) htxAll hw2 (l - 2) (by omega)

/-- **Lemma 5.9 (Nanahji 2022):** Under unit-speed wake-up, indistinguishability at level `l`
(`2 <= l <= D - 1`) through round `l + t` propagates to all levels `l <= l' <= D`. -/
theorem lemma5_9_indist_propagates {M : Type} (A : CDAlgo M) {D : Nat} (hD : 2 <= D) (mu0 mu1 : M)
    (hw0 : forall l, 1 <= l -> l <= D -> WakesAt A D mu0 l l)
    (hw1 : forall l, 1 <= l -> l <= D -> WakesAt A D mu1 l l)
    {l t : Nat} (hl : 2 <= l) (hlD : l <= D - 1)
    (hagree : forall t', t' <= t -> levelExec A D mu0 (l + t') l = levelExec A D mu1 (l + t') l) :
    forall t', t' <= t -> forall l', l <= l' -> l' <= D ->
      levelExec A D mu0 (l' + t') l' = levelExec A D mu1 (l' + t') l' := by
  have ht1_lt : forall k : Nat, l <= k -> k < D ->
      levelExec A D mu0 (k + 1) k = levelExec A D mu1 (k + 1) k := by
    intro k hlk hkD; have htx := observation5_3_prev_transmits A D mu0 (l := k + 1) (t := k + 1)
      (by omega) (by omega) (hw0 (k + 1) (by omega) (by omega))
    have hst0 := lemma5_6_wake_state A D mu0 (by omega) (by omega) (hw0 k (by omega) (by omega))
    have hst1 := lemma5_6_wake_state A D mu1 (by omega) (by omega) (hw1 k (by omega) (by omega))
    have hnd : decide (k = D) = false := by simp; omega
    rw [hnd] at hst0 hst1
    have hact : isTxAct (A.action k false (wakeState A k)) = true := by simpa [hst0, levelTxOpt, wakeState] using htx
    unfold levelExec levelStepNode; rw [hst0, hst1, hnd]; dsimp only
    cases ha : A.action k false (wakeState A k) with
    | listen => rw [ha] at hact; cases hact | transmit _ => simp only [wakeState] at ha; rw [ha]
  have hstrong : forall (bound t' : Nat), t' <= bound -> t' <= t ->
      forall l', l <= l' -> l' <= D -> levelExec A D mu0 (l' + t') l' = levelExec A D mu1 (l' + t') l' := by
    intro bound; induction bound with
    | zero =>
      intro t' ht' _ l' hll' hl'D; rw [show t' = 0 by omega]
      exact lemma5_6_wake_state_indep A D mu0 mu1 (by omega) hl'D (hw0 l' (by omega) hl'D) (hw1 l' (by omega) hl'D)
    | succ b ih =>
      intro t' ht' htt l' hll' hl'D
      by_cases htb : t' <= b
      . exact ih t' htb htt l' hll' hl'D
      . rw [show t' = b + 1 by omega]
        cases b with
        | zero =>
          by_cases hltD : l' < D
          . exact ht1_lt l' hll' hltD
          . rw [show l' = D by omega]
            have heqD := lemma5_6_wake_state_indep A D mu0 mu1 (by omega) (Nat.le_refl D)
              (hw0 D (by omega) (Nat.le_refl D)) (hw1 D (by omega) (Nat.le_refl D))
            have hDm1 := ht1_lt (D - 1) (by omega) (by omega); rw [show D - 1 + 1 = D by omega] at hDm1
            unfold levelExec levelStepNode; rw [heqD, levelObs_ge2 A D _ hD, levelObs_ge2 A D _ hD, hDm1]; simp
        | succ b' =>
          have hinner : forall d : Nat, l + d <= D ->
              levelExec A D mu0 (l + d + (b' + 2)) (l + d) = levelExec A D mu1 (l + d + (b' + 2)) (l + d) := by
            intro d; induction d with
            | zero => intro _; simpa using hagree (b' + 2) (by omega)
            | succ d ihd =>
              intro hleD; have hprevLv := ihd (by omega)
              have hsameLv := ih (b' + 1) (Nat.le_refl _) (by omega) (l + d + 1) (by omega) hleD
              rw [show l + (d + 1) + (b' + 2) = (l + (d + 1) + (b' + 1)) + 1 by omega]; unfold levelExec levelStepNode
              rw [show l + (d + 1) + (b' + 1) = l + d + 1 + (b' + 1) by omega,
                show l + (d + 1) = l + d + 1 by omega, hsameLv,
                levelObs_ge2 A D _ (by omega), levelObs_ge2 A D _ (by omega),
                show l + d + 1 - 1 = l + d by omega, show l + d + 1 + (b' + 1) = l + d + (b' + 2) by omega, hprevLv]
              by_cases hltD : l + d + 1 < D
              . have hnextLv := ih b' (by omega) (by omega) (l + d + 1 + 1) (by omega) (by omega)
                rw [show l + d + (b' + 2) = l + d + 1 + 1 + b' by omega]; simp only [hltD, ite_true, hnextLv]
              . simp only [hltD, ite_false]
          simpa [show l + (l' - l) = l' by omega] using hinner (l' - l) (by omega)
  exact fun t' htt l' hll' hl'D => hstrong t t' htt htt l' hll' hl'D

/-- **Lemma 5.14 (Nanahji 2022):** If level `l` (`2 <= l <= D < D'`) does not wake in the first `t`
rounds of `alpha_{mu, D}`, then levels `0 .. l - 1` match in `E_D` and `E_{D'}` at round `t` and
level `l` does not wake in the first `t` rounds of `alpha_{mu, D'}`. -/
theorem lemma5_14_prefix_indep_of_D {M : Type} (A : CDAlgo M) {D D' l : Nat}
    (hl : 2 <= l) (hlD : l <= D) (hDD' : D < D') (mu : M) :
    forall t : Nat, Not (AwakeAt A D mu l t) ->
      (forall i : Nat, i < l -> levelExec A D mu t i = levelExec A D' mu t i) /\
      Not (AwakeAt A D' mu l t) := by
  intro t; induction t with
  | zero => intro _; exact And.intro (fun _ _ => by simp [levelExec]) (not_awake_zero A D' mu (by omega))
  | succ t ih =>
    intro hna; have hnaPrev : Not (AwakeAt A D mu l t) := fun ha => hna (awake_succ A D mu ha)
    have hih := ih hnaPrev; have hnoneD := eq_none_of_not_awake hnaPrev; have hnoneD' := eq_none_of_not_awake hih.2
    have hpref : forall i : Nat, i < l -> levelExec A D mu (t + 1) i = levelExec A D' mu (t + 1) i := by
      intro i hi; unfold levelExec levelStepNode
      rw [hih.1 i hi, show decide (i = D) = false by simp; omega, show decide (i = D') = false by simp; omega]
      cases i with
      | zero => unfold levelObs; simp [hih.1 1 (by omega)]
      | succ i1 => cases i1 with
        | zero =>
          unfold levelObs; by_cases hl2 : l = 2
          . rw [hl2] at hnoneD hnoneD'; simp [hnoneD, hnoneD', levelTxOpt, hih.1 0 (by omega)]
          . simp [show decide (2 = D) = false by simp; omega, show decide (2 = D') = false by simp; omega,
              hih.1 0 (by omega), hih.1 2 (by omega)]
        | succ i' =>
          rw [levelObs_ge2 A D _ (by omega), levelObs_ge2 A D' _ (by omega)]
          simp only [show i' + 2 - 1 = i' + 1 by omega, show i' + 2 < D by omega,
            show i' + 2 < D' by omega, ite_true, hih.1 (i' + 1) (by omega)]
          by_cases htop : i' + 3 = l
          . rw [show i' + 2 + 1 = l by omega, hnoneD, hnoneD']; simp [levelTxOpt]
          . simp [show decide (i' + 3 = D) = false by simp; omega,
              show decide (i' + 3 = D') = false by simp; omega, hih.1 (i' + 3) (by omega)]
    refine And.intro hpref ?_
    have htpFalse : levelTxOpt A (l - 1) false (levelExec A D mu t (l - 1)) = false := by
      cases htp : levelTxOpt A (l - 1) false (levelExec A D mu t (l - 1)) with
      | false => rfl
      | true =>
        exfalso; exact hna (by unfold AwakeAt levelExec levelStepNode; rw [hnoneD, levelObs_ge2 A D _ hl, htp]; simp)
    have hnoneNext : levelExec A D' mu t (l + 1) = none := by
      apply eq_none_of_not_awake; intro ha3; cases t with
      | zero => exact not_awake_zero A D' mu (by omega) ha3
      | succ t' =>
        have hprev := awake_succ_imp_prev_level A D' mu t' l (l + 1) (by omega) (by omega) (by omega) ha3
        exact hih.2 (awake_succ A D' mu hprev)
    intro ha; unfold AwakeAt levelExec levelStepNode at ha
    rw [hnoneD', levelObs_ge2 A D' _ hl, <- hih.1 (l - 1) (by omega), htpFalse, hnoneNext] at ha
    simp [show l < D' by omega, levelTxOpt] at ha

/-- **Lemma 5.15 (Nanahji 2022):** For `2 <= l <= D < D'`, wake-up round at level `l` is preserved
from `E_D` to `E_{D'}`. -/
theorem lemma5_15_wake_round_indep_of_D {M : Type} (A : CDAlgo M) {D D' l t : Nat}
    (hl : 2 <= l) (hlD : l <= D) (hDD' : D < D') (mu : M)
    (hw : WakesAt A D mu l t) : WakesAt A D' mu l t := by
  have htx := observation5_3_prev_transmits A D mu hl hlD hw
  have h14 := lemma5_14_prefix_indep_of_D A hl hlD hDD' mu (t - 1) hw.2.1
  refine And.intro hw.1 (And.intro h14.2 ?_)
  rw [show t = (t - 1) + 1 by have := hw.1; omega]; unfold AwakeAt levelExec levelStepNode
  rw [eq_none_of_not_awake h14.2, levelObs_ge2 A D' _ hl, <- h14.1 (l - 1) (by omega), htx]; simp

end Section51

/-! ## Section 2: Property `P(k)` and Quotient-Tuple Simulators `B'` & `A'` (Sections 5.2-5.3) -/

section PropertyPAndSimulators

/-- **Definition 5.16 (Nanahji 2022):** Algorithm `A` on `Fin (w_{k-1} + 1)` has property `P(k)` if
for all `D >= 12`: (1) every level `1 <= l <= D` wakes at round `l`, and (2) every distinct pair of
messages is distinguished at every interior level `2 <= l <= D - 1` within `k - 1` rounds. -/
def HasPropertyPAlg (k : Nat) (A : CDAlgo (Fin (narayana (k - 1) + 1))) : Prop :=
  (forall D, 12 <= D -> forall mu l, 1 <= l -> l <= D -> WakesAt A D mu l l) /\
  (forall D, 12 <= D -> forall mu1 mu2, Not (mu1 = mu2) ->
    forall l, 2 <= l -> l <= D - 1 ->
      Exists fun t => t <= k - 1 /\
        Not (levelExec A D mu1 (l + t) l = levelExec A D mu2 (l + t) l))

/-- Existential predicate asserting that some `CDAlgo` has property `P(k)`. -/
def HasPropertyP (k : Nat) : Prop :=
  Exists fun A : CDAlgo (Fin (narayana (k - 1) + 1)) => HasPropertyPAlg k A

/-- Collapse any `CDObs` to `.silence` or `.collision` via `cdObsToBeep`. -/
private def collapseObs {Msg1 Msg2 : Type} (obs : CDObs Msg1) : CDObs Msg2 :=
  if cdObsToBeep obs then .collision else .silence

/-- Helper: `isTxAct (if b then .transmit u else .listen) = b`. -/
private theorem isTxAct_ite {Msg : Type} (b : Bool) (u : Msg) :
    isTxAct (if b then CDAct.transmit u else .listen) = b := by cases b <;> rfl

/-- Helper: `cdObsToBeep (if b then .collision else .silence) = b`. -/
private theorem cdObsToBeep_ite {Msg : Type} (b : Bool) :
    cdObsToBeep (if b then (CDObs.collision : CDObs Msg) else .silence) = b := by cases b <;> rfl

/-- Constructive 1-round simulator `stepPrefix` for levels `0 .. l0` (`2 <= l0`), taking external
transmission bit `extTx` from level `l0 + 1` (realizes `S_A(l0, mu)` transitions). -/
def stepPrefix {M : Type} (A : CDAlgo M) (l0 : Nat)
    (vec : Fin (l0 + 1) -> Option A.St) (extTx : Bool) : Fin (l0 + 1) -> Option A.St :=
  fun i =>
    let getSt (idx : Nat) : Option A.St := if h : idx < l0 + 1 then vec (Fin.mk idx h) else none
    let obs : CDObs A.Msg :=
      match i.val with
      | 0 => if levelTxOpt A 1 false (getSt 1) then .collision else .silence
      | 1 =>
        if levelTxOpt A 2 false (getSt 2) then .collision
        else match levelTxMsgOpt A 0 false (getSt 0) with | some m => .single m | none => .silence
      | k + 2 =>
        let txPrev := levelTxOpt A (k + 1) false (getSt (k + 1))
        let txNext := if k + 2 < l0 then levelTxOpt A (k + 3) false (getSt (k + 3)) else extTx
        if txPrev || txNext then .collision else .silence
    levelStepNode A i.val false (vec i) obs

/-- When level `l0` in `vec` transmits, `stepPrefix` does not depend on `extTx` (Obs. 5.12). -/
private theorem stepPrefix_tx_indep {M : Type} (A : CDAlgo M) {l0 : Nat}
    (vec : Fin (l0 + 1) -> Option A.St) (b1 b2 : Bool)
    (htx : levelTxOpt A l0 false (vec (Fin.mk l0 (Nat.lt_succ_self l0))) = true) :
    stepPrefix A l0 vec b1 = stepPrefix A l0 vec b2 := by
  funext i; unfold stepPrefix; dsimp only
  by_cases hi : i.val = l0
  . have heq : i = Fin.mk l0 (Nat.lt_succ_self l0) := Fin.ext hi
    subst heq; dsimp only
    cases hst : vec (Fin.mk l0 (Nat.lt_succ_self l0)) with
    | none => rw [hst] at htx; cases htx
    | some st =>
      rw [hst] at htx; simp only [levelTxOpt] at htx; unfold levelStepNode; dsimp only
      cases ha : A.action l0 false st with | listen => rw [ha] at htx; cases htx | transmit _ => rfl
  . cases hi0 : i.val with
    | zero => rfl
    | succ i1 => cases i1 with | zero => rfl | succ k => simp [show k + 2 < l0 by have := i.isLt; omega]

/-- Exact 1-round simulation law for `stepPrefix` (Observations 5.12 & 5.13). -/
theorem stepPrefix_eq {M : Type} (A : CDAlgo M) {l0 D : Nat} (hl0 : 2 <= l0) (hlD : l0 < D)
    (mu : M) (t : Nat) (vec : Fin (l0 + 1) -> Option A.St)
    (hvec : forall i : Fin (l0 + 1), vec i = levelExec A D mu t i.val) (extTx : Bool)
    (hext : extTx = levelTxOpt A (l0 + 1) (decide (l0 + 1 = D)) (levelExec A D mu t (l0 + 1))) :
    forall i : Fin (l0 + 1), stepPrefix A l0 vec extTx i = levelExec A D mu (t + 1) i.val := by
  intro i; have hget : forall idx (h : idx < l0 + 1),
      (if h' : idx < l0 + 1 then vec (Fin.mk idx h') else none) = levelExec A D mu t idx := by
    intro idx h; simp only [h, dite_true]; exact hvec (Fin.mk idx h)
  have hd : decide (i.val = D) = false := by have := i.isLt; simp; omega
  unfold stepPrefix levelExec; rw [hd, hvec i]; dsimp only; congr 1
  cases hi : i.val with
  | zero => unfold levelObs; dsimp only; simp only [hget 1 (by omega)]
  | succ i1 => cases i1 with
    | zero =>
      unfold levelObs; dsimp only
      simp only [show decide (2 = D) = false by simp; omega, hget 0 (by omega), hget 2 (by omega)]
      cases levelTxMsgOpt A 0 false (levelExec A D mu t 0) <;> rfl
    | succ k =>
      have hilt := i.isLt; unfold levelObs; dsimp only
      simp only [show k + 2 < D by omega, ite_true, hget (k + 1) (by omega)]
      by_cases hkl0 : k + 2 < l0
      . simp only [hkl0, ite_true, show decide (k + 3 = D) = false by simp; omega, hget (k + 3) (by omega)]
      . simp only [hkl0, ite_false, show k + 3 = l0 + 1 by omega, hext]

/-- Constructive 1-round simulator `stepSuffix` for the last 7 levels `l0 + D .. l0 + D + 6`
(`2 <= l0`, `2 <= D`), taking external transmission bit `extTx` from level `l0 + D - 1`
(realizes `L_A(D)` transitions). -/
def stepSuffix {M : Type} (A : CDAlgo M) (l0 D : Nat)
    (vec : Fin 7 -> Option A.St) (extTx : Bool) : Fin 7 -> Option A.St :=
  fun i =>
    let lv := l0 + D + i.val
    let txPrev :=
      if h : 0 < i.val then levelTxOpt A (lv - 1) false (vec (Fin.mk (i.val - 1) (by omega))) else extTx
    let txNext :=
      if h : i.val < 6 then
        levelTxOpt A (lv + 1) (decide (i.val + 1 = 6)) (vec (Fin.mk (i.val + 1) (by omega)))
      else false
    levelStepNode A lv (decide (i.val = 6)) (vec i) (if txPrev || txNext then .collision else .silence)

/-- When level `l0 + D` (`vec 0`) transmits, `stepSuffix` does not depend on `extTx` (Obs. 5.10). -/
private theorem stepSuffix_tx_indep {M : Type} (A : CDAlgo M) (l0 D : Nat)
    (vec : Fin 7 -> Option A.St) (b1 b2 : Bool)
    (htx : levelTxOpt A (l0 + D) false (vec (Fin.mk 0 (by omega))) = true) :
    stepSuffix A l0 D vec b1 = stepSuffix A l0 D vec b2 := by
  funext i; unfold stepSuffix; dsimp only
  by_cases hi : i.val = 0
  . rw [show i = Fin.mk 0 (by omega) from Fin.ext hi]; dsimp only
    cases hst : vec (Fin.mk 0 (by omega)) with
    | none => rw [hst] at htx; cases htx
    | some st =>
      rw [hst] at htx; simp only [levelTxOpt] at htx; unfold levelStepNode; dsimp only
      rw [Nat.add_zero]; simp only [show decide (0 = 6) = false by decide]
      cases ha : A.action (l0 + D) false st with | listen => rw [ha] at htx; cases htx | transmit _ => rfl
  . simp [show 0 < i.val by omega]

/-- Exact 1-round simulation law for `stepSuffix` (Observations 5.10 & 5.11). -/
theorem stepSuffix_eq {M : Type} (A : CDAlgo M) {l0 D : Nat} (hl0 : 2 <= l0) (hD : 2 <= D)
    (mu : M) (t : Nat) (vec : Fin 7 -> Option A.St)
    (hvec : forall i : Fin 7, vec i = levelExec A (l0 + D + 6) mu t (l0 + D + i.val))
    (extTx : Bool)
    (hext : extTx = levelTxOpt A (l0 + D - 1) false (levelExec A (l0 + D + 6) mu t (l0 + D - 1))) :
    forall i : Fin 7,
      stepSuffix A l0 D vec extTx i = levelExec A (l0 + D + 6) mu (t + 1) (l0 + D + i.val) := by
  intro i; have hilt := i.isLt; unfold stepSuffix levelExec; rw [hvec i, levelObs_ge2 A _ _ (by omega)]
  rw [show decide (i.val = 6) = decide (l0 + D + i.val = l0 + D + 6) by by_cases h6 : i.val = 6 <;> simp [h6] <;> omega]
  dsimp only; congr 1
  have hprev : (if h : 0 < i.val then
        levelTxOpt A (l0 + D + i.val - 1) false (vec (Fin.mk (i.val - 1) (by omega))) else extTx) =
      levelTxOpt A (l0 + D + i.val - 1) false (levelExec A (l0 + D + 6) mu t (l0 + D + i.val - 1)) := by
    by_cases h0 : 0 < i.val
    . simp only [h0, dite_true, hvec, show l0 + D + (i.val - 1) = l0 + D + i.val - 1 by omega]
    . simp only [h0, dite_false, hext, show l0 + D + i.val - 1 = l0 + D - 1 by omega]
  have hnext : (if h : i.val < 6 then
        levelTxOpt A (l0 + D + i.val + 1) (decide (i.val + 1 = 6)) (vec (Fin.mk (i.val + 1) (by omega))) else false) =
      (if l0 + D + i.val < l0 + D + 6 then
        levelTxOpt A (l0 + D + i.val + 1) (decide (l0 + D + i.val + 1 = l0 + D + 6))
          (levelExec A (l0 + D + 6) mu t (l0 + D + i.val + 1)) else false) := by
    by_cases h6 : i.val < 6
    . simp only [h6, dite_true, show l0 + D + i.val < l0 + D + 6 by omega, ite_true, hvec,
        show l0 + D + (i.val + 1) = l0 + D + i.val + 1 by omega,
        show decide (i.val + 1 = 6) = decide (l0 + D + i.val + 1 = l0 + D + 6) by
          by_cases he : i.val + 1 = 6 <;> simp [he] <;> omega]
    . simp only [h6, dite_false, show Not (l0 + D + i.val < l0 + D + 6) by omega, ite_false]
  rw [hprev, hnext]

/-- Strictly increasing list of levels `>= max 2 lb` whose wake-up state `wakeState B l` listens. -/
def IsListenChainFrom {M : Type} (B : CDAlgo M) : Nat -> List Nat -> Prop
  | _, [] => True
  | lb, x :: xs =>
    2 <= x /\ lb <= x /\ isTxAct (B.action x false (wakeState B x)) = false /\ IsListenChainFrom B (x + 1) xs

/-- **Lemma 5.17 (Nanahji 2022):** If `B` wakes level `D` within `D + r - 1` rounds on every `E_D`
(`D >= 12`), then every strictly increasing chain of listening levels `>= 2` has length `< r`. -/
theorem lemma5_17_listen_levels_bound {M : Type} (B : CDAlgo M) (mu0 : M) {r : Nat} (hr : 1 <= r)
    (hAwake : forall D, 12 <= D -> AwakeAt B D mu0 D (D + r - 1)) :
    forall L : List Nat, IsListenChainFrom B 1 L -> L.length < r := by
  have hchain : forall (L : List Nat) (D0 prev delay : Nat),
      IsListenChainFrom B prev L -> 1 <= prev -> prev <= D0 ->
      (forall x, Membership.mem L x -> x + 12 <= D0) ->
      Not (AwakeAt B D0 mu0 prev (prev + delay - 1)) ->
      Not (AwakeAt B D0 mu0 D0 (D0 + delay + L.length - 1)) := by
    intro L; induction L with
    | nil =>
      intro D0 prev delay _ h1 hle _ hna; simpa [show prev + (D0 - prev) = D0 by omega,
        show prev + delay - 1 + (D0 - prev) = D0 + delay + 0 - 1 by omega] using
        lemma5_4_multi_hop_delay B D0 mu0 h1 hna (D0 - prev) (by omega)
    | cons x xs ih =>
      intro D0 prev delay hch h1 hle hmem hna
      have hx2 := hch.1; have hxPrev := hch.2.1; have hxD := hmem x List.mem_cons_self
      have hnaX : Not (AwakeAt B D0 mu0 x (x + delay - 1)) := by
        simpa [show prev + (x - prev) = x by omega, show prev + delay - 1 + (x - prev) = x + delay - 1 by omega] using
          lemma5_4_multi_hop_delay B D0 mu0 h1 hna (x - prev) (by omega)
      have hnaX1 : Not (AwakeAt B D0 mu0 (x + 1) (x + delay)) := by
        simpa [show x + delay - 1 + 1 = x + delay by omega] using
          lemma5_4_multi_hop_delay B D0 mu0 (by omega) hnaX 1 (by omega)
      have hnaX2 : Not (AwakeAt B D0 mu0 (x + 2) (x + delay)) := fun ha =>
        (lemma5_4_multi_hop_delay B D0 mu0 (by omega) hnaX 2 (by omega))
          (by simpa [show x + delay - 1 + 2 = x + delay + 1 by omega] using awake_succ B D0 mu0 ha)
      have hnaNext : Not (AwakeAt B D0 mu0 (x + 1) (x + delay + 1)) := by
        by_cases hax : AwakeAt B D0 mu0 x (x + delay)
        . have hst := lemma5_6_wake_state B D0 mu0 hx2 (by omega) (And.intro (by omega) (And.intro hnaX hax))
          rw [show decide (x = D0) = false by simp; omega] at hst
          intro ha; unfold AwakeAt levelExec levelStepNode at ha
          rw [eq_none_of_not_awake hnaX1, levelObs_ge2 B D0 _ (by omega), show x + 1 - 1 = x by omega, hst,
            show x + 1 + 1 = x + 2 by omega, eq_none_of_not_awake hnaX2] at ha
          have hlst := hch.2.2.1; unfold wakeState at hlst; simp [show x + 1 < D0 by omega, levelTxOpt, hlst] at ha
        . exact observation5_2_wake_delay B D0 mu0 (by omega) (by omega) (by omega) hax
      have hrec := ih D0 (x + 1) (delay + 1) hch.2.2.2 (by omega) (by omega)
        (fun y hy => hmem y (List.mem_cons_of_mem x hy))
        (by simpa [show x + 1 + (delay + 1) - 1 = x + delay + 1 by omega] using hnaNext)
      simpa [show D0 + (delay + 1) + xs.length - 1 = D0 + delay + (xs.length + 1) - 1 by omega] using hrec
  intro L hL; let D0 := listMax L + 12; have hna := hchain L D0 1 0 hL (Nat.le_refl 1) (by dsimp [D0]; omega)
    (fun x hx => by dsimp [D0]; have := le_listMax hx; omega) (not_awake_zero B D0 mu0 (Nat.le_refl 1))
  have ha := hAwake D0 (by dsimp [D0]; omega)
  by_cases hlt : L.length < r
  . exact hlt
  . exact False.elim (hna (awake_mono B D0 mu0 ha (by omega)))

/-- Corollary of **Lemma 5.17**: there exists `l0 >= 11` such that `wakeState B l` transmits for
every `l >= l0`. -/
theorem exists_transmit_tail {M : Type} (B : CDAlgo M) (mu0 : M) {r : Nat} (hr : 1 <= r)
    (hAwake : forall D, 12 <= D -> AwakeAt B D mu0 D (D + r - 1)) :
    Exists fun l0 => 11 <= l0 /\ forall l, l0 <= l -> isTxAct (B.action l false (wakeState B l)) = true := by
  apply Classical.byContradiction; intro hno
  have hinf : forall lb : Nat, 11 <= lb ->
      Exists fun x => lb <= x /\ isTxAct (B.action x false (wakeState B x)) = false := by
    intro lb hlb; apply Classical.byContradiction; intro hnone; apply hno
    refine Exists.intro lb (And.intro hlb (fun l hl => ?_))
    cases hx : isTxAct (B.action l false (wakeState B l)) with
    | true => rfl | false => exact False.elim (hnone (Exists.intro l (And.intro hl hx)))
  have hbuild : forall k lb : Nat, 11 <= lb -> Exists fun L : List Nat => L.length = k /\ IsListenChainFrom B lb L := by
    intro k; induction k with
    | zero => intro _ _; exact Exists.intro [] (And.intro rfl trivial)
    | succ k ih =>
      intro lb hlb; match hinf lb hlb with
      | Exists.intro x (And.intro hxge hxLst) =>
        match ih (x + 1) (by omega) with
        | Exists.intro xs (And.intro hlen hch) =>
          exact Exists.intro (x :: xs)
            (And.intro (by simp [hlen]) (And.intro (by omega) (And.intro hxge (And.intro hxLst hch))))
  match hbuild r 11 (Nat.le_refl 11) with
  | Exists.intro L (And.intro hlen hch) =>
    have hch1 : IsListenChainFrom B 1 L :=
      match L, hch with | [], _ => trivial | _ :: _, h => And.intro h.1 (And.intro (by have := h.2.1; omega) h.2.2)
    have hlt := lemma5_17_listen_levels_bound B mu0 hr hAwake L hch1; omega

/-- Bounded search for the exact wake-up round `t <= fuel` of level `l` in `levelExec B D mu`. -/
def findWakeRound {M : Type} (B : CDAlgo M) (D : Nat) (mu : M) (l : Nat) : Nat -> Nat -> Nat
  | 0, t => t | fuel + 1, t => if (levelExec B D mu t l).isSome then t else findWakeRound B D mu l fuel (t + 1)

/-- `findWakeRound` returns the exact `t0` whenever `WakesAt B D mu l t0` and `t0 <= t + fuel`. -/
private theorem findWakeRound_eq {M : Type} (B : CDAlgo M) (D : Nat) (mu : M) {l t0 : Nat}
    (hw : WakesAt B D mu l t0) :
    forall (fuel t : Nat), t <= t0 -> t0 <= t + fuel -> findWakeRound B D mu l fuel t = t0 := by
  intro fuel; induction fuel with
  | zero => intro t _ _; simp [findWakeRound]; omega
  | succ f ih =>
    intro t h1 h2; unfold findWakeRound; by_cases heq : t = t0
    . subst heq; have ha : (levelExec B D mu t l).isSome = true := hw.2.2; simp [ha]
    . have hf : (levelExec B D mu t l).isSome = false := by
        cases h : (levelExec B D mu t l).isSome with
        | false => rfl | true => exact False.elim (hw.2.1 (awake_mono B D mu h (by omega)))
      simp only [hf, Bool.false_eq_true, ite_false]; exact ih (t + 1) (by omega) (by omega)

/-- State type of the shifted simulator `B'` constructed in Section 5.2. -/
inductive BPrimeSt (St : Type) (l0 : Nat) where
  -- Source simulates levels `0 .. l0` via `stepPrefix`.
  | srcPrefix (vec : Fin (l0 + 1) -> Option St)
  -- Non-source node at level `l` simulates level `l0 + l`.
  | nodeSt (st : St)

/-- Construction of algorithm `B'` from `B` and cutoff `l0 >= 11` (Section 5.2). -/
def buildBPrime {M : Type} (B : CDAlgo M) (l0 r : Nat) : CDAlgo M where
  St := BPrimeSt B.St l0
  Msg := Unit
  initSource := fun mu =>
    let t0 := findWakeRound B (l0 + 1) mu l0 (l0 + r) 0
    .srcPrefix (fun i => levelExec B (l0 + 1) mu t0 i.val)
  wakeTrans := fun l isLast _ => .nodeSt (B.wakeTrans (l0 + l) isLast .collision)
  action := fun l isLast st =>
    match st with
    | .srcPrefix vec =>
      if levelTxOpt B l0 false (vec (Fin.mk l0 (Nat.lt_succ_self l0))) then .transmit () else .listen
    | .nodeSt s => if isTxAct (B.action (l0 + l) isLast s) then .transmit () else .listen
  stepTransmit := fun l isLast st =>
    match st with
    | .srcPrefix vec => .srcPrefix (stepPrefix B l0 vec false)
    | .nodeSt s => .nodeSt (B.stepTransmit (l0 + l) isLast s)
  stepListen := fun l isLast st obs =>
    match st with
    | .srcPrefix vec => .srcPrefix (stepPrefix B l0 vec (cdObsToBeep obs))
    | .nodeSt s => .nodeSt (B.stepListen (l0 + l) isLast s (collapseObs obs))
  output := fun l isLast st => match st with | .srcPrefix _ => none | .nodeSt s => B.output (l0 + l) isLast s

/-- **Lemma 5.18 (Nanahji 2022):** Constant-shift lockstep simulation of `B` on `E_{l0 + D}` by
`B' = buildBPrime B l0 r` on `E_D` (`D >= 12`). -/
theorem lemma5_18_BPrime_sim {M : Type} (B : CDAlgo M) {l0 r D : Nat}
    (hl0 : 11 <= l0) (hD : 12 <= D) (mu : M)
    (htxAll : forall l, l0 <= l -> isTxAct (B.action l false (wakeState B l)) = true)
    {t0 : Nat} (hw0 : WakesAt B (l0 + 1) mu l0 t0) (ht0le : t0 <= l0 + r) :
    forall T : Nat,
      levelExec (buildBPrime B l0 r) D mu T 0 =
        some (.srcPrefix (fun i => levelExec B (l0 + D) mu (t0 + T) i.val)) /\
      (forall l, 1 <= l -> l <= D ->
        levelExec (buildBPrime B l0 r) D mu T l =
          (levelExec B (l0 + D) mu (t0 + T) (l0 + l)).map .nodeSt) := by
  have hw0D := lemma5_15_wake_round_indep_of_D B (D' := l0 + D) (by omega) (by omega) (by omega) mu hw0
  have hna1 : Not (AwakeAt B (l0 + 1) mu (l0 + 1) t0) := by
    have h := observation5_2_wake_delay B (l0 + 1) mu (l := l0) (l' := l0 + 1) (t := t0 - 1)
      (by omega) (by omega) (Nat.le_refl _) hw0.2.1
    rwa [show t0 - 1 + 1 = t0 by have := hw0.1; omega] at h
  have h14 := lemma5_14_prefix_indep_of_D B (D := l0 + 1) (D' := l0 + D) (l := l0 + 1)
    (by omega) (Nat.le_refl _) (by omega) mu t0 hna1
  have hcas := lemma5_7_cascade_wake B (l0 + D) mu (l := l0) (t := t0) (by omega) (fun l' hl' _ => htxAll l' hl') hw0D
  intro T; induction T with
  | zero =>
    refine And.intro ?_ (fun l hl hlD => ?_)
    . conv => lhs; unfold levelExec buildBPrime
      simp only [ite_true]; rw [findWakeRound_eq B (l0 + 1) mu hw0 (l0 + r) 0 (Nat.zero_le _) (by omega)]
      congr 2; funext i; rw [show t0 + 0 = t0 by omega]; exact h14.1 i.val i.isLt
    . conv => lhs; unfold levelExec
      simp only [show Not (l = 0) by omega, ite_false]; have hna : Not (AwakeAt B (l0 + D) mu (l0 + l) t0) :=
        fun ha => (hcas l (by omega)).2.1 (awake_mono B (l0 + D) mu ha (by omega))
      rw [Nat.add_zero, eq_none_of_not_awake hna]; rfl
  | succ T ih =>
    have htxL : forall l, 1 <= l -> l <= D ->
        levelTxOpt (buildBPrime B l0 r) l (decide (l = D)) (levelExec (buildBPrime B l0 r) D mu T l) =
          levelTxOpt B (l0 + l) (decide (l0 + l = l0 + D)) (levelExec B (l0 + D) mu (t0 + T) (l0 + l)) := by
      intro l hl hlD; have hdec : decide (l = D) = decide (l0 + l = l0 + D) := by by_cases h : l = D <;> simp [h]
      rw [ih.2 l hl hlD, hdec]
      cases levelExec B (l0 + D) mu (t0 + T) (l0 + l) with
      | none => rfl | some st => simp only [Option.map_some, levelTxOpt, buildBPrime, isTxAct_ite]
    refine And.intro ?_ (fun l hl hlD => ?_)
    . conv => lhs; unfold levelExec levelStepNode levelObs
      rw [ih.1, show decide (0 = D) = false by simp; omega]
      have htx1 := htxL 1 (Nat.le_refl 1) (by omega); rw [show decide (1 = D) = false by simp; omega] at htx1
      rw [htx1]; dsimp only [buildBPrime]
      cases hcur : levelTxOpt B l0 false (levelExec B (l0 + D) mu (t0 + T) l0) with
      | true =>
        simp only [ite_true]; congr 2; funext i
        rw [stepPrefix_tx_indep B _ false _ hcur, show t0 + (T + 1) = (t0 + T) + 1 by omega]
        exact stepPrefix_eq B (by omega) (by omega) mu (t0 + T)
          (fun j => levelExec B (l0 + D) mu (t0 + T) j.val) (fun _ => rfl) _ rfl i
      | false =>
        simp only [Bool.false_eq_true, ite_false]; congr 2; funext i
        rw [cdObsToBeep_ite, show t0 + (T + 1) = (t0 + T) + 1 by omega]
        exact stepPrefix_eq B (by omega) (by omega) mu (t0 + T)
          (fun j => levelExec B (l0 + D) mu (t0 + T) j.val) (fun _ => rfl) _ rfl i
    . have hd : decide (l = D) = decide (l0 + l = l0 + D) := by by_cases h : l = D <;> simp [h]
      have hcoll : collapseObs (levelObs (buildBPrime B l0 r) D (levelExec (buildBPrime B l0 r) D mu T) l) =
          levelObs B (l0 + D) (levelExec B (l0 + D) mu (t0 + T)) (l0 + l) := by
        rw [levelObs_ge2 B (l0 + D) _ (by omega)]; unfold collapseObs
        by_cases h1 : l = 1
        . subst h1; unfold levelObs; rw [htxL 2 (by omega) (by omega), show l0 + 1 - 1 = l0 by omega,
            show l0 + 1 + 1 = l0 + 2 by omega]; simp only [show l0 + 1 < l0 + D by omega, ite_true]
          cases levelTxOpt B (l0 + 2) (decide (l0 + 2 = l0 + D)) (levelExec B (l0 + D) mu (t0 + T) (l0 + 2)) with
          | true => simp [cdObsToBeep]
          | false =>
            simp only [Bool.false_eq_true, ite_false, Bool.or_false]; rw [ih.1]
            unfold levelTxMsgOpt buildBPrime; dsimp only
            by_cases hx : levelTxOpt B l0 false (levelExec B (l0 + D) mu (t0 + T) l0) = true <;>
              simp [hx, txMsgOf, cdObsToBeep]
        . rw [levelObs_ge2 (buildBPrime B l0 r) D _ (by omega)]
          have htp := htxL (l - 1) (by omega) (by omega); rw [show decide (l - 1 = D) = false by simp; omega,
            show decide (l0 + (l - 1) = l0 + D) = false by simp; omega] at htp
          rw [htp, show l0 + l - 1 = l0 + (l - 1) by omega, cdObsToBeep_ite]
          by_cases hltD : l < D
          . simp only [hltD, show l0 + l < l0 + D by omega, ite_true,
              show l0 + l + 1 = l0 + (l + 1) by omega, htxL (l + 1) (by omega) (by omega)]
          . simp only [hltD, show Not (l0 + l < l0 + D) by omega, ite_false]
      rw [show t0 + (T + 1) = (t0 + T) + 1 by omega]; unfold levelExec levelStepNode; rw [ih.2 l hl hlD, hd]
      cases levelExec B (l0 + D) mu (t0 + T) (l0 + l) with
      | none =>
        cases hobs : levelObs (buildBPrime B l0 r) D (levelExec (buildBPrime B l0 r) D mu T) l <;>
          (rw [hobs] at hcoll; unfold collapseObs cdObsToBeep at hcoll; simp [<- hcoll, buildBPrime])
      | some st =>
        dsimp only [Option.map_some, buildBPrime]
        cases ha : B.action (l0 + l) (decide (l0 + l = l0 + D)) st with
        | transmit _ => simp [isTxAct]
        | listen => simp only [isTxAct, Bool.false_eq_true, ite_false]; congr 3

/-- **Lemmas 5.19 & 5.20 (Nanahji 2022):** If `B` solves broadcast on `Fin (w_{r-1} + 1)` within
`D + r - 1` rounds on every `E_D` (`D >= 12`), then `HasPropertyP r`. -/
theorem lemma5_20_BPrime_hasPropertyP {r : Nat} (hr : 3 <= r)
    (B : CDAlgo (Fin (narayana (r - 1) + 1)))
    (hsol : forall D, 12 <= D -> forall mu, CDSolvesIn (edGraph D) B mu (D + r - 1)) :
    HasPropertyP r := by
  have hAwakeD : forall D, 12 <= D -> forall mu, AwakeAt B D mu D (D + r - 1) := by
    intro D hD mu; let vD : Fin (2 * D + 1) := Fin.mk (2 * D) (by omega)
    have hne : Not (vD = (edGraph D).source) :=
      fun h => by have := congrArg Fin.val h; dsimp [vD, edGraph] at this; omega
    match (hsol D hD mu).1 vD hne with
    | Exists.intro t (And.intro ht (Exists.intro st (And.intro hrun _))) =>
      rw [cdRun_edGraph_eq_levelExec B (by omega) mu t vD,
        show edLevel vD.val = D by dsimp [vD, edLevel]; omega] at hrun
      exact awake_mono B D mu (by unfold AwakeAt; rw [hrun]; rfl) ht
  let mu0 : Fin (narayana (r - 1) + 1) := Fin.mk 0 (by omega)
  match exists_transmit_tail B mu0 (by omega) (fun D hD => hAwakeD D hD mu0) with
  | Exists.intro l0 (And.intro hl0 htxAll) =>
    let B' := buildBPrime B l0 r
    have hwake_l0 : forall mu, Exists fun t0 => t0 <= l0 + r /\ WakesAt B (l0 + 1) mu l0 t0 := by
      intro mu; have haL0 : AwakeAt B (l0 + 1) mu l0 (l0 + r - 1) :=
        awake_succ_imp_prev_level B (l0 + 1) mu (l0 + r - 1) l0 (l0 + 1) (by omega) (by omega) (Nat.le_refl _)
          (by simpa [show l0 + 1 + r - 1 = l0 + r - 1 + 1 by omega] using hAwakeD (l0 + 1) (by omega) mu)
      have hfind : forall k, AwakeAt B (l0 + 1) mu l0 k -> Exists fun t0 => t0 <= k /\ WakesAt B (l0 + 1) mu l0 t0 := by
        intro k; induction k with
        | zero => intro ha; exact False.elim (not_awake_zero B (l0 + 1) mu (by omega) ha)
        | succ k ih =>
          intro ha; by_cases hp : AwakeAt B (l0 + 1) mu l0 k
          . match ih hp with | Exists.intro t0 (And.intro _ hw) => exact Exists.intro t0 (And.intro (by omega) hw)
          . exact Exists.intro (k + 1) (And.intro (Nat.le_refl _) (And.intro (by omega) (And.intro hp ha)))
      match hfind (l0 + r - 1) haL0 with
      | Exists.intro t0 (And.intro _ hw) => exact Exists.intro t0 (And.intro (by omega) hw)
    have hwAll : forall D, 12 <= D -> forall mu l, 1 <= l -> l <= D -> WakesAt B' D mu l l := by
      intro D hD mu l hl hlD; match hwake_l0 mu with
      | Exists.intro t0 (And.intro ht0 hw0) =>
        have hsim := lemma5_18_BPrime_sim B hl0 hD mu htxAll hw0 ht0
        have hw0D := lemma5_15_wake_round_indep_of_D B (D' := l0 + D) (by omega) (by omega) (by omega) mu hw0
        have hcas := lemma5_7_cascade_wake B (l0 + D) mu (l := l0) (t := t0) (by omega)
          (fun l' hl' _ => htxAll l' hl') hw0D l (by omega)
        refine And.intro hl (And.intro ?_ ?_)
        . intro ha; unfold AwakeAt at ha; rw [(hsim (l - 1)).2 l hl hlD] at ha
          cases h : levelExec B (l0 + D) mu (t0 + (l - 1)) (l0 + l) with
          | none => rw [h] at ha; cases ha
          | some _ => exact hcas.2.1 (by unfold AwakeAt; rw [show t0 + l - 1 = t0 + (l - 1) by omega, h]; rfl)
        . unfold AwakeAt; rw [(hsim l).2 l hl hlD]
          cases h : levelExec B (l0 + D) mu (t0 + l) (l0 + l) with
          | none => exact False.elim (by have := hcas.2.2; unfold AwakeAt at this; rw [h] at this; cases this)
          | some _ => rfl
    refine Exists.intro B' (And.intro hwAll ?_)
    intro D hD mu1 mu2 hne l hl hlD; apply Classical.byContradiction; intro hno
    have hagree : forall t', t' <= r - 1 ->
        levelExec B' D mu1 (l + t') l = levelExec B' D mu2 (l + t') l :=
      fun t' ht' => Classical.byContradiction (fun hdiff => hno (Exists.intro t' (And.intro ht' hdiff)))
    have hDagree : forall t', t' <= r - 1 ->
        levelExec B' D mu1 (D + t') D = levelExec B' D mu2 (D + t') D :=
      fun t' ht' => lemma5_9_indist_propagates B' (by omega) mu1 mu2
        (hwAll D hD mu1) (hwAll D hD mu2) hl hlD hagree t' ht' D (by omega) (Nat.le_refl D)
    have hcontra : forall (ma mb : Fin (narayana (r - 1) + 1)) (ta tb : Nat),
        Not (ma = mb) -> tb <= ta -> ta <= l0 + r -> tb <= l0 + r ->
        WakesAt B (l0 + 1) ma l0 ta -> WakesAt B (l0 + 1) mb l0 tb ->
        (forall t', t' <= r - 1 -> levelExec B' D ma (D + t') D = levelExec B' D mb (D + t') D) -> False := by
      intro ma mb ta tb hne' hle hta htb hwa hwb hDeq
      let vTop : Fin (2 * (l0 + D) + 1) := Fin.mk (2 * (l0 + D)) (by omega)
      have hvne : Not (vTop = (edGraph (l0 + D)).source) :=
        fun h => by have := congrArg Fin.val h; dsimp [vTop, edGraph] at this; omega
      have hvLv : edLevel vTop.val = l0 + D := by dsimp [vTop, edLevel]; omega
      match (hsol (l0 + D) (by omega) ma).1 vTop hvne with
      | Exists.intro tDec (And.intro htDec (Exists.intro stDec (And.intro hrunDec houtDec))) =>
        rw [cdRun_edGraph_eq_levelExec B (by omega) ma tDec vTop, hvLv] at hrunDec
        rw [edGraph_level, edGraph_eccentricity, hvLv] at houtDec
        have hwaD := lemma5_15_wake_round_indep_of_D B (D' := l0 + D) (by omega) (by omega) (by omega) ma hwa
        have hcasA := lemma5_7_cascade_wake B (l0 + D) ma (l := l0) (t := ta) (by omega)
          (fun l' hl' _ => htxAll l' hl') hwaD D (Nat.le_refl _)
        have hgeTaD : ta + D <= tDec := by
          by_cases hlt : tDec < ta + D
          . exact False.elim (hcasA.2.1 (awake_mono B (l0 + D) ma (by unfold AwakeAt; rw [hrunDec]; rfl) (by omega)))
          . omega
        have htaGeL0 : l0 <= ta := by
          by_cases hlt : ta < l0
          . exact False.elim (corollary5_5_earliest_wake B (l0 + 1) ma (by omega) (by omega)
              (awake_mono B (l0 + 1) ma hwa.2.2 (by omega)))
          . omega
        let dt := tDec - (ta + D)
        have hsimA := (lemma5_18_BPrime_sim B hl0 hD ma htxAll hwa hta (D + dt)).2 D (by omega) (Nat.le_refl D)
        have hsimB := (lemma5_18_BPrime_sim B hl0 hD mb htxAll hwb htb (D + dt)).2 D (by omega) (Nat.le_refl D)
        have hstA : levelExec B' D ma (D + dt) D = some (.nodeSt stDec) := by
          rw [hsimA, show ta + (D + dt) = tDec by omega, hrunDec]; rfl
        have hstB : levelExec B' D mb (D + dt) D = some (.nodeSt stDec) := (hDeq dt (by omega)).symm.trans hstA
        rw [hsimB] at hstB; have hrunB : levelExec B (l0 + D) mb (tb + (D + dt)) (l0 + D) = some stDec := by
          cases h : levelExec B (l0 + D) mb (tb + (D + dt)) (l0 + D) with
          | none => rw [h] at hstB; cases hstB | some _ => rw [h] at hstB; cases hstB; rfl
        exact hne' ((hsol (l0 + D) (by omega) mb).2 vTop hvne (tb + (D + dt)) ma (by omega)
          (Exists.intro stDec (And.intro (by rw [cdRun_edGraph_eq_levelExec B (by omega) mb _ vTop, hvLv]; exact hrunB)
            (by rw [edGraph_level, edGraph_eccentricity, hvLv]; exact houtDec))))
    match hwake_l0 mu1, hwake_l0 mu2 with
    | Exists.intro t1 (And.intro ht1 hw1), Exists.intro t2 (And.intro ht2 hw2) =>
      by_cases hle : t2 <= t1
      . exact hcontra mu1 mu2 t1 t2 hne hle ht1 ht2 hw1 hw2 hDagree
      . exact hcontra mu2 mu1 t2 t1 (fun h => hne h.symm) (by omega) ht2 ht1 hw2 hw1
          (fun t' ht' => (hDagree t' ht').symm)

/-- State type of the reduced simulator `A'` constructed in Section 5.3. -/
inductive APrimeSt (St M : Type) (l0 : Nat) where
  -- Source bootstrap rounds `step = 0, 1, 2, 3`.
  | srcBoot (step : Nat) (mu : M)
  -- Source simulating levels `0 .. l0` via `stepPrefix`.
  | srcPrefix (vec : Fin (l0 + 1) -> Option St)
  -- Level-1 bootstrap rounds `step = 1, 2, 3`.
  | l1Boot (step : Nat) (mu : M)
  -- Levels `2 .. D`: round `l` wake-up state (transmits at `l + 1`).
  | bootWake
  -- Levels `2 .. D`: round `l + 1` state (acts like `c_A(l0 + l, t0 - 1)` at `l + 2`).
  | bootAct
  -- Levels `1 .. D - 1`: directly simulating level `l0 + l` of `A`.
  | simNode (st : St)
  -- Level `D`: simulating tail levels `l0 + D .. l0 + D + 6` via `stepSuffix`.
  | lastSuffix (vec : Fin 7 -> Option St)

/-- Reference graph size `max 12 (l + 1)` used to extract the `D`- and `mu`-independent interior
states `c_A(l0 + l, t0 - 1)` and `c_A(l0 + l, t0)` constructively (Section 5.3). -/
def refDim (l : Nat) : Nat := max 12 (l + 1)

/-- Construction of algorithm `A'` on `Fin m'` from `A` on `Fin m` and injection `embed`
(Section 5.3, Lemma 5.24). -/
def buildAPrime {m m' : Nat} (A : CDAlgo (Fin m)) (l0 t0 : Nat) (hm' : 0 < m')
    (embed : Fin m' -> Fin m) : CDAlgo (Fin m') :=
  let mu0 : Fin m := embed (Fin.mk 0 hm')
  let cPrev (l : Nat) : Option A.St := levelExec A (l0 + refDim l + 6) mu0 (l0 + l + t0 - 1) (l0 + l)
  let cCurr (l : Nat) : Option A.St := levelExec A (l0 + refDim l + 6) mu0 (l0 + l + t0) (l0 + l)
  let tailInit (D : Nat) : Fin 7 -> Option A.St := fun i => levelExec A (l0 + D + 6) mu0 (l0 + D + t0) (l0 + D + i.val)
  let tailPrev (D : Nat) : Option A.St := levelExec A (l0 + D + 6) mu0 (l0 + D + t0 - 1) (l0 + D)
  let stOf (o : Option A.St) : APrimeSt A.St (Fin m') l0 := match o with | some s => .simNode s | none => .bootWake
  { St := APrimeSt A.St (Fin m') l0, Msg := Option (Fin m'), initSource := fun x => .srcBoot 0 x
    wakeTrans := fun l _ obs =>
      if l = 1 then match obs with | .single (some x) => .l1Boot 1 x | _ => .bootWake else .bootWake
    action := fun l isLast st =>
      match st with
      | .srcBoot step x => if step = 0 then .transmit (some x) else .listen
      | .srcPrefix vec =>
        if levelTxOpt A l0 false (vec (Fin.mk l0 (Nat.lt_succ_self l0))) then .transmit none else .listen
      | .l1Boot step _ => if step = 1 then .transmit none else .listen
      | .bootWake => .transmit none
      | .bootAct =>
        if (if isLast then levelTxOpt A (l0 + l) false (tailPrev l) else levelTxOpt A (l0 + l) false (cPrev l))
        then .transmit none else .listen
      | .simNode s => if isTxAct (A.action (l0 + l) false s) then .transmit none else .listen
      | .lastSuffix vec => if levelTxOpt A (l0 + l) false (vec (Fin.mk 0 (by omega))) then .transmit none else .listen
    stepTransmit := fun l isLast st =>
      match st with
      | .srcBoot _ x => .srcBoot 1 x | .srcPrefix vec => .srcPrefix (stepPrefix A l0 vec false)
      | .l1Boot _ x => .l1Boot 2 x | .bootWake => .bootAct
      | .bootAct => if isLast then .lastSuffix (tailInit l) else stOf (cCurr l)
      | .simNode s => .simNode (A.stepTransmit (l0 + l) false s)
      | .lastSuffix vec => .lastSuffix (stepSuffix A l0 l vec false)
    stepListen := fun l isLast st obs =>
      match st with
      | .srcBoot step x =>
        if step < 3 then .srcBoot (step + 1) x else .srcPrefix (fun i => levelExec A 12 (embed x) (l0 + t0 + 2) i.val)
      | .srcPrefix vec => .srcPrefix (stepPrefix A l0 vec (cdObsToBeep obs))
      | .l1Boot step x =>
        if step < 3 then .l1Boot (step + 1) x else stOf (levelExec A 12 (embed x) (l0 + t0 + 2) (l0 + 1))
      | .bootWake => .bootAct
      | .bootAct => if isLast then .lastSuffix (tailInit l) else stOf (cCurr l)
      | .simNode s => .simNode (A.stepListen (l0 + l) false s (collapseObs obs))
      | .lastSuffix vec => .lastSuffix (stepSuffix A l0 l vec (cdObsToBeep obs))
    output := fun _ _ _ => none }

/-- **Observation 5.21 & Lemma 5.22 (Nanahji 2022):** Prefix equality between `E_{12}` and
`E_{l0 + D + 6}` through round `l0 + t0 + 2`, plus propagation of indistinguishability across all
levels `l0 .. l0 + D + 6` through `t0` rounds after waking up. -/
private theorem obs5_21_and_lemma5_22 {k k' l0 t0 : Nat}
    (hl0 : 2 <= l0) (hl0U : l0 <= 4) (ht0 : 3 <= t0) (ht0U : t0 <= 5)
    (A : CDAlgo (Fin (narayana (k - 1) + 1))) (hP : HasPropertyPAlg k A)
    (embed : Fin (narayana (k' - 1) + 1) -> Fin (narayana (k - 1) + 1))
    (hind : forall x y t, t <= t0 -> levelExec A 12 (embed x) (l0 + t) l0 = levelExec A 12 (embed y) (l0 + t) l0) :
    (forall D, 12 <= D -> forall mu i t, i <= l0 + 1 -> t <= l0 + t0 + 2 ->
      levelExec A (l0 + D + 6) mu t i = levelExec A 12 mu t i) /\
    (forall D, 12 <= D -> forall x y l t, l <= D + 6 -> t <= t0 ->
      levelExec A (l0 + D + 6) (embed x) (l0 + l + t) (l0 + l) =
        levelExec A (l0 + D + 6) (embed y) (l0 + l + t) (l0 + l)) := by
  have h521 : forall D, 12 <= D -> forall mu i t, i <= l0 + 1 -> t <= l0 + t0 + 2 ->
      levelExec A (l0 + D + 6) mu t i = levelExec A 12 mu t i := fun D hD mu i t hi ht =>
    ((lemma5_14_prefix_indep_of_D A (D := 12) (D' := l0 + D + 6) (l := 12) (by omega) (Nat.le_refl 12) (by omega)
      mu t (fun ha => corollary5_5_earliest_wake A 12 mu (by omega) (Nat.le_refl 12)
        (awake_mono A 12 mu ha (by omega)))).1 i (by omega)).symm
  refine And.intro h521 (fun D hD x y l t hl ht => ?_)
  exact lemma5_9_indist_propagates A (D := l0 + D + 6) (by omega) (embed x) (embed y)
    (hP.1 (l0 + D + 6) (by omega) (embed x)) (hP.1 (l0 + D + 6) (by omega) (embed y)) hl0 (by omega)
    (fun t' ht' => by rw [h521 D hD (embed x) l0 (l0 + t') (by omega) (by omega),
      h521 D hD (embed y) l0 (l0 + t') (by omega) (by omega)]; exact hind x y t' ht')
    t ht (l0 + l) (by omega) (by omega)

/-- **Lemmas 5.23 & 5.24 (Nanahji 2022):** If `A` has `P(k)` and `embed` maps `w_{k'-1} + 1`
distinct messages (`k' = k - t0 + 2`, `2 <= l0 <= 4`, `3 <= t0 <= 5`) to messages indistinguishable
at level `l0` for `0 <= t <= t0` on `E_{12}`, then `buildAPrime` simulates `A` with constant time
shift `l0 + t0 - 2` and therefore has property `P(k')`. -/
theorem lemma5_24_reduce_propertyP {k l0 t0 : Nat}
    (hl0 : 2 <= l0) (hl0U : l0 <= 4) (ht0 : 3 <= t0) (ht0U : t0 <= 5) (hk' : 3 <= k - t0 + 2)
    (A : CDAlgo (Fin (narayana (k - 1) + 1))) (hP : HasPropertyPAlg k A)
    (embed : Fin (narayana (k - t0 + 2 - 1) + 1) -> Fin (narayana (k - 1) + 1))
    (hinj : forall x y, embed x = embed y -> x = y)
    (hind : forall x y t, t <= t0 ->
      levelExec A 12 (embed x) (l0 + t) l0 = levelExec A 12 (embed y) (l0 + t) l0) :
    HasPropertyP (k - t0 + 2) := by
  let k' := k - t0 + 2; have hm' : 0 < narayana (k' - 1) + 1 := by omega
  let A' := buildAPrime A l0 t0 hm' embed; let mu0 := embed (Fin.mk 0 hm'); let shift := l0 + t0 - 2
  have h52122 := obs5_21_and_lemma5_22 hl0 hl0U ht0 ht0U A hP embed hind
  have hna55 : forall D' mu l' t', 1 <= l' -> l' <= D' -> t' <= l' - 1 -> Not (AwakeAt A D' mu l' t') :=
    fun D' mu l' t' hl' hl'D ht' ha => corollary5_5_earliest_wake A D' mu hl' hl'D (awake_mono A D' mu ha ht')
  have hcEq : forall (D : Nat), 12 <= D -> forall (x : Fin (narayana (k' - 1) + 1)) (l t : Nat),
      2 <= l -> l <= D - 1 -> t <= t0 ->
      levelExec A (l0 + refDim l + 6) mu0 (l0 + l + t) (l0 + l) =
        levelExec A (l0 + D + 6) (embed x) (l0 + l + t) (l0 + l) := by
    intro D hD x l t hl hlD ht; let Dbig := max D (refDim l) + 1
    have hL1 : l0 + l + t0 + 1 <= l0 + refDim l + 6 := by dsimp [refDim]; omega
    have hL2 : l0 + l + t0 + 1 <= l0 + D + 6 := by omega
    have he1 := (lemma5_14_prefix_indep_of_D A (D' := l0 + Dbig + 6) (by omega) hL1
      (by dsimp [Dbig]; omega) mu0 (l0 + l + t) (hna55 _ mu0 _ _ (by omega) hL1 (by omega))).1 (l0 + l) (by omega)
    have he2 := (lemma5_14_prefix_indep_of_D A (D' := l0 + Dbig + 6) (by omega) hL2
      (by dsimp [Dbig]; omega) mu0 (l0 + l + t) (hna55 _ mu0 _ _ (by omega) hL2 (by omega))).1 (l0 + l) (by omega)
    rw [he1, <- he2]; exact h52122.2 D hD (Fin.mk 0 hm') x l t (by omega) ht
  have htailEq : forall (D : Nat), 12 <= D -> forall (x : Fin (narayana (k' - 1) + 1)) (i t : Nat),
      i <= 6 -> t <= t0 ->
      levelExec A (l0 + D + 6) mu0 (l0 + D + t) (l0 + D + i) =
        levelExec A (l0 + D + 6) (embed x) (l0 + D + t) (l0 + D + i) := by
    intro D hD x i t hi ht; by_cases hlt : t < i
    . rw [eq_none_of_not_awake (hna55 (l0 + D + 6) mu0 _ _ (by omega) (by omega) (by omega)),
          eq_none_of_not_awake (hna55 (l0 + D + 6) (embed x) _ _ (by omega) (by omega) (by omega))]
    . have h := h52122.2 D hD (Fin.mk 0 hm') x (D + i) (t - i) (by omega) (by omega)
      rw [show l0 + (D + i) = l0 + D + i by omega, show l0 + D + i + (t - i) = l0 + D + t by omega] at h; exact h
  have hsim : forall (D : Nat), 12 <= D -> forall (x : Fin (narayana (k' - 1) + 1)) (T : Nat),
      (levelExec A' D x T 0 = if T < 4 then some (.srcBoot T x) else
        some (.srcPrefix (fun i => levelExec A (l0 + D + 6) (embed x) (T + shift) i.val))) /\
      (levelExec A' D x T 1 = if T = 0 then none else if T < 4 then some (.l1Boot T x) else
        (levelExec A (l0 + D + 6) (embed x) (T + shift) (l0 + 1)).map .simNode) /\
      (forall l, 2 <= l -> l <= D - 1 ->
        levelExec A' D x T l =
          if T < l then none else if T = l then some .bootWake else if T = l + 1 then some .bootAct
          else (levelExec A (l0 + D + 6) (embed x) (T + shift) (l0 + l)).map .simNode) /\
      (levelExec A' D x T D =
        if T < D then none else if T = D then some .bootWake else if T = D + 1 then some .bootAct
        else some (.lastSuffix (fun i => levelExec A (l0 + D + 6) (embed x) (T + shift) (l0 + D + i.val)))) := by
    intro D hD x T; induction T with
    | zero =>
      refine And.intro (by simp [levelExec, A', buildAPrime]) (And.intro (by simp [levelExec])
        (And.intro (fun l hl _ => by simp [levelExec, show Not (l = 0) by omega, show 0 < l by omega])
          (by simp [levelExec, show Not (D = 0) by omega, show 0 < D by omega])))
    | succ T ih =>
      have htx1_ge4 : 4 <= T -> levelTxOpt A' 1 false (levelExec A' D x T 1) =
          levelTxOpt A (l0 + 1) false (levelExec A (l0 + D + 6) (embed x) (T + shift) (l0 + 1)) := by
        intro h4; rw [ih.2.1]; simp only [show Not (T = 0) by omega, show Not (T < 4) by omega, ite_false]
        cases levelExec A (l0 + D + 6) (embed x) (T + shift) (l0 + 1) with
        | none => rfl | some _ => simp only [Option.map_some, levelTxOpt, A', buildAPrime, isTxAct_ite]
      have htxMid : forall l, 2 <= l -> l <= D - 1 -> l + 1 <= T ->
          levelTxOpt A' l false (levelExec A' D x T l) =
            levelTxOpt A (l0 + l) false (levelExec A (l0 + D + 6) (embed x) (T + shift) (l0 + l)) := by
        intro l hl hlD hge; rw [ih.2.2.1 l hl hlD]
        simp only [show Not (T < l) by omega, show Not (T = l) by omega, ite_false]
        by_cases heq : T = l + 1
        . subst heq; simp only [ite_true]; dsimp only [levelTxOpt, A', buildAPrime]
          simp only [Bool.false_eq_true, ite_false]
          rw [isTxAct_ite, show l + 1 + shift = l0 + l + (t0 - 1) by dsimp [shift]; omega,
            show l0 + l + t0 - 1 = l0 + l + (t0 - 1) by omega, hcEq D hD x l (t0 - 1) hl hlD (by omega)]
        . simp only [heq, ite_false]
          cases levelExec A (l0 + D + 6) (embed x) (T + shift) (l0 + l) with
          | none => rfl | some _ => simp only [Option.map_some, levelTxOpt, A', buildAPrime, isTxAct_ite]
      have htxD_ge : D + 1 <= T -> levelTxOpt A' D true (levelExec A' D x T D) =
          levelTxOpt A (l0 + D) false (levelExec A (l0 + D + 6) (embed x) (T + shift) (l0 + D)) := by
        intro hge; rw [ih.2.2.2]; simp only [show Not (T < D) by omega, show Not (T = D) by omega, ite_false]
        by_cases heq : T = D + 1
        . subst heq; have ht := htailEq D hD x 0 (t0 - 1) (Nat.zero_le 6) (by omega); simp only [Nat.add_zero] at ht
          simp only [ite_true]; dsimp only [levelTxOpt, A', buildAPrime]; simp only [ite_true]
          rw [isTxAct_ite, show D + 1 + shift = l0 + D + (t0 - 1) by dsimp [shift]; omega,
            show l0 + D + t0 - 1 = l0 + D + (t0 - 1) by omega, ht]
        . simp only [heq, ite_false]; dsimp only [levelTxOpt, A', buildAPrime]; exact isTxAct_ite _ _
      refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
      . conv => lhs; unfold levelExec levelStepNode
        rw [ih.1, show decide (0 = D) = false by simp; omega]
        by_cases hT3 : T < 3
        . simp only [show T < 4 by omega, show T + 1 < 4 by omega, ite_true]
          cases T with | zero => simp [A', buildAPrime] | succ _ => simp [A', buildAPrime, hT3]
        . by_cases hT3eq : T = 3
          . subst hT3eq; simp only [show 3 < 4 by omega, ite_true, show Not (3 + 1 < 4) by omega, ite_false]
            dsimp only [A', buildAPrime]; simp only [show Not (3 = 0) by omega, show Not (3 < 3) by omega, ite_false]
            congr 2; funext i; rw [show 3 + 1 + shift = l0 + t0 + 2 by dsimp [shift]; omega]
            exact (h52122.1 D hD (embed x) i.val (l0 + t0 + 2) (by have := i.isLt; omega) (Nat.le_refl _)).symm
          . have h4 : 4 <= T := by omega
            simp only [show Not (T < 4) by omega, show Not (T + 1 < 4) by omega, ite_false]
            have hobs0 : cdObsToBeep (levelObs A' D (levelExec A' D x T) 0) =
                levelTxOpt A (l0 + 1) false (levelExec A (l0 + D + 6) (embed x) (T + shift) (l0 + 1)) := by
              unfold levelObs; rw [htx1_ge4 h4, cdObsToBeep_ite]
            have hd1 : decide (l0 + 1 = l0 + D + 6) = false := (by simp; omega); dsimp only [A', buildAPrime]
            cases hcur : levelTxOpt A l0 false (levelExec A (l0 + D + 6) (embed x) (T + shift) l0) with
            | true =>
              simp only [ite_true]; congr 2; funext i
              rw [stepPrefix_tx_indep A _ false _ hcur, show T + 1 + shift = T + shift + 1 by omega]
              exact stepPrefix_eq A hl0 (by omega) (embed x) (T + shift)
                (fun j => levelExec A (l0 + D + 6) (embed x) (T + shift) j.val) (fun _ => rfl) _ rfl i
            | false =>
              simp only [Bool.false_eq_true, ite_false]; congr 2; funext i
              rw [show T + 1 + shift = T + shift + 1 by omega]
              exact stepPrefix_eq A hl0 (by omega) (embed x) (T + shift)
                (fun j => levelExec A (l0 + D + 6) (embed x) (T + shift) j.val) (fun _ => rfl) _
                (hobs0.trans (by rw [hd1])) i
      . conv => lhs; unfold levelExec levelStepNode
        rw [ih.2.1, show decide (1 = D) = false by simp; omega]
        cases T with
        | zero =>
          simp only [ite_true, show Not (0 + 1 = 0) by omega, ite_false, show 0 + 1 < 4 by omega]
          unfold levelObs; rw [ih.1, ih.2.2.1 2 (Nat.le_refl 2) (by omega)]
          simp [A', buildAPrime, levelTxOpt, levelTxMsgOpt, txMsgOf]
        | succ T1 =>
          simp only [show Not (T1 + 1 = 0) by omega, show Not (T1 + 1 + 1 = 0) by omega, ite_false]
          by_cases hT3 : T1 + 1 < 3
          . simp only [show T1 + 1 < 4 by omega, show T1 + 1 + 1 < 4 by omega, ite_true]
            cases T1 with | zero => simp [A', buildAPrime] | succ _ => simp [A', buildAPrime, hT3]
          . by_cases hT3eq : T1 + 1 = 3
            . rw [hT3eq]; simp only [show 3 < 4 by omega, ite_true, show Not (3 + 1 < 4) by omega, ite_false]
              rw [show 3 + 1 + shift = l0 + t0 + 2 by dsimp [shift]; omega,
                h52122.1 D hD (embed x) (l0 + 1) (l0 + t0 + 2) (Nat.le_refl _) (Nat.le_refl _)]
              dsimp only [A', buildAPrime]; simp only [show Not (3 = 1) by omega, show Not (3 < 3) by omega, ite_false]
              cases hst : levelExec A 12 (embed x) (l0 + t0 + 2) (l0 + 1) with
              | some _ => rfl
              | none =>
                have ha := awake_mono A 12 (embed x) (t2 := l0 + t0 + 2)
                  (hP.1 12 (Nat.le_refl 12) (embed x) (l0 + 1) (by omega) (by omega)).2.2 (by omega)
                unfold AwakeAt at ha; rw [hst] at ha; cases ha
            . have h4 : 4 <= T1 + 1 := by omega
              simp only [show Not (T1 + 1 < 4) by omega, show Not (T1 + 1 + 1 < 4) by omega, ite_false]
              have hobs1 : collapseObs (levelObs A' D (levelExec A' D x (T1 + 1)) 1) =
                  levelObs A (l0 + D + 6) (levelExec A (l0 + D + 6) (embed x) (T1 + 1 + shift)) (l0 + 1) := by
                rw [levelObs_ge2 A (l0 + D + 6) _ (by omega), show l0 + 1 - 1 = l0 by omega,
                  show l0 + 1 + 1 = l0 + 2 by omega, show decide (l0 + 2 = l0 + D + 6) = false by simp; omega]
                unfold collapseObs levelObs
                rw [show decide (2 = D) = false by simp; omega, htxMid 2 (Nat.le_refl 2) (by omega) (by omega)]
                simp only [show l0 + 1 < l0 + D + 6 by omega, ite_true]
                cases levelTxOpt A (l0 + 2) false (levelExec A (l0 + D + 6) (embed x) (T1 + 1 + shift) (l0 + 2)) with
                | true => simp [cdObsToBeep]
                | false =>
                  simp only [Bool.false_eq_true, ite_false, Bool.or_false]; rw [ih.1]
                  simp only [show Not (T1 + 1 < 4) by omega, ite_false]; unfold levelTxMsgOpt A' buildAPrime; dsimp only
                  by_cases hx : levelTxOpt A l0 false
                      (levelExec A (l0 + D + 6) (embed x) (T1 + 1 + shift) l0) = true <;>
                    simp [hx, txMsgOf, cdObsToBeep]
              rw [show T1 + 1 + 1 + shift = (T1 + 1 + shift) + 1 by omega]
              conv => rhs; unfold levelExec; dsimp only
              rw [show decide (l0 + 1 = l0 + D + 6) = false by simp; omega]; unfold levelStepNode
              cases hst : levelExec A (l0 + D + 6) (embed x) (T1 + 1 + shift) (l0 + 1) with
              | none =>
                have hsh : shift = l0 + t0 - 2 := rfl
                have ha := awake_mono A (l0 + D + 6) (embed x) (t2 := T1 + 1 + shift)
                  (hP.1 (l0 + D + 6) (by omega) (embed x) (l0 + 1) (by omega) (by omega)).2.2 (by omega)
                unfold AwakeAt at ha; rw [hst] at ha; cases ha
              | some st =>
                dsimp only [Option.map_some, A', buildAPrime]
                cases ha : A.action (l0 + 1) false st with
                | transmit _ => simp [isTxAct]
                | listen => simp only [isTxAct, Bool.false_eq_true, ite_false]; congr 3
      . intro l hl hlD; conv => lhs; unfold levelExec levelStepNode
        rw [ih.2.2.1 l hl hlD, show decide (l = D) = false by simp; omega]
        by_cases hlt1 : T + 1 < l
        . simp only [show T < l by omega, hlt1, ite_true]
          have hobs : levelObs A' D (levelExec A' D x T) l = .silence := by
            rw [levelObs_ge2 A' D _ hl]
            have htn : levelTxOpt A' (l + 1) (decide (l + 1 = D)) (levelExec A' D x T (l + 1)) = false := by
              by_cases h3D : l + 1 = D
              . rw [h3D, ih.2.2.2]; simp [show T < D by omega, levelTxOpt]
              . rw [ih.2.2.1 (l + 1) (by omega) (by omega)]; simp [show T < l + 1 by omega, levelTxOpt]
            have htp : levelTxOpt A' (l - 1) false (levelExec A' D x T (l - 1)) = false := by
              by_cases h1 : l - 1 = 1
              . rw [h1, ih.2.1]; simp [show T = 0 by omega, levelTxOpt]
              . rw [ih.2.2.1 (l - 1) (by omega) (by omega)]; simp [show T < l - 1 by omega, levelTxOpt]
            simp [htp, htn, show l < D by omega]
          rw [hobs]
        . by_cases heq1 : T + 1 = l
          . simp only [show T < l by omega, heq1, Nat.lt_irrefl, ite_false, ite_true]
            have hobs : levelObs A' D (levelExec A' D x T) l = .collision := by
              rw [levelObs_ge2 A' D _ hl]
              have htp : levelTxOpt A' (l - 1) false (levelExec A' D x T (l - 1)) = true := by
                by_cases h1 : l - 1 = 1
                . rw [h1, ih.2.1]; simp [show T = 1 by omega, levelTxOpt, A', buildAPrime, isTxAct]
                . rw [ih.2.2.1 (l - 1) (by omega) (by omega)]
                  simp [show T = l - 1 by omega, levelTxOpt, A', buildAPrime, isTxAct]
              simp [htp]
            rw [hobs]; simp [A', buildAPrime, show Not (l = 1) by omega]
          . by_cases heq2 : T = l
            . simp only [heq2, Nat.lt_irrefl, ite_true, show Not (l + 1 < l) by omega,
                show Not (l + 1 = l) by omega, ite_false]; simp [A', buildAPrime]
            . by_cases heq3 : T = l + 1
              . subst heq3
                simp only [show Not (l + 1 < l) by omega, show Not (l + 1 = l) by omega, ite_true,
                  show Not (l + 1 + 1 < l) by omega, show Not (l + 1 + 1 = l) by omega,
                  show Not (l + 1 + 1 = l + 1) by omega, ite_false]
                rw [show l + 1 + 1 + shift = l0 + l + t0 by dsimp [shift]; omega,
                  <- hcEq D hD x l t0 hl hlD (Nat.le_refl t0)]
                dsimp only [A', buildAPrime]; have ha := awake_mono A (l0 + refDim l + 6) mu0
                  (hP.1 (l0 + refDim l + 6) (by dsimp [refDim]; omega) mu0 (l0 + l) (by omega)
                    (by dsimp [refDim]; omega)).2.2 (by omega : l0 + l <= l0 + l + t0)
                cases hc : levelExec A (l0 + refDim l + 6) mu0 (l0 + l + t0) (l0 + l) with
                | none => unfold AwakeAt at ha; rw [hc] at ha; cases ha
                | some _ =>
                  cases levelTxOpt A (l0 + l) false
                    (levelExec A (l0 + refDim l + 6) mu0 (l0 + l + t0 - 1) (l0 + l)) <;> rfl
              . have hge : l + 2 <= T := by omega
                simp only [show Not (T < l) by omega, show Not (T = l) by omega, show Not (T = l + 1) by omega,
                  show Not (T + 1 < l) by omega, show Not (T + 1 = l) by omega,
                  show Not (T + 1 = l + 1) by omega, ite_false]
                have hobsL : collapseObs (levelObs A' D (levelExec A' D x T) l) =
                    levelObs A (l0 + D + 6) (levelExec A (l0 + D + 6) (embed x) (T + shift)) (l0 + l) := by
                  have htp : levelTxOpt A' (l - 1) false (levelExec A' D x T (l - 1)) = levelTxOpt A (l0 + l - 1) false
                      (levelExec A (l0 + D + 6) (embed x) (T + shift) (l0 + l - 1)) := by
                    by_cases h2 : l = 2
                    . subst h2; exact htx1_ge4 (by omega)
                    . simpa [show l0 + (l - 1) = l0 + l - 1 by omega] using
                        htxMid (l - 1) (by omega) (by omega) (by omega)
                  have htn : levelTxOpt A' (l + 1) (decide (l + 1 = D)) (levelExec A' D x T (l + 1)) =
                    levelTxOpt A (l0 + l + 1) false (levelExec A (l0 + D + 6) (embed x) (T + shift) (l0 + l + 1)) := by
                    by_cases htop : l + 1 = D
                    . rw [htop, show l0 + l + 1 = l0 + D by omega]; simp only [decide_true]; exact htxD_ge (by omega)
                    . rw [show decide (l + 1 = D) = false by simp [htop]]
                      simpa [Nat.add_assoc] using htxMid (l + 1) (by omega) (by omega) (by omega)
                  rw [levelObs_ge2 A' D _ hl, levelObs_ge2 A (l0 + D + 6) _ (by omega)]
                  unfold collapseObs; rw [cdObsToBeep_ite]
                  simp only [show l < D by omega, show l0 + l < l0 + D + 6 by omega,
                    show decide (l0 + l + 1 = l0 + D + 6) = false by simp; omega, ite_true, htp, htn]
                rw [show T + 1 + shift = T + shift + 1 by omega]
                conv => rhs; unfold levelExec; dsimp only
                rw [show decide (l0 + l = l0 + D + 6) = false by simp; omega]; unfold levelStepNode
                cases hst : levelExec A (l0 + D + 6) (embed x) (T + shift) (l0 + l) with
                | none =>
                  have hsh : shift = l0 + t0 - 2 := rfl
                  have ha := awake_mono A (l0 + D + 6) (embed x) (t2 := T + shift)
                    (hP.1 (l0 + D + 6) (by omega) (embed x) (l0 + l) (by omega) (by omega)).2.2 (by omega)
                  unfold AwakeAt at ha; rw [hst] at ha; cases ha
                | some st =>
                  dsimp only [Option.map_some, A', buildAPrime]
                  cases ha : A.action (l0 + l) false st with
                  | transmit _ => simp [isTxAct]
                  | listen => simp only [isTxAct, Bool.false_eq_true, ite_false]; congr 3
      . conv => lhs; unfold levelExec levelStepNode
        rw [ih.2.2.2]; simp only [decide_true]
        by_cases hlt1 : T + 1 < D
        . simp only [show T < D by omega, hlt1, ite_true]
          have hobs : levelObs A' D (levelExec A' D x T) D = .silence := by
            rw [levelObs_ge2 A' D _ (by omega), ih.2.2.1 (D - 1) (by omega) (Nat.le_refl _)]
            simp [show T < D - 1 by omega, show Not (D < D) by omega, levelTxOpt]
          rw [hobs]
        . by_cases heq1 : T + 1 = D
          . simp only [show T < D by omega, heq1, Nat.lt_irrefl, ite_false, ite_true]
            have hobs : levelObs A' D (levelExec A' D x T) D = .collision := by
              rw [levelObs_ge2 A' D _ (by omega), ih.2.2.1 (D - 1) (by omega) (Nat.le_refl _)]
              simp [show T = D - 1 by omega, levelTxOpt, A', buildAPrime, isTxAct]
            rw [hobs]; simp [A', buildAPrime, show Not (D = 1) by omega]
          . by_cases heq2 : T = D
            . simp only [heq2, Nat.lt_irrefl, ite_true, show Not (D + 1 < D) by omega,
                show Not (D + 1 = D) by omega, ite_false]; simp [A', buildAPrime]
            . by_cases heq3 : T = D + 1
              . subst heq3
                simp only [show Not (D + 1 < D) by omega, show Not (D + 1 = D) by omega, ite_true,
                  show Not (D + 1 + 1 < D) by omega, show Not (D + 1 + 1 = D) by omega,
                  show Not (D + 1 + 1 = D + 1) by omega, ite_false]
                dsimp only [A', buildAPrime]
                cases levelTxOpt A (l0 + D) false (levelExec A (l0 + D + 6) mu0 (l0 + D + t0 - 1) (l0 + D)) <;>
                  (simp only [ite_true, Bool.false_eq_true, ite_false]; congr 2; funext i;
                    rw [show D + 1 + 1 + shift = l0 + D + t0 by dsimp [shift]; omega];
                    exact htailEq D hD x i.val t0 (by have := i.isLt; omega) (Nat.le_refl t0))
              . have hge : D + 2 <= T := by omega
                simp only [show Not (T < D) by omega, show Not (T = D) by omega, show Not (T = D + 1) by omega,
                  show Not (T + 1 < D) by omega, show Not (T + 1 = D) by omega,
                  show Not (T + 1 = D + 1) by omega, ite_false]
                have hobsD : cdObsToBeep (levelObs A' D (levelExec A' D x T) D) =
                    levelTxOpt A (l0 + D - 1) false (levelExec A (l0 + D + 6) (embed x) (T + shift) (l0 + D - 1)) := by
                  rw [levelObs_ge2 A' D _ (by omega), htxMid (D - 1) (by omega) (Nat.le_refl _) (by omega),
                    show l0 + (D - 1) = l0 + D - 1 by omega]
                  simp only [show Not (D < D) by omega, ite_false, Bool.or_false, cdObsToBeep_ite]
                dsimp only [A', buildAPrime]
                cases hcur : levelTxOpt A (l0 + D) false (levelExec A (l0 + D + 6) (embed x) (T + shift) (l0 + D)) with
                | true =>
                  simp only [ite_true]; congr 2; funext i
                  rw [stepSuffix_tx_indep A l0 D _ false _ (by simpa using hcur),
                    show T + 1 + shift = T + shift + 1 by omega]
                  exact stepSuffix_eq A hl0 (by omega) (embed x) (T + shift)
                    (fun j => levelExec A (l0 + D + 6) (embed x) (T + shift) (l0 + D + j.val)) (fun _ => rfl) _ rfl i
                | false =>
                  simp only [Bool.false_eq_true, ite_false]; congr 2; funext i
                  rw [show T + 1 + shift = T + shift + 1 by omega]
                  exact stepSuffix_eq A hl0 (by omega) (embed x) (T + shift)
                    (fun j => levelExec A (l0 + D + 6) (embed x) (T + shift) (l0 + D + j.val)) (fun _ => rfl) _ hobsD i
  refine Exists.intro A' (And.intro ?_ ?_)
  . intro D hD x l hl hlD; refine And.intro hl (And.intro ?_ ?_)
    . intro ha; unfold AwakeAt at ha; by_cases h1 : l = 1
      . subst h1; rw [(hsim D hD x 0).2.1] at ha; cases ha
      . by_cases htop : l = D
        . rw [htop, (hsim D hD x (D - 1)).2.2.2] at ha; simp [show D - 1 < D by omega] at ha
        . rw [(hsim D hD x (l - 1)).2.2.1 l (by omega) (by omega)] at ha; simp [show l - 1 < l by omega] at ha
    . unfold AwakeAt; by_cases h1 : l = 1
      . subst h1; rw [(hsim D hD x 1).2.1]; rfl
      . by_cases htop : l = D
        . rw [htop, (hsim D hD x D).2.2.2]; simp only [Nat.lt_irrefl, ite_false, ite_true]; rfl
        . rw [(hsim D hD x l).2.2.1 l (by omega) (by omega)]; simp only [Nat.lt_irrefl, ite_false, ite_true]; rfl
  . intro D hD x y hne l hl hlD
    match hP.2 (l0 + D + 6) (by omega) (embed x) (embed y) (fun h => hne (hinj x y h))
        (l0 + l) (by omega) (by omega) with
    | Exists.intro tl (And.intro htl hdiff) =>
      have hgt : t0 < tl := by
        by_cases hle : tl <= t0
        . exact False.elim (hdiff (h52122.2 D hD x y l tl (by omega) hle))
        . omega
      refine Exists.intro (tl - t0 + 2) (And.intro (by omega) ?_); intro heq
      rw [(hsim D hD x (l + (tl - t0 + 2))).2.2.1 l hl hlD, (hsim D hD y (l + (tl - t0 + 2))).2.2.1 l hl hlD] at heq
      simp only [show Not (l + (tl - t0 + 2) < l) by omega, show Not (l + (tl - t0 + 2) = l) by omega,
        show Not (l + (tl - t0 + 2) = l + 1) by omega, ite_false,
        show l + (tl - t0 + 2) + shift = l0 + l + tl by dsimp [shift]; omega] at heq
      apply hdiff
      cases hx : levelExec A (l0 + D + 6) (embed x) (l0 + l + tl) (l0 + l) with
      | none => cases hy : levelExec A (l0 + D + 6) (embed y) (l0 + l + tl) (l0 + l) with
        | none => rfl | some _ => rw [hx, hy] at heq; cases heq
      | some _ => cases hy : levelExec A (l0 + D + 6) (embed y) (l0 + l + tl) (l0 + l) with
        | none => rw [hx, hy] at heq; cases heq | some _ => rw [hx, hy] at heq; cases heq; rfl

end PropertyPAndSimulators

/-! ## Section 3: Strong Induction Refuting `P(k)` and Theorem 5.1 (Section 5.4) -/

section Section54

/-- Canonical message-independent state `c_X(l, t)` for `t in {0, 1, 2}` under `HasPropertyPAlg`. -/
def cXState {k : Nat} (X : CDAlgo (Fin (narayana (k - 1) + 1))) (l : Nat) : Nat -> X.St
  | 0 => wakeState X l
  | 1 => X.stepTransmit l false (wakeState X l)
  | _ =>
    let s1 := X.stepTransmit l false (wakeState X l)
    match X.action l false s1 with
    | .transmit _ => X.stepTransmit l false s1 | .listen => X.stepListen l false s1 .collision

/-- **Lemma 5.25 (Nanahji 2022):** Under `HasPropertyPAlg k X`, for all `D >= 12`, `2 <= l <= D - 2`,
and `t <= 2`, level `l` at round `l + t` occupies `some (cXState X l t)` independently of `mu`. -/
theorem lemma5_25_first_two_rounds {k : Nat} (X : CDAlgo (Fin (narayana (k - 1) + 1)))
    (hP : HasPropertyPAlg k X) {D l : Nat} (hD : 12 <= D) (hl : 2 <= l) (hlD : l <= D - 2)
    (mu : Fin (narayana (k - 1) + 1)) :
    forall t, t <= 2 -> levelExec X D mu (l + t) l = some (cXState X l t) := by
  have ht0 : forall l', 2 <= l' -> l' <= D - 1 -> levelExec X D mu l' l' = some (wakeState X l') := by
    intro l' hl' hl'D; have h := lemma5_6_wake_state X D mu hl' (by omega) (hP.1 D hD mu l' (by omega) (by omega))
    rwa [show decide (l' = D) = false by simp; omega] at h
  have htx0 : forall l', 2 <= l' -> l' <= D - 1 -> isTxAct (X.action l' false (wakeState X l')) = true := by
    intro l' hl' hl'D; have h := observation5_3_prev_transmits X D mu (l := l' + 1) (t := l' + 1)
      (by omega) (by omega) (hP.1 D hD mu (l' + 1) (by omega) (by omega))
    simpa [ht0 l' hl' hl'D, levelTxOpt] using h
  have ht1 : levelExec X D mu (l + 1) l = some (cXState X l 1) := by
    unfold levelExec levelStepNode; rw [ht0 l hl (by omega), show decide (l = D) = false by simp; omega]; dsimp only
    cases ha : X.action l false (wakeState X l) with
    | listen => have h := htx0 l hl (by omega); rw [ha] at h; cases h | transmit _ => rfl
  intro t ht; match t with
  | 0 => exact ht0 l hl (by omega) | 1 => exact ht1
  | 2 =>
    have htxNext : levelTxOpt X (l + 1) false (levelExec X D mu (l + 1) (l + 1)) = true := by
      rw [ht0 (l + 1) (by omega) (by omega)]; exact htx0 (l + 1) (by omega) (by omega)
    have hobs : levelObs X D (levelExec X D mu (l + 1)) l = .collision := by
      rw [levelObs_ge2 X D _ hl, show decide (l + 1 = D) = false by simp; omega]; simp [show l < D by omega, htxNext]
    rw [show l + 2 = (l + 1) + 1 by omega]; unfold levelExec levelStepNode
    rw [ht1, show decide (l = D) = false by simp; omega, hobs]
    unfold cXState; dsimp only; cases X.action l false (X.stepTransmit l false (wakeState X l)) <;> rfl
  | _ + 3 => omega

/-- Explicit base case `~P(3)`: at `k = 3`, `w_2 + 1 = 2` messages cannot be distinguished within
`2` rounds at level `2` on `E_{12}` (contradicts Lemma 5.25). -/
theorem not_hasPropertyP_three : Not (HasPropertyP 3) := by
  intro hex; match hex with
  | Exists.intro X hP =>
    match hP.2 12 (by omega) (Fin.mk 0 (by decide)) (Fin.mk 1 (by decide)) (by decide) 2 (by omega) (by omega) with
    | Exists.intro t (And.intro ht hdiff) =>
      rw [lemma5_25_first_two_rounds X hP (Nat.le_refl 12) (Nat.le_refl 2) (by omega) _ t ht,
        lemma5_25_first_two_rounds X hP (Nat.le_refl 12) (Nat.le_refl 2) (by omega) _ t ht] at hdiff
      exact hdiff rfl

/-- Helper: a `Nodup` list `L` of length `> narayana (k' - 1)` agreeing on `0 .. t0` at level `l0`
yields `HasPropertyP k'` via `lemma5_24_reduce_propertyP`. -/
private theorem reduce_of_nodup_agree {k l0 t0 k' : Nat}
    (hl0 : 2 <= l0) (hl0U : l0 <= 4) (ht0 : 3 <= t0) (ht0U : t0 <= 5) (hk' : 3 <= k') (hkEq : k - t0 + 2 = k')
    (X : CDAlgo (Fin (narayana (k - 1) + 1))) (hP : HasPropertyPAlg k X)
    {L : List (Fin (narayana (k - 1) + 1))} (hnd : L.Nodup) (hlen : narayana (k' - 1) + 1 <= L.length)
    (hagree : forall x y, Membership.mem L x -> Membership.mem L y ->
      forall t, t <= t0 -> levelExec X 12 x (l0 + t) l0 = levelExec X 12 y (l0 + t) l0) : HasPropertyP k' := by
  have hcast : narayana (k - t0 + 2 - 1) + 1 = narayana (k' - 1) + 1 := by rw [hkEq]
  let embed : Fin (narayana (k - t0 + 2 - 1) + 1) -> Fin (narayana (k - 1) + 1) :=
    fun i => L[i.val]'(by have := i.isLt; omega)
  have hred := lemma5_24_reduce_propertyP (k := k) (l0 := l0) (t0 := t0) hl0 hl0U ht0 ht0U (by omega) X hP embed
    (fun x y hxy => Fin.ext (nodup_getElem_inj hnd _ _ hxy))
    (fun x y t ht => hagree (embed x) (embed y) (List.getElem_mem _) (List.getElem_mem _) t ht)
  rwa [hkEq] at hred

/-- **Lemma 5.26 (Nanahji 2022):** Under minimality of `k >= 4` (`~P(k - 1)`), for `2 <= l <= 4`,
at most `w_{k-2}` messages share any single state at level `l` at round `l + 3` on `E_{12}`
(expressed via `GayMP24CAMPBroadcastCore.DistinctCountAtMost`). -/
theorem lemma5_26_round3_fiber_bound {k : Nat} (hk : 4 <= k) (hprev : Not (HasPropertyP (k - 1)))
    (X : CDAlgo (Fin (narayana (k - 1) + 1))) (hP : HasPropertyPAlg k X)
    {l : Nat} (hl : 2 <= l) (hl4 : l <= 4) (q : Option X.St) :
    DistinctCountAtMost (fun mu => levelExec X 12 mu (l + 3) l = q) (narayana (k - 2)) := by
  intro L hnd hL; by_cases hle : L.length <= narayana (k - 2)
  . exact hle
  . apply False.elim (hprev (reduce_of_nodup_agree (k := k) (l0 := l) (t0 := 3) (k' := k - 1)
      hl hl4 (Nat.le_refl 3) (by omega) (by omega) (by omega) X hP hnd
      (by rw [show k - 1 - 1 = k - 2 by omega]; omega) (fun x y hx hy t ht => by
        by_cases ht2 : t <= 2
        . rw [lemma5_25_first_two_rounds X hP (Nat.le_refl 12) hl (by omega) x t ht2,
            lemma5_25_first_two_rounds X hP (Nat.le_refl 12) hl (by omega) y t ht2]
        . rw [show t = 3 by omega, hL x hx, hL y hy])))

/-- Helper: filtering a `Nodup` list preserves `Nodup`. -/
private theorem nodup_filter_list {a : Type} (p : a -> Bool) (xs : List a) (hnd : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd; cases hp : p x with
    | false => simp [hp]; exact ih hnd.2
    | true =>
      simp only [List.filter_cons, hp, ite_true, List.nodup_cons]
      exact And.intro (fun hm => hnd.1 (List.mem_filter.1 hm).1) (ih hnd.2)

/-- Helper: `filter p` and `filter (!p)` partition list length. -/
private theorem length_filter_partition {a : Type} (p : a -> Bool) (xs : List a) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length := by
  induction xs with | nil => rfl | cons x xs ih => cases hp : p x <;> simp [hp] <;> omega

/-- **Strong-Induction Step & Explicit `~P(4)`, `~P(5)`, `[Nanahji22-E3]`, Lemmas 5.27-5.32:**
For every `k >= 3`, no `CDAlgo` has property `P(k)`. -/
theorem not_hasPropertyP : forall k : Nat, 3 <= k -> Not (HasPropertyP k) := by
  have hstrong : forall bound k : Nat, k <= bound -> 3 <= k -> Not (HasPropertyP k) := by
    intro bound; induction bound with
    | zero => intro _ hk h3; omega
    | succ b ih =>
      intro k hkb h3; by_cases hk3 : k = 3
      . subst hk3; exact not_hasPropertyP_three
      . have hk4 : 4 <= k := by omega
        have hih : forall j, 3 <= j -> j < k -> Not (HasPropertyP j) := fun j hj1 hj2 => ih j (by omega) hj1
        intro hex; match hex with
        | Exists.intro X hP =>
          have h25 := fun {l : Nat} => lemma5_25_first_two_rounds X hP (D := 12) (l := l) (Nat.le_refl 12)
          have h526 : forall {l : Nat}, 2 <= l -> l <= 4 -> forall q : Option X.St,
              DistinctCountAtMost (fun mu => levelExec X 12 mu (l + 3) l = q) (narayana (k - 2)) :=
            fun hl hl4 q => lemma5_26_round3_fiber_bound hk4 (hih (k - 1) (by omega) (by omega)) X hP hl hl4 q
          have hwGt : narayana (k - 2) < narayana (k - 1) + 1 := by
            have := narayana_mono (i := k - 2) (j := k - 1) (by omega); omega
          have hc2Lst : forall l, 2 <= l -> l <= 4 -> isTxAct (X.action l false (cXState X l 2)) = false := by
            intro l hl hl4; cases ha : X.action l false (cXState X l 2) with
            | listen => rfl
            | transmit _ =>
              have hle := h526 hl hl4 (some (X.stepTransmit l false (cXState X l 2)))
                (List.finRange _) (List.nodup_finRange _) (fun mu _ => by
                  dsimp only; rw [show l + 3 = (l + 2) + 1 by omega]; unfold levelExec levelStepNode
                  rw [h25 hl (by omega) mu 2 (Nat.le_refl 2), show decide (l = 12) = false by simp; omega]
                  dsimp only; rw [ha])
              simp only [List.length_finRange] at hle; omega
          have hr3_step : forall l, 2 <= l -> l <= 4 -> forall mu, levelExec X 12 mu (l + 3) l =
              some (X.stepListen l false (cXState X l 2) (levelObs X 12 (levelExec X 12 mu (l + 2)) l)) := by
            intro l hl hl4 mu; rw [show l + 3 = (l + 2) + 1 by omega]; unfold levelExec levelStepNode
            rw [h25 hl (by omega) mu 2 (Nat.le_refl 2), show decide (l = 12) = false by simp; omega]; dsimp only
            cases ha : X.action l false (cXState X l 2) with
            | transmit _ => have h := hc2Lst l hl hl4; rw [ha] at h; cases h | listen => rfl
          let qColl (l : Nat) : Option X.St := some (X.stepListen l false (cXState X l 2) .collision)
          let qSil (l : Nat) : Option X.St := some (X.stepListen l false (cXState X l 2) .silence)
          have hr3_cases : forall l, 2 <= l -> l <= 4 -> forall mu,
              levelExec X 12 mu (l + 3) l = qColl l \/ levelExec X 12 mu (l + 3) l = qSil l := fun l hl hl4 mu => by
            rw [hr3_step l hl hl4 mu, levelObs_ge2 X 12 _ hl]
            cases (levelTxOpt X (l - 1) false (levelExec X 12 mu (l + 2) (l - 1)) ||
              if l < 12 then levelTxOpt X (l + 1) (decide (l + 1 = 12)) (levelExec X 12 mu (l + 2) (l + 1)) else false)
            . exact Or.inr rfl
            . exact Or.inl rfl
          have hqNe : forall l, 2 <= l -> l <= 4 -> Not (qColl l = qSil l) := fun l hl hl4 heq => by
            have hle := h526 hl hl4 (qColl l) (List.finRange _) (List.nodup_finRange _) (fun mu _ =>
              (hr3_cases l hl hl4 mu).elim id (fun hs => hs.trans heq.symm))
            simp only [List.length_finRange] at hle; omega
          have h527 : forall l, 2 <= l -> l <= 3 ->
              Not (levelTxOpt X l false (qColl l) = levelTxOpt X l false (qSil l)) := by
            intro l hl hl3 hsame; let b := levelTxOpt X l false (qColl l)
            have htxL : forall mu, levelTxOpt X l false (levelExec X 12 mu (l + 3) l) = b := fun mu =>
              (hr3_cases l hl (by omega) mu).elim (fun h => by rw [h]) (fun h => by rw [h, <- hsame])
            let obs1 : CDObs X.Msg :=
              if b || levelTxOpt X (l + 2) false (some (cXState X (l + 2) 1)) then .collision else .silence
            have hle := h526 (l := l + 1) (by omega) (by omega)
              (some (X.stepListen (l + 1) false (cXState X (l + 1) 2) obs1))
              (List.finRange _) (List.nodup_finRange _) (fun mu _ => by
                dsimp only; rw [hr3_step (l + 1) (by omega) (by omega) mu, levelObs_ge2 X 12 _ (by omega),
                  show l + 1 - 1 = l by omega, show l + 1 + 1 = l + 2 by omega,
                  show decide (l + 2 = 12) = false by simp; omega, show l + 1 + 2 = l + 3 by omega, htxL mu]
                simp only [show l + 1 < 12 by omega, ite_true]
                rw [show l + 3 = (l + 2) + 1 by omega, h25 (by omega) (by omega) mu 1 (by omega)])
            simp only [List.length_finRange] at hle; omega
          let pU : Fin (narayana (k - 1) + 1) -> Bool := fun mu => levelTxOpt X 2 false (levelExec X 12 mu 5 2)
          let U := (List.finRange (narayana (k - 1) + 1)).filter pU
          let U' := (List.finRange (narayana (k - 1) + 1)).filter (fun mu => !(pU mu))
          have hSum : U.length + U'.length = narayana (k - 1) + 1 := by
            simpa [U, U', List.length_finRange] using length_filter_partition pU (List.finRange (narayana (k - 1) + 1))
          have hU_nd : U.Nodup := nodup_filter_list pU _ (List.nodup_finRange _)
          have hU'_nd : U'.Nodup := nodup_filter_list _ _ (List.nodup_finRange _)
          let cTx2 : Option X.St := if levelTxOpt X 2 false (qColl 2) then qColl 2 else qSil 2
          let cLst2 : Option X.St := if levelTxOpt X 2 false (qColl 2) then qSil 2 else qColl 2
          have hSplit2 : forall (b : Bool) (mu : Fin (narayana (k - 1) + 1)), pU mu = b ->
              levelExec X 12 mu 5 2 = if b then cTx2 else cLst2 := by
            intro b mu hpm; have hne2 := h527 2 (Nat.le_refl 2) (by omega)
            cases hr3_cases 2 (Nat.le_refl 2) (by omega) mu with
            | inl hc =>
              have htxc : levelTxOpt X 2 false (qColl 2) = b := by simpa [pU, hc] using hpm
              cases b <;> simp [cTx2, cLst2, htxc, hc]
            | inr hs =>
              have htxs : levelTxOpt X 2 false (qSil 2) = b := by simpa [pU, hs] using hpm
              have htxc : levelTxOpt X 2 false (qColl 2) = !b := by
                cases hc : levelTxOpt X 2 false (qColl 2) <;> cases b <;>
                  first | rfl | exact False.elim (hne2 (hc.trans htxs.symm))
              cases b <;> simp [cTx2, cLst2, htxc, hs]
          have hU_state : forall mu, Membership.mem U mu -> levelExec X 12 mu 5 2 = cTx2 := fun mu hm =>
            hSplit2 true mu (List.mem_filter.1 hm).2
          have hU'_state : forall mu, Membership.mem U' mu -> levelExec X 12 mu 5 2 = cLst2 := fun mu hm =>
            hSplit2 false mu (by have h := (List.mem_filter.1 hm).2; cases hb : pU mu <;> simp_all)
          have hU_le : U.length <= narayana (k - 2) := h526 (Nat.le_refl 2) (by omega) cTx2 U hU_nd hU_state
          have hU'_le : U'.length <= narayana (k - 2) := h526 (Nat.le_refl 2) (by omega) cLst2 U' hU'_nd hU'_state
          by_cases hk4eq : k = 4
          . subst hk4eq; simp [narayana] at hSum hU_le hU'_le; omega
          . have hk5 : 5 <= k := by omega
            have hcTx2_some : Exists fun st => cTx2 = some st /\ isTxAct (X.action 2 false st) = true := by
              have hne2 := h527 2 (Nat.le_refl 2) (by omega); dsimp only [cTx2]
              cases hc : levelTxOpt X 2 false (qColl 2) with
              | true => exact Exists.intro _ (And.intro rfl (by simpa [qColl, levelTxOpt] using hc))
              | false =>
                have hs : levelTxOpt X 2 false (qSil 2) = true := by
                  cases h : levelTxOpt X 2 false (qSil 2) with
                  | true => rfl | false => exact False.elim (hne2 (hc.trans h.symm))
                exact Exists.intro _ (And.intro rfl (by simpa [qSil, levelTxOpt] using hs))
            match hcTx2_some with
            | Exists.intro stTx2 (And.intro hcTx2Eq hstTx2) =>
              have hU_r6 : forall mu, Membership.mem U mu ->
                  levelExec X 12 mu 6 2 = some (X.stepTransmit 2 false stTx2) := by
                intro mu hmu; unfold levelExec levelStepNode
                rw [hU_state mu hmu, hcTx2Eq, show decide (2 = 12) = false by decide]; dsimp only
                cases ha : X.action 2 false stTx2 with | listen => rw [ha] at hstTx2; cases hstTx2 | transmit _ => rfl
              by_cases hk5eq : k = 5
              . subst hk5eq
                have hU2 : 2 <= U.length := by change _ = 4 at hSum; change _ <= 2 at hU'_le; omega
                have hne01 : Not (U[0]'(by omega) = U[1]'(by omega)) :=
                  fun h => by have := nodup_getElem_inj hU_nd (by omega) (by omega) h; omega
                match hP.2 12 (Nat.le_refl 12) (U[0]'(by omega)) (U[1]'(by omega)) hne01 2 (by omega) (by omega) with
                | Exists.intro t (And.intro ht hdiff) =>
                  match t with
                  | 0 | 1 | 2 =>
                    rw [h25 (Nat.le_refl 2) (by omega) _ _ (by omega),
                      h25 (Nat.le_refl 2) (by omega) _ _ (by omega)] at hdiff; exact hdiff rfl
                  | 3 => rw [hU_state _ (List.getElem_mem _), hU_state _ (List.getElem_mem _)] at hdiff; exact hdiff rfl
                  | 4 => rw [hU_r6 _ (List.getElem_mem _), hU_r6 _ (List.getElem_mem _)] at hdiff; exact hdiff rfl
                  | _ + 5 => omega
              . have hk6 : 6 <= k := by omega
                have hNar_k1 : narayana (k - 1) = narayana (k - 2) + narayana (k - 4) := by
                  rw [show k - 1 = (k - 4) + 3 by omega]; simp [narayana, show k - 4 + 2 = k - 2 by omega]
                have h529 : levelTxOpt X 3 false (qColl 3) = false := by
                  cases hq3 : levelTxOpt X 3 false (qColl 3) with
                  | false => rfl
                  | true =>
                    have hU_l3_r6 : forall mu, Membership.mem U mu -> levelExec X 12 mu 6 3 = qColl 3 := by
                      intro mu hmu
                      have htx2 : levelTxOpt X 2 false (levelExec X 12 mu 5 2) = true := (List.mem_filter.1 hmu).2
                      rw [show (6 : Nat) = 3 + 3 by rfl, hr3_step 3 (by omega) (by omega) mu,
                        levelObs_ge2 X 12 _ (by omega)]; simp [htx2, qColl]
                    let s24 := X.stepTransmit 2 false stTx2; let s25 := match X.action 2 false s24 with
                      | .transmit _ => X.stepTransmit 2 false s24 | .listen => X.stepListen 2 false s24 .collision
                    have hU_r7 : forall mu, Membership.mem U mu -> levelExec X 12 mu 7 2 = some s25 := fun mu hmu => by
                      unfold levelExec levelStepNode; rw [hU_r6 mu hmu, show decide (2 = 12) = false by decide]
                      have hobs7 : levelObs X 12 (levelExec X 12 mu 6) 2 = .collision := by
                        rw [levelObs_ge2 X 12 _ (Nat.le_refl 2), hU_l3_r6 mu hmu,
                          show decide (3 = 12) = false by decide]; simp [hq3]
                      rw [hobs7]; dsimp only [s25, s24]; cases X.action 2 false s24 <;> rfl
                    exact False.elim (hih (k - 3) (by omega) (by omega)
                      (reduce_of_nodup_agree (k := k) (l0 := 2) (t0 := 5) (k' := k - 3)
                        (Nat.le_refl 2) (by omega) (by omega) (Nat.le_refl 5) (by omega) (by omega) X hP hU_nd
                        (by rw [show k - 3 - 1 = k - 4 by omega]; omega) (fun x y hx hy t ht => by
                          match t with
                          | 0 | 1 | 2 => rw [h25 (Nat.le_refl 2) (by omega) x _ (by omega),
                              h25 (Nat.le_refl 2) (by omega) y _ (by omega)]
                          | 3 => rw [hU_state x hx, hU_state y hy] | 4 => rw [hU_r6 x hx, hU_r6 y hy]
                          | 5 => rw [hU_r7 x hx, hU_r7 y hy] | _ + 6 => omega)))
                have h530 : isTxAct (X.action 4 false (cXState X 4 1)) = false := by
                  cases htx4 : isTxAct (X.action 4 false (cXState X 4 1)) with
                  | false => rfl
                  | true =>
                    have hle := h526 (l := 3) (by omega) (by omega) (qColl 3)
                      (List.finRange _) (List.nodup_finRange _) (fun mu _ => by
                        dsimp only; rw [hr3_step 3 (by omega) (by omega) mu, levelObs_ge2 X 12 _ (by omega),
                          show (3 + 2 : Nat) = 4 + 1 by rfl, show decide (4 = 12) = false by decide,
                          h25 (by omega) (by omega) mu 1 (by omega)]
                        simp [levelTxOpt, htx4, qColl])
                    simp only [List.length_finRange] at hle; omega
                have hqSil3_tx : levelTxOpt X 3 false (qSil 3) = true := by
                  have hne3 := h527 3 (by omega) (Nat.le_refl 3)
                  cases hs : levelTxOpt X 3 false (qSil 3) with
                  | true => rfl | false => exact False.elim (hne3 (h529.trans hs.symm))
                have h531 : forall mu, Membership.mem U' mu -> levelExec X 12 mu 6 3 = qSil 3 := fun mu hmu => by
                  have htx2 : levelTxOpt X 2 false (levelExec X 12 mu 5 2) = false := by
                    have h := (List.mem_filter.1 hmu).2; cases hb : pU mu <;> simp_all [pU]
                  rw [show (6 : Nat) = 3 + 3 by rfl, hr3_step 3 (by omega) (by omega) mu,
                    levelObs_ge2 X 12 _ (by omega), show (3 + 2 : Nat) = 5 by rfl, htx2, show (5 : Nat) = 4 + 1 by rfl,
                    show decide (4 = 12) = false by decide, h25 (by omega) (by omega) mu 1 (by omega)]
                  simp [levelTxOpt, h530, qSil]
                have hU'_l3_r7 : forall mu, Membership.mem U' mu ->
                    levelExec X 12 mu 7 3 =
                      some (X.stepTransmit 3 false (X.stepListen 3 false (cXState X 3 2) .silence)) := by
                  intro mu hmu; unfold levelExec levelStepNode
                  rw [h531 mu hmu, show decide (3 = 12) = false by decide]; dsimp only [qSil]
                  cases ha : X.action 3 false (X.stepListen 3 false (cXState X 3 2) .silence) with
                  | listen => simp [qSil, levelTxOpt, ha, isTxAct] at hqSil3_tx | transmit _ => rfl
                have hFiber4 : forall (l : Nat) (L : List (Fin (narayana (k - 1) + 1))) (s3 s4 : Option X.St),
                    2 <= l -> l <= 4 -> L.Nodup ->
                    (forall mu, Membership.mem L mu -> levelExec X 12 mu (l + 3) l = s3) ->
                    (forall mu, Membership.mem L mu -> levelExec X 12 mu (l + 4) l = s4) ->
                    L.length <= narayana (k - 3) := fun l L s3 s4 hl hl4 hnd h3 h4 => by
                  by_cases hle : L.length <= narayana (k - 3)
                  . exact hle
                  . exact False.elim (hih (k - 2) (by omega) (by omega)
                      (reduce_of_nodup_agree (k := k) (l0 := l) (t0 := 4) (k' := k - 2)
                        hl hl4 (by omega) (by omega) (by omega) (by omega) X hP hnd
                        (by rw [show k - 2 - 1 = k - 3 by omega]; omega) (fun x y hx hy t ht => by
                          match t with
                          | 0 | 1 | 2 => rw [h25 hl (by omega) x _ (by omega), h25 hl (by omega) y _ (by omega)]
                          | 3 => rw [h3 x hx, h3 y hy] | 4 => rw [h4 x hx, h4 y hy] | _ + 5 => omega)))
                have hU_le3 := hFiber4 2 U cTx2 _ (Nat.le_refl 2) (by omega) hU_nd hU_state hU_r6
                have hU'_le3 := hFiber4 3 U' (qSil 3) _ (by omega) (by omega) hU'_nd h531 hU'_l3_r7
                have hNar_k3 : narayana (k - 3) = narayana (k - 4) + narayana (k - 6) := by
                  rw [show k - 3 = (k - 6) + 3 by omega]; simp [narayana, show k - 6 + 2 = k - 4 by omega]
                have hNar_k2 : narayana (k - 2) = narayana (k - 3) + narayana (k - 5) := by
                  rw [show k - 2 = (k - 5) + 3 by omega]; simp [narayana, show k - 5 + 2 = k - 3 by omega]
                have hMono65 : narayana (k - 6) <= narayana (k - 5) := narayana_mono (by omega); omega
  exact fun k hk => hstrong k k (Nat.le_refl k) hk

/-- Explicit `~P(4)` theorem (closing the missing `k = 4` base case in Nanahji 2022 Section 5.4). -/
theorem not_hasPropertyP_four : Not (HasPropertyP 4) := not_hasPropertyP 4 (by omega)

/-- Explicit `~P(5)` theorem. -/
theorem not_hasPropertyP_five : Not (HasPropertyP 5) := not_hasPropertyP 5 (by omega)

/-- **Theorem 5.1 (Nanahji 2022):** For every `m >= 2` (`r = minNarayanaRounds m >= 3`) and every
deterministic collision-detection algorithm `B : CDAlgo (Fin m)`, there exist `D >= 12` and a
message `mu : Fin m` such that `B` fails to complete broadcast on `E_D` within `D + r - 1` rounds
(so at least `D + r` rounds are required). -/
theorem theorem5_1_cd_lower_bound {m : Nat} (hm : 2 <= m) (B : CDAlgo (Fin m)) :
    Exists fun D : Nat => 12 <= D /\
      Exists fun mu : Fin m =>
        Not (CDSolvesIn (edGraph D) B mu (D + minNarayanaRounds m - 1)) := by
  let r := minNarayanaRounds m; have hr3 : 3 <= r := minNarayanaRounds_ge_three hm
  have hleM : narayana (r - 1) + 1 <= m := narayana_pred_lt hm
  apply Classical.byContradiction; intro hno
  have hall : forall D, 12 <= D -> forall mu : Fin m, CDSolvesIn (edGraph D) B mu (D + r - 1) :=
    fun D hD mu => Classical.byContradiction (fun hfail => hno (Exists.intro D (And.intro hD (Exists.intro mu hfail))))
  let Bres : CDAlgo (Fin (narayana (r - 1) + 1)) := {
    St := B.St, Msg := B.Msg, initSource := fun mu => B.initSource (Fin.castLE hleM mu),
    wakeTrans := B.wakeTrans, action := B.action, stepTransmit := B.stepTransmit, stepListen := B.stepListen,
    output := fun l isLast st => match B.output l isLast st with
      | none => none | some out => if h : out.val < narayana (r - 1) + 1 then some (Fin.mk out.val h) else none }
  have hlvEq : forall (D : Nat) (mu : Fin (narayana (r - 1) + 1)) (t l : Nat),
      levelExec Bres D mu t l = levelExec B D (Fin.castLE hleM mu) t l := by
    intro D mu t; induction t with
    | zero => intro l; rfl
    | succ t ih =>
      intro l; unfold levelExec; rw [funext ih]
      have htxEq : forall lv b ost, levelTxOpt Bres lv b ost = levelTxOpt B lv b ost :=
        fun _ _ ost => by cases ost <;> rfl
      have hmsgEq : forall lv b ost, levelTxMsgOpt Bres lv b ost = levelTxMsgOpt B lv b ost :=
        fun _ _ ost => by cases ost <;> rfl
      have hobsEq : levelObs Bres D (levelExec B D (Fin.castLE hleM mu) t) l =
          levelObs B D (levelExec B D (Fin.castLE hleM mu) t) l := by
        cases l with
        | zero => unfold levelObs; rw [htxEq]
        | succ l1 => cases l1 with
          | zero =>
            unfold levelObs; dsimp only; simp only [htxEq, hmsgEq]
            cases levelTxOpt B 2 (decide (2 = D)) (levelExec B D (Fin.castLE hleM mu) t 2) <;>
              cases levelTxMsgOpt B 0 false (levelExec B D (Fin.castLE hleM mu) t 0) <;> rfl
          | succ _ => unfold levelObs; dsimp only; rw [htxEq, htxEq]
      rw [hobsEq]; unfold levelStepNode; cases levelExec B D (Fin.castLE hleM mu) t l with
      | none => dsimp only; cases levelObs B D (levelExec B D (Fin.castLE hleM mu) t) l <;> rfl
      | some st => dsimp only [Bres]; cases B.action l (decide (l = D)) st <;> rfl
  have hrunEq : forall (D : Nat), 2 <= D -> forall (mu : Fin (narayana (r - 1) + 1)) (t : Nat) (v : Fin (2 * D + 1)),
      cdRun (edGraph D) Bres mu t v = cdRun (edGraph D) B (Fin.castLE hleM mu) t v := fun D hD mu t v => by
    rw [cdRun_edGraph_eq_levelExec Bres hD, cdRun_edGraph_eq_levelExec B hD, hlvEq]
  have hsolRes : forall D, 12 <= D -> forall mu : Fin (narayana (r - 1) + 1),
      CDSolvesIn (edGraph D) Bres mu (D + r - 1) := by
    intro D hD mu; have hB := hall D hD (Fin.castLE hleM mu)
    refine And.intro ?_ ?_
    . intro v hv; match hB.1 v hv with
      | Exists.intro t (And.intro ht (Exists.intro st (And.intro hr ho))) =>
        refine Exists.intro t (And.intro ht (Exists.intro st (And.intro (by rw [hrunEq D (by omega)]; exact hr) ?_)))
        dsimp only [Bres]; rw [ho]; have hlt : (Fin.castLE hleM mu).val < narayana (r - 1) + 1 := mu.isLt
        simp only [hlt, dite_true]; exact congrArg some (Fin.ext rfl)
    . intro v hv t out ht hdec; match hdec with
      | Exists.intro st (And.intro hr ho) =>
        rw [hrunEq D (by omega)] at hr; dsimp only [Bres] at ho
        cases hbo : B.output (level (edGraph D) v) (decide (level (edGraph D) v = eccentricity (edGraph D))) st with
        | none => rw [hbo] at ho; cases ho
        | some bOut =>
          rw [hbo] at ho; by_cases hlt : bOut.val < narayana (r - 1) + 1
          . simp only [hlt, dite_true] at ho
            have hEq := hB.2 v hv t bOut ht (Exists.intro st (And.intro hr hbo))
            have hval : out.val = bOut.val := (by cases ho; rfl); exact Fin.ext (by rw [hval, hEq]; rfl)
          . simp only [hlt, dite_false] at ho; cases ho
  exact not_hasPropertyP r hr3 (lemma5_20_BPrime_hasPropertyP hr3 Bres hsolRes)

/-- **Combined Exact Optimality Theorem (Nanahji 2022, Theorems 4.7 & 5.1):** For every `m >= 2`
(`r = minNarayanaRounds m <= 2 * clog2 m + 2`), the deterministic beeping algorithm
`nanahjiBeepingAlgo m` solves broadcast in `D + r` rounds on every connected network of eccentricity
`D`, while every collision-detection algorithm requires at least `D + r` rounds on some `E_D`
(`D >= 12`). -/
theorem nanahji22_exact_round_complexity {m : Nat} (hm : 2 <= m) :
    (minNarayanaRounds m <= 2 * clog2 m + 2) /\
    (forall {n : Nat} {G : RadioGraph n}, Connected G -> forall mu : Fin m,
      BeepingSolvesIn G (nanahjiBeepingAlgo m) mu (eccentricity G + minNarayanaRounds m)) /\
    (forall B : CDAlgo (Fin m),
      Exists fun D : Nat => 12 <= D /\
        Exists fun mu : Fin m =>
          Not (CDSolvesIn (edGraph D) B mu (D + minNarayanaRounds m - 1))) :=
  And.intro (minNarayanaRounds_le_two_clog2_add_two m)
    (And.intro (fun hC mu => (theorem4_7_beeping_upper_bound hm hC mu).1)
      (fun B => theorem5_1_cd_lower_bound hm B))

end Section54

end PNP.Nanahji22
