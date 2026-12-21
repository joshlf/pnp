/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HiwatashiN23ProtocolCore
import PNP.HiwatashiN23OnlineOptimalLB

/-!
# Hiwatashi & Nuida (ITC 2023) Module 3: Multi-Round Communication-Optimal Lower Bound

This module formalizes Section 5 of Keitaro Hiwatashi and Koji Nuida, *"Exponential Correlated
Randomness Is Necessary in Communication-Optimal Perfectly Secure Two-Party Computation"*,
ITC 2023, LIPIcs Vol. 267, Art. 18, pp. 18:1-18:16, `doi:10.4230/LIPIcs.ITC.2023.18`, together
with the embedding of online-optimal protocols into 2-round communication-optimal protocols, a
genuinely interactive 2-round witness, and a non-causal negative control, in pure standalone `Init`
(zero Mathlib, zero black boxes).

## Contents

1. **Matrix Representation of Multi-Round Protocols (Section 5.1, Lemmas 12-15, Theorem 16):**
   - Transcript map `Tmap`, graph sets `S0` / `S1`, and constructive **Lemma 12**
     (`lemma12_intersection_iff`) proved by strong induction on round index `k < T` under causal
     round-by-round execution (`step0`, `step1`).
   - **Lemma 13** (`lemma13_Tmap_injective`, `lemma13_Tmap_bijective`, constructive `TmapEquiv`),
     **Lemma 14** (`lemma14_p0`, `lemma14_p1`), **Lemma 15** (`lemma15_p0`, `lemma15_p1`), and
     **Theorem 16** (`theorem16_matrix_representation`) over any `AbGroup G`.
2. **Exponential Lower Bound for `f_hn23` (Section 5.2, Theorem 17, Corollaries 18-19):**
   - First-bit correctness equation and safe region `inSafeM` (`M = ([N] x [N]) \ {(m, 0) | m >= 1}`).
   - **Theorem 17** (`theorem17_comm_single_flip`), repairing the printed p. 18:14 subtraction
     typo (`S^0_{0, r''_0} \ {(i, 0)}` -> `S^0_{0, r''_0} \ {(i + 1, 0)}`) via the explicit
     choice-free witness `(g^0_{0, r''_0}(1), 1) in M`, plus formal typo certification
     (`theorem17_printed_typo_witness`).
   - **Corollary 18** (`corollary18_comm_arbitrary_column`) and **Corollary 19**
     (`corollary19_injection_R0`, `corollary19_card_R0`, plus distributional security exports).
   - Singleton dummy-round party swap (`swapCommProtocol`, Section 2.3 p. 18:5 remark) yielding
     the symmetric `P1` lower bound `|R1| >= 2 ^ (N - 1)` (`corollary19_card_R1`).
3. **Online-to-Multi-Round Embedding, Interactive `T = 2` Witness, and Non-Causal Control:**
   - `onlineToComm` and `distOnlineToComm` embedding every Definition 1 protocol into a `T = 2`
     Definition 2 protocol.
   - Genuinely adaptive `T = 2` `DistCommOptimalProtocol` (`interactiveT2DistProtocol`) for
     `f_hn23 2` over `NNRat` with `|R0| = |R1| = 4`, where round 1 depends non-trivially on round 0.
   - Non-causal control (`nonCausal_violates_lemma12`) demonstrating that dropping round causality
     breaks Lemma 12's unique-intersection property.
-/

set_option autoImplicit false

namespace PNP.HiwatashiN23CommOptimalLB

open PNP.HiwatashiN23ProtocolCore
open PNP.HiwatashiN23OnlineOptimalLB

/-! ## Section 1: Multi-Round Matrix Representation (Section 5.1, Lemmas 12-15, Theorem 16) -/

/-- Transcript map `T_{r0, r1}(x0, x1) = (m0, m1) in M0 x M1` (Section 5.1). -/
def Tmap {X0 X1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : CommOptimalProtocol X0 X1 R0 R1 G f) (r0 : R0) (r1 : R1) (p : Prod X0 X1) :
    Prod (P0Msg P.RoundMsg) (P1Msg P.RoundMsg) :=
  splitTranscript (runTranscript P.step0 P.step1 p.1 r0 p.2 r1)

/-- Graph predicate `S^0_{x0, r0}`: `(m0, m1) in S^0_{x0, r0}` iff `g^0_{x0, r0}(m1) = m0`. -/
def S0 {X0 X1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : CommOptimalProtocol X0 X1 R0 R1 G f) (x0 : X0) (r0 : R0)
    (m : Prod (P0Msg P.RoundMsg) (P1Msg P.RoundMsg)) : Prop :=
  party0Map P.step0 x0 r0 m.2 = m.1

/-- Graph predicate `S^1_{x1, r1}`: `(m0, m1) in S^1_{x1, r1}` iff `g^1_{x1, r1}(m0) = m1`. -/
def S1 {X0 X1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : CommOptimalProtocol X0 X1 R0 R1 G f) (x1 : X1) (r1 : R1)
    (m : Prod (P0Msg P.RoundMsg) (P1Msg P.RoundMsg)) : Prop :=
  party1Map P.step1 x1 r1 m.1 = m.2

/-- Causal simulation of `P0` against the actual `P1` transcript reproduces every round `k < T`. -/
theorem sim0Round_eq_runRound {T : Nat} {RoundMsg : Fin T -> Type} {X0 X1 R0 R1 : Type}
    (step0 : (t : Fin T) -> t.val % 2 = 0 -> X0 -> R0 -> RoundPrefix RoundMsg t -> RoundMsg t)
    (step1 : (t : Fin T) -> t.val % 2 = 1 -> X1 -> R1 -> RoundPrefix RoundMsg t -> RoundMsg t)
    (x0 : X0) (r0 : R0) (x1 : X1) (r1 : R1) (k : Nat) (hk : k < T) :
    sim0Round step0 x0 r0 (splitTranscript (runTranscript step0 step1 x0 r0 x1 r1)).2 k hk =
      runRound step0 step1 x0 r0 x1 r1 k hk := by
  unfold sim0Round
  by_cases h : k % 2 = 0
  . simp only [h, dite_true]
    unfold runRound
    simp only [h, dite_true]
    apply congrArg (step0 (Fin.mk k hk) h x0 r0)
    funext s hs
    exact sim0Round_eq_runRound step0 step1 x0 r0 x1 r1 s.val (Nat.lt_trans hs hk)
  . simp only [h, dite_false]
    rfl
termination_by k

/-- Causal simulation of `P1` against the actual `P0` transcript reproduces every round `k < T`. -/
theorem sim1Round_eq_runRound {T : Nat} {RoundMsg : Fin T -> Type} {X0 X1 R0 R1 : Type}
    (step0 : (t : Fin T) -> t.val % 2 = 0 -> X0 -> R0 -> RoundPrefix RoundMsg t -> RoundMsg t)
    (step1 : (t : Fin T) -> t.val % 2 = 1 -> X1 -> R1 -> RoundPrefix RoundMsg t -> RoundMsg t)
    (x0 : X0) (r0 : R0) (x1 : X1) (r1 : R1) (k : Nat) (hk : k < T) :
    sim1Round step1 x1 r1 (splitTranscript (runTranscript step0 step1 x0 r0 x1 r1)).1 k hk =
      runRound step0 step1 x0 r0 x1 r1 k hk := by
  unfold sim1Round
  by_cases h : k % 2 = 0
  . simp only [h, dite_true]
    rfl
  . simp only [h, dite_false]
    unfold runRound
    simp only [h, dite_false]
    apply congrArg (step1 (Fin.mk k hk) (by show k % 2 = 1; omega) x1 r1)
    funext s hs
    exact sim1Round_eq_runRound step0 step1 x0 r0 x1 r1 s.val (Nat.lt_trans hs hk)
termination_by k

/-- If `party0Map step0 x0 r0 m1 = m0`, then `sim0Round` equals `combineTranscript m0 m1`. -/
theorem sim0Round_eq_combine {T : Nat} {RoundMsg : Fin T -> Type} {X0 R0 : Type}
    (step0 : (t : Fin T) -> t.val % 2 = 0 -> X0 -> R0 -> RoundPrefix RoundMsg t -> RoundMsg t)
    (x0 : X0) (r0 : R0) (m0 : P0Msg RoundMsg) (m1 : P1Msg RoundMsg)
    (hm0 : party0Map step0 x0 r0 m1 = m0) (k : Nat) (hk : k < T) :
    sim0Round step0 x0 r0 m1 k hk = combineTranscript m0 m1 (Fin.mk k hk) := by
  by_cases h : k % 2 = 0
  . unfold combineTranscript
    simp only [h, dite_true]
    exact congrFun (congrFun hm0 (Fin.mk k hk)) h
  . unfold sim0Round combineTranscript
    simp only [h, dite_false]

/-- If `party1Map step1 x1 r1 m0 = m1`, then `sim1Round` equals `combineTranscript m0 m1`. -/
theorem sim1Round_eq_combine {T : Nat} {RoundMsg : Fin T -> Type} {X1 R1 : Type}
    (step1 : (t : Fin T) -> t.val % 2 = 1 -> X1 -> R1 -> RoundPrefix RoundMsg t -> RoundMsg t)
    (x1 : X1) (r1 : R1) (m0 : P0Msg RoundMsg) (m1 : P1Msg RoundMsg)
    (hm1 : party1Map step1 x1 r1 m0 = m1) (k : Nat) (hk : k < T) :
    sim1Round step1 x1 r1 m0 k hk = combineTranscript m0 m1 (Fin.mk k hk) := by
  by_cases h : k % 2 = 0
  . unfold sim1Round combineTranscript
    simp only [h, dite_true]
  . unfold combineTranscript
    simp only [h, dite_false]
    exact congrFun (congrFun hm1 (Fin.mk k hk)) (by show k % 2 = 1; omega)

/-- Causal round-by-round uniqueness: any `(m0, m1) in S0 x0 r0 inter S1 x1 r1` equals `runRound`. -/
theorem combine_eq_runRound_of_S0_S1 {T : Nat} {RoundMsg : Fin T -> Type} {X0 X1 R0 R1 : Type}
    (step0 : (t : Fin T) -> t.val % 2 = 0 -> X0 -> R0 -> RoundPrefix RoundMsg t -> RoundMsg t)
    (step1 : (t : Fin T) -> t.val % 2 = 1 -> X1 -> R1 -> RoundPrefix RoundMsg t -> RoundMsg t)
    (x0 : X0) (r0 : R0) (x1 : X1) (r1 : R1) (m0 : P0Msg RoundMsg) (m1 : P1Msg RoundMsg)
    (hm0 : party0Map step0 x0 r0 m1 = m0) (hm1 : party1Map step1 x1 r1 m0 = m1)
    (k : Nat) (hk : k < T) :
    combineTranscript m0 m1 (Fin.mk k hk) = runRound step0 step1 x0 r0 x1 r1 k hk := by
  by_cases h : k % 2 = 0
  . rw [<- sim0Round_eq_combine step0 x0 r0 m0 m1 hm0 k hk]
    unfold sim0Round runRound
    simp only [h, dite_true]
    apply congrArg (step0 (Fin.mk k hk) h x0 r0)
    funext s hs
    rw [sim0Round_eq_combine step0 x0 r0 m0 m1 hm0 s.val (Nat.lt_trans hs hk)]
    exact combine_eq_runRound_of_S0_S1 step0 step1 x0 r0 x1 r1 m0 m1 hm0 hm1 s.val (Nat.lt_trans hs hk)
  . rw [<- sim1Round_eq_combine step1 x1 r1 m0 m1 hm1 k hk]
    unfold sim1Round runRound
    simp only [h, dite_false]
    apply congrArg (step1 (Fin.mk k hk) (by show k % 2 = 1; omega) x1 r1)
    funext s hs
    rw [sim1Round_eq_combine step1 x1 r1 m0 m1 hm1 s.val (Nat.lt_trans hs hk)]
    exact combine_eq_runRound_of_S0_S1 step0 step1 x0 r0 x1 r1 m0 m1 hm0 hm1 s.val (Nat.lt_trans hs hk)
termination_by k

/-- Lemma 12 (Hiwatashi-Nuida 2023, p. 18:12): `S^0_{x0, r0} inter S^1_{x1, r1} = {T_{r0, r1}(x0, x1)}`. -/
theorem lemma12_intersection_iff {X0 X1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : CommOptimalProtocol X0 X1 R0 R1 G f) (r0 : R0) (r1 : R1) (x0 : X0) (x1 : X1)
    (m : Prod (P0Msg P.RoundMsg) (P1Msg P.RoundMsg)) :
    (S0 P x0 r0 m /\ S1 P x1 r1 m) <-> Tmap P r0 r1 (x0, x1) = m := by
  cases m with
  | mk m0 m1 =>
    constructor
    . intro h
      have htr : combineTranscript m0 m1 = runTranscript P.step0 P.step1 x0 r0 x1 r1 :=
        funext fun t =>
          combine_eq_runRound_of_S0_S1 P.step0 P.step1 x0 r0 x1 r1 m0 m1 h.1 h.2 t.val t.isLt
      unfold Tmap
      rw [<- htr, split_combineTranscript]
    . intro ht
      rw [<- ht]
      constructor
      . funext t ht0
        exact sim0Round_eq_runRound P.step0 P.step1 x0 r0 x1 r1 t.val t.isLt
      . funext t ht1
        exact sim1Round_eq_runRound P.step0 P.step1 x0 r0 x1 r1 t.val t.isLt

/-- Lemma 13 Part 1: `T_{r0, r1}` is injective for every `(r0, r1) in CR`. -/
theorem lemma13_Tmap_injective {X0 X1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : CommOptimalProtocol X0 X1 R0 R1 G f) (hnr : NonRedundant f)
    {r0 : R0} {r1 : R1} (hcr : P.CR r0 r1) :
    Injective (Tmap P r0 r1) := by
  intro p q hT
  cases p with
  | mk x0 x1 =>
    cases q with
    | mk x0' x1' =>
      let tr := runTranscript P.step0 P.step1 x0 r0 x1 r1
      have htr' : runTranscript P.step0 P.step1 x0' r0 x1' r1 = tr := by
        have hc := congrArg (fun m => combineTranscript m.1 m.2) hT
        unfold Tmap at hc
        rw [combine_splitTranscript, combine_splitTranscript] at hc
        exact hc.symm
      have hS0_x0' : S0 P x0' r0 (splitTranscript tr) := by
        have h12 := (lemma12_intersection_iff P r0 r1 x0' x1' (splitTranscript tr)).mpr
          (by unfold Tmap; rw [htr'])
        exact h12.1
      have hS1_x1' : S1 P x1' r1 (splitTranscript tr) := by
        have h12 := (lemma12_intersection_iff P r0 r1 x0' x1' (splitTranscript tr)).mpr
          (by unfold Tmap; rw [htr'])
        exact h12.2
      have hx0 : x0 = x0' := by
        apply Classical.byContradiction
        intro hne
        apply hnr.1 x0 x0' hne
        refine Exists.intro (AbGroup.sub (P.eval0 x0 r0 tr) (P.eval0 x0' r0 tr)) ?_
        intro x1''
        cases P.sec0 x0 x1 x1'' r0 tr (Exists.intro r1 (And.intro hcr rfl)) with
        | intro r1'' hr1'' =>
          have hS1'' : S1 P x1'' r1'' (splitTranscript tr) :=
            ((lemma12_intersection_iff P r0 r1'' x0 x1'' (splitTranscript tr)).mpr
              (by unfold Tmap; rw [hr1''.2])).2
          have hT'' : Tmap P r0 r1'' (x0', x1'') = splitTranscript tr :=
            (lemma12_intersection_iff P r0 r1'' x0' x1'' (splitTranscript tr)).mp
              (And.intro hS0_x0' hS1'')
          have htr'' : runTranscript P.step0 P.step1 x0' r0 x1'' r1'' = tr := by
            have hc := congrArg (fun m => combineTranscript m.1 m.2) hT''
            unfold Tmap at hc
            rw [combine_splitTranscript, combine_splitTranscript] at hc
            exact hc
          have hc1 := P.correct x0 x1'' r0 r1'' hr1''.1
          have hc2 := P.correct x0' x1'' r0 r1'' hr1''.1
          dsimp only at hc1 hc2
          rw [hr1''.2] at hc1
          rw [htr''] at hc2
          exact (AbGroup.sub_eq_sub_of_add_eq_add hc1 hc2).symm
      have hx1 : x1 = x1' := by
        apply Classical.byContradiction
        intro hne
        apply hnr.2 x1 x1' hne
        refine Exists.intro (AbGroup.sub (P.eval1 x1 r1 tr) (P.eval1 x1' r1 tr)) ?_
        intro x0''
        cases P.sec1 x0 x0'' x1 r1 tr (Exists.intro r0 (And.intro hcr rfl)) with
        | intro r0'' hr0'' =>
          have hS0'' : S0 P x0'' r0'' (splitTranscript tr) :=
            ((lemma12_intersection_iff P r0'' r1 x0'' x1 (splitTranscript tr)).mpr
              (by unfold Tmap; rw [hr0''.2])).1
          have hT'' : Tmap P r0'' r1 (x0'', x1') = splitTranscript tr :=
            (lemma12_intersection_iff P r0'' r1 x0'' x1' (splitTranscript tr)).mp
              (And.intro hS0'' hS1_x1')
          have htr'' : runTranscript P.step0 P.step1 x0'' r0'' x1' r1 = tr := by
            have hc := congrArg (fun m => combineTranscript m.1 m.2) hT''
            unfold Tmap at hc
            rw [combine_splitTranscript, combine_splitTranscript] at hc
            exact hc
          have hc1 := P.correct x0'' x1 r0'' r1 hr0''.1
          have hc2 := P.correct x0'' x1' r0'' r1 hr0''.1
          dsimp only at hc1 hc2
          rw [hr0''.2] at hc1
          rw [htr''] at hc2
          exact (AbGroup.sub_eq_sub_of_add_eq_add_left hc1 hc2).symm
      exact Prod.ext hx0 hx1

/-- Lemma 13 (Hiwatashi-Nuida 2023, p. 18:12): `T_{r0, r1}` is bijective for `(r0, r1) in CR`. -/
theorem lemma13_Tmap_bijective {X0 X1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : CommOptimalProtocol X0 X1 R0 R1 G f) (hnr : NonRedundant f)
    {r0 : R0} {r1 : R1} (hcr : P.CR r0 r1) :
    Bijective (Tmap P r0 r1) :=
  bijective_of_injective_of_card_eq
    ((Equiv.prodCongr P.eX0 P.eX1).trans (finProdEquiv P.n0 P.n1))
    ((Equiv.prodCongr P.eM0 P.eM1).trans (finProdEquiv P.n0 P.n1))
    (lemma13_Tmap_injective P hnr hcr)

/-- Constructive equivalence `T_{r0, r1} : X0 x X1 ~= M0 x M1` from Lemma 13. -/
def TmapEquiv {X0 X1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : CommOptimalProtocol X0 X1 R0 R1 G f) (hnr : NonRedundant f)
    {r0 : R0} {r1 : R1} (hcr : P.CR r0 r1) :
    Equiv (Prod X0 X1) (Prod (P0Msg P.RoundMsg) (P1Msg P.RoundMsg)) :=
  invOfInjectiveCardEq
    ((Equiv.prodCongr P.eX0 P.eX1).trans (finProdEquiv P.n0 P.n1))
    ((Equiv.prodCongr P.eM0 P.eM1).trans (finProdEquiv P.n0 P.n1))
    (Tmap P r0 r1)
    (lemma13_Tmap_injective P hnr hcr)

/-- Lemma 14 (for `b = 0`): given `r0, x1, m`, some `r1` satisfies `(r0, r1) in CR` and `m in S^1_{x1, r1}`. -/
theorem lemma14_p0 {X0 X1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : CommOptimalProtocol X0 X1 R0 R1 G f) (hnr : NonRedundant f)
    (r0 : R0) (x1 : X1) (m : Prod (P0Msg P.RoundMsg) (P1Msg P.RoundMsg)) :
    exists r1 : R1, P.CR r0 r1 /\ S1 P x1 r1 m := by
  cases P.left_active r0 with
  | intro r1' hcr' =>
    let p' := (TmapEquiv P hnr hcr').invFun m
    have hT' : Tmap P r0 r1' p' = m := (TmapEquiv P hnr hcr').right_inv m
    have htr' : runTranscript P.step0 P.step1 p'.1 r0 p'.2 r1' = combineTranscript m.1 m.2 := by
      have hc := congrArg (fun q => combineTranscript q.1 q.2) hT'
      unfold Tmap at hc
      rw [combine_splitTranscript] at hc
      exact hc
    cases P.sec0 p'.1 p'.2 x1 r0 (combineTranscript m.1 m.2) (Exists.intro r1' (And.intro hcr' htr')) with
    | intro r1 hr1 =>
      refine Exists.intro r1 (And.intro hr1.1 ?_)
      have hT : Tmap P r0 r1 (p'.1, x1) = m := by
        unfold Tmap
        rw [hr1.2, split_combineTranscript]
      exact ((lemma12_intersection_iff P r0 r1 p'.1 x1 m).mpr hT).2

/-- Lemma 14 (for `b = 1`): given `r1, x0, m`, some `r0` satisfies `(r0, r1) in CR` and `m in S^0_{x0, r0}`. -/
theorem lemma14_p1 {X0 X1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : CommOptimalProtocol X0 X1 R0 R1 G f) (hnr : NonRedundant f)
    (r1 : R1) (x0 : X0) (m : Prod (P0Msg P.RoundMsg) (P1Msg P.RoundMsg)) :
    exists r0 : R0, P.CR r0 r1 /\ S0 P x0 r0 m := by
  cases P.right_active r1 with
  | intro r0' hcr' =>
    let p' := (TmapEquiv P hnr hcr').invFun m
    have hT' : Tmap P r0' r1 p' = m := (TmapEquiv P hnr hcr').right_inv m
    have htr' : runTranscript P.step0 P.step1 p'.1 r0' p'.2 r1 = combineTranscript m.1 m.2 := by
      have hc := congrArg (fun q => combineTranscript q.1 q.2) hT'
      unfold Tmap at hc
      rw [combine_splitTranscript] at hc
      exact hc
    cases P.sec1 p'.1 x0 p'.2 r1 (combineTranscript m.1 m.2) (Exists.intro r0' (And.intro hcr' htr')) with
    | intro r0 hr0 =>
      refine Exists.intro r0 (And.intro hr0.1 ?_)
      have hT : Tmap P r0 r1 (x0, p'.2) = m := by
        unfold Tmap
        rw [hr0.2, split_combineTranscript]
      exact ((lemma12_intersection_iff P r0 r1 x0 p'.2 m).mpr hT).1

/-- Lemma 15 (for `b = 0`): for all `m` and `r0`, there is a unique `x0` with `m in S^0_{x0, r0}`. -/
theorem lemma15_p0 {X0 X1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : CommOptimalProtocol X0 X1 R0 R1 G f) (hnr : NonRedundant f)
    (m : Prod (P0Msg P.RoundMsg) (P1Msg P.RoundMsg)) (r0 : R0) :
    (exists x0 : X0, S0 P x0 r0 m) /\
    (forall x0 x0' : X0, S0 P x0 r0 m -> S0 P x0' r0 m -> x0 = x0') := by
  constructor
  . cases P.left_active r0 with
    | intro r1 hcr =>
      let p := (TmapEquiv P hnr hcr).invFun m
      have hT : Tmap P r0 r1 p = m := (TmapEquiv P hnr hcr).right_inv m
      exact Exists.intro p.1 ((lemma12_intersection_iff P r0 r1 p.1 p.2 m).mpr hT).1
  . intro x0 x0' h0 h0'
    let x1 : X1 := P.eX1.invFun (P.eM1.toFun m.2)
    cases lemma14_p0 P hnr r0 x1 m with
    | intro r1 hr1 =>
      have hT := (lemma12_intersection_iff P r0 r1 x0 x1 m).mp (And.intro h0 hr1.2)
      have hT' := (lemma12_intersection_iff P r0 r1 x0' x1 m).mp (And.intro h0' hr1.2)
      have hp := lemma13_Tmap_injective P hnr hr1.1 (hT.trans hT'.symm)
      exact congrArg Prod.fst hp

/-- Lemma 15 (for `b = 1`): for all `m` and `r1`, there is a unique `x1` with `m in S^1_{x1, r1}`. -/
theorem lemma15_p1 {X0 X1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : CommOptimalProtocol X0 X1 R0 R1 G f) (hnr : NonRedundant f)
    (m : Prod (P0Msg P.RoundMsg) (P1Msg P.RoundMsg)) (r1 : R1) :
    (exists x1 : X1, S1 P x1 r1 m) /\
    (forall x1 x1' : X1, S1 P x1 r1 m -> S1 P x1' r1 m -> x1 = x1') := by
  constructor
  . cases P.right_active r1 with
    | intro r0 hcr =>
      let p := (TmapEquiv P hnr hcr).invFun m
      have hT : Tmap P r0 r1 p = m := (TmapEquiv P hnr hcr).right_inv m
      exact Exists.intro p.2 ((lemma12_intersection_iff P r0 r1 p.1 p.2 m).mpr hT).2
  . intro x1 x1' h1 h1'
    let x0 : X0 := P.eX0.invFun (P.eM0.toFun m.1)
    cases lemma14_p1 P hnr r1 x0 m with
    | intro r0 hr0 =>
      have hT := (lemma12_intersection_iff P r0 r1 x0 x1 m).mp (And.intro hr0.2 h1)
      have hT' := (lemma12_intersection_iff P r0 r1 x0 x1' m).mp (And.intro hr0.2 h1')
      have hp := lemma13_Tmap_injective P hnr hr0.1 (hT.trans hT'.symm)
      exact congrArg Prod.snd hp

/-- Unique `P0` input recovered from `(r0, m)` via Lemma 15. -/
noncomputable def recoverX0 {X0 X1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : CommOptimalProtocol X0 X1 R0 R1 G f) (hnr : NonRedundant f)
    (r0 : R0) (m : Prod (P0Msg P.RoundMsg) (P1Msg P.RoundMsg)) : X0 :=
  Classical.choose (lemma15_p0 P hnr m r0).1

/-- Unique `P1` input recovered from `(r1, m)` via Lemma 15. -/
noncomputable def recoverX1 {X0 X1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : CommOptimalProtocol X0 X1 R0 R1 G f) (hnr : NonRedundant f)
    (r1 : R1) (m : Prod (P0Msg P.RoundMsg) (P1Msg P.RoundMsg)) : X1 :=
  Classical.choose (lemma15_p1 P hnr m r1).1

/-- Multi-round evaluation matrix `A_{0, r0}[m0, m1]` (Theorem 16). -/
noncomputable def commMatA0 {X0 X1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : CommOptimalProtocol X0 X1 R0 R1 G f) (hnr : NonRedundant f)
    (r0 : R0) (m : Prod (P0Msg P.RoundMsg) (P1Msg P.RoundMsg)) : G :=
  P.eval0 (recoverX0 P hnr r0 m) r0 (combineTranscript m.1 m.2)

/-- Multi-round evaluation matrix `A_{1, r1}[m0, m1]` (Theorem 16). -/
noncomputable def commMatA1 {X0 X1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : CommOptimalProtocol X0 X1 R0 R1 G f) (hnr : NonRedundant f)
    (r1 : R1) (m : Prod (P0Msg P.RoundMsg) (P1Msg P.RoundMsg)) : G :=
  P.eval1 (recoverX1 P hnr r1 m) r1 (combineTranscript m.1 m.2)

/-- Reindexed matrix `(T_{r0, r1} o F)[m0, m1] = F[T_{r0, r1}^{-1}(m0, m1)]` (Theorem 16). -/
def transcriptReindex {X0 X1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : CommOptimalProtocol X0 X1 R0 R1 G f) (hnr : NonRedundant f)
    {r0 : R0} {r1 : R1} (hcr : P.CR r0 r1)
    (m : Prod (P0Msg P.RoundMsg) (P1Msg P.RoundMsg)) : G :=
  let p := (TmapEquiv P hnr hcr).invFun m
  f p.1 p.2

/-- Theorem 16 (Hiwatashi-Nuida 2023, p. 18:13): multi-round matrix representation over `AbGroup G`. -/
theorem theorem16_matrix_representation {X0 X1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : CommOptimalProtocol X0 X1 R0 R1 G f) (hnr : NonRedundant f) :
    (forall r0 r1 (hcr : P.CR r0 r1) m,
      AbGroup.add (commMatA0 P hnr r0 m) (commMatA1 P hnr r1 m) =
        transcriptReindex P hnr hcr m) /\
    (forall r0 x1 m, exists r1, P.CR r0 r1 /\ S1 P x1 r1 m) /\
    (forall r1 x0 m, exists r0, P.CR r0 r1 /\ S0 P x0 r0 m) := by
  refine And.intro ?_ (And.intro (lemma14_p0 P hnr) (lemma14_p1 P hnr))
  intro r0 r1 hcr m
  let p := (TmapEquiv P hnr hcr).invFun m
  have hT : Tmap P r0 r1 p = m := (TmapEquiv P hnr hcr).right_inv m
  have h12 := (lemma12_intersection_iff P r0 r1 p.1 p.2 m).mpr hT
  have hx0 : recoverX0 P hnr r0 m = p.1 :=
    (lemma15_p0 P hnr m r0).2 _ _ (Classical.choose_spec (lemma15_p0 P hnr m r0).1) h12.1
  have hx1 : recoverX1 P hnr r1 m = p.2 :=
    (lemma15_p1 P hnr m r1).2 _ _ (Classical.choose_spec (lemma15_p1 P hnr m r1).1) h12.2
  have htr : runTranscript P.step0 P.step1 p.1 r0 p.2 r1 = combineTranscript m.1 m.2 := by
    have hc := congrArg (fun q => combineTranscript q.1 q.2) hT
    unfold Tmap at hc
    rw [combine_splitTranscript] at hc
    exact hc
  unfold commMatA0 commMatA1 transcriptReindex
  rw [hx0, hx1]
  have hc := P.correct p.1 p.2 r0 r1 hcr
  dsimp only at hc
  rw [htr] at hc
  exact hc

/-! ## Section 2: Multi-Round Exponential Lower Bound for `f_hn23` (Thm 17, Cors 18-19) -/

/-- Normalized `P0` message equivalence `P0Msg P.RoundMsg ~= Fin N` when `X0 = Fin N`. -/
def eCommM0Fin {N : Nat} {X1 R0 R1 G : Type} [AbGroup G] {f : Fin N -> X1 -> G}
    (P : CommOptimalProtocol (Fin N) X1 R0 R1 G f) : Equiv (P0Msg P.RoundMsg) (Fin N) :=
  equivFinCast P.eM0 (equiv_fin_card_eq P.eX0).symm

/-- Normalized `P1` message equivalence `P1Msg P.RoundMsg ~= Fin N` when `X1 = Fin N`. -/
def eCommM1Fin {N : Nat} {X0 R0 R1 G : Type} [AbGroup G] {f : X0 -> Fin N -> G}
    (P : CommOptimalProtocol X0 (Fin N) R0 R1 G f) : Equiv (P1Msg P.RoundMsg) (Fin N) :=
  equivFinCast P.eM1 (equiv_fin_card_eq P.eX1).symm

/-- Decode `(a, b) : Fin N x Fin N` to a message pair in `P0Msg x P1Msg`. -/
def mIdx {N : Nat} {R0 R1 : Type}
    (P : CommOptimalProtocol (Fin N) (Fin N) R0 R1 (Prod Bool Bool) (f_hn23 N))
    (a b : Fin N) : Prod (P0Msg P.RoundMsg) (P1Msg P.RoundMsg) :=
  ((eCommM0Fin P).invFun a, (eCommM1Fin P).invFun b)

/-- Indexed `S^0_{x0, r0}` membership on `Fin N x Fin N`. -/
def S0idx {N : Nat} {R0 R1 : Type}
    (P : CommOptimalProtocol (Fin N) (Fin N) R0 R1 (Prod Bool Bool) (f_hn23 N))
    (x0 : Fin N) (r0 : R0) (a b : Fin N) : Prop :=
  S0 P x0 r0 (mIdx P a b)

/-- Indexed `S^1_{x1, r1}` membership on `Fin N x Fin N`. -/
def S1idx {N : Nat} {R0 R1 : Type}
    (P : CommOptimalProtocol (Fin N) (Fin N) R0 R1 (Prod Bool Bool) (f_hn23 N))
    (x1 : Fin N) (r1 : R1) (a b : Fin N) : Prop :=
  S1 P x1 r1 (mIdx P a b)

/-- Indexed transcript map `Tidx(r0, r1, x0, x1) in Fin N x Fin N`. -/
def Tidx {N : Nat} {R0 R1 : Type}
    (P : CommOptimalProtocol (Fin N) (Fin N) R0 R1 (Prod Bool Bool) (f_hn23 N))
    (r0 : R0) (r1 : R1) (x0 x1 : Fin N) : Prod (Fin N) (Fin N) :=
  let m := Tmap P r0 r1 (x0, x1)
  ((eCommM0Fin P).toFun m.1, (eCommM1Fin P).toFun m.2)

/-- Indexed Lemma 12: `(S0idx x0 r0 a b /\ S1idx x1 r1 a b) <-> Tidx r0 r1 x0 x1 = (a, b)`. -/
theorem lemma12_idx_iff {N : Nat} {R0 R1 : Type}
    (P : CommOptimalProtocol (Fin N) (Fin N) R0 R1 (Prod Bool Bool) (f_hn23 N))
    (r0 : R0) (r1 : R1) (x0 x1 a b : Fin N) :
    (S0idx P x0 r0 a b /\ S1idx P x1 r1 a b) <-> Tidx P r0 r1 x0 x1 = (a, b) := by
  unfold S0idx S1idx Tidx mIdx
  rw [lemma12_intersection_iff P r0 r1 x0 x1]
  constructor
  . intro h
    rw [h]
    exact Prod.ext ((eCommM0Fin P).right_inv a) ((eCommM1Fin P).right_inv b)
  . intro h
    have h1 := congrArg (fun p => (eCommM0Fin P).invFun p.1) h
    have h2 := congrArg (fun p => (eCommM1Fin P).invFun p.2) h
    dsimp only at h1 h2
    rw [(eCommM0Fin P).left_inv] at h1
    rw [(eCommM1Fin P).left_inv] at h2
    exact Prod.ext h1 h2

/-- First-bit matrix `A0bit(r0)[a, b]` for multi-round protocols. -/
noncomputable def commA0bit {N : Nat} {R0 R1 : Type}
    (P : CommOptimalProtocol (Fin N) (Fin N) R0 R1 (Prod Bool Bool) (f_hn23 N))
    (r0 : R0) (a b : Fin N) : Bool :=
  (commMatA0 P (f_hn23_nonRedundant N) r0 (mIdx P a b)).1

/-- First-bit matrix `A1bit(r1)[a, b]` for multi-round protocols. -/
noncomputable def commA1bit {N : Nat} {R0 R1 : Type}
    (P : CommOptimalProtocol (Fin N) (Fin N) R0 R1 (Prod Bool Bool) (f_hn23 N))
    (r1 : R1) (a b : Fin N) : Bool :=
  (commMatA1 P (f_hn23_nonRedundant N) r1 (mIdx P a b)).1

/-- Bottom-left `(N - 1) x 1` column `B_{0, r0}[i] = A0bit(r0)[i + 1, 0]` (Theorem 17). -/
noncomputable def commB0 {N : Nat} {R0 R1 : Type} (hN : 1 <= N)
    (P : CommOptimalProtocol (Fin N) (Fin N) R0 R1 (Prod Bool Bool) (f_hn23 N))
    (r0 : R0) (i : Fin (N - 1)) : Bool :=
  commA0bit P r0 (Fin.mk (i.val + 1) (by omega)) (Fin.mk 0 hN)

/-- Bottom-left `(N - 1) x 1` column `B_{1, r1}[i] = A1bit(r1)[i + 1, 0]` (Theorem 17). -/
noncomputable def commB1 {N : Nat} {R0 R1 : Type} (hN : 1 <= N)
    (P : CommOptimalProtocol (Fin N) (Fin N) R0 R1 (Prod Bool Bool) (f_hn23 N))
    (r1 : R1) (i : Fin (N - 1)) : Bool :=
  commA1bit P r1 (Fin.mk (i.val + 1) (by omega)) (Fin.mk 0 hN)

/-- Safe region `M = ([N] x [N]) \ {(m, 0) | 1 <= m <= N - 1}` outside bottom-left column. -/
def inSafeM {N : Nat} (a b : Fin N) : Prop :=
  a.val = 0 \/ 1 <= b.val

/-- First-bit correctness equation: `commA0bit r0 XOR commA1bit r1 = Delta(Tidx r0 r1 0 0)`. -/
theorem comm_first_bit_correctness_eq {N : Nat} {R0 R1 : Type} (hN : 1 <= N)
    (P : CommOptimalProtocol (Fin N) (Fin N) R0 R1 (Prod Bool Bool) (f_hn23 N))
    {r0 : R0} {r1 : R1} (hcr : P.CR r0 r1) (a b : Fin N) :
    xor (commA0bit P r0 a b) (commA1bit P r1 a b) =
      deltaFin (Tidx P r0 r1 (Fin.mk 0 hN) (Fin.mk 0 hN)).1
               (Tidx P r0 r1 (Fin.mk 0 hN) (Fin.mk 0 hN)).2 a b := by
  have h16 := (theorem16_matrix_representation P (f_hn23_nonRedundant N)).1 r0 r1 hcr (mIdx P a b)
  have hfst := congrArg Prod.fst h16
  let p := (TmapEquiv P (f_hn23_nonRedundant N) hcr).invFun (mIdx P a b)
  change xor (commA0bit P r0 a b) (commA1bit P r1 a b) =
    ((p.1.val == 0) && (p.2.val == 0)) at hfst
  rw [hfst]
  unfold deltaFin
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq, beq_iff_eq]
  constructor
  . intro h0
    have hp : p = (Fin.mk 0 hN, Fin.mk 0 hN) := Prod.ext (Fin.ext h0.1) (Fin.ext h0.2)
    have hT : Tmap P r0 r1 (Fin.mk 0 hN, Fin.mk 0 hN) = mIdx P a b := by
      rw [<- hp]
      exact (TmapEquiv P (f_hn23_nonRedundant N) hcr).right_inv (mIdx P a b)
    have hTi : Tidx P r0 r1 (Fin.mk 0 hN) (Fin.mk 0 hN) = (a, b) := by
      unfold Tidx
      rw [hT]
      unfold mIdx
      exact Prod.ext ((eCommM0Fin P).right_inv a) ((eCommM1Fin P).right_inv b)
    rw [hTi]
    exact And.intro rfl rfl
  . intro hab
    have hTi : Tidx P r0 r1 (Fin.mk 0 hN) (Fin.mk 0 hN) = (a, b) :=
      Prod.ext (Fin.ext hab.1.symm) (Fin.ext hab.2.symm)
    have hT : Tmap P r0 r1 (Fin.mk 0 hN, Fin.mk 0 hN) = mIdx P a b := by
      have h12 := (lemma12_idx_iff P r0 r1 (Fin.mk 0 hN) (Fin.mk 0 hN) a b).mpr hTi
      exact (lemma12_intersection_iff P r0 r1 (Fin.mk 0 hN) (Fin.mk 0 hN) (mIdx P a b)).mp h12
    have hp : p = (Fin.mk 0 hN, Fin.mk 0 hN) := by
      change (TmapEquiv P (f_hn23_nonRedundant N) hcr).invFun (mIdx P a b) = _
      rw [<- hT]
      exact (TmapEquiv P (f_hn23_nonRedundant N) hcr).left_inv (Fin.mk 0 hN, Fin.mk 0 hN)
    rw [hp]
    exact And.intro rfl rfl

/-- If `Tidx(r0, r1, 0, 0) in M`, then the bottom-left column sum `B_{0, r0} XOR B_{1, r1} = 0`. -/
theorem commB_zero_of_inSafeM {N : Nat} {R0 R1 : Type} (hN : 1 <= N)
    (P : CommOptimalProtocol (Fin N) (Fin N) R0 R1 (Prod Bool Bool) (f_hn23 N))
    {r0 : R0} {r1 : R1} (hcr : P.CR r0 r1)
    (hM : inSafeM (Tidx P r0 r1 (Fin.mk 0 hN) (Fin.mk 0 hN)).1
                  (Tidx P r0 r1 (Fin.mk 0 hN) (Fin.mk 0 hN)).2)
    (k : Fin (N - 1)) :
    xor (commB0 hN P r0 k) (commB1 hN P r1 k) = false := by
  unfold commB0 commB1
  rw [comm_first_bit_correctness_eq hN P hcr]
  unfold deltaFin
  cases hM with
  | inl hu0 =>
    have hne : ((Fin.mk (k.val + 1) (by omega) : Fin N).val ==
        (Tidx P r0 r1 (Fin.mk 0 hN) (Fin.mk 0 hN)).1.val) = false :=
      beq_false_of_ne (by show Not (k.val + 1 = _); omega)
    rw [hne, Bool.false_and]
  | inr hv1 =>
    have hne : ((Fin.mk 0 hN : Fin N).val ==
        (Tidx P r0 r1 (Fin.mk 0 hN) (Fin.mk 0 hN)).2.val) = false :=
      beq_false_of_ne (by show Not (0 = _); omega)
    rw [hne, Bool.and_false]

/-- If `Tidx(r0, r1, 0, 0) = (i + 1, 0)`, then `B_{0, r0}[k] XOR B_{1, r1}[k] = (k == i)`. -/
theorem commB_delta_of_target {N : Nat} {R0 R1 : Type} (hN : 1 <= N)
    (P : CommOptimalProtocol (Fin N) (Fin N) R0 R1 (Prod Bool Bool) (f_hn23 N))
    {r0 : R0} {r1 : R1} (hcr : P.CR r0 r1) (i : Fin (N - 1))
    (htgt : Tidx P r0 r1 (Fin.mk 0 hN) (Fin.mk 0 hN) =
      (Fin.mk (i.val + 1) (by omega), Fin.mk 0 hN))
    (k : Fin (N - 1)) :
    xor (commB0 hN P r0 k) (commB1 hN P r1 k) = (k.val == i.val) := by
  unfold commB0 commB1
  rw [comm_first_bit_correctness_eq hN P hcr, htgt]
  unfold deltaFin
  dsimp only
  have h0 : ((0 : Nat) == 0) = true := rfl
  rw [h0, Bool.and_true]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq]
  omega

/-- If `(0, 0) in S^0_{0, r0}`, then the entire graph `S^0_{0, r0}` lies inside `M`. -/
theorem S0idx_subset_inSafeM {N : Nat} {R0 R1 : Type} (hN : 1 <= N)
    (P : CommOptimalProtocol (Fin N) (Fin N) R0 R1 (Prod Bool Bool) (f_hn23 N))
    (r0 : R0) (h00 : S0idx P (Fin.mk 0 hN) r0 (Fin.mk 0 hN) (Fin.mk 0 hN))
    {a b : Fin N} (hab : S0idx P (Fin.mk 0 hN) r0 a b) : inSafeM a b := by
  by_cases hb : b.val = 0
  . left
    have hbeq : b = Fin.mk 0 hN := Fin.ext hb
    subst hbeq
    unfold S0idx S0 mIdx at h00 hab
    dsimp only at h00 hab
    have hinv : (eCommM0Fin P).invFun a = (eCommM0Fin P).invFun (Fin.mk 0 hN) :=
      hab.symm.trans h00
    have ha : a = Fin.mk 0 hN := (eCommM0Fin P).invFun_injective hinv
    exact congrArg Fin.val ha
  . right
    omega

/-- Formal witness of the printed p. 18:14 Theorem 17 typo: `(i + 1, 0)` is outside `M` yet `!= (i, 0)`. -/
theorem theorem17_printed_typo_witness {N : Nat} (hN : 2 <= N) (i : Fin (N - 1)) :
    Ne (Fin.mk (i.val + 1) (by omega) : Fin N) (Fin.mk i.val (by omega)) /\
    Not (inSafeM (Fin.mk (i.val + 1) (by omega) : Fin N) (Fin.mk 0 (by omega))) := by
  constructor
  . intro h
    have hv : i.val + 1 = i.val := congrArg Fin.val h
    omega
  . intro hM
    cases hM with
    | inl h0 =>
      change i.val + 1 = 0 at h0
      omega
    | inr h1 =>
      change 1 <= 0 at h1
      omega

/-- Theorem 17 (Hiwatashi-Nuida 2023, p. 18:14, repaired via explicit `(g^0(1), 1) in M` witness). -/
theorem theorem17_comm_single_flip {N : Nat} {R0 R1 : Type} (hN : 1 <= N)
    (P : CommOptimalProtocol (Fin N) (Fin N) R0 R1 (Prod Bool Bool) (f_hn23 N))
    (r0 : R0) (h00 : S0idx P (Fin.mk 0 hN) r0 (Fin.mk 0 hN) (Fin.mk 0 hN))
    (i : Fin (N - 1)) :
    exists r0' : R0,
      S0idx P (Fin.mk 0 hN) r0' (Fin.mk 0 hN) (Fin.mk 0 hN) /\
      forall k : Fin (N - 1), xor (commB0 hN P r0 k) (commB0 hN P r0' k) = (k.val == i.val) := by
  let z0 : Fin N := Fin.mk 0 hN
  have hiLt : i.val < N - 1 := i.isLt
  let i1 : Fin N := Fin.mk (i.val + 1) (by omega)
  let one : Fin N := Fin.mk 1 (by omega)
  cases lemma14_p0 P (f_hn23_nonRedundant N) r0 z0 (mIdx P i1 z0) with
  | intro r1 hr1 =>
    cases lemma14_p1 P (f_hn23_nonRedundant N) r1 z0 (mIdx P i1 z0) with
    | intro r0'' hr0'' =>
      let m0' : Fin N := (eCommM0Fin P).toFun (party0Map P.step0 z0 r0'' ((eCommM1Fin P).invFun one))
      have hm'_in_S0 : S0idx P z0 r0'' m0' one := by
        unfold S0idx S0 mIdx
        dsimp only [m0']
        rw [(eCommM0Fin P).left_inv]
      have hm'_in_M : inSafeM m0' one := Or.inr (Nat.le_refl 1)
      cases lemma14_p0 P (f_hn23_nonRedundant N) r0'' z0 (mIdx P m0' one) with
      | intro r1' hr1' =>
        cases lemma14_p1 P (f_hn23_nonRedundant N) r1' z0 (mIdx P z0 z0) with
        | intro r0' hr0' =>
          refine Exists.intro r0' (And.intro hr0'.2 ?_)
          have hT1_in_S0 : S0idx P z0 r0 (Tidx P r0 r1 z0 z0).1 (Tidx P r0 r1 z0 z0).2 :=
            ((lemma12_idx_iff P r0 r1 z0 z0 _ _).mpr rfl).1
          have hT1_M := S0idx_subset_inSafeM hN P r0 h00 hT1_in_S0
          have hT2 : Tidx P r0'' r1 z0 z0 = (i1, z0) :=
            (lemma12_idx_iff P r0'' r1 z0 z0 i1 z0).mp (And.intro hr0''.2 hr1.2)
          have hT3 : Tidx P r0'' r1' z0 z0 = (m0', one) :=
            (lemma12_idx_iff P r0'' r1' z0 z0 m0' one).mp (And.intro hm'_in_S0 hr1'.2)
          have hT4_in_S0 : S0idx P z0 r0' (Tidx P r0' r1' z0 z0).1 (Tidx P r0' r1' z0 z0).2 :=
            ((lemma12_idx_iff P r0' r1' z0 z0 _ _).mpr rfl).1
          have hT4_M := S0idx_subset_inSafeM hN P r0' hr0'.2 hT4_in_S0
          intro k
          have e1 := commB_zero_of_inSafeM hN P hr1.1 hT1_M k
          have e2 := commB_delta_of_target hN P hr0''.1 i hT2 k
          have e3 := commB_zero_of_inSafeM hN P hr1'.1 (by rw [hT3]; exact hm'_in_M) k
          have e4 := commB_zero_of_inSafeM hN P hr0'.1 hT4_M k
          have hc := xor_four_cancel _ _ _ _ _ _ _ _ _ e1 e2 e3 e4
          rw [hc]
          cases (k.val == i.val) <;> rfl

/-- Prefix induction step for Corollary 18: match `v : Fin (N - 1) -> Bool` on indices `< k`. -/
theorem corollary18_prefix {N : Nat} {R0 R1 : Type} (hN : 1 <= N)
    (P : CommOptimalProtocol (Fin N) (Fin N) R0 R1 (Prod Bool Bool) (f_hn23 N))
    (r0 : R0) (h00 : S0idx P (Fin.mk 0 hN) r0 (Fin.mk 0 hN) (Fin.mk 0 hN))
    (v : Fin (N - 1) -> Bool) :
    forall k : Nat, k <= N - 1 ->
      exists r0' : R0,
        S0idx P (Fin.mk 0 hN) r0' (Fin.mk 0 hN) (Fin.mk 0 hN) /\
        forall j : Fin (N - 1),
          xor (commB0 hN P r0 j) (commB0 hN P r0' j) = if j.val < k then v j else false
  | 0, _ => by
    refine Exists.intro r0 (And.intro h00 ?_)
    intro j
    have h0 : Not (j.val < 0) := Nat.not_lt_zero j.val
    simp only [h0, ite_false]
    exact Bool.xor_self _
  | k + 1, hk => by
    cases corollary18_prefix hN P r0 h00 v k (by omega) with
    | intro rPrev hrPrev =>
      let idx : Fin (N - 1) := Fin.mk k (by omega)
      cases hv : v idx with
      | false =>
        refine Exists.intro rPrev (And.intro hrPrev.1 ?_)
        intro j
        rw [hrPrev.2 j]
        by_cases hlt : j.val < k
        . have hlt' : j.val < k + 1 := by omega
          simp only [hlt, hlt', ite_true]
        . by_cases heq : j.val = k
          . have hlt' : j.val < k + 1 := by omega
            have hj : j = idx := Fin.ext heq
            simp only [hlt, hlt', ite_false, ite_true]
            rw [hj, hv]
          . have hlt' : Not (j.val < k + 1) := by omega
            simp only [hlt, hlt', ite_false]
      | true =>
        cases theorem17_comm_single_flip hN P rPrev hrPrev.1 idx with
        | intro rNext hrNext =>
          refine Exists.intro rNext (And.intro hrNext.1 ?_)
          intro j
          have hstep :
              xor (commB0 hN P r0 j) (commB0 hN P rNext j) =
                xor (xor (commB0 hN P r0 j) (commB0 hN P rPrev j))
                    (xor (commB0 hN P rPrev j) (commB0 hN P rNext j)) := by
            cases commB0 hN P r0 j <;> cases commB0 hN P rPrev j <;>
              cases commB0 hN P rNext j <;> rfl
          rw [hstep, hrPrev.2 j, hrNext.2 j]
          by_cases hlt : j.val < k
          . have hlt' : j.val < k + 1 := by omega
            have hne : (j.val == idx.val) = false := beq_false_of_ne (by show Not (j.val = k); omega)
            simp only [hlt, hlt', ite_true, hne, Bool.xor_false]
          . by_cases heq : j.val = k
            . have hlt' : j.val < k + 1 := by omega
              have hjeq : (j.val == idx.val) = true := beq_iff_eq.mpr heq
              have hj : j = idx := Fin.ext heq
              simp only [hlt, hlt', ite_false, ite_true, hjeq, Bool.false_xor]
              rw [hj, hv]
            . have hlt' : Not (j.val < k + 1) := by omega
              have hne : (j.val == idx.val) = false := beq_false_of_ne (by show Not (j.val = k); omega)
              simp only [hlt, hlt', ite_false, hne, Bool.false_xor]

/-- Corollary 18 (Hiwatashi-Nuida 2023, p. 18:14): every bottom-left `(N - 1) x 1` column. -/
theorem corollary18_comm_arbitrary_column {N : Nat} {R0 R1 : Type} (hN : 1 <= N)
    (P : CommOptimalProtocol (Fin N) (Fin N) R0 R1 (Prod Bool Bool) (f_hn23 N))
    (r0 : R0) (h00 : S0idx P (Fin.mk 0 hN) r0 (Fin.mk 0 hN) (Fin.mk 0 hN))
    (v : Fin (N - 1) -> Bool) :
    exists r0' : R0,
      S0idx P (Fin.mk 0 hN) r0' (Fin.mk 0 hN) (Fin.mk 0 hN) /\
      forall j : Fin (N - 1), xor (commB0 hN P r0 j) (commB0 hN P r0' j) = v j := by
  cases corollary18_prefix hN P r0 h00 v (N - 1) (Nat.le_refl _) with
  | intro r0' hr0' =>
    refine Exists.intro r0' (And.intro hr0'.1 ?_)
    intro j
    have h := hr0'.2 j
    simp only [j.isLt, ite_true] at h
    exact h

/-- Corollary 19 (cardinality-free injection): `(Fin (N - 1) -> Bool)` injects into `R0`. -/
theorem corollary19_injection_R0 {N : Nat} {R0 R1 : Type} (hN : 1 <= N)
    (P : CommOptimalProtocol (Fin N) (Fin N) R0 R1 (Prod Bool Bool) (f_hn23 N)) :
    exists emb : (Fin (N - 1) -> Bool) -> R0, Injective emb := by
  cases P.cr_nonempty with
  | intro _ h =>
    cases h with
    | intro r1 _ =>
      let z0 : Fin N := Fin.mk 0 hN
      cases lemma14_p1 P (f_hn23_nonRedundant N) r1 z0 (mIdx P z0 z0) with
      | intro r0 hr0 =>
        let emb : (Fin (N - 1) -> Bool) -> R0 := fun v =>
          Classical.choose (corollary18_comm_arbitrary_column hN P r0 hr0.2 v)
        refine Exists.intro emb ?_
        intro v1 v2 heq
        funext j
        have h1 := (Classical.choose_spec (corollary18_comm_arbitrary_column hN P r0 hr0.2 v1)).2 j
        have h2 := (Classical.choose_spec (corollary18_comm_arbitrary_column hN P r0 hr0.2 v2)).2 j
        change xor (commB0 hN P r0 j) (commB0 hN P (emb v1) j) = v1 j at h1
        change xor (commB0 hN P r0 j) (commB0 hN P (emb v2) j) = v2 j at h2
        rw [heq] at h1
        exact h1.symm.trans h2

/-- Corollary 19 (Hiwatashi-Nuida 2023, p. 18:14): `|R0| >= 2 ^ (N - 1)` (support security). -/
theorem corollary19_card_R0 {N c : Nat} {R0 R1 : Type} (hN : 1 <= N)
    (P : CommOptimalProtocol (Fin N) (Fin N) R0 R1 (Prod Bool Bool) (f_hn23 N))
    (eR0 : Equiv R0 (Fin c)) : 2 ^ (N - 1) <= c := by
  cases corollary19_injection_R0 hN P with
  | intro emb hemb =>
    exact card_le_of_injective eR0
      (fun idx => emb ((finBoolFunEquiv (N - 1)).invFun idx))
      (fun h => (finBoolFunEquiv (N - 1)).invFun_injective (hemb h))

/-- Round message family prepending a singleton `Unit` round 0 (Section 2.3 p. 18:5 remark). -/
def shiftedRoundMsg {T : Nat} (RoundMsg : Fin T -> Type) (t : Fin (T + 1)) : Type :=
  match t with
  | Fin.mk 0 _ => Unit
  | Fin.mk (k + 1) hk => RoundMsg (Fin.mk k (by omega))

/-- Drop the singleton round 0 from a shifted `P0Msg` to recover `P1Msg`. -/
def shiftedP0EquivP1 {T : Nat} (RoundMsg : Fin T -> Type) :
    Equiv (P0Msg (shiftedRoundMsg RoundMsg)) (P1Msg RoundMsg) where
  toFun m0 t ht := m0 (Fin.mk (t.val + 1) (by omega)) (by show (t.val + 1) % 2 = 0; omega)
  invFun m1 t ht :=
    match t with
    | Fin.mk 0 _ => ()
    | Fin.mk (k + 1) hk => m1 (Fin.mk k (by omega)) (by change (k + 1) % 2 = 0 at ht; show k % 2 = 1; omega)
  left_inv m0 := funext fun t => funext fun ht => by
    cases t with
    | mk v hv =>
      cases v with
      | zero => rfl
      | succ k => rfl
  right_inv m1 := funext fun t => funext fun ht => rfl

/-- Drop the singleton round 0 from a shifted `P1Msg` to recover `P0Msg`. -/
def shiftedP1EquivP0 {T : Nat} (RoundMsg : Fin T -> Type) :
    Equiv (P1Msg (shiftedRoundMsg RoundMsg)) (P0Msg RoundMsg) where
  toFun m1 t ht := m1 (Fin.mk (t.val + 1) (by omega)) (by show (t.val + 1) % 2 = 1; omega)
  invFun m0 t ht :=
    match t with
    | Fin.mk 0 _ => False.elim (by change 0 % 2 = 1 at ht; omega)
    | Fin.mk (k + 1) hk => m0 (Fin.mk k (by omega)) (by change (k + 1) % 2 = 1 at ht; show k % 2 = 0; omega)
  left_inv m1 := funext fun t => funext fun ht => by
    cases t with
    | mk v hv =>
      cases v with
      | zero => exact False.elim (by change 0 % 2 = 1 at ht; omega)
      | succ k => rfl
  right_inv m0 := funext fun t => funext fun ht => rfl

/-- Drop round 0 from a shifted transcript. -/
def dropRound0 {T : Nat} {RoundMsg : Fin T -> Type}
    (tr : Transcript (shiftedRoundMsg RoundMsg)) : Transcript RoundMsg :=
  fun s => tr (Fin.mk (s.val + 1) (by omega))

/-- Prepend dummy `()` at round 0 to a transcript. -/
def addRound0 {T : Nat} {RoundMsg : Fin T -> Type}
    (tr : Transcript RoundMsg) : Transcript (shiftedRoundMsg RoundMsg) :=
  fun t =>
    match t with
    | Fin.mk 0 _ => ()
    | Fin.mk (k + 1) hk => tr (Fin.mk k (by omega))

/-- `addRound0 (dropRound0 tr) = tr` because round 0 is `Unit`. -/
theorem addRound0_dropRound0 {T : Nat} {RoundMsg : Fin T -> Type}
    (tr : Transcript (shiftedRoundMsg RoundMsg)) :
    addRound0 (dropRound0 tr) = tr := by
  funext t
  cases t with
  | mk v hv =>
    cases v with
    | zero => rfl
    | succ k => rfl

/-- Shifted even-round step function (`P1` acts as new `P0`, sending `()` at round 0). -/
def swapStep0 {T : Nat} {RoundMsg : Fin T -> Type} {X1 R1 : Type}
    (step1 : (t : Fin T) -> t.val % 2 = 1 -> X1 -> R1 -> RoundPrefix RoundMsg t -> RoundMsg t)
    (t : Fin (T + 1)) (ht : t.val % 2 = 0) (x1 : X1) (r1 : R1)
    (pref : RoundPrefix (shiftedRoundMsg RoundMsg) t) : shiftedRoundMsg RoundMsg t :=
  match t with
  | Fin.mk 0 _ => ()
  | Fin.mk (k + 1) hk =>
    step1 (Fin.mk k (by omega)) (by change (k + 1) % 2 = 0 at ht; show k % 2 = 1; omega) x1 r1
      (fun s hs => pref (Fin.mk (s.val + 1) (by omega))
        (by change s.val < k at hs; show s.val + 1 < k + 1; omega))

/-- Shifted odd-round step function (`P0` acts as new `P1`). -/
def swapStep1 {T : Nat} {RoundMsg : Fin T -> Type} {X0 R0 : Type}
    (step0 : (t : Fin T) -> t.val % 2 = 0 -> X0 -> R0 -> RoundPrefix RoundMsg t -> RoundMsg t)
    (t : Fin (T + 1)) (ht : t.val % 2 = 1) (x0 : X0) (r0 : R0)
    (pref : RoundPrefix (shiftedRoundMsg RoundMsg) t) : shiftedRoundMsg RoundMsg t :=
  match t with
  | Fin.mk 0 _ => False.elim (by change 0 % 2 = 1 at ht; omega)
  | Fin.mk (k + 1) hk =>
    step0 (Fin.mk k (by omega)) (by change (k + 1) % 2 = 1 at ht; show k % 2 = 0; omega) x0 r0
      (fun s hs => pref (Fin.mk (s.val + 1) (by omega))
        (by change s.val < k at hs; show s.val + 1 < k + 1; omega))

/-- Round `k + 1` of the shifted swapped protocol coincides with round `k` of the original protocol. -/
theorem swap_runRound_succ {T : Nat} {RoundMsg : Fin T -> Type} {X0 X1 R0 R1 : Type}
    (step0 : (t : Fin T) -> t.val % 2 = 0 -> X0 -> R0 -> RoundPrefix RoundMsg t -> RoundMsg t)
    (step1 : (t : Fin T) -> t.val % 2 = 1 -> X1 -> R1 -> RoundPrefix RoundMsg t -> RoundMsg t)
    (x0 : X0) (r0 : R0) (x1 : X1) (r1 : R1) (k : Nat) (hk : k < T) :
    runRound (swapStep0 step1) (swapStep1 step0) x1 r1 x0 r0 (k + 1) (by omega) =
      runRound step0 step1 x0 r0 x1 r1 k hk := by
  unfold runRound
  by_cases h : k % 2 = 0
  . have hne : Not ((k + 1) % 2 = 0) := by omega
    simp only [h, hne, dite_true, dite_false]
    unfold swapStep1
    apply congrArg (step0 (Fin.mk k hk) h x0 r0)
    funext s hs
    exact swap_runRound_succ step0 step1 x0 r0 x1 r1 s.val (Nat.lt_trans hs hk)
  . have hev : (k + 1) % 2 = 0 := by omega
    simp only [h, hev, dite_true, dite_false]
    unfold swapStep0
    apply congrArg (step1 (Fin.mk k hk) (by show k % 2 = 1; omega) x1 r1)
    funext s hs
    exact swap_runRound_succ step0 step1 x0 r0 x1 r1 s.val (Nat.lt_trans hs hk)
termination_by k

/-- Singleton dummy-round party swap (Section 2.3 p. 18:5): swaps `P0`/`P1` in `T + 1` rounds. -/
def swapCommProtocol {X0 X1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : CommOptimalProtocol X0 X1 R0 R1 G f) :
    CommOptimalProtocol X1 X0 R1 R0 G (fun x1 x0 => f x0 x1) where
  T := P.T + 1
  RoundMsg := shiftedRoundMsg P.RoundMsg
  n0 := P.n1
  n1 := P.n0
  eX0 := P.eX1
  eM0 := (shiftedP0EquivP1 P.RoundMsg).trans P.eM1
  eX1 := P.eX0
  eM1 := (shiftedP1EquivP0 P.RoundMsg).trans P.eM0
  CR r1 r0 := P.CR r0 r1
  cr_nonempty := by
    cases P.cr_nonempty with
    | intro r0 h =>
      cases h with
      | intro r1 hcr => exact Exists.intro r1 (Exists.intro r0 hcr)
  left_active := P.right_active
  right_active := P.left_active
  step0 := swapStep0 P.step1
  step1 := swapStep1 P.step0
  eval0 x1 r1 tr := P.eval1 x1 r1 (dropRound0 tr)
  eval1 x0 r0 tr := P.eval0 x0 r0 (dropRound0 tr)
  correct x1 x0 r1 r0 hcr := by
    have hdrop :
        dropRound0 (runTranscript (swapStep0 P.step1) (swapStep1 P.step0) x1 r1 x0 r0) =
          runTranscript P.step0 P.step1 x0 r0 x1 r1 :=
      funext fun s => swap_runRound_succ P.step0 P.step1 x0 r0 x1 r1 s.val s.isLt
    dsimp only
    rw [hdrop, AbGroup.add_comm]
    exact P.correct x0 x1 r0 r1 hcr
  sec0 x1 x0 x0' r1 tr h := by
    cases h with
    | intro r0 hr0 =>
      have hdrop : runTranscript P.step0 P.step1 x0 r0 x1 r1 = dropRound0 tr := by
        rw [<- hr0.2]
        exact (funext fun s => swap_runRound_succ P.step0 P.step1 x0 r0 x1 r1 s.val s.isLt).symm
      cases P.sec1 x0 x0' x1 r1 (dropRound0 tr) (Exists.intro r0 (And.intro hr0.1 hdrop)) with
      | intro r0' hr0' =>
        refine Exists.intro r0' (And.intro hr0'.1 ?_)
        rw [<- addRound0_dropRound0 tr, <- hr0'.2]
        funext t
        cases t with
        | mk v hv =>
          cases v with
          | zero => rfl
          | succ k => exact swap_runRound_succ P.step0 P.step1 x0' r0' x1 r1 k (by omega)
  sec1 x1 x1' x0 r0 tr h := by
    cases h with
    | intro r1 hr1 =>
      have hdrop : runTranscript P.step0 P.step1 x0 r0 x1 r1 = dropRound0 tr := by
        rw [<- hr1.2]
        exact (funext fun s => swap_runRound_succ P.step0 P.step1 x0 r0 x1 r1 s.val s.isLt).symm
      cases P.sec0 x0 x1 x1' r0 (dropRound0 tr) (Exists.intro r1 (And.intro hr1.1 hdrop)) with
      | intro r1' hr1' =>
        refine Exists.intro r1' (And.intro hr1'.1 ?_)
        rw [<- addRound0_dropRound0 tr, <- hr1'.2]
        funext t
        cases t with
        | mk v hv =>
          cases v with
          | zero => rfl
          | succ k => exact swap_runRound_succ P.step0 P.step1 x0 r0 x1' r1' k (by omega)

/-- Symmetric `CommOptimalProtocol` transport along `f_hn23_symm`. -/
def swapCommForHN23 {N : Nat} {R0 R1 : Type}
    (P : CommOptimalProtocol (Fin N) (Fin N) R0 R1 (Prod Bool Bool) (f_hn23 N)) :
    CommOptimalProtocol (Fin N) (Fin N) R1 R0 (Prod Bool Bool) (f_hn23 N) :=
  { swapCommProtocol P with
    correct := fun x1 x0 r1 r0 hcr => by
      have hc := (swapCommProtocol P).correct x1 x0 r1 r0 hcr
      dsimp only at hc
      dsimp only
      rw [hc]
      exact f_hn23_symm N x0 x1 }

/-- Symmetric Corollary 19 for `P1`: `(Fin (N - 1) -> Bool)` injects into `R1`. -/
theorem corollary19_injection_R1 {N : Nat} {R0 R1 : Type} (hN : 1 <= N)
    (P : CommOptimalProtocol (Fin N) (Fin N) R0 R1 (Prod Bool Bool) (f_hn23 N)) :
    exists emb : (Fin (N - 1) -> Bool) -> R1, Injective emb :=
  corollary19_injection_R0 hN (swapCommForHN23 P)

/-- Symmetric Corollary 19 for `P1`: `|R1| >= 2 ^ (N - 1)`. -/
theorem corollary19_card_R1 {N c : Nat} {R0 R1 : Type} (hN : 1 <= N)
    (P : CommOptimalProtocol (Fin N) (Fin N) R0 R1 (Prod Bool Bool) (f_hn23 N))
    (eR1 : Equiv R1 (Fin c)) : 2 ^ (N - 1) <= c :=
  corollary19_card_R0 hN (swapCommForHN23 P) eR1

/-- Corollary 19 under exact Distributional Security (Def. 2): `|R0| >= 2 ^ (N - 1)`. -/
theorem corollary19_dist_card_R0 {N c : Nat} {R0 R1 P : Type} [PosWeight P]
    [DecidableEq R0] [DecidableEq R1] (hN : 1 <= N)
    (proto : DistCommOptimalProtocol (Fin N) (Fin N) R0 R1 (Prod Bool Bool) P (f_hn23 N))
    (eR0 : Equiv R0 (Fin c)) : 2 ^ (N - 1) <= c :=
  corollary19_card_R0 hN proto.toSupport eR0

/-- Symmetric Corollary 19 under exact Distributional Security: `|R1| >= 2 ^ (N - 1)`. -/
theorem corollary19_dist_card_R1 {N c : Nat} {R0 R1 P : Type} [PosWeight P]
    [DecidableEq R0] [DecidableEq R1] (hN : 1 <= N)
    (proto : DistCommOptimalProtocol (Fin N) (Fin N) R0 R1 (Prod Bool Bool) P (f_hn23 N))
    (eR1 : Equiv R1 (Fin c)) : 2 ^ (N - 1) <= c :=
  corollary19_card_R1 hN proto.toSupport eR1

/-! ## Section 3: Embedding `Online -> Comm (T=2)`, Interactive Witness, and Non-Causal Control -/

/-- Two-round message family `RoundMsg2 M0 M1`: round 0 has type `M0`, round 1 has type `M1`. -/
def RoundMsg2 (M0 M1 : Type) (t : Fin 2) : Type :=
  match t with
  | Fin.mk 0 _ => M0
  | Fin.mk (_ + 1) _ => M1

/-- Equivalence `P0Msg (RoundMsg2 M0 M1) ~= M0`. -/
def p0Msg2Equiv (M0 M1 : Type) : Equiv (P0Msg (RoundMsg2 M0 M1)) M0 where
  toFun f := f (Fin.mk 0 (by omega)) rfl
  invFun m0 t ht :=
    match t with
    | Fin.mk 0 _ => m0
    | Fin.mk 1 _ => False.elim (by change 1 % 2 = 0 at ht; omega)
    | Fin.mk (_ + 2) hv => False.elim (by omega)
  left_inv f := funext fun t => funext fun ht => by
    cases t with
    | mk v hv =>
      match v with
      | 0 => rfl
      | 1 => exact False.elim (by change 1 % 2 = 0 at ht; omega)
      | _ + 2 => omega
  right_inv _ := rfl

/-- Equivalence `P1Msg (RoundMsg2 M0 M1) ~= M1`. -/
def p1Msg2Equiv (M0 M1 : Type) : Equiv (P1Msg (RoundMsg2 M0 M1)) M1 where
  toFun f := f (Fin.mk 1 (by omega)) rfl
  invFun m1 t ht :=
    match t with
    | Fin.mk 0 _ => False.elim (by change 0 % 2 = 1 at ht; omega)
    | Fin.mk 1 _ => m1
    | Fin.mk (_ + 2) hv => False.elim (by omega)
  left_inv f := funext fun t => funext fun ht => by
    cases t with
    | mk v hv =>
      match v with
      | 0 => exact False.elim (by change 0 % 2 = 1 at ht; omega)
      | 1 => rfl
      | _ + 2 => omega
  right_inv _ := rfl

/-- Equivalence `Transcript (RoundMsg2 M0 M1) ~= Prod M0 M1`. -/
def transcript2Equiv (M0 M1 : Type) : Equiv (Transcript (RoundMsg2 M0 M1)) (Prod M0 M1) where
  toFun tr := (tr (Fin.mk 0 (by omega)), tr (Fin.mk 1 (by omega)))
  invFun p t :=
    match t with
    | Fin.mk 0 _ => p.1
    | Fin.mk (_ + 1) _ => p.2
  left_inv tr := funext fun t => by
    cases t with
    | mk v hv =>
      match v with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => omega
  right_inv p := by cases p; rfl

/-- Decidable equality on `Transcript (RoundMsg2 M0 M1)` from `[DecidableEq M0] [DecidableEq M1]`. -/
def decEqTranscript2 {M0 M1 : Type} [DecidableEq M0] [DecidableEq M1] :
    DecidableEq (Transcript (RoundMsg2 M0 M1)) := fun a b =>
  if h : (transcript2Equiv M0 M1).toFun a = (transcript2Equiv M0 M1).toFun b then
    isTrue ((transcript2Equiv M0 M1).toFun_injective h)
  else
    isFalse (fun heq => h (congrArg (transcript2Equiv M0 M1).toFun heq))

/-- Round-0 reduction equation for any `T = 2` causal transcript. -/
theorem runTranscript2_0 {M0 M1 X0 X1 R0 R1 : Type}
    (step0 : (t : Fin 2) -> t.val % 2 = 0 -> X0 -> R0 ->
      RoundPrefix (RoundMsg2 M0 M1) t -> RoundMsg2 M0 M1 t)
    (step1 : (t : Fin 2) -> t.val % 2 = 1 -> X1 -> R1 ->
      RoundPrefix (RoundMsg2 M0 M1) t -> RoundMsg2 M0 M1 t)
    (x0 : X0) (r0 : R0) (x1 : X1) (r1 : R1) :
    runTranscript step0 step1 x0 r0 x1 r1 (Fin.mk 0 (by omega)) =
      step0 (Fin.mk 0 (by omega)) rfl x0 r0
        (fun s hs => runRound step0 step1 x0 r0 x1 r1 s.val (Nat.lt_trans hs (by omega))) := by
  unfold runTranscript
  rw [runRound]
  rfl

/-- Round-1 reduction equation for any `T = 2` causal transcript. -/
theorem runTranscript2_1 {M0 M1 X0 X1 R0 R1 : Type}
    (step0 : (t : Fin 2) -> t.val % 2 = 0 -> X0 -> R0 ->
      RoundPrefix (RoundMsg2 M0 M1) t -> RoundMsg2 M0 M1 t)
    (step1 : (t : Fin 2) -> t.val % 2 = 1 -> X1 -> R1 ->
      RoundPrefix (RoundMsg2 M0 M1) t -> RoundMsg2 M0 M1 t)
    (x0 : X0) (r0 : R0) (x1 : X1) (r1 : R1) :
    runTranscript step0 step1 x0 r0 x1 r1 (Fin.mk 1 (by omega)) =
      step1 (Fin.mk 1 (by omega)) rfl x1 r1
        (fun s hs => runRound step0 step1 x0 r0 x1 r1 s.val (Nat.lt_trans hs (by omega))) := by
  unfold runTranscript
  rw [runRound]
  have h1 : Not (1 % 2 = 0) := by omega
  simp only [h1, dite_false]

/-- Canonical embedding of any `OnlineOptimalProtocol` into a `T = 2` `CommOptimalProtocol`. -/
def onlineToComm {X0 X1 M0 M1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : OnlineOptimalProtocol X0 X1 M0 M1 R0 R1 G f) :
    CommOptimalProtocol X0 X1 R0 R1 G f where
  T := 2
  RoundMsg := RoundMsg2 M0 M1
  n0 := P.n0
  n1 := P.n1
  eX0 := P.eX0
  eM0 := (p0Msg2Equiv M0 M1).trans P.eM0
  eX1 := P.eX1
  eM1 := (p1Msg2Equiv M0 M1).trans P.eM1
  CR := P.CR
  cr_nonempty := P.cr_nonempty
  left_active := P.left_active
  right_active := P.right_active
  step0 t ht x0 r0 _ :=
    match t with
    | Fin.mk 0 _ => P.msg0 x0 r0
    | Fin.mk 1 _ => False.elim (by change 1 % 2 = 0 at ht; omega)
    | Fin.mk (_ + 2) hv => False.elim (by omega)
  step1 t ht x1 r1 _ :=
    match t with
    | Fin.mk 0 _ => False.elim (by change 0 % 2 = 1 at ht; omega)
    | Fin.mk 1 _ => P.msg1 x1 r1
    | Fin.mk (_ + 2) hv => False.elim (by omega)
  eval0 x0 r0 tr := P.eval0 x0 r0 (tr (Fin.mk 1 (by omega)))
  eval1 x1 r1 tr := P.eval1 x1 r1 (tr (Fin.mk 0 (by omega)))
  correct x0 x1 r0 r1 hcr := by
    dsimp only
    rw [runTranscript2_0, runTranscript2_1]
    exact P.correct x0 x1 r0 r1 hcr
  sec0 x0 x1 x1' r0 tr h := by
    cases h with
    | intro r1 hr1 =>
      have hm0 : P.msg0 x0 r0 = tr (Fin.mk 0 (by omega)) := by
        have hc := congrFun hr1.2 (Fin.mk 0 (by omega))
        rw [runTranscript2_0] at hc
        exact hc
      have hm1 : P.msg1 x1 r1 = tr (Fin.mk 1 (by omega)) := by
        have hc := congrFun hr1.2 (Fin.mk 1 (by omega))
        rw [runTranscript2_1] at hc
        exact hc
      cases P.sec0 x1 x1' r0 (tr (Fin.mk 1 (by omega))) (Exists.intro r1 (And.intro hr1.1 hm1)) with
      | intro r1' hr1' =>
        refine Exists.intro r1' (And.intro hr1'.1 ?_)
        funext t
        cases t with
        | mk v hv =>
          match v with
          | 0 => rw [runTranscript2_0]; exact hm0
          | 1 => rw [runTranscript2_1]; exact hr1'.2
          | _ + 2 => omega
  sec1 x0 x0' x1 r1 tr h := by
    cases h with
    | intro r0 hr0 =>
      have hm0 : P.msg0 x0 r0 = tr (Fin.mk 0 (by omega)) := by
        have hc := congrFun hr0.2 (Fin.mk 0 (by omega))
        rw [runTranscript2_0] at hc
        exact hc
      have hm1 : P.msg1 x1 r1 = tr (Fin.mk 1 (by omega)) := by
        have hc := congrFun hr0.2 (Fin.mk 1 (by omega))
        rw [runTranscript2_1] at hc
        exact hc
      cases P.sec1 x0 x0' r1 (tr (Fin.mk 0 (by omega))) (Exists.intro r0 (And.intro hr0.1 hm0)) with
      | intro r0' hr0' =>
        refine Exists.intro r0' (And.intro hr0'.1 ?_)
        funext t
        cases t with
        | mk v hv =>
          match v with
          | 0 => rw [runTranscript2_0]; exact hr0'.2
          | 1 => rw [runTranscript2_1]; exact hm1
          | _ + 2 => omega

/-- Canonical embedding of any `DistOnlineOptimalProtocol` into a `T = 2` `DistCommOptimalProtocol`. -/
def distOnlineToComm {X0 X1 M0 M1 R0 R1 G P : Type} [AbGroup G] [PosWeight P]
    [DecidableEq R0] [DecidableEq R1] [DecidableEq M0] [DecidableEq M1] {f : X0 -> X1 -> G}
    (proto : DistOnlineOptimalProtocol X0 X1 M0 M1 R0 R1 G P f) :
    DistCommOptimalProtocol X0 X1 R0 R1 G P f where
  T := 2
  RoundMsg := RoundMsg2 M0 M1
  decTr := decEqTranscript2
  n0 := proto.n0
  n1 := proto.n1
  eX0 := proto.eX0
  eM0 := (p0Msg2Equiv M0 M1).trans proto.eM0
  eX1 := proto.eX1
  eM1 := (p1Msg2Equiv M0 M1).trans proto.eM1
  gen := proto.gen
  left_active := proto.left_active
  right_active := proto.right_active
  step0 t ht x0 r0 _ :=
    match t with
    | Fin.mk 0 _ => proto.msg0 x0 r0
    | Fin.mk 1 _ => False.elim (by change 1 % 2 = 0 at ht; omega)
    | Fin.mk (_ + 2) hv => False.elim (by omega)
  step1 t ht x1 r1 _ :=
    match t with
    | Fin.mk 0 _ => False.elim (by change 0 % 2 = 1 at ht; omega)
    | Fin.mk 1 _ => proto.msg1 x1 r1
    | Fin.mk (_ + 2) hv => False.elim (by omega)
  eval0 x0 r0 tr := proto.eval0 x0 r0 (tr (Fin.mk 1 (by omega)))
  eval1 x1 r1 tr := proto.eval1 x1 r1 (tr (Fin.mk 0 (by omega)))
  correct x0 x1 r0 r1 hcr := by
    dsimp only
    rw [runTranscript2_0, runTranscript2_1]
    exact proto.correct x0 x1 r0 r1 hcr
  dist_sec0 x0 x1 x1' v := by
    cases v with
    | mk r0 tr =>
      letI : DecidableEq (Transcript (RoundMsg2 M0 M1)) := decEqTranscript2
      let m0 := tr (Fin.mk 0 (by omega))
      let m1 := tr (Fin.mk 1 (by omega))
      let s0 : (t : Fin 2) -> t.val % 2 = 0 -> X0 -> R0 ->
          RoundPrefix (RoundMsg2 M0 M1) t -> RoundMsg2 M0 M1 t :=
        fun t ht x r _ => match t with
          | Fin.mk 0 _ => proto.msg0 x r
          | Fin.mk 1 _ => False.elim (by change 1 % 2 = 0 at ht; omega)
          | Fin.mk (_ + 2) hv => False.elim (by omega)
      let s1 : (t : Fin 2) -> t.val % 2 = 1 -> X1 -> R1 ->
          RoundPrefix (RoundMsg2 M0 M1) t -> RoundMsg2 M0 M1 t :=
        fun t ht x r _ => match t with
          | Fin.mk 0 _ => False.elim (by change 0 % 2 = 1 at ht; omega)
          | Fin.mk 1 _ => proto.msg1 x r
          | Fin.mk (_ + 2) hv => False.elim (by omega)
      by_cases hm0 : m0 = proto.msg0 x0 r0
      . have hcongr : forall x : X1,
            proto.gen.pushforwardWeight (fun p => (p.1, runTranscript s0 s1 x0 p.1 x p.2)) (r0, tr) =
            proto.gen.pushforwardWeight (fun p => (p.1, proto.msg1 x p.2)) (r0, m1) := by
          intro x
          unfold FinitePMF.pushforwardWeight
          apply congrArg listWeightSum
          apply List.map_congr_left
          intro p _
          have hiff : (p.1, runTranscript s0 s1 x0 p.1 x p.2) = (r0, tr) <->
              (p.1, proto.msg1 x p.2) = (r0, m1) := by
            constructor
            . intro h
              have hp1 : p.1 = r0 := congrArg Prod.fst h
              have htr1 := congrFun (congrArg Prod.snd h) (Fin.mk 1 (by omega))
              dsimp only at htr1
              rw [runTranscript2_1] at htr1
              exact Prod.ext hp1 htr1
            . intro h
              have hp1 : p.1 = r0 := congrArg Prod.fst h
              have hm1' : proto.msg1 x p.2 = m1 := congrArg Prod.snd h
              apply Prod.ext
              . exact hp1
              . funext t
                cases t with
                | mk vt hvt =>
                  match vt with
                  | 0 => dsimp only; rw [runTranscript2_0]; dsimp only [s0]; rw [hp1]; exact hm0.symm
                  | 1 => dsimp only; rw [runTranscript2_1]; exact hm1'
                  | _ + 2 => omega
          dsimp only
          split <;> split
          . rfl
          . rename_i h1 h2; exact False.elim (h2 (hiff.mp h1))
          . rename_i h1 h2; exact False.elim (h1 (hiff.mpr h2))
          . rfl
        change proto.gen.pushforwardWeight (fun p => (p.1, runTranscript s0 s1 x0 p.1 x1 p.2)) (r0, tr) =
               proto.gen.pushforwardWeight (fun p => (p.1, runTranscript s0 s1 x0 p.1 x1' p.2)) (r0, tr)
        rw [hcongr x1, hcongr x1']
        exact proto.dist_sec0 x1 x1' (r0, m1)
      . have hzero : forall x : X1,
            proto.gen.pushforwardWeight (fun p => (p.1, runTranscript s0 s1 x0 p.1 x p.2)) (r0, tr) =
              PosWeight.zero := by
          intro x
          apply listWeightSum_filter_none
          intro p _ hobs
          have hp1 : p.1 = r0 := congrArg Prod.fst hobs
          have htr0 := congrFun (congrArg Prod.snd hobs) (Fin.mk 0 (by omega))
          dsimp only at htr0
          rw [runTranscript2_0] at htr0
          dsimp only [s0] at htr0
          rw [hp1] at htr0
          exact hm0 htr0.symm
        change proto.gen.pushforwardWeight (fun p => (p.1, runTranscript s0 s1 x0 p.1 x1 p.2)) (r0, tr) =
               proto.gen.pushforwardWeight (fun p => (p.1, runTranscript s0 s1 x0 p.1 x1' p.2)) (r0, tr)
        rw [hzero x1, hzero x1']
  dist_sec1 x0 x0' x1 v := by
    cases v with
    | mk r1 tr =>
      letI : DecidableEq (Transcript (RoundMsg2 M0 M1)) := decEqTranscript2
      let m0 := tr (Fin.mk 0 (by omega))
      let m1 := tr (Fin.mk 1 (by omega))
      let s0 : (t : Fin 2) -> t.val % 2 = 0 -> X0 -> R0 ->
          RoundPrefix (RoundMsg2 M0 M1) t -> RoundMsg2 M0 M1 t :=
        fun t ht x r _ => match t with
          | Fin.mk 0 _ => proto.msg0 x r
          | Fin.mk 1 _ => False.elim (by change 1 % 2 = 0 at ht; omega)
          | Fin.mk (_ + 2) hv => False.elim (by omega)
      let s1 : (t : Fin 2) -> t.val % 2 = 1 -> X1 -> R1 ->
          RoundPrefix (RoundMsg2 M0 M1) t -> RoundMsg2 M0 M1 t :=
        fun t ht x r _ => match t with
          | Fin.mk 0 _ => False.elim (by change 0 % 2 = 1 at ht; omega)
          | Fin.mk 1 _ => proto.msg1 x r
          | Fin.mk (_ + 2) hv => False.elim (by omega)
      by_cases hm1 : m1 = proto.msg1 x1 r1
      . have hcongr : forall x : X0,
            proto.gen.pushforwardWeight (fun p => (p.2, runTranscript s0 s1 x p.1 x1 p.2)) (r1, tr) =
            proto.gen.pushforwardWeight (fun p => (p.2, proto.msg0 x p.1)) (r1, m0) := by
          intro x
          unfold FinitePMF.pushforwardWeight
          apply congrArg listWeightSum
          apply List.map_congr_left
          intro p _
          have hiff : (p.2, runTranscript s0 s1 x p.1 x1 p.2) = (r1, tr) <->
              (p.2, proto.msg0 x p.1) = (r1, m0) := by
            constructor
            . intro h
              have hp2 : p.2 = r1 := congrArg Prod.fst h
              have htr0 := congrFun (congrArg Prod.snd h) (Fin.mk 0 (by omega))
              dsimp only at htr0
              rw [runTranscript2_0] at htr0
              exact Prod.ext hp2 htr0
            . intro h
              have hp2 : p.2 = r1 := congrArg Prod.fst h
              have hm0' : proto.msg0 x p.1 = m0 := congrArg Prod.snd h
              apply Prod.ext
              . exact hp2
              . funext t
                cases t with
                | mk vt hvt =>
                  match vt with
                  | 0 => dsimp only; rw [runTranscript2_0]; exact hm0'
                  | 1 => dsimp only; rw [runTranscript2_1]; dsimp only [s1]; rw [hp2]; exact hm1.symm
                  | _ + 2 => omega
          dsimp only
          split <;> split
          . rfl
          . rename_i h1 h2; exact False.elim (h2 (hiff.mp h1))
          . rename_i h1 h2; exact False.elim (h1 (hiff.mpr h2))
          . rfl
        change proto.gen.pushforwardWeight (fun p => (p.2, runTranscript s0 s1 x0 p.1 x1 p.2)) (r1, tr) =
               proto.gen.pushforwardWeight (fun p => (p.2, runTranscript s0 s1 x0' p.1 x1 p.2)) (r1, tr)
        rw [hcongr x0, hcongr x0']
        exact proto.dist_sec1 x0 x0' (r1, m0)
      . have hzero : forall x : X0,
            proto.gen.pushforwardWeight (fun p => (p.2, runTranscript s0 s1 x p.1 x1 p.2)) (r1, tr) =
              PosWeight.zero := by
          intro x
          apply listWeightSum_filter_none
          intro p _ hobs
          have hp2 : p.2 = r1 := congrArg Prod.fst hobs
          have htr1 := congrFun (congrArg Prod.snd hobs) (Fin.mk 1 (by omega))
          dsimp only at htr1
          rw [runTranscript2_1] at htr1
          dsimp only [s1] at htr1
          rw [hp2] at htr1
          exact hm1 htr1.symm
        change proto.gen.pushforwardWeight (fun p => (p.2, runTranscript s0 s1 x0 p.1 x1 p.2)) (r1, tr) =
               proto.gen.pushforwardWeight (fun p => (p.2, runTranscript s0 s1 x0' p.1 x1 p.2)) (r1, tr)
        rw [hzero x0, hzero x0']

/-- Round-0 message function for the genuinely adaptive `T = 2` witness on `f_hn23 2`. -/
def interactiveStep0 (t : Fin 2) (ht : t.val % 2 = 0) (x0 : Fin 2) (r0 : Prod Bool Bool)
    (_ : RoundPrefix (RoundMsg2 (Fin 2) (Fin 2)) t) : RoundMsg2 (Fin 2) (Fin 2) t :=
  match t with
  | Fin.mk 0 _ => boolEquivFin2.toFun (xor (x0.val == 0) r0.1)
  | Fin.mk 1 _ => False.elim (by change 1 % 2 = 0 at ht; omega)
  | Fin.mk (_ + 2) hv => False.elim (by omega)

/-- Round-1 adaptive message function: XORs round 0's received message into `P1`'s masked bit. -/
def interactiveStep1 (t : Fin 2) (ht : t.val % 2 = 1) (x1 : Fin 2) (r1 : Prod Bool Bool)
    (pref : RoundPrefix (RoundMsg2 (Fin 2) (Fin 2)) t) : RoundMsg2 (Fin 2) (Fin 2) t :=
  match t with
  | Fin.mk 0 _ => False.elim (by change 0 % 2 = 1 at ht; omega)
  | Fin.mk 1 _ =>
    let m0b := boolEquivFin2.invFun (pref (Fin.mk 0 (by omega)) Nat.zero_lt_one)
    boolEquivFin2.toFun (xor (xor (x1.val == 0) r1.1) m0b)
  | Fin.mk (_ + 2) hv => False.elim (by omega)

/-- Round-0 evaluation formula for `interactiveStep0`/`interactiveStep1`. -/
theorem interactive_tr0 (x0 : Fin 2) (r0 : Prod Bool Bool) (x1 : Fin 2) (r1 : Prod Bool Bool) :
    runTranscript interactiveStep0 interactiveStep1 x0 r0 x1 r1 (Fin.mk 0 (by omega)) =
      boolEquivFin2.toFun (xor (x0.val == 0) r0.1) := by
  rw [runTranscript2_0]
  rfl

/-- Round-1 evaluation formula for `interactiveStep0`/`interactiveStep1`. -/
theorem interactive_tr1 (x0 : Fin 2) (r0 : Prod Bool Bool) (x1 : Fin 2) (r1 : Prod Bool Bool) :
    runTranscript interactiveStep0 interactiveStep1 x0 r0 x1 r1 (Fin.mk 1 (by omega)) =
      boolEquivFin2.toFun (xor (xor (x1.val == 0) r1.1) (xor (x0.val == 0) r0.1)) := by
  rw [runTranscript2_1]
  show boolEquivFin2.toFun
    (xor (xor (x1.val == 0) r1.1)
      (boolEquivFin2.invFun
        (runTranscript interactiveStep0 interactiveStep1 x0 r0 x1 r1 (Fin.mk 0 (by omega))))) = _
  rw [interactive_tr0, boolEquivFin2.left_inv]

/-- Genuinely interactive `T = 2` `DistCommOptimalProtocol` for `f_hn23 2` over `NNRat` (`|R0| = 4`). -/
def interactiveT2DistProtocol :
    DistCommOptimalProtocol (Fin 2) (Fin 2) (Prod Bool Bool) (Prod Bool Bool)
      (Prod Bool Bool) NNRat (f_hn23 2) where
  T := 2
  RoundMsg := RoundMsg2 (Fin 2) (Fin 2)
  decTr := decEqTranscript2
  n0 := 2
  n1 := 2
  eX0 := Equiv.refl (Fin 2)
  eM0 := p0Msg2Equiv (Fin 2) (Fin 2)
  eX1 := Equiv.refl (Fin 2)
  eM1 := p1Msg2Equiv (Fin 2) (Fin 2)
  gen := beaverUniformPMF
  left_active := beaverN2DistProtocol.left_active
  right_active := beaverN2DistProtocol.right_active
  step0 := interactiveStep0
  step1 := interactiveStep1
  eval0 x0 r0 tr :=
    let m0b := boolEquivFin2.invFun (tr (Fin.mk 0 (by omega)))
    let m1b := xor (boolEquivFin2.invFun (tr (Fin.mk 1 (by omega)))) m0b
    (xor (xor (m0b && m1b) (r0.1 && m1b)) r0.2, x0.val == 0)
  eval1 x1 r1 tr :=
    let m0b := boolEquivFin2.invFun (tr (Fin.mk 0 (by omega)))
    (xor (r1.1 && m0b) r1.2, x1.val == 1)
  correct x0 x1 r0 r1 hcr := by
    have htr := (mem_beaverSupport_iff r0 r1).mp hcr
    dsimp only
    rw [interactive_tr0, interactive_tr1, boolEquivFin2.left_inv, boolEquivFin2.left_inv]
    cases x0 with
    | mk vx0 hx0 =>
      cases x1 with
      | mk vx1 hx1 =>
        cases r0 with
        | mk a c0 =>
          cases r1 with
          | mk b c1 =>
            match vx0, vx1 with
            | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
              cases a <;> cases c0 <;> cases b <;> cases c1 <;> first | rfl | cases htr
            | _ + 2, _ | _, _ + 2 => omega
  dist_sec0 x0 x1 x1' v := by
    cases v with
    | mk r0 tr =>
      letI : DecidableEq (Transcript (RoundMsg2 (Fin 2) (Fin 2))) := decEqTranscript2
      let m0 := tr (Fin.mk 0 (by omega))
      let m1 := tr (Fin.mk 1 (by omega))
      let expectedM0 := boolEquivFin2.toFun (xor (x0.val == 0) r0.1)
      by_cases hm0 : m0 = expectedM0
      . have hval : forall x : Fin 2,
            beaverUniformPMF.pushforwardWeight
              (fun p => (p.1, runTranscript interactiveStep0 interactiveStep1 x0 p.1 x p.2))
              (r0, tr) = NNRat.mk 1 8 (by omega) := by
          intro x
          let m0b := boolEquivFin2.invFun m0
          let m1b := boolEquivFin2.invFun m1
          have hm0b : m0b = xor (x0.val == 0) r0.1 := by
            dsimp only [m0b]
            rw [hm0]
            exact boolEquivFin2.left_inv _
          let b : Bool := xor (x.val == 0) (xor m1b m0b)
          let c1 : Bool := xor r0.2 (r0.1 && b)
          let w : Prod (Prod Bool Bool) (Prod Bool Bool) := (r0, (b, c1))
          have hw_cr : xor r0.2 c1 = (r0.1 && b) := by
            dsimp only [c1]; cases r0.1 <;> cases r0.2 <;> cases b <;> rfl
          have hw_mem : List.Mem w beaverUniformPMF.support :=
            (mem_beaverSupport_iff r0 (b, c1)).mpr hw_cr
          have hw_obs : (w.1, runTranscript interactiveStep0 interactiveStep1 x0 w.1 x w.2) =
              (r0, tr) := by
            apply Prod.ext
            . rfl
            . funext t
              cases t with
              | mk vt hvt =>
                match vt with
                | 0 => dsimp only; rw [interactive_tr0]; exact hm0.symm
                | 1 =>
                  dsimp only
                  rw [interactive_tr1, <- hm0b]
                  have hx1b : xor (xor (x.val == 0) b) m0b = m1b := by
                    dsimp only [b]
                    cases (x.val == 0) <;> cases m0b <;> cases m1b <;> rfl
                  rw [hx1b]
                  exact boolEquivFin2.right_inv m1
                | _ + 2 => omega
          have huniq : forall u, List.Mem u beaverUniformPMF.support ->
              (u.1, runTranscript interactiveStep0 interactiveStep1 x0 u.1 x u.2) = (r0, tr) ->
              u = w := by
            intro u hu hobs
            cases u with
            | mk u0 u1 =>
              have hu0 : u0 = r0 := congrArg Prod.fst hobs
              subst hu0
              have htr1 := congrFun (congrArg Prod.snd hobs) (Fin.mk 1 (by omega))
              dsimp only at htr1
              rw [interactive_tr1, <- hm0b] at htr1
              have hm1eq : xor (xor (x.val == 0) u1.1) m0b = m1b := by
                have hinv := congrArg boolEquivFin2.invFun htr1
                rw [boolEquivFin2.left_inv] at hinv
                exact hinv
              have hb_eq : u1.1 = b := by
                dsimp only [b]
                rw [<- hm1eq]
                cases (x.val == 0) <;> cases u1.1 <;> cases m0b <;> rfl
              have hcr := (mem_beaverSupport_iff u0 u1).mp hu
              have hc1_eq : u1.2 = c1 := by
                dsimp only [c1]
                rw [<- hb_eq, <- hcr]
                cases u0.2 <;> cases u1.2 <;> rfl
              exact Prod.ext rfl (Prod.ext hb_eq hc1_eq)
          have hsum := listWeightSum_filter_unique beaverUniformPMF.weight
            (fun p => (p.1, runTranscript interactiveStep0 interactiveStep1 x0 p.1 x p.2))
            (r0, tr) beaverUniformPMF.support beaverUniformPMF.nodup w hw_mem hw_obs huniq
          change listWeightSum _ = _
          rw [hsum]
          show (if xor r0.2 c1 = (r0.1 && b) then NNRat.mk 1 8 (by omega) else NNRat.zero) = _
          simp only [hw_cr, ite_true]
        rw [hval x1, hval x1']
      . have hzero : forall x : Fin 2,
            beaverUniformPMF.pushforwardWeight
              (fun p => (p.1, runTranscript interactiveStep0 interactiveStep1 x0 p.1 x p.2))
              (r0, tr) = PosWeight.zero := by
          intro x
          apply listWeightSum_filter_none
          intro u _ hobs
          have hu0 : u.1 = r0 := congrArg Prod.fst hobs
          have htr0 := congrFun (congrArg Prod.snd hobs) (Fin.mk 0 (by omega))
          dsimp only at htr0
          rw [interactive_tr0, hu0] at htr0
          exact hm0 htr0.symm
        rw [hzero x1, hzero x1']
  dist_sec1 x0 x0' x1 v := by
    cases v with
    | mk r1 tr =>
      letI : DecidableEq (Transcript (RoundMsg2 (Fin 2) (Fin 2))) := decEqTranscript2
      let m0 := tr (Fin.mk 0 (by omega))
      let m1 := tr (Fin.mk 1 (by omega))
      let m0b := boolEquivFin2.invFun m0
      let expectedM1 := boolEquivFin2.toFun (xor (xor (x1.val == 0) r1.1) m0b)
      by_cases hm1 : m1 = expectedM1
      . have hval : forall x : Fin 2,
            beaverUniformPMF.pushforwardWeight
              (fun p => (p.2, runTranscript interactiveStep0 interactiveStep1 x p.1 x1 p.2))
              (r1, tr) = NNRat.mk 1 8 (by omega) := by
          intro x
          let a : Bool := xor (x.val == 0) m0b
          let c0 : Bool := xor r1.2 (a && r1.1)
          let w : Prod (Prod Bool Bool) (Prod Bool Bool) := ((a, c0), r1)
          have hw_cr : xor c0 r1.2 = (a && r1.1) := by
            dsimp only [c0]; cases a <;> cases r1.1 <;> cases r1.2 <;> rfl
          have hw_mem : List.Mem w beaverUniformPMF.support :=
            (mem_beaverSupport_iff (a, c0) r1).mpr hw_cr
          have hxa : xor (x.val == 0) a = m0b := by
            dsimp only [a]; cases (x.val == 0) <;> cases m0b <;> rfl
          have hw_obs : (w.2, runTranscript interactiveStep0 interactiveStep1 x w.1 x1 w.2) =
              (r1, tr) := by
            apply Prod.ext
            . rfl
            . funext t
              cases t with
              | mk vt hvt =>
                match vt with
                | 0 =>
                  dsimp only
                  rw [interactive_tr0]
                  dsimp only [w]
                  rw [hxa]
                  exact boolEquivFin2.right_inv m0
                | 1 =>
                  dsimp only
                  rw [interactive_tr1]
                  dsimp only [w]
                  rw [hxa]
                  exact hm1.symm
                | _ + 2 => omega
          have huniq : forall u, List.Mem u beaverUniformPMF.support ->
              (u.2, runTranscript interactiveStep0 interactiveStep1 x u.1 x1 u.2) = (r1, tr) ->
              u = w := by
            intro u hu hobs
            cases u with
            | mk u0 u1 =>
              have hu1 : u1 = r1 := congrArg Prod.fst hobs
              subst hu1
              have htr0 := congrFun (congrArg Prod.snd hobs) (Fin.mk 0 (by omega))
              dsimp only at htr0
              rw [interactive_tr0] at htr0
              have hm0eq : xor (x.val == 0) u0.1 = m0b := by
                have hinv := congrArg boolEquivFin2.invFun htr0
                rw [boolEquivFin2.left_inv] at hinv
                exact hinv
              have ha_eq : u0.1 = a := by
                dsimp only [a]
                rw [<- hm0eq]
                cases (x.val == 0) <;> cases u0.1 <;> rfl
              have hcr := (mem_beaverSupport_iff u0 u1).mp hu
              have hc0_eq : u0.2 = c0 := by
                dsimp only [c0]
                rw [<- ha_eq, <- hcr]
                cases u0.2 <;> cases u1.2 <;> rfl
              exact Prod.ext (Prod.ext ha_eq hc0_eq) rfl
          have hsum := listWeightSum_filter_unique beaverUniformPMF.weight
            (fun p => (p.2, runTranscript interactiveStep0 interactiveStep1 x p.1 x1 p.2))
            (r1, tr) beaverUniformPMF.support beaverUniformPMF.nodup w hw_mem hw_obs huniq
          change listWeightSum _ = _
          rw [hsum]
          show (if xor c0 r1.2 = (a && r1.1) then NNRat.mk 1 8 (by omega) else NNRat.zero) = _
          simp only [hw_cr, ite_true]
        rw [hval x0, hval x0']
      . have hzero : forall x : Fin 2,
            beaverUniformPMF.pushforwardWeight
              (fun p => (p.2, runTranscript interactiveStep0 interactiveStep1 x p.1 x1 p.2))
              (r1, tr) = PosWeight.zero := by
          intro x
          apply listWeightSum_filter_none
          intro u _ hobs
          have hu1 : u.2 = r1 := congrArg Prod.fst hobs
          have htr0 := congrFun (congrArg Prod.snd hobs) (Fin.mk 0 (by omega))
          have htr1 := congrFun (congrArg Prod.snd hobs) (Fin.mk 1 (by omega))
          dsimp only at htr0 htr1
          rw [interactive_tr0] at htr0
          rw [interactive_tr1, hu1] at htr1
          have hm0eq : xor (x.val == 0) u.1.1 = m0b := by
            have hinv := congrArg boolEquivFin2.invFun htr0
            rw [boolEquivFin2.left_inv] at hinv
            exact hinv
          rw [hm0eq] at htr1
          exact hm1 htr1.symm
        rw [hzero x0, hzero x0']

/-- `interactiveT2DistProtocol` is genuinely adaptive: round 1 varies with round 0's message. -/
theorem interactiveT2_is_nontrivially_adaptive :
    let pref0 : RoundPrefix (RoundMsg2 (Fin 2) (Fin 2)) (Fin.mk 1 (by omega)) :=
      fun s hs =>
        match s with
        | Fin.mk 0 _ => Fin.mk 0 (by omega)
        | Fin.mk (_ + 1) _ => False.elim (by change _ + 1 < 1 at hs; omega)
    let pref1 : RoundPrefix (RoundMsg2 (Fin 2) (Fin 2)) (Fin.mk 1 (by omega)) :=
      fun s hs =>
        match s with
        | Fin.mk 0 _ => Fin.mk 1 (by omega)
        | Fin.mk (_ + 1) _ => False.elim (by change _ + 1 < 1 at hs; omega)
    Ne (interactiveStep1 (Fin.mk 1 (by omega)) rfl (Fin.mk 0 (by omega)) (false, false) pref0)
       (interactiveStep1 (Fin.mk 1 (by omega)) rfl (Fin.mk 0 (by omega)) (false, false) pref1) := by
  dsimp only
  intro h
  cases h

/-- Negative control: non-causal `(g0, g1) = (id, id)` has two distinct intersections (breaks Lemma 12). -/
theorem nonCausal_violates_lemma12 :
    let g0 : Bool -> Bool := id
    let g1 : Bool -> Bool := id
    (g0 false = false /\ g1 false = false) /\
    (g0 true = true /\ g1 true = true) /\
    Ne (false, false) (true, true) :=
  And.intro (And.intro rfl rfl) (And.intro (And.intro rfl rfl) (by decide))

end PNP.HiwatashiN23CommOptimalLB
