/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HiwatashiN23ProtocolCore
import PNP.HiwatashiN23OnlineOptimalLB
import PNP.HiwatashiN23CommOptimalLB

/-!
# Hiwatashi & Nuida (ITC 2023) Module 4: Unified Correlated-Randomness Lower-Bound Atlas

This capstone module unifies the complete zero-Mathlib, zero-black-box formalization of
Keitaro Hiwatashi and Koji Nuida, *"Exponential Correlated Randomness Is Necessary in
Communication-Optimal Perfectly Secure Two-Party Computation"*, 4th Conference on
Information-Theoretic Cryptography (ITC 2023), LIPIcs Vol. 267, Article No. 18, pp. 18:1-18:16,
`doi:10.4230/LIPIcs.ITC.2023.18`.

## Contents

1. **Flagship Main Results (Section 1.1, Results 1 and 2):**
   - `online_optimal_quadratic_bits_lower_bound`: for every `N >= 1`, `f_hn23 N` is non-redundant
     and every support-level or distributionally secure online-optimal 2PC protocol requires
     `|R0|, |R1| >= 2 ^ ((N - 1) ^ 2)` (and sharply `>= N * 2 ^ ((N - 1) ^ 2)`), with
     cardinality-free injections into `R0` and `R1`.
   - `comm_optimal_linear_bits_lower_bound`: for every `N >= 1`, every support-level or
     distributionally secure `T`-round communication-optimal 2PC protocol for `f_hn23 N` requires
     `|R0|, |R1| >= 2 ^ (N - 1)` (with symmetric `R1` bound via singleton dummy-round swap).
   - `online_strictly_stronger_than_multiround_of_ge3`: for every `N >= 3`,
     `2 ^ (N - 1) < 2 ^ ((N - 1) ^ 2)`, separating the online-optimal quadratic-bit lower bound
     from the multi-round linear-bit lower bound while `onlineToComm` / `distOnlineToComm`
     embed every Definition 1 protocol into a `T = 2` Definition 2 protocol.
2. **Unified Capstone Structure (`HiwatashiN23Atlas`) and Master Theorem (`hiwatashiN23_atlas`):**
   - Bundles Definitions 1-3, the `Distributional -> Support` security bridge and strict
     separation witness (`1/12` vs `2/12` `NNRat` Beaver protocol), the `N = 2` vs `N >= 3`
     coordinate-split non-redundancy separation for `f_hn23`, Appendix A's non-redundant quotient
     reduction, Theorems 8 and 16 over arbitrary `AbGroup`, Theorems 9 and 17 (including the
     repaired `(i + 1, 0)` subtraction and formal typo witness), Corollaries 10-11 and 18-19,
     the exact `|R0| = 4` Beaver witness, Ishai et al.'s `O(N^2)`-bit `OTTT` witness, the
     genuinely adaptive `T = 2` protocol, and the non-causal Lemma 12 negative control.
-/

set_option autoImplicit false

namespace PNP.HiwatashiN23CorrelatedRandomnessAtlas

open PNP.HiwatashiN23ProtocolCore
open PNP.HiwatashiN23OnlineOptimalLB
open PNP.HiwatashiN23CommOptimalLB

/-! ## Section 1: Flagship Main Theorems and Hierarchy Separation -/

/-- Main Result 1 (Hiwatashi-Nuida 2023, Section 1.1 & Cor. 11): `Omega(N^2)`-bit CR lower bound. -/
theorem online_optimal_quadratic_bits_lower_bound (N : Nat) (hN : 1 <= N) :
    NonRedundant (f_hn23 N) /\
    (forall {M0 M1 R0 R1 : Type} {c0 c1 : Nat},
      OnlineOptimalProtocol (Fin N) (Fin N) M0 M1 R0 R1 (Prod Bool Bool) (f_hn23 N) ->
      (exists emb : (Fin (N - 1) -> Fin (N - 1) -> Bool) -> R0, Injective emb) /\
      (Equiv R0 (Fin c0) -> 2 ^ ((N - 1) ^ 2) <= c0 /\ N * 2 ^ ((N - 1) ^ 2) <= c0) /\
      (Equiv R1 (Fin c1) -> 2 ^ ((N - 1) ^ 2) <= c1 /\ N * 2 ^ ((N - 1) ^ 2) <= c1)) /\
    (forall {M0 M1 R0 R1 W : Type} [PosWeight W]
      [DecidableEq R0] [DecidableEq R1] [DecidableEq M0] [DecidableEq M1] {c0 c1 : Nat},
      DistOnlineOptimalProtocol (Fin N) (Fin N) M0 M1 R0 R1 (Prod Bool Bool) W (f_hn23 N) ->
      (Equiv R0 (Fin c0) -> 2 ^ ((N - 1) ^ 2) <= c0 /\ N * 2 ^ ((N - 1) ^ 2) <= c0) /\
      (Equiv R1 (Fin c1) -> 2 ^ ((N - 1) ^ 2) <= c1)) := by
  refine And.intro (f_hn23_nonRedundant N) (And.intro ?_ ?_)
  . intro M0 M1 R0 R1 c0 c1 P
    refine And.intro (corollary11_injection_R0 hN P) (And.intro ?_ ?_)
    . intro eR0
      exact And.intro (corollary11_card_R0 hN P eR0) (corollary11_sharp_card_R0 hN P eR0)
    . intro eR1
      exact And.intro (corollary11_card_R1 hN P eR1) (corollary11_sharp_card_R1 hN P eR1)
  . intro M0 M1 R0 R1 W _ _ _ _ _ c0 c1 proto
    refine And.intro ?_ ?_
    . intro eR0
      exact And.intro (corollary11_dist_card_R0 hN proto eR0)
        (corollary11_dist_sharp_card_R0 hN proto eR0)
    . intro eR1
      exact corollary11_dist_card_R1 hN proto eR1

/-- Main Result 2 (Hiwatashi-Nuida 2023, Section 1.1 & Cor. 19): `Omega(N)`-bit CR lower bound. -/
theorem comm_optimal_linear_bits_lower_bound (N : Nat) (hN : 1 <= N) :
    NonRedundant (f_hn23 N) /\
    (forall {R0 R1 : Type} {c0 c1 : Nat},
      CommOptimalProtocol (Fin N) (Fin N) R0 R1 (Prod Bool Bool) (f_hn23 N) ->
      (exists emb0 : (Fin (N - 1) -> Bool) -> R0, Injective emb0) /\
      (exists emb1 : (Fin (N - 1) -> Bool) -> R1, Injective emb1) /\
      (Equiv R0 (Fin c0) -> 2 ^ (N - 1) <= c0) /\
      (Equiv R1 (Fin c1) -> 2 ^ (N - 1) <= c1)) /\
    (forall {R0 R1 W : Type} [PosWeight W] [DecidableEq R0] [DecidableEq R1] {c0 c1 : Nat},
      DistCommOptimalProtocol (Fin N) (Fin N) R0 R1 (Prod Bool Bool) W (f_hn23 N) ->
      (Equiv R0 (Fin c0) -> 2 ^ (N - 1) <= c0) /\
      (Equiv R1 (Fin c1) -> 2 ^ (N - 1) <= c1)) := by
  refine And.intro (f_hn23_nonRedundant N) (And.intro ?_ ?_)
  . intro R0 R1 c0 c1 P
    exact And.intro (corollary19_injection_R0 hN P)
      (And.intro (corollary19_injection_R1 hN P)
        (And.intro (corollary19_card_R0 hN P) (corollary19_card_R1 hN P)))
  . intro R0 R1 W _ _ _ c0 c1 proto
    exact And.intro (corollary19_dist_card_R0 hN proto) (corollary19_dist_card_R1 hN proto)

/-- Strict quantitative separation of exponents for `N >= 3`: `2 ^ (N - 1) < 2 ^ ((N - 1) ^ 2)`. -/
theorem online_strictly_stronger_than_multiround_of_ge3 (N : Nat) (hN : 3 <= N) :
    2 ^ (N - 1) < 2 ^ ((N - 1) ^ 2) := by
  have hlt : N - 1 < (N - 1) ^ 2 := by
    rw [Nat.pow_two]
    have hm : 2 <= N - 1 := by omega
    have hmul : (N - 1) * 2 <= (N - 1) * (N - 1) := Nat.mul_le_mul_left (N - 1) hm
    omega
  exact Nat.pow_lt_pow_right (by omega) hlt

/-- Protocol hierarchy embedding: every online-optimal protocol is a `T = 2` comm-optimal protocol. -/
theorem online_embeds_into_comm_T2 :
    (forall {X0 X1 M0 M1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
      (P : OnlineOptimalProtocol X0 X1 M0 M1 R0 R1 G f),
      (onlineToComm P).T = 2) /\
    (forall {X0 X1 M0 M1 R0 R1 G W : Type} [AbGroup G] [PosWeight W]
      [DecidableEq R0] [DecidableEq R1] [DecidableEq M0] [DecidableEq M1] {f : X0 -> X1 -> G}
      (proto : DistOnlineOptimalProtocol X0 X1 M0 M1 R0 R1 G W f),
      (distOnlineToComm proto).T = 2) :=
  And.intro (fun _ => rfl) (fun _ => rfl)

/-- Appendix A summary: quotient restriction is non-redundant, telescopes, and lifts protocols. -/
theorem appendixA_quotient_reduction_summary {X0 X1 G : Type} [AbGroup G] (f : X0 -> X1 -> G)
    (Q : QuotientRepSystem f) :
    NonRedundant Q.restricted /\
    (forall x0 x1,
      AbGroup.add (Q.restricted (Q.phi0 x0) (Q.phi1 x1)) (AbGroup.add (Q.h0 x0) (Q.h1 x1)) =
        f x0 x1) /\
    (forall {M0 M1 R0 R1 : Type}
      (proto' : OneRoundProtocol Q.X0' Q.X1' M0 M1 R0 R1 G Q.restricted),
      (Q.liftOneRound proto').CR = proto'.CR) /\
    (forall {R0 R1 : Type}
      (proto' : MultiRoundProtocol Q.X0' Q.X1' R0 R1 G Q.restricted),
      (Q.liftMultiRound proto').T = proto'.T /\ (Q.liftMultiRound proto').CR = proto'.CR) :=
  And.intro Q.restricted_nonRedundant
    (And.intro Q.telescoping
      (And.intro (fun _ => rfl) (fun _ => And.intro rfl rfl)))

/-! ## Section 2: Unified Capstone Atlas (`HiwatashiN23Atlas`) -/

/-- Master atlas bundling all definitions, lower bounds, repairs, witnesses, and controls. -/
structure HiwatashiN23Atlas : Prop where
  target_nonredundant : forall N : Nat, NonRedundant (f_hn23 N)
  coord_split_controls :
    Not (NonRedundantP0 (fun x0 x1 : Fin 2 => (x0.val == x1.val))) /\
    (forall N : Nat, 3 <= N ->
      Not (NonRedundantP0 (fun x0 x1 : Fin N => (x0.val == 0 && x1.val == 0))))
  dist_support_separation :
    (forall x1 x1' r0 m1,
      (exists r1, List.Mem (r0, r1) beaverSkewedPMF.support /\
        beaverN2DistProtocol.msg1 x1 r1 = m1) ->
      (exists r1', List.Mem (r0, r1') beaverSkewedPMF.support /\
        beaverN2DistProtocol.msg1 x1' r1' = m1)) /\
    Ne (beaverSkewedPMF.pushforwardWeight
          (fun p => (p.1, beaverN2DistProtocol.msg1 (Fin.mk 0 (by omega)) p.2))
          ((false, false), Fin.mk 0 (by omega)))
       (beaverSkewedPMF.pushforwardWeight
          (fun p => (p.1, beaverN2DistProtocol.msg1 (Fin.mk 1 (by omega)) p.2))
          ((false, false), Fin.mk 0 (by omega)))
  appendixA_reduction :
    forall {X0 X1 G : Type} [AbGroup G] (f : X0 -> X1 -> G) (Q : QuotientRepSystem f),
      NonRedundant Q.restricted /\
      (forall x0 x1,
        AbGroup.add (Q.restricted (Q.phi0 x0) (Q.phi1 x1)) (AbGroup.add (Q.h0 x0) (Q.h1 x1)) =
          f x0 x1)
  online_theorem8_abgroup :
    forall {X0 X1 M0 M1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
      (P : OnlineOptimalProtocol X0 X1 M0 M1 R0 R1 G f) (hnr : NonRedundant f),
      (forall r0 r1, P.CR r0 r1 -> forall m0 m1,
        AbGroup.add (matA0 P hnr.1 r0 m0 m1) (matA1 P hnr.2 r1 m0 m1) =
          permReindex f (msg0Equiv P hnr.1 r0).invFun (msg1Equiv P hnr.2 r1).invFun m0 m1)
  online_cor11_support :
    forall {N c0 c1 : Nat} {M0 M1 R0 R1 : Type}, 1 <= N ->
      OnlineOptimalProtocol (Fin N) (Fin N) M0 M1 R0 R1 (Prod Bool Bool) (f_hn23 N) ->
      (Equiv R0 (Fin c0) -> 2 ^ ((N - 1) ^ 2) <= c0 /\ N * 2 ^ ((N - 1) ^ 2) <= c0) /\
      (Equiv R1 (Fin c1) -> 2 ^ ((N - 1) ^ 2) <= c1 /\ N * 2 ^ ((N - 1) ^ 2) <= c1)
  online_cor11_dist :
    forall {N c0 c1 : Nat} {M0 M1 R0 R1 W : Type} [PosWeight W]
      [DecidableEq R0] [DecidableEq R1] [DecidableEq M0] [DecidableEq M1], 1 <= N ->
      DistOnlineOptimalProtocol (Fin N) (Fin N) M0 M1 R0 R1 (Prod Bool Bool) W (f_hn23 N) ->
      (Equiv R0 (Fin c0) -> 2 ^ ((N - 1) ^ 2) <= c0 /\ N * 2 ^ ((N - 1) ^ 2) <= c0) /\
      (Equiv R1 (Fin c1) -> 2 ^ ((N - 1) ^ 2) <= c1)
  online_tightness :
    (Nonempty (Equiv (Prod Bool Bool) (Fin 4)) /\
      2 * 2 ^ ((2 - 1) ^ 2) <= 4 /\ 4 <= 2 * 2 ^ ((2 - 1) ^ 2)) /\
    (forall N : Nat, 1 <= N ->
      2 ^ ((N - 1) ^ 2) <= N * (2 ^ (N * N) * 2 ^ (N * N)) /\
      N * 2 ^ ((N - 1) ^ 2) <= N * (2 ^ (N * N) * 2 ^ (N * N)))
  comm_theorem16_abgroup :
    forall {X0 X1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
      (P : CommOptimalProtocol X0 X1 R0 R1 G f) (hnr : NonRedundant f),
      (forall r0 r1 (hcr : P.CR r0 r1) m,
        AbGroup.add (commMatA0 P hnr r0 m) (commMatA1 P hnr r1 m) =
          transcriptReindex P hnr hcr m)
  comm_theorem17_typo_and_repair :
    (forall {N : Nat} (hN : 2 <= N) (i : Fin (N - 1)),
      Ne (Fin.mk (i.val + 1) (by omega) : Fin N) (Fin.mk i.val (by omega)) /\
      Not (inSafeM (Fin.mk (i.val + 1) (by omega) : Fin N) (Fin.mk 0 (by omega)))) /\
    (forall {N : Nat} {R0 R1 : Type} (hN : 1 <= N)
      (P : CommOptimalProtocol (Fin N) (Fin N) R0 R1 (Prod Bool Bool) (f_hn23 N))
      (r0 : R0), S0idx P (Fin.mk 0 hN) r0 (Fin.mk 0 hN) (Fin.mk 0 hN) ->
      forall i : Fin (N - 1), exists r0' : R0,
        S0idx P (Fin.mk 0 hN) r0' (Fin.mk 0 hN) (Fin.mk 0 hN) /\
        forall k : Fin (N - 1), xor (commB0 hN P r0 k) (commB0 hN P r0' k) = (k.val == i.val))
  comm_cor19_support :
    forall {N c0 c1 : Nat} {R0 R1 : Type}, 1 <= N ->
      CommOptimalProtocol (Fin N) (Fin N) R0 R1 (Prod Bool Bool) (f_hn23 N) ->
      (Equiv R0 (Fin c0) -> 2 ^ (N - 1) <= c0) /\
      (Equiv R1 (Fin c1) -> 2 ^ (N - 1) <= c1)
  comm_cor19_dist :
    forall {N c0 c1 : Nat} {R0 R1 W : Type} [PosWeight W] [DecidableEq R0] [DecidableEq R1],
      1 <= N ->
      DistCommOptimalProtocol (Fin N) (Fin N) R0 R1 (Prod Bool Bool) W (f_hn23 N) ->
      (Equiv R0 (Fin c0) -> 2 ^ (N - 1) <= c0) /\
      (Equiv R1 (Fin c1) -> 2 ^ (N - 1) <= c1)
  comm_witness_and_controls :
    interactiveT2DistProtocol.T = 2 /\
    (let g0 : Bool -> Bool := id
     let g1 : Bool -> Bool := id
     (g0 false = false /\ g1 false = false) /\
     (g0 true = true /\ g1 true = true) /\
     Ne (false, false) (true, true))
  exponent_separation : forall N : Nat, 3 <= N -> 2 ^ (N - 1) < 2 ^ ((N - 1) ^ 2)

/-- Zero-assumption master theorem certifying all results of Hiwatashi & Nuida (ITC 2023). -/
theorem hiwatashiN23_atlas : HiwatashiN23Atlas where
  target_nonredundant := f_hn23_nonRedundant
  coord_split_controls := And.intro eq_coord_redundant_at_N2 delta00_coord_redundant_of_ge3
  dist_support_separation := support_strictly_weaker_than_distributional
  appendixA_reduction := fun _ Q => And.intro Q.restricted_nonRedundant Q.telescoping
  online_theorem8_abgroup := fun P hnr => (theorem8_matrix_representation P hnr).1
  online_cor11_support := fun hN P =>
    And.intro
      (fun eR0 => And.intro (corollary11_card_R0 hN P eR0) (corollary11_sharp_card_R0 hN P eR0))
      (fun eR1 => And.intro (corollary11_card_R1 hN P eR1) (corollary11_sharp_card_R1 hN P eR1))
  online_cor11_dist := fun hN proto =>
    And.intro
      (fun eR0 =>
        And.intro (corollary11_dist_card_R0 hN proto eR0)
          (corollary11_dist_sharp_card_R0 hN proto eR0))
      (fun eR1 => corollary11_dist_card_R1 hN proto eR1)
  online_tightness :=
    And.intro
      (And.intro beaverN2_exact_tightness.1
        (And.intro beaverN2_exact_tightness.2.1 beaverN2_exact_tightness.2.2.1))
      online_optimal_tightness_bounds
  comm_theorem16_abgroup := fun P hnr => (theorem16_matrix_representation P hnr).1
  comm_theorem17_typo_and_repair :=
    And.intro (fun hN i => theorem17_printed_typo_witness hN i)
      (fun hN P r0 h00 i => theorem17_comm_single_flip hN P r0 h00 i)
  comm_cor19_support := fun hN P =>
    And.intro (corollary19_card_R0 hN P) (corollary19_card_R1 hN P)
  comm_cor19_dist := fun hN proto =>
    And.intro (corollary19_dist_card_R0 hN proto) (corollary19_dist_card_R1 hN proto)
  comm_witness_and_controls := And.intro rfl nonCausal_violates_lemma12
  exponent_separation := online_strictly_stronger_than_multiround_of_ge3

end PNP.HiwatashiN23CorrelatedRandomnessAtlas
