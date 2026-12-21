/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HiwatashiN23ProtocolCore

/-!
# Hiwatashi & Nuida (ITC 2023) Module 2: Online-Optimal Exponential Lower Bound

This module formalizes Section 4 of Keitaro Hiwatashi and Koji Nuida, *"Exponential Correlated
Randomness Is Necessary in Communication-Optimal Perfectly Secure Two-Party Computation"*,
ITC 2023, LIPIcs Vol. 267, Art. 18, pp. 18:1-18:16, `doi:10.4230/LIPIcs.ITC.2023.18`, together
with constructive tightness witnesses and separation controls, in pure standalone `Init`
(zero Mathlib, zero black boxes).

## Contents

1. **Matrix Representation of Online-Optimal Protocols (Section 4.1, Lemmas 4-7, Theorem 8):**
   - Message-class partition `Rset0` / `Rset1` and **Lemma 4** (`lemma4_p0`, `lemma4_p1`).
   - Party-swap symmetry (`OnlineOptimalProtocol.swap`) deriving all `P1` results from `P0`.
   - **Lemma 5** (`lemma5_p0_injective`, `lemma5_p0_disjoint`, `lemma5_p0_cover`) and **Lemma 6**
     (`lemma6_msg0_bijective`, constructive inverse `msg0Equiv`), proved without assuming `R0`/`R1`
     finite.
   - **Lemma 7** (`lemma7_p0`, `lemma7_p1`) and **Theorem 8** (`theorem8_matrix_representation`)
     via ring-free permutation reindexing over any `AbGroup G`.
2. **Exponential Lower Bound for `f_hn23` (Section 4.2, Theorem 9, Corollaries 10-11):**
   - First-bit correctness equation `A0bit(r0) XOR A1bit(r1) = Delta(Msg(0, 0, r0), Msg(1, 0, r1))`.
   - **Theorem 9** (`theorem9_general`, `theorem9_online_single_flip`): 4-step XOR cancellation
     isolating any single entry in the `(N - 1) x (N - 1)` submatrix.
   - **Corollary 10** (`corollary10_general`, `corollary10_online_arbitrary_submatrix`): realizing
     every Boolean `(N - 1) x (N - 1)` submatrix while fixing `Msg(0, 0, r0')`.
   - **Corollary 11** (`corollary11_injection_R0`, `corollary11_card_R0`,
     `corollary11_sharp_card_R0`, symmetric `R1` bounds, and distributional-security exports):
     `|R0| >= 2 ^ ((N - 1) ^ 2)` and sharper `|R0| >= N * 2 ^ ((N - 1) ^ 2)` (and likewise `|R1|`).
3. **Non-Vacuity, Asymptotic Tightness, and Separation Witnesses:**
   - Exact `|R0| = |R1| = 4` Beaver-triple `DistOnlineOptimalProtocol` for `f_hn23 2` over `NNRat`,
     matching the sharp lower bound `N * 2 ^ ((N - 1) ^ 2) = 4` with equality.
   - Strict separation between support-level security and distributional security (`1/12` vs `2/12`
     non-uniform `NNRat` Beaver protocol).
   - Constructive Ishai et al. One-Time Truth Table (`OTTT`) `DistOnlineOptimalProtocol` for
     `f_hn23 N` for every `N >= 1` with `|R0| = N * 2 ^ (2 * N * N)` (`O(N^2)`-bit CR).
-/

set_option autoImplicit false

namespace PNP.HiwatashiN23OnlineOptimalLB

open PNP.HiwatashiN23ProtocolCore

/-! ## Section 1: Matrix Representation (Section 4.1, Lemmas 4-7 and Theorem 8) -/

/-- Equal cardinalities of `Fin a` and `Fin b` witnessed by an equivalence `Equiv (Fin a) (Fin b)`. -/
theorem equiv_fin_card_eq {a b : Nat} (e : Equiv (Fin a) (Fin b)) : a = b :=
  Nat.le_antisymm
    (card_le_of_injective e id (fun h => h))
    (card_le_of_injective e.symm id (fun h => h))

/-- Cast `Equiv alpha (Fin a)` along `a = b` to `Equiv alpha (Fin b)`. -/
def equivFinCast {alpha : Type} {a b : Nat} (e : Equiv alpha (Fin a)) (h : a = b) :
    Equiv alpha (Fin b) :=
  match h with
  | rfl => e

/-- Message-class subset `R_{0, x, m} = {r in R0 | Msg(0, x, r) = m}` (Section 4.1). -/
def Rset0 {X0 X1 M0 M1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : OnlineOptimalProtocol X0 X1 M0 M1 R0 R1 G f) (x : X0) (m : M0) (r : R0) : Prop :=
  P.msg0 x r = m

/-- Message-class subset `R_{1, x, m} = {r in R1 | Msg(1, x, r) = m}` (Section 4.1). -/
def Rset1 {X0 X1 M0 M1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : OnlineOptimalProtocol X0 X1 M0 M1 R0 R1 G f) (x : X1) (m : M1) (r : R1) : Prop :=
  P.msg1 x r = m

/-- Swapping `P0` and `P1` preserves `NonRedundant`. -/
theorem nonRedundant_swap {X0 X1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (hnr : NonRedundant f) : NonRedundant (fun x1 x0 => f x0 x1) :=
  And.intro hnr.2 hnr.1

/-- Swapping the roles of `P0` and `P1` in an `OnlineOptimalProtocol`. -/
def swapOnlineProtocol {X0 X1 M0 M1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : OnlineOptimalProtocol X0 X1 M0 M1 R0 R1 G f) :
    OnlineOptimalProtocol X1 X0 M1 M0 R1 R0 G (fun x1 x0 => f x0 x1) where
  n0 := P.n1
  n1 := P.n0
  eX0 := P.eX1
  eM0 := P.eM1
  eX1 := P.eX0
  eM1 := P.eM0
  CR r1 r0 := P.CR r0 r1
  cr_nonempty := by
    cases P.cr_nonempty with
    | intro r0 h =>
      cases h with
      | intro r1 hcr => exact Exists.intro r1 (Exists.intro r0 hcr)
  left_active := P.right_active
  right_active := P.left_active
  msg0 := P.msg1
  msg1 := P.msg0
  eval0 := P.eval1
  eval1 := P.eval0
  correct := fun x1 x0 r1 r0 hcr => by
    rw [AbGroup.add_comm]
    exact P.correct x0 x1 r0 r1 hcr
  sec0 := P.sec1
  sec1 := P.sec0

/-- Lemma 4 (for `P0`): `{R_{0, x, m}}_{m in M0}` partitions `R0`. -/
theorem lemma4_p0 {X0 X1 M0 M1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : OnlineOptimalProtocol X0 X1 M0 M1 R0 R1 G f) (x : X0) :
    (forall m m', Ne m m' -> forall r, Not (Rset0 P x m r /\ Rset0 P x m' r)) /\
    (forall r, exists m, Rset0 P x m r) :=
  And.intro
    (fun _ _ hne _ h => hne (h.1.symm.trans h.2))
    (fun r => Exists.intro (P.msg0 x r) rfl)

/-- Lemma 4 (for `P1`): `{R_{1, x, m}}_{m in M1}` partitions `R1`. -/
theorem lemma4_p1 {X0 X1 M0 M1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : OnlineOptimalProtocol X0 X1 M0 M1 R0 R1 G f) (x : X1) :
    (forall m m', Ne m m' -> forall r, Not (Rset1 P x m r /\ Rset1 P x m' r)) /\
    (forall r, exists m, Rset1 P x m r) :=
  lemma4_p0 (swapOnlineProtocol P) x

/-- Lemma 5 Part 1 (for `P0`): `Msg(0, ., r0)` is injective for every `r0 in R0`. -/
theorem lemma5_p0_injective {X0 X1 M0 M1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : OnlineOptimalProtocol X0 X1 M0 M1 R0 R1 G f) (hnr : NonRedundantP0 f) (r0 : R0) :
    Injective (fun x => P.msg0 x r0) := by
  intro x x' hm
  change P.msg0 x r0 = P.msg0 x' r0 at hm
  apply Classical.byContradiction
  intro hne
  apply hnr x x' hne
  cases hn1 : P.n1 with
  | zero =>
    refine Exists.intro AbGroup.zero ?_
    intro y
    have hlt : (P.eX1.toFun y).val < 0 := Nat.lt_of_lt_of_eq (P.eX1.toFun y).isLt hn1
    exact False.elim (Nat.not_lt_zero _ hlt)
  | succ k =>
    cases P.left_active r0 with
    | intro r1 hcr =>
      let y0 : X1 := P.eX1.invFun (Fin.mk 0 (by omega))
      let m1 : M1 := P.msg1 y0 r1
      refine Exists.intro (AbGroup.sub (P.eval0 x r0 m1) (P.eval0 x' r0 m1)) ?_
      intro y
      cases P.sec0 y0 y r0 m1 (Exists.intro r1 (And.intro hcr rfl)) with
      | intro r1' hr1' =>
        have hc1 := P.correct x y r0 r1' hr1'.1
        have hc2 := P.correct x' y r0 r1' hr1'.1
        rw [hr1'.2] at hc1 hc2
        rw [<- hm] at hc2
        exact (AbGroup.sub_eq_sub_of_add_eq_add hc1 hc2).symm

/-- Lemma 5 Part 1 (for `P1`): `Msg(1, ., r1)` is injective for every `r1 in R1`. -/
theorem lemma5_p1_injective {X0 X1 M0 M1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : OnlineOptimalProtocol X0 X1 M0 M1 R0 R1 G f) (hnr : NonRedundantP1 f) (r1 : R1) :
    Injective (fun x => P.msg1 x r1) :=
  lemma5_p0_injective (swapOnlineProtocol P) hnr r1

/-- Lemma 6 (for `P0`): `Msg(0, ., r0) : X0 -> M0` is bijective for every `r0 in R0`. -/
theorem lemma6_msg0_bijective {X0 X1 M0 M1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : OnlineOptimalProtocol X0 X1 M0 M1 R0 R1 G f) (hnr : NonRedundantP0 f) (r0 : R0) :
    Bijective (fun x => P.msg0 x r0) :=
  bijective_of_injective_of_card_eq P.eX0 P.eM0 (lemma5_p0_injective P hnr r0)

/-- Lemma 6 (for `P1`): `Msg(1, ., r1) : X1 -> M1` is bijective for every `r1 in R1`. -/
theorem lemma6_msg1_bijective {X0 X1 M0 M1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : OnlineOptimalProtocol X0 X1 M0 M1 R0 R1 G f) (hnr : NonRedundantP1 f) (r1 : R1) :
    Bijective (fun x => P.msg1 x r1) :=
  lemma6_msg0_bijective (swapOnlineProtocol P) hnr r1

/-- Lemma 5 (for `P0`): `{R_{0, x, m}}_{x in X0}` partitions `R0` (valid even for infinite `R0`). -/
theorem lemma5_p0 {X0 X1 M0 M1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : OnlineOptimalProtocol X0 X1 M0 M1 R0 R1 G f) (hnr : NonRedundantP0 f) (m : M0) :
    (forall x x', Ne x x' -> forall r, Not (Rset0 P x m r /\ Rset0 P x' m r)) /\
    (forall r, exists x, Rset0 P x m r) :=
  And.intro
    (fun _ _ hne r h => hne (lemma5_p0_injective P hnr r (h.1.trans h.2.symm)))
    (fun r => (lemma6_msg0_bijective P hnr r).2 m)

/-- Lemma 5 (for `P1`): `{R_{1, x, m}}_{x in X1}` partitions `R1` (valid even for infinite `R1`). -/
theorem lemma5_p1 {X0 X1 M0 M1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : OnlineOptimalProtocol X0 X1 M0 M1 R0 R1 G f) (hnr : NonRedundantP1 f) (m : M1) :
    (forall x x', Ne x x' -> forall r, Not (Rset1 P x m r /\ Rset1 P x' m r)) /\
    (forall r, exists x, Rset1 P x m r) :=
  lemma5_p0 (swapOnlineProtocol P) hnr m

/-- Constructive equivalence `Msg(0, ., r0) : X0 ~= M0` from Lemma 6. -/
def msg0Equiv {X0 X1 M0 M1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : OnlineOptimalProtocol X0 X1 M0 M1 R0 R1 G f) (hnr : NonRedundantP0 f) (r0 : R0) :
    Equiv X0 M0 :=
  invOfInjectiveCardEq P.eX0 P.eM0 (fun x => P.msg0 x r0) (lemma5_p0_injective P hnr r0)

/-- Constructive equivalence `Msg(1, ., r1) : X1 ~= M1` from Lemma 6. -/
def msg1Equiv {X0 X1 M0 M1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : OnlineOptimalProtocol X0 X1 M0 M1 R0 R1 G f) (hnr : NonRedundantP1 f) (r1 : R1) :
    Equiv X1 M1 :=
  invOfInjectiveCardEq P.eX1 P.eM1 (fun x => P.msg1 x r1) (lemma5_p1_injective P hnr r1)

/-- Lemma 7 (for `P0`): given `r1`, `x0`, `m0`, some `r0` satisfies `(r0, r1) in CR` and `msg0 x0 r0 = m0`. -/
theorem lemma7_p0 {X0 X1 M0 M1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : OnlineOptimalProtocol X0 X1 M0 M1 R0 R1 G f) (hnr : NonRedundantP0 f)
    (r1 : R1) (x0 : X0) (m0 : M0) :
    exists r0 : R0, P.CR r0 r1 /\ P.msg0 x0 r0 = m0 := by
  cases P.right_active r1 with
  | intro rStar hcr =>
    let x' : X0 := (msg0Equiv P hnr rStar).invFun m0
    have hm : P.msg0 x' rStar = m0 := (msg0Equiv P hnr rStar).right_inv m0
    exact P.sec1 x' x0 r1 m0 (Exists.intro rStar (And.intro hcr hm))

/-- Lemma 7 (for `P1`): given `r0`, `x1`, `m1`, some `r1` satisfies `(r0, r1) in CR` and `msg1 x1 r1 = m1`. -/
theorem lemma7_p1 {X0 X1 M0 M1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : OnlineOptimalProtocol X0 X1 M0 M1 R0 R1 G f) (hnr : NonRedundantP1 f)
    (r0 : R0) (x1 : X1) (m1 : M1) :
    exists r1 : R1, P.CR r0 r1 /\ P.msg1 x1 r1 = m1 :=
  lemma7_p0 (swapOnlineProtocol P) hnr r0 x1 m1

/-- Matrix `A_{0, r0}[m0, m1] = Eval(0, pi_{0, r0}^{-1}(m0), r0, m1)` (Theorem 8). -/
def matA0 {X0 X1 M0 M1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : OnlineOptimalProtocol X0 X1 M0 M1 R0 R1 G f) (hnr : NonRedundantP0 f)
    (r0 : R0) (m0 : M0) (m1 : M1) : G :=
  P.eval0 ((msg0Equiv P hnr r0).invFun m0) r0 m1

/-- Matrix `A_{1, r1}[m0, m1] = Eval(1, pi_{1, r1}^{-1}(m1), r1, m0)` (Theorem 8). -/
def matA1 {X0 X1 M0 M1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : OnlineOptimalProtocol X0 X1 M0 M1 R0 R1 G f) (hnr : NonRedundantP1 f)
    (r1 : R1) (m0 : M0) (m1 : M1) : G :=
  P.eval1 ((msg1Equiv P hnr r1).invFun m1) r1 m0

/-- Ring-free permutation-reindexing `(P_{0, r0}^T F P_{1, r1})[m0, m1] = F[pi0^{-1}(m0), pi1^{-1}(m1)]`. -/
def permReindex {X0 X1 M0 M1 G : Type} (F : X0 -> X1 -> G)
    (pi0inv : M0 -> X0) (pi1inv : M1 -> X1) (m0 : M0) (m1 : M1) : G :=
  F (pi0inv m0) (pi1inv m1)

/-- Boolean entry `P_{b, r}[x, m] = 1` iff `pi(x) = m` for a bijection `pi`. -/
def permMatrixEntry {X M : Type} (pi : X -> M) (x : X) (m : M) : Prop :=
  pi x = m

/-- Theorem 8 (Hiwatashi-Nuida 2023, p. 18:9): matrix representation over any `AbGroup G`. -/
theorem theorem8_matrix_representation {X0 X1 M0 M1 R0 R1 G : Type} [AbGroup G] {f : X0 -> X1 -> G}
    (P : OnlineOptimalProtocol X0 X1 M0 M1 R0 R1 G f) (hnr : NonRedundant f) :
    (forall r0 r1, P.CR r0 r1 -> forall m0 m1,
      AbGroup.add (matA0 P hnr.1 r0 m0 m1) (matA1 P hnr.2 r1 m0 m1) =
        permReindex f (msg0Equiv P hnr.1 r0).invFun (msg1Equiv P hnr.2 r1).invFun m0 m1) /\
    (forall r1 x0 m0, exists r0, P.CR r0 r1 /\ permMatrixEntry (fun x => P.msg0 x r0) x0 m0) /\
    (forall r0 x1 m1, exists r1, P.CR r0 r1 /\ permMatrixEntry (fun x => P.msg1 x r1) x1 m1) := by
  refine And.intro ?_ (And.intro (lemma7_p0 P hnr.1) (lemma7_p1 P hnr.2))
  intro r0 r1 hcr m0 m1
  let x0 := (msg0Equiv P hnr.1 r0).invFun m0
  let x1 := (msg1Equiv P hnr.2 r1).invFun m1
  have hm0 : P.msg0 x0 r0 = m0 := (msg0Equiv P hnr.1 r0).right_inv m0
  have hm1 : P.msg1 x1 r1 = m1 := (msg1Equiv P hnr.2 r1).right_inv m1
  unfold matA0 matA1 permReindex
  have hc := P.correct x0 x1 r0 r1 hcr
  rw [hm0, hm1] at hc
  exact hc

/-! ## Section 2: Exponential Lower Bound for `f_hn23` (Theorem 9, Corollaries 10-11) -/

/-- Index injection skipping a distinguished value `mStar : Fin N`. -/
def skipIdx {N : Nat} (mStar : Fin N) (i : Fin (N - 1)) : Fin N :=
  if h : i.val < mStar.val then
    Fin.mk i.val (by omega)
  else
    Fin.mk (i.val + 1) (by omega)

/-- `skipIdx mStar i` never equals `mStar`. -/
theorem skipIdx_ne {N : Nat} (mStar : Fin N) (i : Fin (N - 1)) :
    Ne (skipIdx mStar i) mStar := by
  intro heq
  have hv : (skipIdx mStar i).val = mStar.val := congrArg Fin.val heq
  unfold skipIdx at hv
  split at hv <;> simp only at hv <;> omega

/-- `skipIdx mStar` is injective. -/
theorem skipIdx_injective {N : Nat} (mStar : Fin N) : Injective (skipIdx mStar) := by
  intro a b hab
  have hv : (skipIdx mStar a).val = (skipIdx mStar b).val := congrArg Fin.val hab
  unfold skipIdx at hv
  split at hv <;> split at hv <;> simp only at hv <;> apply Fin.ext <;> omega

/-- When `mStar = 0`, `skipIdx 0 i = i + 1` (the bottom-right submatrix indexing). -/
theorem skipIdx_zero {N : Nat} (hN : 1 <= N) (i : Fin (N - 1)) :
    skipIdx (Fin.mk 0 hN) i = Fin.mk (i.val + 1) (by omega) := by
  unfold skipIdx
  have hnot : Not (i.val < 0) := Nat.not_lt_zero i.val
  simp only [hnot, dite_false]

/-- Normalized `P0` message-space equivalence `M0 ~= Fin N` when `X0 = Fin N`. -/
def eM0Fin {N : Nat} {X1 M0 M1 R0 R1 G : Type} [AbGroup G] {f : Fin N -> X1 -> G}
    (P : OnlineOptimalProtocol (Fin N) X1 M0 M1 R0 R1 G f) : Equiv M0 (Fin N) :=
  equivFinCast P.eM0 (equiv_fin_card_eq P.eX0).symm

/-- Normalized `P1` message-space equivalence `M1 ~= Fin N` when `X1 = Fin N`. -/
def eM1Fin {N : Nat} {X0 M0 M1 R0 R1 G : Type} [AbGroup G] {f : X0 -> Fin N -> G}
    (P : OnlineOptimalProtocol X0 (Fin N) M0 M1 R0 R1 G f) : Equiv M1 (Fin N) :=
  equivFinCast P.eM1 (equiv_fin_card_eq P.eX1).symm

/-- `Fin N`-indexed `P0` message map. -/
def msg0Idx {N : Nat} {M0 M1 R0 R1 : Type}
    (P : OnlineOptimalProtocol (Fin N) (Fin N) M0 M1 R0 R1 (Prod Bool Bool) (f_hn23 N))
    (x0 : Fin N) (r0 : R0) : Fin N :=
  (eM0Fin P).toFun (P.msg0 x0 r0)

/-- `Fin N`-indexed `P1` message map. -/
def msg1Idx {N : Nat} {M0 M1 R0 R1 : Type}
    (P : OnlineOptimalProtocol (Fin N) (Fin N) M0 M1 R0 R1 (Prod Bool Bool) (f_hn23 N))
    (x1 : Fin N) (r1 : R1) : Fin N :=
  (eM1Fin P).toFun (P.msg1 x1 r1)

/-- First-bit matrix `A0bit(r0)[a, b]` indexed by `Fin N x Fin N`. -/
def A0bit {N : Nat} {M0 M1 R0 R1 : Type}
    (P : OnlineOptimalProtocol (Fin N) (Fin N) M0 M1 R0 R1 (Prod Bool Bool) (f_hn23 N))
    (r0 : R0) (a b : Fin N) : Bool :=
  (matA0 P (f_hn23_nonRedundant N).1 r0 ((eM0Fin P).invFun a) ((eM1Fin P).invFun b)).1

/-- First-bit matrix `A1bit(r1)[a, b]` indexed by `Fin N x Fin N`. -/
def A1bit {N : Nat} {M0 M1 R0 R1 : Type}
    (P : OnlineOptimalProtocol (Fin N) (Fin N) M0 M1 R0 R1 (Prod Bool Bool) (f_hn23 N))
    (r1 : R1) (a b : Fin N) : Bool :=
  (matA1 P (f_hn23_nonRedundant N).2 r1 ((eM0Fin P).invFun a) ((eM1Fin P).invFun b)).1

/-- Point-indicator matrix `Delta^{N x N}(u, v)[a, b]`. -/
def deltaFin {N : Nat} (u v a b : Fin N) : Bool :=
  (a.val == u.val) && (b.val == v.val)

/-- First-bit correctness equation: `A0bit r0 a b XOR A1bit r1 a b = Delta(msg0(0, r0), msg1(0, r1))[a, b]`. -/
theorem first_bit_correctness_eq {N : Nat} {M0 M1 R0 R1 : Type} (hN : 1 <= N)
    (P : OnlineOptimalProtocol (Fin N) (Fin N) M0 M1 R0 R1 (Prod Bool Bool) (f_hn23 N))
    {r0 : R0} {r1 : R1} (hcr : P.CR r0 r1) (a b : Fin N) :
    xor (A0bit P r0 a b) (A1bit P r1 a b) =
      deltaFin (msg0Idx P (Fin.mk 0 hN) r0) (msg1Idx P (Fin.mk 0 hN) r1) a b := by
  have h8 := (theorem8_matrix_representation P (f_hn23_nonRedundant N)).1 r0 r1 hcr
    ((eM0Fin P).invFun a) ((eM1Fin P).invFun b)
  have hfst := congrArg Prod.fst h8
  change xor (A0bit P r0 a b) (A1bit P r1 a b) =
    ((((msg0Equiv P (f_hn23_nonRedundant N).1 r0).invFun ((eM0Fin P).invFun a)).val == 0) &&
     (((msg1Equiv P (f_hn23_nonRedundant N).2 r1).invFun ((eM1Fin P).invFun b)).val == 0)) at hfst
  rw [hfst]
  unfold deltaFin
  have heq0 :
      (((msg0Equiv P (f_hn23_nonRedundant N).1 r0).invFun ((eM0Fin P).invFun a)).val == 0) =
      (a.val == (msg0Idx P (Fin.mk 0 hN) r0).val) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, beq_iff_eq]
    constructor
    . intro hv
      have hx : (msg0Equiv P (f_hn23_nonRedundant N).1 r0).invFun ((eM0Fin P).invFun a) =
          Fin.mk 0 hN := Fin.ext hv
      have hm := congrArg (fun x => P.msg0 x r0) hx
      change (msg0Equiv P (f_hn23_nonRedundant N).1 r0).toFun _ = _ at hm
      rw [(msg0Equiv P (f_hn23_nonRedundant N).1 r0).right_inv] at hm
      have hidx := congrArg (eM0Fin P).toFun hm
      rw [(eM0Fin P).right_inv] at hidx
      exact congrArg Fin.val hidx
    . intro hv
      have hidx : a = msg0Idx P (Fin.mk 0 hN) r0 := Fin.ext hv
      have hm : (eM0Fin P).invFun a = P.msg0 (Fin.mk 0 hN) r0 := by
        rw [hidx]
        exact (eM0Fin P).left_inv _
      rw [hm]
      have hl := (msg0Equiv P (f_hn23_nonRedundant N).1 r0).left_inv (Fin.mk 0 hN)
      exact congrArg Fin.val hl
  have heq1 :
      (((msg1Equiv P (f_hn23_nonRedundant N).2 r1).invFun ((eM1Fin P).invFun b)).val == 0) =
      (b.val == (msg1Idx P (Fin.mk 0 hN) r1).val) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, beq_iff_eq]
    constructor
    . intro hv
      have hx : (msg1Equiv P (f_hn23_nonRedundant N).2 r1).invFun ((eM1Fin P).invFun b) =
          Fin.mk 0 hN := Fin.ext hv
      have hm := congrArg (fun x => P.msg1 x r1) hx
      change (msg1Equiv P (f_hn23_nonRedundant N).2 r1).toFun _ = _ at hm
      rw [(msg1Equiv P (f_hn23_nonRedundant N).2 r1).right_inv] at hm
      have hidx := congrArg (eM1Fin P).toFun hm
      rw [(eM1Fin P).right_inv] at hidx
      exact congrArg Fin.val hidx
    . intro hv
      have hidx : b = msg1Idx P (Fin.mk 0 hN) r1 := Fin.ext hv
      have hm : (eM1Fin P).invFun b = P.msg1 (Fin.mk 0 hN) r1 := by
        rw [hidx]
        exact (eM1Fin P).left_inv _
      rw [hm]
      have hl := (msg1Equiv P (f_hn23_nonRedundant N).2 r1).left_inv (Fin.mk 0 hN)
      exact congrArg Fin.val hl
  rw [heq0, heq1]

/-- Indexed Lemma 7 for `P0`: given `r1` and target `m0 : Fin N`, find `r0` with `msg0Idx 0 r0 = m0`. -/
theorem lemma7_idx_p0 {N : Nat} {M0 M1 R0 R1 : Type} (hN : 1 <= N)
    (P : OnlineOptimalProtocol (Fin N) (Fin N) M0 M1 R0 R1 (Prod Bool Bool) (f_hn23 N))
    (r1 : R1) (m0 : Fin N) :
    exists r0 : R0, P.CR r0 r1 /\ msg0Idx P (Fin.mk 0 hN) r0 = m0 := by
  cases lemma7_p0 P (f_hn23_nonRedundant N).1 r1 (Fin.mk 0 hN) ((eM0Fin P).invFun m0) with
  | intro r0 hr0 =>
    refine Exists.intro r0 (And.intro hr0.1 ?_)
    unfold msg0Idx
    rw [hr0.2, (eM0Fin P).right_inv]

/-- Indexed Lemma 7 for `P1`: given `r0` and target `m1 : Fin N`, find `r1` with `msg1Idx 0 r1 = m1`. -/
theorem lemma7_idx_p1 {N : Nat} {M0 M1 R0 R1 : Type} (hN : 1 <= N)
    (P : OnlineOptimalProtocol (Fin N) (Fin N) M0 M1 R0 R1 (Prod Bool Bool) (f_hn23 N))
    (r0 : R0) (m1 : Fin N) :
    exists r1 : R1, P.CR r0 r1 /\ msg1Idx P (Fin.mk 0 hN) r1 = m1 := by
  cases lemma7_p1 P (f_hn23_nonRedundant N).2 r0 (Fin.mk 0 hN) ((eM1Fin P).invFun m1) with
  | intro r1 hr1 =>
    refine Exists.intro r1 (And.intro hr1.1 ?_)
    unfold msg1Idx
    rw [hr1.2, (eM1Fin P).right_inv]

/-- Submatrix `(N - 1) x (N - 1)` of `A0bit` skipping row `mStar` and column `0`. -/
def subA0At {N : Nat} {M0 M1 R0 R1 : Type}
    (P : OnlineOptimalProtocol (Fin N) (Fin N) M0 M1 R0 R1 (Prod Bool Bool) (f_hn23 N))
    (mStar : Fin N) (r0 : R0) (i j : Fin (N - 1)) : Bool :=
  A0bit P r0 (skipIdx mStar i) (Fin.mk (j.val + 1) (by omega))

/-- Bottom-right `(N - 1) x (N - 1)` submatrix of `A0bit` (Section 4.2, p. 18:10). -/
def bottomRightA0 {N : Nat} {M0 M1 R0 R1 : Type} (hN : 1 <= N)
    (P : OnlineOptimalProtocol (Fin N) (Fin N) M0 M1 R0 R1 (Prod Bool Bool) (f_hn23 N))
    (r0 : R0) (i j : Fin (N - 1)) : Bool :=
  A0bit P r0 (Fin.mk (i.val + 1) (by omega)) (Fin.mk (j.val + 1) (by omega))

/-- Four-step XOR cancellation helper in `Bool`. -/
theorem xor_four_cancel (a0 a1 a0'' a1' a0' d1 d2 d3 d4 : Bool)
    (h1 : xor a0 a1 = d1) (h2 : xor a0'' a1 = d2)
    (h3 : xor a0'' a1' = d3) (h4 : xor a0' a1' = d4) :
    xor a0 a0' = xor (xor d1 d2) (xor d3 d4) := by
  rw [<- h1, <- h2, <- h3, <- h4]
  cases a0 <;> cases a1 <;> cases a0'' <;> cases a1' <;> cases a0' <;> rfl

/-- Generalized Theorem 9 (for any fixed `mStar : Fin N`): flip a single `(i, j)` submatrix entry. -/
theorem theorem9_general {N : Nat} {M0 M1 R0 R1 : Type} (hN : 1 <= N)
    (P : OnlineOptimalProtocol (Fin N) (Fin N) M0 M1 R0 R1 (Prod Bool Bool) (f_hn23 N))
    (mStar : Fin N) (r0 : R0) (hm0 : msg0Idx P (Fin.mk 0 hN) r0 = mStar)
    (i j : Fin (N - 1)) :
    exists r0' : R0,
      msg0Idx P (Fin.mk 0 hN) r0' = mStar /\
      forall a b : Fin (N - 1),
        xor (subA0At P mStar r0 a b) (subA0At P mStar r0' a b) = deltaFin i j a b := by
  let z0 : Fin N := Fin.mk 0 hN
  let iRow : Fin N := skipIdx mStar i
  let jCol : Fin N := Fin.mk (j.val + 1) (by omega)
  cases lemma7_idx_p1 hN P r0 jCol with
  | intro r1 hr1 =>
    cases lemma7_idx_p0 hN P r1 iRow with
    | intro r0'' hr0'' =>
      cases lemma7_idx_p1 hN P r0'' z0 with
      | intro r1' hr1' =>
        cases lemma7_idx_p0 hN P r1' mStar with
        | intro r0' hr0' =>
          refine Exists.intro r0' (And.intro hr0'.2 ?_)
          intro a b
          let aRow : Fin N := skipIdx mStar a
          let bCol : Fin N := Fin.mk (b.val + 1) (by omega)
          have e1 := first_bit_correctness_eq hN P hr1.1 aRow bCol
          have e2 := first_bit_correctness_eq hN P hr0''.1 aRow bCol
          have e3 := first_bit_correctness_eq hN P hr1'.1 aRow bCol
          have e4 := first_bit_correctness_eq hN P hr0'.1 aRow bCol
          rw [hm0, hr1.2] at e1
          rw [hr0''.2, hr1.2] at e2
          rw [hr0''.2, hr1'.2] at e3
          rw [hr0'.2, hr1'.2] at e4
          have hcancel := xor_four_cancel _ _ _ _ _ _ _ _ _ e1 e2 e3 e4
          change xor (subA0At P mStar r0 a b) (subA0At P mStar r0' a b) = _ at hcancel
          rw [hcancel]
          have hne_a : (aRow.val == mStar.val) = false :=
            beq_false_of_ne (fun hv => skipIdx_ne mStar a (Fin.ext hv))
          have hne_b : (bCol.val == z0.val) = false :=
            beq_false_of_ne (by show Not (b.val + 1 = 0); omega)
          have hd1 : deltaFin mStar jCol aRow bCol = false := by
            unfold deltaFin; rw [hne_a, Bool.false_and]
          have hd3 : deltaFin iRow z0 aRow bCol = false := by
            unfold deltaFin; rw [hne_b, Bool.and_false]
          have hd4 : deltaFin mStar z0 aRow bCol = false := by
            unfold deltaFin; rw [hne_a, Bool.false_and]
          have hd2 : deltaFin iRow jCol aRow bCol = deltaFin i j a b := by
            unfold deltaFin
            have ha_eq : (aRow.val == iRow.val) = (a.val == i.val) := by
              apply Bool.eq_iff_iff.mpr
              rw [beq_iff_eq, beq_iff_eq]
              constructor
              . intro hv; exact congrArg Fin.val (skipIdx_injective mStar (Fin.ext hv))
              . intro hv; exact congrArg (fun x => (skipIdx mStar x).val) (Fin.ext hv)
            have hb_eq : (bCol.val == jCol.val) = (b.val == j.val) := by
              apply Bool.eq_iff_iff.mpr
              rw [beq_iff_eq, beq_iff_eq]
              show (b.val + 1 = j.val + 1) <-> (b.val = j.val)
              omega
            rw [ha_eq, hb_eq]
          rw [hd1, hd2, hd3, hd4]
          cases deltaFin i j a b <;> rfl

/-- Theorem 9 (Hiwatashi-Nuida 2023, p. 18:10): single-entry flip in bottom-right submatrix. -/
theorem theorem9_online_single_flip {N : Nat} {M0 M1 R0 R1 : Type} (hN : 1 <= N)
    (P : OnlineOptimalProtocol (Fin N) (Fin N) M0 M1 R0 R1 (Prod Bool Bool) (f_hn23 N))
    (r0 : R0) (hm0 : msg0Idx P (Fin.mk 0 hN) r0 = Fin.mk 0 hN) (i j : Fin (N - 1)) :
    exists r0' : R0,
      msg0Idx P (Fin.mk 0 hN) r0' = Fin.mk 0 hN /\
      forall a b : Fin (N - 1),
        xor (bottomRightA0 hN P r0 a b) (bottomRightA0 hN P r0' a b) = deltaFin i j a b := by
  cases theorem9_general hN P (Fin.mk 0 hN) r0 hm0 i j with
  | intro r0' hr0' =>
    refine Exists.intro r0' (And.intro hr0'.1 ?_)
    intro a b
    have h := hr0'.2 a b
    unfold subA0At at h
    rw [skipIdx_zero hN a] at h
    exact h

/-- Prefix induction step for Corollary 10: realize `M` on the first `k` entries of `(N-1)x(N-1)`. -/
theorem corollary10_prefix {N : Nat} {M0 M1 R0 R1 : Type} (hN : 1 <= N)
    (P : OnlineOptimalProtocol (Fin N) (Fin N) M0 M1 R0 R1 (Prod Bool Bool) (f_hn23 N))
    (mStar : Fin N) (r0 : R0) (hm0 : msg0Idx P (Fin.mk 0 hN) r0 = mStar)
    (M : Fin (N - 1) -> Fin (N - 1) -> Bool) :
    forall (k : Nat), k <= (N - 1) * (N - 1) ->
      exists r0' : R0,
        msg0Idx P (Fin.mk 0 hN) r0' = mStar /\
        forall a b : Fin (N - 1),
          xor (subA0At P mStar r0 a b) (subA0At P mStar r0' a b) =
            if ((finProdEquiv (N - 1) (N - 1)).toFun (a, b)).val < k then M a b else false
  | 0, _ => by
    refine Exists.intro r0 (And.intro hm0 ?_)
    intro a b
    have h0 : Not (((finProdEquiv (N - 1) (N - 1)).toFun (a, b)).val < 0) := Nat.not_lt_zero _
    simp only [h0, ite_false]
    exact Bool.xor_self _
  | k + 1, hk => by
    cases corollary10_prefix hN P mStar r0 hm0 M k (by omega) with
    | intro rPrev hrPrev =>
      let idx : Fin ((N - 1) * (N - 1)) := Fin.mk k (by omega)
      let ij := (finProdEquiv (N - 1) (N - 1)).invFun idx
      have hbij : (finProdEquiv (N - 1) (N - 1)).toFun ij = idx :=
        (finProdEquiv (N - 1) (N - 1)).right_inv idx
      cases hM : M ij.1 ij.2 with
      | false =>
        refine Exists.intro rPrev (And.intro hrPrev.1 ?_)
        intro a b
        rw [hrPrev.2 a b]
        by_cases hlt : ((finProdEquiv (N - 1) (N - 1)).toFun (a, b)).val < k
        . have hlt' : ((finProdEquiv (N - 1) (N - 1)).toFun (a, b)).val < k + 1 := by omega
          simp only [hlt, hlt', ite_true]
        . by_cases heq : ((finProdEquiv (N - 1) (N - 1)).toFun (a, b)).val = k
          . have hlt' : ((finProdEquiv (N - 1) (N - 1)).toFun (a, b)).val < k + 1 := by omega
            have hab : (a, b) = ij :=
              (finProdEquiv (N - 1) (N - 1)).toFun_injective (by
                rw [hbij]
                exact Fin.ext heq)
            have ha : a = ij.1 := congrArg Prod.fst hab
            have hb : b = ij.2 := congrArg Prod.snd hab
            simp only [hlt, hlt', ite_false, ite_true]
            rw [ha, hb, hM]
          . have hlt' : Not (((finProdEquiv (N - 1) (N - 1)).toFun (a, b)).val < k + 1) := by omega
            simp only [hlt, hlt', ite_false]
      | true =>
        cases theorem9_general hN P mStar rPrev hrPrev.1 ij.1 ij.2 with
        | intro rNext hrNext =>
          refine Exists.intro rNext (And.intro hrNext.1 ?_)
          intro a b
          have hstep :
              xor (subA0At P mStar r0 a b) (subA0At P mStar rNext a b) =
                xor (xor (subA0At P mStar r0 a b) (subA0At P mStar rPrev a b))
                    (xor (subA0At P mStar rPrev a b) (subA0At P mStar rNext a b)) := by
            cases subA0At P mStar r0 a b <;> cases subA0At P mStar rPrev a b <;>
              cases subA0At P mStar rNext a b <;> rfl
          rw [hstep, hrPrev.2 a b, hrNext.2 a b]
          have hdelta : deltaFin ij.1 ij.2 a b = true <->
              ((finProdEquiv (N - 1) (N - 1)).toFun (a, b)).val = k := by
            unfold deltaFin
            rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
            constructor
            . intro hpair
              have hab : (a, b) = ij := Prod.ext (Fin.ext hpair.1) (Fin.ext hpair.2)
              rw [hab, hbij]
            . intro hval
              have hab : (a, b) = ij :=
                (finProdEquiv (N - 1) (N - 1)).toFun_injective (by
                  rw [hbij]
                  exact Fin.ext hval)
              exact And.intro (congrArg (fun p => p.1.val) hab) (congrArg (fun p => p.2.val) hab)
          by_cases hlt : ((finProdEquiv (N - 1) (N - 1)).toFun (a, b)).val < k
          . have hlt' : ((finProdEquiv (N - 1) (N - 1)).toFun (a, b)).val < k + 1 := by omega
            have hd0 : deltaFin ij.1 ij.2 a b = false := by
              cases hd : deltaFin ij.1 ij.2 a b with
              | false => rfl
              | true =>
                have hk' := hdelta.mp hd
                omega
            simp only [hlt, hlt', ite_true, hd0, Bool.xor_false]
          . by_cases heq : ((finProdEquiv (N - 1) (N - 1)).toFun (a, b)).val = k
            . have hlt' : ((finProdEquiv (N - 1) (N - 1)).toFun (a, b)).val < k + 1 := by omega
              have hd1 : deltaFin ij.1 ij.2 a b = true := hdelta.mpr heq
              have hab : (a, b) = ij :=
                (finProdEquiv (N - 1) (N - 1)).toFun_injective (by
                  rw [hbij]
                  exact Fin.ext heq)
              have ha : a = ij.1 := congrArg Prod.fst hab
              have hb : b = ij.2 := congrArg Prod.snd hab
              simp only [hlt, hlt', ite_false, ite_true, hd1, Bool.false_xor]
              rw [ha, hb, hM]
            . have hlt' : Not (((finProdEquiv (N - 1) (N - 1)).toFun (a, b)).val < k + 1) := by omega
              have hd0 : deltaFin ij.1 ij.2 a b = false := by
                cases hd : deltaFin ij.1 ij.2 a b with
                | false => rfl
                | true => exact False.elim (heq (hdelta.mp hd))
              simp only [hlt, hlt', ite_false, hd0, Bool.false_xor]

/-- Generalized Corollary 10 (for any `mStar : Fin N`): realize every `(N - 1) x (N - 1)` matrix. -/
theorem corollary10_general {N : Nat} {M0 M1 R0 R1 : Type} (hN : 1 <= N)
    (P : OnlineOptimalProtocol (Fin N) (Fin N) M0 M1 R0 R1 (Prod Bool Bool) (f_hn23 N))
    (mStar : Fin N) (r0 : R0) (hm0 : msg0Idx P (Fin.mk 0 hN) r0 = mStar)
    (M : Fin (N - 1) -> Fin (N - 1) -> Bool) :
    exists r0' : R0,
      msg0Idx P (Fin.mk 0 hN) r0' = mStar /\
      forall a b : Fin (N - 1),
        xor (subA0At P mStar r0 a b) (subA0At P mStar r0' a b) = M a b := by
  cases corollary10_prefix hN P mStar r0 hm0 M ((N - 1) * (N - 1)) (Nat.le_refl _) with
  | intro r0' hr0' =>
    refine Exists.intro r0' (And.intro hr0'.1 ?_)
    intro a b
    have h := hr0'.2 a b
    have hlt := ((finProdEquiv (N - 1) (N - 1)).toFun (a, b)).isLt
    simp only [hlt, ite_true] at h
    exact h

/-- Corollary 10 (Hiwatashi-Nuida 2023, p. 18:10): every bottom-right `(N - 1) x (N - 1)` matrix. -/
theorem corollary10_online_arbitrary_submatrix {N : Nat} {M0 M1 R0 R1 : Type} (hN : 1 <= N)
    (P : OnlineOptimalProtocol (Fin N) (Fin N) M0 M1 R0 R1 (Prod Bool Bool) (f_hn23 N))
    (r0 : R0) (hm0 : msg0Idx P (Fin.mk 0 hN) r0 = Fin.mk 0 hN)
    (M : Fin (N - 1) -> Fin (N - 1) -> Bool) :
    exists r0' : R0,
      msg0Idx P (Fin.mk 0 hN) r0' = Fin.mk 0 hN /\
      forall a b : Fin (N - 1),
        xor (bottomRightA0 hN P r0 a b) (bottomRightA0 hN P r0' a b) = M a b := by
  cases corollary10_general hN P (Fin.mk 0 hN) r0 hm0 M with
  | intro r0' hr0' =>
    refine Exists.intro r0' (And.intro hr0'.1 ?_)
    intro a b
    have h := hr0'.2 a b
    unfold subA0At at h
    rw [skipIdx_zero hN a] at h
    exact h

/-- Existence of a `P0` randomness value achieving any target `mStar : Fin N` on input `0`. -/
theorem exists_anchor_p0 {N : Nat} {M0 M1 R0 R1 : Type} (hN : 1 <= N)
    (P : OnlineOptimalProtocol (Fin N) (Fin N) M0 M1 R0 R1 (Prod Bool Bool) (f_hn23 N))
    (mStar : Fin N) :
    exists r0 : R0, msg0Idx P (Fin.mk 0 hN) r0 = mStar := by
  cases P.cr_nonempty with
  | intro _ h =>
    cases h with
    | intro r1 _ =>
      cases lemma7_idx_p0 hN P r1 mStar with
      | intro r0 hr0 => exact Exists.intro r0 hr0.2

/-- Corollary 11 (cardinality-free injection): `(Fin (N-1) -> Fin (N-1) -> Bool)` injects into `R0`. -/
theorem corollary11_injection_R0 {N : Nat} {M0 M1 R0 R1 : Type} (hN : 1 <= N)
    (P : OnlineOptimalProtocol (Fin N) (Fin N) M0 M1 R0 R1 (Prod Bool Bool) (f_hn23 N)) :
    exists emb : (Fin (N - 1) -> Fin (N - 1) -> Bool) -> R0, Injective emb := by
  cases exists_anchor_p0 hN P (Fin.mk 0 hN) with
  | intro r0 hr0 =>
    let emb : (Fin (N - 1) -> Fin (N - 1) -> Bool) -> R0 := fun M =>
      Classical.choose (corollary10_online_arbitrary_submatrix hN P r0 hr0 M)
    refine Exists.intro emb ?_
    intro M1 M2 heq
    funext a b
    have h1 := (Classical.choose_spec (corollary10_online_arbitrary_submatrix hN P r0 hr0 M1)).2 a b
    have h2 := (Classical.choose_spec (corollary10_online_arbitrary_submatrix hN P r0 hr0 M2)).2 a b
    have h1' : xor (bottomRightA0 hN P r0 a b) (bottomRightA0 hN P (emb M1) a b) = M1 a b := h1
    have h2' : xor (bottomRightA0 hN P r0 a b) (bottomRightA0 hN P (emb M2) a b) = M2 a b := h2
    rw [heq] at h1'
    exact h1'.symm.trans h2'

/-- Sharper Corollary 11 injection via Lemma 4 partition: `Fin N x {0, 1}^{(N-1)x(N-1)}` into `R0`. -/
theorem corollary11_sharp_injection_R0 {N : Nat} {M0 M1 R0 R1 : Type} (hN : 1 <= N)
    (P : OnlineOptimalProtocol (Fin N) (Fin N) M0 M1 R0 R1 (Prod Bool Bool) (f_hn23 N)) :
    exists emb : Prod (Fin N) (Fin (N - 1) -> Fin (N - 1) -> Bool) -> R0, Injective emb := by
  let anchor : Fin N -> R0 := fun mStar => Classical.choose (exists_anchor_p0 hN P mStar)
  have hanchor : forall mStar, msg0Idx P (Fin.mk 0 hN) (anchor mStar) = mStar :=
    fun mStar => Classical.choose_spec (exists_anchor_p0 hN P mStar)
  let emb : Prod (Fin N) (Fin (N - 1) -> Fin (N - 1) -> Bool) -> R0 := fun p =>
    Classical.choose (corollary10_general hN P p.1 (anchor p.1) (hanchor p.1) p.2)
  refine Exists.intro emb ?_
  intro p q heq
  cases p with
  | mk m1 M1 =>
    cases q with
    | mk m2 M2 =>
      have hm1 := (Classical.choose_spec (corollary10_general hN P m1 (anchor m1) (hanchor m1) M1)).1
      have hm2 := (Classical.choose_spec (corollary10_general hN P m2 (anchor m2) (hanchor m2) M2)).1
      have hmeq : m1 = m2 := by
        change msg0Idx P (Fin.mk 0 hN) (emb (m1, M1)) = m1 at hm1
        change msg0Idx P (Fin.mk 0 hN) (emb (m2, M2)) = m2 at hm2
        rw [heq] at hm1
        exact hm1.symm.trans hm2
      subst hmeq
      apply Prod.ext
      . rfl
      . funext a b
        have h1 := (Classical.choose_spec (corollary10_general hN P m1 (anchor m1) (hanchor m1) M1)).2 a b
        have h2 := (Classical.choose_spec (corollary10_general hN P m1 (anchor m1) (hanchor m1) M2)).2 a b
        change xor (subA0At P m1 (anchor m1) a b) (subA0At P m1 (emb (m1, M1)) a b) = M1 a b at h1
        change xor (subA0At P m1 (anchor m1) a b) (subA0At P m1 (emb (m1, M2)) a b) = M2 a b at h2
        rw [heq] at h1
        exact h1.symm.trans h2

/-- Corollary 11 (Hiwatashi-Nuida 2023, p. 18:11): `|R0| >= 2 ^ ((N - 1) ^ 2)` (support security). -/
theorem corollary11_card_R0 {N c : Nat} {M0 M1 R0 R1 : Type} (hN : 1 <= N)
    (P : OnlineOptimalProtocol (Fin N) (Fin N) M0 M1 R0 R1 (Prod Bool Bool) (f_hn23 N))
    (eR0 : Equiv R0 (Fin c)) : 2 ^ ((N - 1) ^ 2) <= c := by
  cases corollary11_injection_R0 hN P with
  | intro emb hemb =>
    have hsq : (N - 1) ^ 2 = (N - 1) * (N - 1) := by rw [Nat.pow_two]
    rw [hsq]
    exact card_le_of_injective eR0
      (fun idx => emb ((finMatrixBoolEquiv (N - 1) (N - 1)).invFun idx))
      (fun h => (finMatrixBoolEquiv (N - 1) (N - 1)).invFun_injective (hemb h))

/-- Sharper Corollary 11: `|R0| >= N * 2 ^ ((N - 1) ^ 2)` via Lemma 4 partition. -/
theorem corollary11_sharp_card_R0 {N c : Nat} {M0 M1 R0 R1 : Type} (hN : 1 <= N)
    (P : OnlineOptimalProtocol (Fin N) (Fin N) M0 M1 R0 R1 (Prod Bool Bool) (f_hn23 N))
    (eR0 : Equiv R0 (Fin c)) : N * 2 ^ ((N - 1) ^ 2) <= c := by
  cases corollary11_sharp_injection_R0 hN P with
  | intro emb hemb =>
    have hsq : (N - 1) ^ 2 = (N - 1) * (N - 1) := by rw [Nat.pow_two]
    rw [hsq]
    let eDom := (Equiv.prodCongr (Equiv.refl (Fin N)) (finMatrixBoolEquiv (N - 1) (N - 1))).trans
      (finProdEquiv N (2 ^ ((N - 1) * (N - 1))))
    exact card_le_of_injective eR0
      (fun idx => emb (eDom.invFun idx))
      (fun h => eDom.invFun_injective (hemb h))

/-- Symmetric `OnlineOptimalProtocol` transport along `f_hn23_symm`. -/
def swapForHN23 {N : Nat} {M0 M1 R0 R1 : Type}
    (P : OnlineOptimalProtocol (Fin N) (Fin N) M0 M1 R0 R1 (Prod Bool Bool) (f_hn23 N)) :
    OnlineOptimalProtocol (Fin N) (Fin N) M1 M0 R1 R0 (Prod Bool Bool) (f_hn23 N) :=
  { swapOnlineProtocol P with
    correct := fun x1 x0 r1 r0 hcr => by
      rw [(swapOnlineProtocol P).correct x1 x0 r1 r0 hcr]
      exact f_hn23_symm N x0 x1 }

/-- Symmetric Corollary 11 for `P1`: `|R1| >= 2 ^ ((N - 1) ^ 2)`. -/
theorem corollary11_card_R1 {N c : Nat} {M0 M1 R0 R1 : Type} (hN : 1 <= N)
    (P : OnlineOptimalProtocol (Fin N) (Fin N) M0 M1 R0 R1 (Prod Bool Bool) (f_hn23 N))
    (eR1 : Equiv R1 (Fin c)) : 2 ^ ((N - 1) ^ 2) <= c :=
  corollary11_card_R0 hN (swapForHN23 P) eR1

/-- Sharper symmetric Corollary 11 for `P1`: `|R1| >= N * 2 ^ ((N - 1) ^ 2)`. -/
theorem corollary11_sharp_card_R1 {N c : Nat} {M0 M1 R0 R1 : Type} (hN : 1 <= N)
    (P : OnlineOptimalProtocol (Fin N) (Fin N) M0 M1 R0 R1 (Prod Bool Bool) (f_hn23 N))
    (eR1 : Equiv R1 (Fin c)) : N * 2 ^ ((N - 1) ^ 2) <= c :=
  corollary11_sharp_card_R0 hN (swapForHN23 P) eR1

/-- Corollary 11 under exact Distributional Security (Def. 1): `|R0| >= 2 ^ ((N - 1) ^ 2)`. -/
theorem corollary11_dist_card_R0 {N c : Nat} {M0 M1 R0 R1 P : Type} [PosWeight P]
    [DecidableEq R0] [DecidableEq R1] [DecidableEq M0] [DecidableEq M1] (hN : 1 <= N)
    (proto : DistOnlineOptimalProtocol (Fin N) (Fin N) M0 M1 R0 R1 (Prod Bool Bool) P (f_hn23 N))
    (eR0 : Equiv R0 (Fin c)) : 2 ^ ((N - 1) ^ 2) <= c :=
  corollary11_card_R0 hN proto.toSupport eR0

/-- Sharper Corollary 11 under exact Distributional Security: `|R0| >= N * 2 ^ ((N - 1) ^ 2)`. -/
theorem corollary11_dist_sharp_card_R0 {N c : Nat} {M0 M1 R0 R1 P : Type} [PosWeight P]
    [DecidableEq R0] [DecidableEq R1] [DecidableEq M0] [DecidableEq M1] (hN : 1 <= N)
    (proto : DistOnlineOptimalProtocol (Fin N) (Fin N) M0 M1 R0 R1 (Prod Bool Bool) P (f_hn23 N))
    (eR0 : Equiv R0 (Fin c)) : N * 2 ^ ((N - 1) ^ 2) <= c :=
  corollary11_sharp_card_R0 hN proto.toSupport eR0

/-- Symmetric Corollary 11 under exact Distributional Security: `|R1| >= 2 ^ ((N - 1) ^ 2)`. -/
theorem corollary11_dist_card_R1 {N c : Nat} {M0 M1 R0 R1 P : Type} [PosWeight P]
    [DecidableEq R0] [DecidableEq R1] [DecidableEq M0] [DecidableEq M1] (hN : 1 <= N)
    (proto : DistOnlineOptimalProtocol (Fin N) (Fin N) M0 M1 R0 R1 (Prod Bool Bool) P (f_hn23 N))
    (eR1 : Equiv R1 (Fin c)) : 2 ^ ((N - 1) ^ 2) <= c :=
  corollary11_card_R1 hN proto.toSupport eR1

/-! ## Section 3: Non-Vacuity, Asymptotic Tightness, and Separation Witnesses -/

/-- Helper: if no element of `l` maps to `v`, the filtered weight sum is zero. -/
theorem listWeightSum_filter_none {Omega View P : Type} [PosWeight P] [DecidableEq View]
    (w : Omega -> P) (obs : Omega -> View) (v : View) :
    forall l : List Omega, (forall x, List.Mem x l -> Ne (obs x) v) ->
      listWeightSum (l.map fun x => if obs x = v then w x else PosWeight.zero) = PosWeight.zero
  | [], _ => rfl
  | x :: xs, h => by
    have hx : Ne (obs x) v := h x (List.Mem.head _)
    have hxs : forall u, List.Mem u xs -> Ne (obs u) v := fun u hu => h u (List.Mem.tail _ hu)
    simp only [List.map_cons, listWeightSum, hx, ite_false, PosWeight.zero_add]
    exact listWeightSum_filter_none w obs v xs hxs

/-- Helper: if `l` is nodup and has a unique `x` mapping to `v`, the filtered sum equals `w x`. -/
theorem listWeightSum_filter_unique {Omega View P : Type} [PosWeight P] [DecidableEq View]
    (w : Omega -> P) (obs : Omega -> View) (v : View) :
    forall (l : List Omega), l.Nodup ->
      forall x, List.Mem x l -> obs x = v ->
        (forall u, List.Mem u l -> obs u = v -> u = x) ->
        listWeightSum (l.map fun u => if obs u = v then w u else PosWeight.zero) = w x
  | [], _, _, hmem, _, _ => by cases hmem
  | y :: ys, hnd, x, hmem, hobs, huniq => by
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.map_cons, listWeightSum]
    cases hmem with
    | head =>
      simp only [hobs, ite_true]
      have hnone : forall u, List.Mem u ys -> Ne (obs u) v := by
        intro u hu huv
        have heq := huniq u (List.Mem.tail _ hu) huv
        rw [heq] at hu
        exact hnd'.1 hu
      rw [listWeightSum_filter_none w obs v ys hnone, PosWeight.add_zero]
    | tail _ hxy =>
      have hyne : Ne (obs y) v := by
        intro hyv
        have heq := huniq y (List.Mem.head _) hyv
        rw [<- heq] at hxy
        exact hnd'.1 hxy
      simp only [hyne, ite_false, PosWeight.zero_add]
      exact listWeightSum_filter_unique w obs v ys hnd'.2 x hxy hobs
        (fun u hu huv => huniq u (List.Mem.tail _ hu) huv)

/-- Uniform `NNRat` Beaver-triple PMF on the 8 valid triples `c0 XOR c1 = a && b`. -/
def beaverSupport : List (Prod (Prod Bool Bool) (Prod Bool Bool)) :=
  [ ((false, false), (false, false)), ((false, true), (false, true)),
    ((false, false), (true, false)),  ((false, true), (true, true)),
    ((true, false),  (false, false)), ((true, true),  (false, true)),
    ((true, false),  (true, true)),   ((true, true),  (true, false)) ]

/-- Membership in `beaverSupport` characterizes `c0 XOR c1 = a && b`. -/
theorem mem_beaverSupport_iff (r0 r1 : Prod Bool Bool) :
    List.Mem (r0, r1) beaverSupport <-> xor r0.2 r1.2 = (r0.1 && r1.1) := by
  have hmem : List.Mem (r0, r1) beaverSupport <-> beaverSupport.elem (r0, r1) = true :=
    List.elem_iff.symm
  rw [hmem]
  cases r0 with
  | mk a c0 =>
    cases r1 with
    | mk b c1 =>
      cases a <;> cases c0 <;> cases b <;> cases c1 <;> decide

/-- Uniform `1/8` `NNRat` PMF on `beaverSupport`. -/
def beaverUniformPMF : FinitePMF (Prod (Prod Bool Bool) (Prod Bool Bool)) NNRat where
  support := beaverSupport
  nodup := by decide
  weight p := if xor p.1.2 p.2.2 = (p.1.1 && p.2.1) then NNRat.mk 1 8 (by omega) else NNRat.zero
  nonneg p := by
    split
    . show 0 * 8 <= 1 * 1; omega
    . show 0 * 1 <= 0 * 1; omega
  pos_iff_mem p := by
    cases p with
    | mk r0 r1 =>
      rw [mem_beaverSupport_iff]
      by_cases h : xor r0.2 r1.2 = (r0.1 && r1.1)
      . simp only [h, ite_true]
        constructor
        . intro _; trivial
        . intro _
          refine And.intro (by show 0 * 8 <= 1 * 1; omega) ?_
          intro heq
          have hr := Quotient.exact heq
          change 0 * 8 = 1 * 1 at hr
          omega
      . simp only [h, ite_false]
        constructor
        . intro hlt; exact False.elim (PosWeight.lt_irrefl NNRat.zero hlt)
        . intro hf; cases hf
  nonempty := Exists.intro ((false, false), (false, false)) (List.Mem.head _)

/-- Exact `|R0| = |R1| = 4` Beaver-triple `DistOnlineOptimalProtocol` for `f_hn23 2` over `NNRat`. -/
def beaverN2DistProtocol :
    DistOnlineOptimalProtocol (Fin 2) (Fin 2) (Fin 2) (Fin 2)
      (Prod Bool Bool) (Prod Bool Bool) (Prod Bool Bool) NNRat (f_hn23 2) where
  n0 := 2
  n1 := 2
  eX0 := Equiv.refl (Fin 2)
  eM0 := Equiv.refl (Fin 2)
  eX1 := Equiv.refl (Fin 2)
  eM1 := Equiv.refl (Fin 2)
  gen := beaverUniformPMF
  left_active r0 :=
    Exists.intro (false, r0.2) ((mem_beaverSupport_iff r0 (false, r0.2)).mpr (by
      cases r0 with | mk a c0 => cases a <;> cases c0 <;> rfl))
  right_active r1 :=
    Exists.intro (false, r1.2) ((mem_beaverSupport_iff (false, r1.2) r1).mpr (by
      cases r1 with | mk b c1 => cases b <;> cases c1 <;> rfl))
  msg0 x0 r0 := boolEquivFin2.toFun (xor (x0.val == 0) r0.1)
  msg1 x1 r1 := boolEquivFin2.toFun (xor (x1.val == 0) r1.1)
  eval0 x0 r0 m1 :=
    let m0b := xor (x0.val == 0) r0.1
    let m1b := boolEquivFin2.invFun m1
    (xor (xor (m0b && m1b) (r0.1 && m1b)) r0.2, x0.val == 0)
  eval1 x1 r1 m0 :=
    let m0b := boolEquivFin2.invFun m0
    (xor (r1.1 && m0b) r1.2, x1.val == 1)
  correct x0 x1 r0 r1 hcr := by
    have htr := (mem_beaverSupport_iff r0 r1).mp hcr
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
  dist_sec0 x1 x1' v := by
    cases v with
    | mk r0 m1 =>
      have hval : forall x : Fin 2,
          beaverUniformPMF.pushforwardWeight
            (fun p => (p.1, boolEquivFin2.toFun (xor (x.val == 0) p.2.1))) (r0, m1) =
          NNRat.mk 1 8 (by omega) := by
        intro x
        let b : Bool := xor (x.val == 0) (boolEquivFin2.invFun m1)
        let c1 : Bool := xor r0.2 (r0.1 && b)
        let w : Prod (Prod Bool Bool) (Prod Bool Bool) := (r0, (b, c1))
        have hw_cr : xor r0.2 c1 = (r0.1 && b) := by
          dsimp only [c1]; cases r0.1 <;> cases r0.2 <;> cases b <;> rfl
        have hw_mem : List.Mem w beaverUniformPMF.support :=
          (mem_beaverSupport_iff r0 (b, c1)).mpr hw_cr
        have hw_obs : (w.1, boolEquivFin2.toFun (xor (x.val == 0) w.2.1)) = (r0, m1) := by
          apply Prod.ext
          . rfl
          . have hxb : xor (x.val == 0) b = boolEquivFin2.invFun m1 := by
              dsimp only [b]; cases (x.val == 0) <;> cases boolEquivFin2.invFun m1 <;> rfl
            rw [hxb, boolEquivFin2.right_inv]
        have huniq : forall u, List.Mem u beaverUniformPMF.support ->
            (u.1, boolEquivFin2.toFun (xor (x.val == 0) u.2.1)) = (r0, m1) -> u = w := by
          intro u hu hobs
          cases u with
          | mk u0 u1 =>
            have h0 : u0 = r0 := congrArg Prod.fst hobs
            subst h0
            have hm : xor (x.val == 0) u1.1 = boolEquivFin2.invFun m1 := by
              have h1 := congrArg (fun p => boolEquivFin2.invFun p.2) hobs
              dsimp only at h1
              rw [boolEquivFin2.left_inv] at h1
              exact h1
            have hb_eq : u1.1 = b := by
              dsimp only [b]
              rw [<- hm]
              cases (x.val == 0) <;> cases u1.1 <;> rfl
            have hu_cr := (mem_beaverSupport_iff u0 u1).mp hu
            have hc1_eq : u1.2 = c1 := by
              dsimp only [c1]
              rw [<- hb_eq, <- hu_cr]
              cases u0.2 <;> cases u1.2 <;> rfl
            exact Prod.ext rfl (Prod.ext hb_eq hc1_eq)
        have hsum := listWeightSum_filter_unique beaverUniformPMF.weight
          (fun p => (p.1, boolEquivFin2.toFun (xor (x.val == 0) p.2.1))) (r0, m1)
          beaverUniformPMF.support beaverUniformPMF.nodup w hw_mem hw_obs huniq
        change listWeightSum _ = _
        rw [hsum]
        show (if xor r0.2 c1 = (r0.1 && b) then NNRat.mk 1 8 (by omega) else NNRat.zero) = _
        simp only [hw_cr, ite_true]
      rw [hval x1, hval x1']
  dist_sec1 x0 x0' v := by
    cases v with
    | mk r1 m0 =>
      have hval : forall x : Fin 2,
          beaverUniformPMF.pushforwardWeight
            (fun p => (p.2, boolEquivFin2.toFun (xor (x.val == 0) p.1.1))) (r1, m0) =
          NNRat.mk 1 8 (by omega) := by
        intro x
        let a : Bool := xor (x.val == 0) (boolEquivFin2.invFun m0)
        let c0 : Bool := xor r1.2 (a && r1.1)
        let w : Prod (Prod Bool Bool) (Prod Bool Bool) := ((a, c0), r1)
        have hw_cr : xor c0 r1.2 = (a && r1.1) := by
          dsimp only [c0]; cases a <;> cases r1.1 <;> cases r1.2 <;> rfl
        have hw_mem : List.Mem w beaverUniformPMF.support :=
          (mem_beaverSupport_iff (a, c0) r1).mpr hw_cr
        have hw_obs : (w.2, boolEquivFin2.toFun (xor (x.val == 0) w.1.1)) = (r1, m0) := by
          apply Prod.ext
          . rfl
          . have hxa : xor (x.val == 0) a = boolEquivFin2.invFun m0 := by
              dsimp only [a]; cases (x.val == 0) <;> cases boolEquivFin2.invFun m0 <;> rfl
            rw [hxa, boolEquivFin2.right_inv]
        have huniq : forall u, List.Mem u beaverUniformPMF.support ->
            (u.2, boolEquivFin2.toFun (xor (x.val == 0) u.1.1)) = (r1, m0) -> u = w := by
          intro u hu hobs
          cases u with
          | mk u0 u1 =>
            have h1 : u1 = r1 := congrArg Prod.fst hobs
            subst h1
            have hm : xor (x.val == 0) u0.1 = boolEquivFin2.invFun m0 := by
              have h0 := congrArg (fun p => boolEquivFin2.invFun p.2) hobs
              dsimp only at h0
              rw [boolEquivFin2.left_inv] at h0
              exact h0
            have ha_eq : u0.1 = a := by
              dsimp only [a]
              rw [<- hm]
              cases (x.val == 0) <;> cases u0.1 <;> rfl
            have hu_cr := (mem_beaverSupport_iff u0 u1).mp hu
            have hc0_eq : u0.2 = c0 := by
              dsimp only [c0]
              rw [<- ha_eq, <- hu_cr]
              cases u0.2 <;> cases u1.2 <;> rfl
            exact Prod.ext (Prod.ext ha_eq hc0_eq) rfl
        have hsum := listWeightSum_filter_unique beaverUniformPMF.weight
          (fun p => (p.2, boolEquivFin2.toFun (xor (x.val == 0) p.1.1))) (r1, m0)
          beaverUniformPMF.support beaverUniformPMF.nodup w hw_mem hw_obs huniq
        change listWeightSum _ = _
        rw [hsum]
        show (if xor c0 r1.2 = (a && r1.1) then NNRat.mk 1 8 (by omega) else NNRat.zero) = _
        simp only [hw_cr, ite_true]
      rw [hval x0, hval x0']

/-- Exact sharpness at `N = 2`: `beaverN2DistProtocol` attains `|R0| = 4 = 2 * 2^((2-1)^2)`. -/
theorem beaverN2_exact_tightness :
    Nonempty (Equiv (Prod Bool Bool) (Fin 4)) /\
    2 * 2 ^ ((2 - 1) ^ 2) <= 4 /\
    4 <= 2 * 2 ^ ((2 - 1) ^ 2) /\
    (forall r0, exists r1, List.Mem (r0, r1) beaverN2DistProtocol.gen.support) :=
  And.intro
    (Nonempty.intro ((Equiv.prodCongr boolEquivFin2 boolEquivFin2).trans (finProdEquiv 2 2)))
    (And.intro (by decide) (And.intro (by decide) beaverN2DistProtocol.left_active))

/-- Non-uniform `1/12` vs `2/12` `NNRat` PMF on `beaverSupport` (same support, breaks dist sec). -/
def beaverSkewedPMF : FinitePMF (Prod (Prod Bool Bool) (Prod Bool Bool)) NNRat where
  support := beaverSupport
  nodup := by decide
  weight p :=
    if xor p.1.2 p.2.2 = (p.1.1 && p.2.1) then
      if p.2.1 then NNRat.mk 2 12 (by omega) else NNRat.mk 1 12 (by omega)
    else NNRat.zero
  nonneg p := by
    split
    . split
      . show 0 * 12 <= 2 * 1; omega
      . show 0 * 12 <= 1 * 1; omega
    . show 0 * 1 <= 0 * 1; omega
  pos_iff_mem p := by
    cases p with
    | mk r0 r1 =>
      rw [mem_beaverSupport_iff]
      by_cases h : xor r0.2 r1.2 = (r0.1 && r1.1)
      . simp only [h, ite_true]
        constructor
        . intro _; trivial
        . intro _
          cases r1.1 with
          | true =>
            refine And.intro (by show 0 * 12 <= 2 * 1; omega) ?_
            intro heq; have hr := Quotient.exact heq; change 0 * 12 = 2 * 1 at hr; omega
          | false =>
            refine And.intro (by show 0 * 12 <= 1 * 1; omega) ?_
            intro heq; have hr := Quotient.exact heq; change 0 * 12 = 1 * 1 at hr; omega
      . simp only [h, ite_false]
        constructor
        . intro hlt; exact False.elim (PosWeight.lt_irrefl NNRat.zero hlt)
        . intro hf; cases hf
  nonempty := Exists.intro ((false, false), (false, false)) (List.Mem.head _)

/-- Strict separation: `beaverSkewedPMF` satisfies support security yet violates distributional security. -/
theorem support_strictly_weaker_than_distributional :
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
          ((false, false), Fin.mk 0 (by omega))) := by
  constructor
  . exact beaverN2DistProtocol.toSupport.sec0
  . intro heq
    have h0 :
        beaverSkewedPMF.pushforwardWeight
          (fun p => (p.1, beaverN2DistProtocol.msg1 (Fin.mk 0 (by omega)) p.2))
          ((false, false), Fin.mk 0 (by omega)) = NNRat.mk 2 12 (by omega) := by
      have hu := listWeightSum_filter_unique beaverSkewedPMF.weight
        (fun p => (p.1, beaverN2DistProtocol.msg1 (Fin.mk 0 (by omega)) p.2))
        ((false, false), Fin.mk 0 (by omega))
        beaverSkewedPMF.support beaverSkewedPMF.nodup
        ((false, false), (true, false))
        ((mem_beaverSupport_iff _ _).mpr rfl)
        rfl
        (by
          intro u hu hobs
          cases u with
          | mk u0 u1 =>
            have hu0 : u0 = (false, false) := congrArg Prod.fst hobs
            subst hu0
            cases u1 with
            | mk b c1 =>
              have hm : xor true b = false := by
                have h1 := congrArg (fun p => boolEquivFin2.invFun p.2) hobs
                dsimp only [beaverN2DistProtocol] at h1
                rw [boolEquivFin2.left_inv] at h1
                exact h1
              have hb : b = true := by cases b <;> first | rfl | cases hm
              have hcr := (mem_beaverSupport_iff _ _).mp hu
              have hc1 : c1 = false := by
                dsimp only at hcr
                rw [hb] at hcr
                cases c1 <;> first | rfl | cases hcr
              exact Prod.ext rfl (Prod.ext hb hc1))
      exact hu
    have h1 :
        beaverSkewedPMF.pushforwardWeight
          (fun p => (p.1, beaverN2DistProtocol.msg1 (Fin.mk 1 (by omega)) p.2))
          ((false, false), Fin.mk 0 (by omega)) = NNRat.mk 1 12 (by omega) := by
      have hu := listWeightSum_filter_unique beaverSkewedPMF.weight
        (fun p => (p.1, beaverN2DistProtocol.msg1 (Fin.mk 1 (by omega)) p.2))
        ((false, false), Fin.mk 0 (by omega))
        beaverSkewedPMF.support beaverSkewedPMF.nodup
        ((false, false), (false, false))
        ((mem_beaverSupport_iff _ _).mpr rfl)
        rfl
        (by
          intro u hu hobs
          cases u with
          | mk u0 u1 =>
            have hu0 : u0 = (false, false) := congrArg Prod.fst hobs
            subst hu0
            cases u1 with
            | mk b c1 =>
              have hm : xor false b = false := by
                have h1 := congrArg (fun p => boolEquivFin2.invFun p.2) hobs
                dsimp only [beaverN2DistProtocol] at h1
                rw [boolEquivFin2.left_inv] at h1
                exact h1
              have hb : b = false := by cases b <;> first | rfl | cases hm
              have hcr := (mem_beaverSupport_iff _ _).mp hu
              have hc1 : c1 = false := by
                dsimp only at hcr
                rw [hb] at hcr
                cases c1 <;> first | rfl | cases hcr
              exact Prod.ext rfl (Prod.ext hb hc1))
      exact hu
    rw [h0, h1] at heq
    have hr := Quotient.exact heq
    change 2 * 12 = 1 * 12 at hr
    omega

/-- Modular addition on `Fin N` for `N >= 1`. -/
def finModAdd {N : Nat} (hN : 1 <= N) (a b : Fin N) : Fin N :=
  Fin.mk ((a.val + b.val) % N) (Nat.mod_lt _ (by omega))

/-- Modular subtraction on `Fin N` for `N >= 1`. -/
def finModSub {N : Nat} (hN : 1 <= N) (a b : Fin N) : Fin N :=
  Fin.mk ((a.val + N - b.val) % N) (Nat.mod_lt _ (by omega))

/-- Modular cancellation `(x + a) - a = x (mod N)`. -/
theorem finModSub_finModAdd {N : Nat} (hN : 1 <= N) (x a : Fin N) :
    finModSub hN (finModAdd hN x a) a = x := by
  apply Fin.ext
  unfold finModSub finModAdd
  dsimp only
  have hx := x.isLt
  have ha := a.isLt
  by_cases hlt : x.val + a.val < N
  . rw [Nat.mod_eq_of_lt hlt]
    have h1 : x.val + a.val + N - a.val = x.val + N := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  . have hmod : (x.val + a.val) % N = x.val + a.val - N := by
      have hsub : x.val + a.val = (x.val + a.val - N) + N := by omega
      calc
        (x.val + a.val) % N = ((x.val + a.val - N) + N) % N := congrArg (fun z => z % N) hsub
        _ = (x.val + a.val - N) % N := Nat.add_mod_right _ _
        _ = x.val + a.val - N := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have h1 : x.val + a.val - N + N - a.val = x.val := by omega
    rw [h1, Nat.mod_eq_of_lt hx]

/-- Modular cancellation `x + (m - x) = m (mod N)`. -/
theorem finModAdd_finModSub {N : Nat} (hN : 1 <= N) (x m : Fin N) :
    finModAdd hN x (finModSub hN m x) = m := by
  apply Fin.ext
  unfold finModAdd finModSub
  dsimp only
  have hx := x.isLt
  have hm := m.isLt
  by_cases hlt : m.val < x.val
  . have h1 : m.val + N - x.val < N := by omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : x.val + (m.val + N - x.val) = m.val + N := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
  . have hmod : (m.val + N - x.val) % N = m.val - x.val := by
      have hsub : m.val + N - x.val = (m.val - x.val) + N := by omega
      calc
        (m.val + N - x.val) % N = ((m.val - x.val) + N) % N := congrArg (fun z => z % N) hsub
        _ = (m.val - x.val) % N := Nat.add_mod_right _ _
        _ = m.val - x.val := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have h2 : x.val + (m.val - x.val) = m.val := by omega
    rw [h2, Nat.mod_eq_of_lt hm]

/-- Constructive Ishai et al. (TCC 2013) One-Time Truth Table online-optimal protocol for any `N >= 1`. -/
def otttOnlineProtocol {N : Nat} {G : Type} [AbGroup G] (hN : 1 <= N) (f : Fin N -> Fin N -> G) :
    OnlineOptimalProtocol (Fin N) (Fin N) (Fin N) (Fin N)
      (Prod (Fin N) (Fin N -> Fin N -> G)) (Prod (Fin N) (Fin N -> Fin N -> G)) G f where
  n0 := N
  n1 := N
  eX0 := Equiv.refl (Fin N)
  eM0 := Equiv.refl (Fin N)
  eX1 := Equiv.refl (Fin N)
  eM1 := Equiv.refl (Fin N)
  CR r0 r1 := forall u v : Fin N,
    AbGroup.add (r0.2 u v) (r1.2 u v) = f (finModSub hN u r0.1) (finModSub hN v r1.1)
  cr_nonempty :=
    Exists.intro (Fin.mk 0 hN, fun _ _ => AbGroup.zero)
      (Exists.intro (Fin.mk 0 hN, fun u v => f (finModSub hN u (Fin.mk 0 hN)) (finModSub hN v (Fin.mk 0 hN)))
        (fun u v => AbGroup.zero_add _))
  left_active r0 :=
    Exists.intro (Fin.mk 0 hN, fun u v =>
      AbGroup.sub (f (finModSub hN u r0.1) (finModSub hN v (Fin.mk 0 hN))) (r0.2 u v))
      (fun u v => by rw [AbGroup.add_comm, AbGroup.sub_add_cancel])
  right_active r1 :=
    Exists.intro (Fin.mk 0 hN, fun u v =>
      AbGroup.sub (f (finModSub hN u (Fin.mk 0 hN)) (finModSub hN v r1.1)) (r1.2 u v))
      (fun u v => AbGroup.sub_add_cancel _ _)
  msg0 x0 r0 := finModAdd hN x0 r0.1
  msg1 x1 r1 := finModAdd hN x1 r1.1
  eval0 x0 r0 m1 := r0.2 (finModAdd hN x0 r0.1) m1
  eval1 x1 r1 m0 := r1.2 m0 (finModAdd hN x1 r1.1)
  correct x0 x1 r0 r1 hcr := by
    rw [hcr (finModAdd hN x0 r0.1) (finModAdd hN x1 r1.1)]
    rw [finModSub_finModAdd hN x0 r0.1, finModSub_finModAdd hN x1 r1.1]
  sec0 _ x1' r0 m1 _ :=
    let b' := finModSub hN m1 x1'
    let T1' : Fin N -> Fin N -> G :=
      fun u v => AbGroup.sub (f (finModSub hN u r0.1) (finModSub hN v b')) (r0.2 u v)
    Exists.intro (b', T1') (And.intro
      (fun u v => by rw [AbGroup.add_comm, AbGroup.sub_add_cancel])
      (finModAdd_finModSub hN x1' m1))
  sec1 _ x0' r1 m0 _ :=
    let a' := finModSub hN m0 x0'
    let T0' : Fin N -> Fin N -> G :=
      fun u v => AbGroup.sub (f (finModSub hN u a') (finModSub hN v r1.1)) (r1.2 u v)
    Exists.intro (a', T0') (And.intro
      (fun u v => AbGroup.sub_add_cancel _ _)
      (finModAdd_finModSub hN x0' m0))

/-- Exact `O(N^2)`-bit correlated randomness cardinality of OTTT for `f_hn23 N`: `|R0| = N * 2^(2*N^2)`. -/
def otttHN23R0Equiv (N : Nat) :
    Equiv (Prod (Fin N) (Fin N -> Fin N -> Prod Bool Bool)) (Fin (N * (2 ^ (N * N) * 2 ^ (N * N)))) :=
  let eTable : Equiv (Fin N -> Fin N -> Prod Bool Bool)
      (Prod (Fin N -> Fin N -> Bool) (Fin N -> Fin N -> Bool)) :=
    { toFun := fun T => (fun u v => (T u v).1, fun u v => (T u v).2)
      invFun := fun p u v => (p.1 u v, p.2 u v)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eTableFin : Equiv (Fin N -> Fin N -> Prod Bool Bool) (Fin (2 ^ (N * N) * 2 ^ (N * N))) :=
    (eTable.trans (Equiv.prodCongr (finMatrixBoolEquiv N N) (finMatrixBoolEquiv N N))).trans
      (finProdEquiv (2 ^ (N * N)) (2 ^ (N * N)))
  (Equiv.prodCongr (Equiv.refl (Fin N)) eTableFin).trans
    (finProdEquiv N (2 ^ (N * N) * 2 ^ (N * N)))

/-- Combined non-vacuity and asymptotic `Theta(N^2)`-bit tightness theorem for `f_hn23 N`. -/
theorem online_optimal_tightness_bounds (N : Nat) (hN : 1 <= N) :
    2 ^ ((N - 1) ^ 2) <= N * (2 ^ (N * N) * 2 ^ (N * N)) /\
    N * 2 ^ ((N - 1) ^ 2) <= N * (2 ^ (N * N) * 2 ^ (N * N)) := by
  have hlow := corollary11_card_R0 hN (otttOnlineProtocol hN (f_hn23 N)) (otttHN23R0Equiv N)
  have hsharp := corollary11_sharp_card_R0 hN (otttOnlineProtocol hN (f_hn23 N)) (otttHN23R0Equiv N)
  exact And.intro hlow hsharp

end PNP.HiwatashiN23OnlineOptimalLB
