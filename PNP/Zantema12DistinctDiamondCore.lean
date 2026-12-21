/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80AbstractRewritingCore

/-!
# Zantema (2012) Module 1: Distinct-Peak Diamond Property and Lemma 1

This module formalizes the abstract rewriting foundations of Hans Zantema,
*"Strategy Independent Reduction Lengths in Rewriting and Binary Arithmetic"*
(*WRS 2011 / EPTCS* Vol. 82, pp. 69-76, 2012, `doi:10.4204/EPTCS.82.5`,
`arXiv:1204.5545`, Section 2), built strictly over `PNP.Huet80AbstractRewritingCore`
with zero Mathlib imports.

## Contents

1. **Exact-Length Reductions (`StepsN`):**
   - Step-counted reduction `StepsN R n x y`, composition/inversion lemmas,
     correspondence with `RedStar R` and `RedPlus R`, normal-form step collapse,
     `HasNormalFormOfLen`, `WeaklyNormalizing`, and `UniformReductionLength`.
2. **Distinct-Peak Diamond Property (`DistinctDiamond`, Zantema's `WCR^1`) and Lemma 1:**
   - `DistinctDiamond R`: `forall s t u, R s t -> R s u -> Ne t u -> exists w, R t w /\ R u w`.
   - Unlike reflexive-target `Diamond` in `Huet80AbstractRewritingCore` (which omits
     `Ne t u` and therefore fails whenever any one-step reduction reaches a normal
     form), `DistinctDiamond` applies directly to normalizing rewrite relations.
   - **Lemma 1 (Zantema 2012, p. 70):** Proved with an explicit `k = 0 | 1 | k' + 2`
     case split avoiding `Nat` subtraction underflow, establishing exact reduct
     distance `p + q = k`, unique normal forms (`UNR`), confluence (`Confluent`),
     uniform reduction lengths (`UniformReductionLengthAll`), local strong
     normalization (`Acc`), and `WeaklyNormalizing R -> Noetherian R`.
3. **Closed-Subset Restriction Transfer (`RestrictARS`, `ClosedUnder`):**
   - Transfers Lemma 1 to any `R`-invariant predicate `P` (such as reducts of a basic
     term or terms satisfying a structural invariant), supplying the abstract engine
     for Theorem 3 in Module 2.
4. **Separation Witnesses and Sharpness Counterexamples:**
   - General impossibility theorem `huet80_diamond_fails_with_normalForm` plus a
     2-element witness showing `DistinctDiamond` holds where `Huet80.Diamond` fails.
   - A 3-element convergent non-diamond fork witness showing confluence and
     termination alone do not imply uniform reduction lengths.
   - A 2-element cycle-with-exit witness showing `WeaklyNormalizing` without
     `DistinctDiamond` does not imply `Noetherian`.
-/

set_option autoImplicit false

namespace PNP.Zantema12DistinctDiamondCore

open PNP.Huet80AbstractRewritingCore

universe u

/-! ## Section 1: Exact-Length Reductions and Normal-Form Lengths -/

/-- Exact `n`-step reduction relation `x ->^n y` for an abstract reduction system `R`. -/
inductive StepsN {alpha : Type u} (R : ARS alpha) : Nat -> alpha -> alpha -> Prop where
  -- Zero-step reflexivity `x ->^0 x`.
  | zero (x : alpha) : StepsN R 0 x x
  -- One step followed by `n` steps: `x -> y ->^n z`.
  | succ {n : Nat} {x y z : alpha} : R x y -> StepsN R n y z -> StepsN R (n + 1) x z

/-- A single `R`-step forms a 1-step reduction. -/
theorem StepsN.single {alpha : Type u} {R : ARS alpha} {x y : alpha}
    (h : R x y) : StepsN R 1 x y :=
  StepsN.succ h (StepsN.zero y)

/-- Concatenation of `m`-step and `n`-step reductions yields an `(m + n)`-step reduction. -/
theorem StepsN.trans {alpha : Type u} {R : ARS alpha} {m n : Nat} {x y z : alpha}
    (h1 : StepsN R m x y) (h2 : StepsN R n y z) : StepsN R (m + n) x z := by
  induction h1 with
  | zero _ =>
    simpa [Nat.zero_add] using h2
  | succ hstep _ ih =>
    rw [Nat.succ_add]
    exact StepsN.succ hstep (ih h2)

/-- Appending a single step on the right of an `n`-step reduction yields an `(n + 1)`-step reduction. -/
theorem StepsN.tail {alpha : Type u} {R : ARS alpha} {n : Nat} {x y z : alpha}
    (h1 : StepsN R n x y) (h2 : R y z) : StepsN R (n + 1) x z :=
  StepsN.trans h1 (StepsN.single h2)

/-- Inversion of a zero-step reduction: `StepsN R 0 x y` forces `x = y`. -/
theorem StepsN.zero_inv {alpha : Type u} {R : ARS alpha} {x y : alpha}
    (h : StepsN R 0 x y) : x = y := by
  cases h
  rfl

/-- Head inversion of an `(n + 1)`-step reduction. -/
theorem StepsN.succ_inv {alpha : Type u} {R : ARS alpha} {n : Nat} {x z : alpha}
    (h : StepsN R (n + 1) x z) : exists y, R x y /\ StepsN R n y z := by
  cases h with
  | succ hxy hyz => exact Exists.intro _ (And.intro hxy hyz)

/-- Tail inversion of an `(n + 1)`-step reduction. -/
theorem StepsN.tail_inv {alpha : Type u} {R : ARS alpha} {n : Nat} {x z : alpha}
    (h : StepsN R (n + 1) x z) : exists y, StepsN R n x y /\ R y z := by
  induction n generalizing x with
  | zero =>
    cases StepsN.succ_inv h with
    | intro y hy =>
      cases StepsN.zero_inv hy.2
      exact Exists.intro x (And.intro (StepsN.zero x) hy.1)
  | succ k ih =>
    cases StepsN.succ_inv h with
    | intro w hw =>
      cases ih hw.2 with
      | intro y hy =>
        exact Exists.intro y (And.intro (StepsN.succ hw.1 hy.1) hy.2)

/-- Every `n`-step reduction embeds into the reflexive-transitive closure `RedStar R`. -/
theorem StepsN.toRedStar {alpha : Type u} {R : ARS alpha} {n : Nat} {x y : alpha}
    (h : StepsN R n x y) : RedStar R x y := by
  induction h with
  | zero a => exact RedStar.refl a
  | succ hstep _ ih => exact RedStar.head hstep ih

/-- Every `RedStar R` derivation admits an exact step length `n`. -/
theorem RedStar.toStepsN {alpha : Type u} {R : ARS alpha} {x y : alpha}
    (h : RedStar R x y) : exists n, StepsN R n x y := by
  induction h with
  | refl => exact Exists.intro 0 (StepsN.zero x)
  | tail _ hstep ih =>
    cases ih with
    | intro n hn => exact Exists.intro (n + 1) (StepsN.tail hn hstep)

/-- Reflexive-transitive closure coincides with existence of an exact-length reduction. -/
theorem redStar_iff_exists_stepsN {alpha : Type u} {R : ARS alpha} {x y : alpha} :
    RedStar R x y <-> exists n, StepsN R n x y :=
  Iff.intro RedStar.toStepsN (fun h => Exists.elim h (fun _ hn => StepsN.toRedStar hn))

/-- Every `(n + 1)`-step reduction embeds into the transitive closure `RedPlus R`. -/
theorem StepsN.toRedPlus {alpha : Type u} {R : ARS alpha} {n : Nat} {x y : alpha}
    (h : StepsN R (n + 1) x y) : RedPlus R x y := by
  cases StepsN.succ_inv h with
  | intro w hw =>
    exact RedPlus.of_redPlus_trans_redStar (RedPlus.single hw.1) (StepsN.toRedStar hw.2)

/-- Every `RedPlus R` derivation admits a positive step length `n + 1`. -/
theorem RedPlus.toStepsN {alpha : Type u} {R : ARS alpha} {x y : alpha}
    (h : RedPlus R x y) : exists n, StepsN R (n + 1) x y := by
  induction h with
  | single hstep => exact Exists.intro 0 (StepsN.single hstep)
  | tail _ hstep ih =>
    cases ih with
    | intro n hn => exact Exists.intro (n + 1) (StepsN.tail hn hstep)

/-- Monotonicity of `StepsN` under relation inclusion. -/
theorem StepsN.mono {alpha : Type u} {R S : ARS alpha}
    (hsub : forall x y, R x y -> S x y) {n : Nat} {x y : alpha}
    (h : StepsN R n x y) : StepsN S n x y := by
  induction h with
  | zero a => exact StepsN.zero a
  | succ hstep _ ih => exact StepsN.succ (hsub _ _ hstep) ih

/-- Any `n`-step reduction out of a normal form has length `0` and leaves the element fixed. -/
theorem IsNormalForm.stepsN_eq_zero {alpha : Type u} {R : ARS alpha} {x y : alpha} {n : Nat}
    (hnf : IsNormalForm R x) (h : StepsN R n x y) : n = 0 /\ x = y := by
  cases h with
  | zero => exact And.intro rfl rfl
  | succ hstep _ => exact False.elim (hnf _ hstep)

/-- Element `y` is a normal form of `x` reachable in exactly `n` steps under `R`. -/
def HasNormalFormOfLen {alpha : Type u} (R : ARS alpha) (x y : alpha) (n : Nat) : Prop :=
  StepsN R n x y /\ IsNormalForm R y

/-- Dropping the exact length from `HasNormalFormOfLen` recovers `HasNormalForm`. -/
theorem HasNormalFormOfLen.toHasNormalForm {alpha : Type u} {R : ARS alpha}
    {x y : alpha} {n : Nat} (h : HasNormalFormOfLen R x y n) : HasNormalForm R x y :=
  And.intro (StepsN.toRedStar h.1) h.2

/-- Every normal-form derivation admits an exact step length. -/
theorem HasNormalForm.exists_len {alpha : Type u} {R : ARS alpha}
    {x y : alpha} (h : HasNormalForm R x y) : exists n, HasNormalFormOfLen R x y n := by
  cases RedStar.toStepsN h.1 with
  | intro n hn => exact Exists.intro n (And.intro hn h.2)

/-- An ARS is weakly normalizing (`WN`) if every element reduces to at least one normal form. -/
def WeaklyNormalizing {alpha : Type u} (R : ARS alpha) : Prop :=
  forall x, exists y, HasNormalForm R x y

/-- Element `x` has strategy-independent (uniform) reduction length under `R`:
any two reductions from `x` to normal forms take the same number of steps. -/
def UniformReductionLength {alpha : Type u} (R : ARS alpha) (x : alpha) : Prop :=
  forall y1 y2 m n, HasNormalFormOfLen R x y1 m -> HasNormalFormOfLen R x y2 n -> m = n

/-- Global uniform reduction length: every element in `alpha` has uniform reduction length. -/
def UniformReductionLengthAll {alpha : Type u} (R : ARS alpha) : Prop :=
  forall x, UniformReductionLength R x

/-! ## Section 2: Distinct-Peak Diamond Property (`WCR^1`) and Lemma 1 -/

/-- Zantema's diamond property (`WCR^1`, Section 2, p. 70): every divergent one-step peak
`t <- s -> u` with distinct targets `Ne t u` closes in one step to a common reduct `w`.
Unlike `Huet80AbstractRewritingCore.Diamond`, the guard `Ne t u` permits normalizing
relations with one-step reductions to normal forms. -/
def DistinctDiamond {alpha : Type u} (R : ARS alpha) : Prop :=
  forall s t u, R s t -> R s u -> Ne t u -> exists w, R t w /\ R u w

/-- The unconditional `Huet80.Diamond` property implies `DistinctDiamond`. -/
theorem diamond_implies_distinctDiamond {alpha : Type u} {R : ARS alpha}
    (hd : Diamond R) : DistinctDiamond R :=
  fun s t u hst hsu _ => hd s t u hst hsu

/-- Every `DistinctDiamond` ARS is strongly confluent (`StrongConf`). -/
theorem distinctDiamond_implies_strongConf {alpha : Type u} {R : ARS alpha}
    (hd : DistinctDiamond R) : StrongConf R := by
  intro x y z hxy hxz
  cases Classical.em (y = z) with
  | inl heq =>
    subst heq
    exact Exists.intro y (And.intro (RedStar.refl y) (Or.inl rfl))
  | inr hne =>
    cases hd x y z hxy hxz hne with
    | intro w hw =>
      exact Exists.intro w (And.intro (RedStar.single hw.1) (Or.inr hw.2))

/-- Every `DistinctDiamond` ARS is confluent. -/
theorem distinctDiamond_implies_confluent {alpha : Type u} {R : ARS alpha}
    (hd : DistinctDiamond R) : Confluent R :=
  strongConf_implies_confluent (distinctDiamond_implies_strongConf hd)

/-- Every `DistinctDiamond` ARS has unique normal forms with respect to conversion (`UN`). -/
theorem distinctDiamond_implies_un {alpha : Type u} {R : ARS alpha}
    (hd : DistinctDiamond R) : UN R :=
  confluent_implies_un (distinctDiamond_implies_confluent hd)

/-- Every `DistinctDiamond` ARS has unique normal forms with respect to reduction (`UNR`). -/
theorem distinctDiamond_implies_unr {alpha : Type u} {R : ARS alpha}
    (hd : DistinctDiamond R) : UNR R :=
  un_implies_unr (distinctDiamond_implies_un hd)

/-- **Core Claim of Lemma 1 (Zantema 2012, p. 70):**
In an ARS satisfying `DistinctDiamond`, if `t` reaches normal form `n` in `k` steps and
`t` reduces to `u` in `p` steps, then `u` reaches `n` in some `q` steps with `p + q = k`.
The induction explicitly splits `k = 0`, `k = 1`, and `k = k' + 2` so the `k = 1` case
discharges `Ne t1 t2` directly from `IsNormalForm R n` without `Nat` subtraction underflow. -/
theorem lemma1_reduct_distance {alpha : Type u} {R : ARS alpha}
    (hd : DistinctDiamond R) :
    forall k t n, HasNormalFormOfLen R t n k ->
      forall p u, StepsN R p t u -> exists q, StepsN R q u n /\ p + q = k := by
  intro k
  induction k with
  | zero =>
    intro t n hnf p u htu
    have hteq : t = n := StepsN.zero_inv hnf.1
    subst hteq
    have hzero := IsNormalForm.stepsN_eq_zero hnf.2 htu
    have hp0 : p = 0 := hzero.1
    have htu_eq : t = u := hzero.2
    subst hp0
    subst htu_eq
    exact Exists.intro 0 (And.intro (StepsN.zero t) rfl)
  | succ k' ih =>
    intro t n hnf p u htu
    cases StepsN.succ_inv hnf.1 with
    | intro t1 ht1 =>
      cases p with
      | zero =>
        have htu_eq : t = u := StepsN.zero_inv htu
        subst htu_eq
        exact Exists.intro (k' + 1) (And.intro (StepsN.succ ht1.1 ht1.2) (Nat.zero_add _))
      | succ p' =>
        cases StepsN.succ_inv htu with
        | intro t2 ht2 =>
          cases Classical.em (t1 = t2) with
          | inl heq =>
            subst heq
            cases ih t1 n (And.intro ht1.2 hnf.2) p' u ht2.2 with
            | intro q hq =>
              exact Exists.intro q (And.intro hq.1 (by omega))
          | inr hne =>
            cases hd t t1 t2 ht1.1 ht2.1 hne with
            | intro v hv =>
              cases k' with
              | zero =>
                have ht1_eq : t1 = n := StepsN.zero_inv ht1.2
                subst ht1_eq
                exact False.elim (hnf.2 v hv.1)
              | succ k'' =>
                cases ih t1 n (And.intro ht1.2 hnf.2) 1 v (StepsN.single hv.1) with
                | intro q1 hq1 =>
                  have hq1_eq : q1 = k'' := by omega
                  have hvn : StepsN R k'' v n := by
                    rw [<- hq1_eq]
                    exact hq1.1
                  have ht2n : StepsN R (k'' + 1) t2 n := StepsN.succ hv.2 hvn
                  cases ih t2 n (And.intro ht2n hnf.2) p' u ht2.2 with
                  | intro q hq =>
                    exact Exists.intro q (And.intro hq.1 (by omega))

/-- Under `DistinctDiamond`, every reduct `u` of `t` retains the same normal form `n`. -/
theorem lemma1_reduct_hasNormalForm {alpha : Type u} {R : ARS alpha}
    (hd : DistinctDiamond R) {t n u : alpha}
    (hnf : HasNormalForm R t n) (htu : RedStar R t u) : HasNormalForm R u n := by
  cases HasNormalForm.exists_len hnf with
  | intro k hk =>
    cases RedStar.toStepsN htu with
    | intro p hp =>
      cases lemma1_reduct_distance hd k t n hk p u hp with
      | intro q hq =>
        exact And.intro (StepsN.toRedStar hq.1) hnf.2

/-- Under `DistinctDiamond`, no reduction from `t` can exceed the length `k` of a normal-form
reduction of `t`. -/
theorem lemma1_step_len_le {alpha : Type u} {R : ARS alpha}
    (hd : DistinctDiamond R) {t n u : alpha} {k p : Nat}
    (hnf : HasNormalFormOfLen R t n k) (htu : StepsN R p t u) : p <= k := by
  cases lemma1_reduct_distance hd k t n hnf p u htu with
  | intro q hq => omega

/-- **Lemma 1 (Exact Normal-Form Equality and Length Uniqueness):**
In a `DistinctDiamond` ARS, any two normal-form reductions of `t` reach the same normal
form in the exact same number of steps. -/
theorem lemma1_same_length {alpha : Type u} {R : ARS alpha}
    (hd : DistinctDiamond R) {t n1 n2 : alpha} {k1 k2 : Nat}
    (h1 : HasNormalFormOfLen R t n1 k1) (h2 : HasNormalFormOfLen R t n2 k2) :
    n1 = n2 /\ k1 = k2 := by
  cases lemma1_reduct_distance hd k1 t n1 h1 k2 n2 h2.1 with
  | intro q hq =>
    have hzero := IsNormalForm.stepsN_eq_zero h2.2 hq.1
    exact And.intro hzero.2.symm (by omega)

/-- **Lemma 1 (Global Uniform Reduction Length):**
Every element in a `DistinctDiamond` ARS has strategy-independent reduction length. -/
theorem lemma1_uniform_reduction_length {alpha : Type u} {R : ARS alpha}
    (hd : DistinctDiamond R) : UniformReductionLengthAll R :=
  fun _ _ _ _ _ h1 h2 => (lemma1_same_length hd h1 h2).2

/-- **Lemma 1 (Local Strong Normalization):**
In a `DistinctDiamond` ARS, any element possessing a normal form is strongly normalizing
(`Acc (fun y x => R x y) t`). -/
theorem lemma1_local_noetherian {alpha : Type u} {R : ARS alpha}
    (hd : DistinctDiamond R) :
    forall k t n, HasNormalFormOfLen R t n k -> Acc (fun y x => R x y) t := by
  intro k
  induction k with
  | zero =>
    intro t n hnf
    have hteq : t = n := StepsN.zero_inv hnf.1
    subst hteq
    exact Acc.intro t (fun u htu => False.elim (hnf.2 u htu))
  | succ k' ih =>
    intro t n hnf
    refine Acc.intro t (fun u htu => ?_)
    cases lemma1_reduct_distance hd (k' + 1) t n hnf 1 u (StepsN.single htu) with
    | intro q hq =>
      have hq_eq : q = k' := by omega
      have hqn : StepsN R k' u n := by
        rw [<- hq_eq]
        exact hq.1
      exact ih u n (And.intro hqn hnf.2)

/-- Under `DistinctDiamond`, weak normalization implies strong normalization (`WN -> SN`). -/
theorem lemma1_wn_implies_noetherian {alpha : Type u} {R : ARS alpha}
    (hd : DistinctDiamond R) (hwn : WeaklyNormalizing R) : Noetherian R := by
  refine WellFounded.intro (fun x => ?_)
  cases hwn x with
  | intro n hnf =>
    cases HasNormalForm.exists_len hnf with
    | intro k hk => exact lemma1_local_noetherian hd k x n hk

/-- Under `DistinctDiamond`, weak normalization implies full convergence. -/
theorem lemma1_wn_implies_convergent {alpha : Type u} {R : ARS alpha}
    (hd : DistinctDiamond R) (hwn : WeaklyNormalizing R) : Convergent R :=
  And.intro (lemma1_wn_implies_noetherian hd hwn) (distinctDiamond_implies_confluent hd)

/-- **Bundled Lemma 1 (Zantema 2012, Section 2, p. 70):**
Combines unique normal forms (`UNR`), confluence (`Confluent`), uniform reduction lengths
(`UniformReductionLengthAll`), and `WN -> SN` for any `DistinctDiamond` ARS. -/
theorem lemma1_zantema12 {alpha : Type u} {R : ARS alpha}
    (hd : DistinctDiamond R) :
    UNR R /\ Confluent R /\ UniformReductionLengthAll R /\
      (WeaklyNormalizing R -> Noetherian R) :=
  And.intro (distinctDiamond_implies_unr hd)
    (And.intro (distinctDiamond_implies_confluent hd)
      (And.intro (lemma1_uniform_reduction_length hd)
        (lemma1_wn_implies_noetherian hd)))

/-! ## Section 3: Closed-Subset Restriction Transfer -/

/-- A predicate `P : alpha -> Prop` is closed under `R` if `R`-steps preserve `P`. -/
def ClosedUnder {alpha : Type u} (R : ARS alpha) (P : alpha -> Prop) : Prop :=
  forall x y, P x -> R x y -> P y

/-- Restriction of an ARS `R` to the subtype `{ x : alpha // P x }`. -/
def RestrictARS {alpha : Type u} (R : ARS alpha) (P : alpha -> Prop) :
    ARS { x : alpha // P x } :=
  fun a b => R a.1 b.1

/-- An `R`-closed predicate is preserved by `StepsN R`. -/
theorem ClosedUnder.stepsN {alpha : Type u} {R : ARS alpha} {P : alpha -> Prop}
    (hclosed : ClosedUnder R P) {n : Nat} {x y : alpha}
    (hx : P x) (h : StepsN R n x y) : P y := by
  induction h with
  | zero _ => exact hx
  | succ hstep _ ih => exact ih (hclosed _ _ hx hstep)

/-- An `R`-closed predicate is preserved by `RedStar R`. -/
theorem ClosedUnder.redStar {alpha : Type u} {R : ARS alpha} {P : alpha -> Prop}
    (hclosed : ClosedUnder R P) {x y : alpha}
    (hx : P x) (h : RedStar R x y) : P y := by
  cases RedStar.toStepsN h with
  | intro n hn => exact hclosed.stepsN hx hn

/-- `StepsN` in `RestrictARS R P` agrees with `StepsN` in `R` when `P` is `R`-closed. -/
theorem ClosedUnder.stepsN_restrict_iff {alpha : Type u} {R : ARS alpha} {P : alpha -> Prop}
    (hclosed : ClosedUnder R P) {n : Nat} (a b : { x : alpha // P x }) :
    StepsN (RestrictARS R P) n a b <-> StepsN R n a.1 b.1 := by
  refine Iff.intro ?_ ?_
  . intro h
    induction h with
    | zero _ => exact StepsN.zero _
    | succ hstep _ ih => exact StepsN.succ hstep ih
  . intro h
    induction n generalizing a with
    | zero =>
      have heq : a.1 = b.1 := StepsN.zero_inv h
      cases a; cases b; dsimp at heq; subst heq
      exact StepsN.zero _
    | succ k ih =>
      cases StepsN.succ_inv h with
      | intro y hy =>
        have hyP : P y := hclosed a.1 y a.2 hy.1
        have hstep : RestrictARS R P a (Subtype.mk y hyP) := hy.1
        exact StepsN.succ hstep (ih (Subtype.mk y hyP) hy.2)

/-- `RedStar` in `RestrictARS R P` agrees with `RedStar` in `R` when `P` is `R`-closed. -/
theorem ClosedUnder.redStar_restrict_iff {alpha : Type u} {R : ARS alpha} {P : alpha -> Prop}
    (hclosed : ClosedUnder R P) (a b : { x : alpha // P x }) :
    RedStar (RestrictARS R P) a b <-> RedStar R a.1 b.1 := by
  rw [redStar_iff_exists_stepsN, redStar_iff_exists_stepsN]
  refine Iff.intro ?_ ?_
  . intro h
    cases h with
    | intro n hn => exact Exists.intro n ((hclosed.stepsN_restrict_iff a b).mp hn)
  . intro h
    cases h with
    | intro n hn => exact Exists.intro n ((hclosed.stepsN_restrict_iff a b).mpr hn)

/-- Normal forms in `RestrictARS R P` agree with normal forms in `R` when `P` is `R`-closed. -/
theorem ClosedUnder.isNormalForm_restrict_iff {alpha : Type u} {R : ARS alpha} {P : alpha -> Prop}
    (hclosed : ClosedUnder R P) (a : { x : alpha // P x }) :
    IsNormalForm (RestrictARS R P) a <-> IsNormalForm R a.1 := by
  refine Iff.intro ?_ ?_
  . intro hnf y hay
    exact hnf (Subtype.mk y (hclosed a.1 y a.2 hay)) hay
  . intro hnf b hab
    exact hnf b.1 hab

/-- `HasNormalFormOfLen` in `RestrictARS R P` agrees with `R` when `P` is `R`-closed. -/
theorem ClosedUnder.hasNormalFormOfLen_restrict_iff {alpha : Type u} {R : ARS alpha}
    {P : alpha -> Prop} (hclosed : ClosedUnder R P)
    (a b : { x : alpha // P x }) (n : Nat) :
    HasNormalFormOfLen (RestrictARS R P) a b n <-> HasNormalFormOfLen R a.1 b.1 n :=
  Iff.intro
    (fun h => And.intro ((hclosed.stepsN_restrict_iff a b).mp h.1)
      ((hclosed.isNormalForm_restrict_iff b).mp h.2))
    (fun h => And.intro ((hclosed.stepsN_restrict_iff a b).mpr h.1)
      ((hclosed.isNormalForm_restrict_iff b).mpr h.2))

/-- Characterization of `DistinctDiamond` on `RestrictARS R P` when `P` is `R`-closed. -/
theorem ClosedUnder.distinctDiamond_restrict_iff {alpha : Type u} {R : ARS alpha}
    {P : alpha -> Prop} (hclosed : ClosedUnder R P) :
    DistinctDiamond (RestrictARS R P) <->
      forall s t u, P s -> R s t -> R s u -> Ne t u -> exists w, R t w /\ R u w := by
  refine Iff.intro ?_ ?_
  . intro hd s t u hs hst hsu hne
    have ht : P t := hclosed s t hs hst
    have hu : P u := hclosed s u hs hsu
    have hne_sub : Ne (Subtype.mk t ht) (Subtype.mk u hu) := fun h => hne (congrArg Subtype.val h)
    cases hd (Subtype.mk s hs) (Subtype.mk t ht) (Subtype.mk u hu) hst hsu hne_sub with
    | intro w hw => exact Exists.intro w.1 (And.intro hw.1 hw.2)
  . intro hd a b c hab hac hne
    have hne_val : Ne b.1 c.1 := fun h => hne (Subtype.ext h)
    cases hd a.1 b.1 c.1 a.2 hab hac hne_val with
    | intro w hw =>
      exact Exists.intro (Subtype.mk w (hclosed b.1 w b.2 hw.1)) (And.intro hw.1 hw.2)

/-- **Closed-Subset Transfer of Lemma 1 (Exact Distance, Unique NF, Uniform Length, Local SN):**
If `P` is `R`-closed and `R` satisfies `DistinctDiamond` on all `P`-elements, then every
`x` with `P x` has unique normal forms, exact reduct distances, uniform reduction length,
and local strong normalization whenever a normal form exists. -/
theorem lemma1_on_closed_subset {alpha : Type u} {R : ARS alpha} {P : alpha -> Prop}
    (hclosed : ClosedUnder R P)
    (hd : forall s t u, P s -> R s t -> R s u -> Ne t u -> exists w, R t w /\ R u w) :
    forall x, P x ->
      (forall n1 n2 k1 k2,
        HasNormalFormOfLen R x n1 k1 -> HasNormalFormOfLen R x n2 k2 -> n1 = n2 /\ k1 = k2) /\
      (forall n k, HasNormalFormOfLen R x n k ->
        (forall p u, StepsN R p x u -> exists q, StepsN R q u n /\ p + q = k) /\
        Acc (fun b a => R a b) x) := by
  have hd_sub : DistinctDiamond (RestrictARS R P) :=
    (hclosed.distinctDiamond_restrict_iff).mpr hd
  intro x hx
  refine And.intro ?_ ?_
  . intro n1 n2 k1 k2 h1 h2
    have hn1 : P n1 := hclosed.stepsN hx h1.1
    have hn2 : P n2 := hclosed.stepsN hx h2.1
    have h1' : HasNormalFormOfLen (RestrictARS R P) (Subtype.mk x hx) (Subtype.mk n1 hn1) k1 :=
      (hclosed.hasNormalFormOfLen_restrict_iff _ _ _).mpr h1
    have h2' : HasNormalFormOfLen (RestrictARS R P) (Subtype.mk x hx) (Subtype.mk n2 hn2) k2 :=
      (hclosed.hasNormalFormOfLen_restrict_iff _ _ _).mpr h2
    have hsame := lemma1_same_length hd_sub h1' h2'
    exact And.intro (congrArg Subtype.val hsame.1) hsame.2
  . intro n k hnf
    have hn : P n := hclosed.stepsN hx hnf.1
    have hnf' : HasNormalFormOfLen (RestrictARS R P) (Subtype.mk x hx) (Subtype.mk n hn) k :=
      (hclosed.hasNormalFormOfLen_restrict_iff _ _ _).mpr hnf
    refine And.intro ?_ ?_
    . intro p u hxu
      have hu : P u := hclosed.stepsN hx hxu
      have hxu' : StepsN (RestrictARS R P) p (Subtype.mk x hx) (Subtype.mk u hu) :=
        (hclosed.stepsN_restrict_iff _ _).mpr hxu
      cases lemma1_reduct_distance hd_sub k (Subtype.mk x hx) (Subtype.mk n hn) hnf'
        p (Subtype.mk u hu) hxu' with
      | intro q hq =>
        exact Exists.intro q (And.intro ((hclosed.stepsN_restrict_iff _ _).mp hq.1) hq.2)
    . have hacc_sub : Acc (fun b a => RestrictARS R P a b) (Subtype.mk x hx) :=
        lemma1_local_noetherian hd_sub k (Subtype.mk x hx) (Subtype.mk n hn) hnf'
      have hlift : forall a : { z : alpha // P z },
          Acc (fun b c => RestrictARS R P c b) a -> Acc (fun b c => R c b) a.1 := by
        intro a ha
        induction ha with
        | intro a' _ ih =>
          refine Acc.intro a'.1 (fun b hab => ?_)
          exact ih (Subtype.mk b (hclosed a'.1 b a'.2 hab)) hab
      exact hlift (Subtype.mk x hx) hacc_sub

/-- The collection of reducts `{ u | RedStar R t u }` of any element `t` is closed under `R`. -/
theorem closedUnder_redStar {alpha : Type u} (R : ARS alpha) (t : alpha) :
    ClosedUnder R (RedStar R t) :=
  fun _ _ htu huv => RedStar.tail htu huv

/-- **Reduct-Subset Corollary of Lemma 1 (Direct Engine of Zantema's Theorem 3):**
If `R` satisfies `DistinctDiamond` on all reducts of `t`, then any two normal-form
reductions of `t` reach the same normal form in the exact same number of steps. -/
theorem lemma1_on_reducts {alpha : Type u} {R : ARS alpha} {t : alpha}
    (hd : forall s u v, RedStar R t s -> R s u -> R s v -> Ne u v ->
      exists w, R u w /\ R v w) :
    forall n1 n2 k1 k2,
      HasNormalFormOfLen R t n1 k1 -> HasNormalFormOfLen R t n2 k2 -> n1 = n2 /\ k1 = k2 :=
  (lemma1_on_closed_subset (closedUnder_redStar R t) hd t (RedStar.refl t)).1

/-! ## Section 4: Separation Witnesses and Sharpness Counterexamples -/

/-- **Impossibility of Reflexive-Target `Diamond` on Any Normalizing Step:**
No ARS containing a one-step reduction `R s nf` to a normal form `nf` can satisfy
`Huet80AbstractRewritingCore.Diamond R` (because the trivial peak `nf <- s -> nf` would
demand a step leaving `nf`). This motivates Zantema's distinct-peak `DistinctDiamond`. -/
theorem huet80_diamond_fails_with_normalForm {alpha : Type u} {R : ARS alpha}
    {s nf : alpha} (hstep : R s nf) (hnf : IsNormalForm R nf) : Not (Diamond R) := by
  intro hd
  cases hd s nf nf hstep hstep with
  | intro w hw => exact hnf w hw.1

/-- Carrier for the 2-element one-step ARS `a -> b` separating `DistinctDiamond`
from `Huet80AbstractRewritingCore.Diamond`. -/
inductive TwoStepElem : Type where
  -- Reducible source element `a`.
  | a : TwoStepElem
  -- Normal-form target element `b`.
  | b : TwoStepElem
  deriving DecidableEq

/-- Single-edge ARS `a -> b` on `TwoStepElem`. -/
inductive TwoStepARS : ARS TwoStepElem where
  -- The sole reduction step `a -> b`.
  | ab : TwoStepARS .a .b

/-- `TwoStepARS` satisfies `DistinctDiamond`, fails `Huet80.Diamond`, and terminates
from `a` at normal form `b` in 1 step. -/
theorem twoStep_separates_distinctDiamond_from_huet80_diamond :
    DistinctDiamond TwoStepARS /\ Not (Diamond TwoStepARS) /\
      HasNormalFormOfLen TwoStepARS .a .b 1 := by
  have hnf_b : IsNormalForm TwoStepARS .b := fun _ h => nomatch h
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro s t u hst hsu hne
    cases hst
    cases hsu
    exact False.elim (hne rfl)
  . exact huet80_diamond_fails_with_normalForm TwoStepARS.ab hnf_b
  . exact And.intro (StepsN.single TwoStepARS.ab) hnf_b

/-- Carrier for the 3-element convergent triangle ARS (`a -> b -> c`, `a -> c`) showing
that confluence and termination do not imply `DistinctDiamond` or uniform reduction lengths. -/
inductive ForkElem : Type where
  -- Start element `a`.
  | a : ForkElem
  -- Intermediate element `b`.
  | b : ForkElem
  -- Unique normal form `c`.
  | c : ForkElem
  deriving DecidableEq

/-- Triangle ARS `a -> b`, `b -> c`, `a -> c` on `ForkElem`. -/
inductive ForkARS : ARS ForkElem where
  -- Step `a -> b`.
  | ab : ForkARS .a .b
  -- Step `b -> c`.
  | bc : ForkARS .b .c
  -- Direct shortcut step `a -> c`.
  | ac : ForkARS .a .c

/-- `ForkARS` is convergent (`Noetherian` and `Confluent`), yet admits normal-form
reductions from `a` to `c` of lengths 1 and 2, failing `UniformReductionLength` and
`DistinctDiamond`. -/
theorem fork_convergent_not_uniform :
    Convergent ForkARS /\
      HasNormalFormOfLen ForkARS .a .c 1 /\
      HasNormalFormOfLen ForkARS .a .c 2 /\
      Not (UniformReductionLength ForkARS .a) /\
      Not (DistinctDiamond ForkARS) := by
  have hnf_c : IsNormalForm ForkARS .c := fun _ h => nomatch h
  have hnoeth : Noetherian ForkARS := by
    refine noetherian_of_measure (fun x => match x with | .a => 2 | .b => 1 | .c => 0) ?_
    intro x y hxy
    cases hxy <;> decide
  have hwcr : WCR ForkARS := by
    intro x y z hxy hxz
    cases hxy with
    | ab =>
      cases hxz with
      | ab => exact Joinable.refl ForkElem.b
      | ac =>
        exact Exists.intro ForkElem.c
          (And.intro (RedStar.single ForkARS.bc) (RedStar.refl ForkElem.c))
    | bc =>
      cases hxz with
      | bc => exact Joinable.refl ForkElem.c
    | ac =>
      cases hxz with
      | ab =>
        exact Exists.intro ForkElem.c
          (And.intro (RedStar.refl ForkElem.c) (RedStar.single ForkARS.bc))
      | ac => exact Joinable.refl ForkElem.c
  have hconf : Confluent ForkARS := huet80_newman_lemma hnoeth hwcr
  have h1 : HasNormalFormOfLen ForkARS .a .c 1 :=
    And.intro (StepsN.single ForkARS.ac) hnf_c
  have h2 : HasNormalFormOfLen ForkARS .a .c 2 :=
    And.intro (StepsN.succ ForkARS.ab (StepsN.single ForkARS.bc)) hnf_c
  have hnot_unif : Not (UniformReductionLength ForkARS .a) := by
    intro hunif
    have h12 : 1 = 2 := hunif .c .c 1 2 h1 h2
    omega
  have hnot_dd : Not (DistinctDiamond ForkARS) :=
    fun hd => hnot_unif (lemma1_uniform_reduction_length hd .a)
  exact And.intro (And.intro hnoeth hconf)
    (And.intro h1 (And.intro h2 (And.intro hnot_unif hnot_dd)))

/-- Carrier for the 2-element cycle-with-exit ARS (`a -> a`, `a -> b`) showing
that `WeaklyNormalizing` alone does not imply `Noetherian` without `DistinctDiamond`. -/
inductive CycleExitElem : Type where
  -- Self-looping element `a`.
  | a : CycleExitElem
  -- Normal-form exit element `b`.
  | b : CycleExitElem
  deriving DecidableEq

/-- Cycle-with-exit ARS `a -> a` and `a -> b` on `CycleExitElem`. -/
inductive CycleExitARS : ARS CycleExitElem where
  -- Self-loop `a -> a`.
  | aa : CycleExitARS .a .a
  -- Exit step `a -> b`.
  | ab : CycleExitARS .a .b

/-- `CycleExitARS` is weakly normalizing and confluent, yet neither `Noetherian` nor
`DistinctDiamond`, demonstrating sharpness of `DistinctDiamond` in `WN -> SN`. -/
theorem cycleExit_wn_not_noetherian :
    WeaklyNormalizing CycleExitARS /\ Not (Noetherian CycleExitARS) /\
      Not (DistinctDiamond CycleExitARS) := by
  have hnf_b : IsNormalForm CycleExitARS .b := fun _ h => nomatch h
  have hwn : WeaklyNormalizing CycleExitARS := by
    intro x
    cases x with
    | a =>
      exact Exists.intro CycleExitElem.b (And.intro (RedStar.single CycleExitARS.ab) hnf_b)
    | b =>
      exact Exists.intro CycleExitElem.b (And.intro (RedStar.refl CycleExitElem.b) hnf_b)
  have hnot_noeth : Not (Noetherian CycleExitARS) := by
    intro hnoeth
    apply noetherian_no_infinite_seq hnoeth
    exact Exists.intro (fun _ => CycleExitElem.a) (fun _ => CycleExitARS.aa)
  have hnot_dd : Not (DistinctDiamond CycleExitARS) :=
    fun hd => hnot_noeth (lemma1_wn_implies_noetherian hd hwn)
  exact And.intro hwn (And.intro hnot_noeth hnot_dd)

end PNP.Zantema12DistinctDiamondCore
