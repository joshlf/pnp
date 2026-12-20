/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AlmagorBHT20DetOCNCore

/-!
# Unambiguous One-Counter Net Universality Problems

This module formalizes Section 6 (`Lemmas 29, 30, 32, 33, 35` and `Theorems 31, 34, 36`) of:

- Shaull Almagor, Udi Boker, Piotr Hofman, and Patrick Totzke,
  *"Parametrized Universality Problems for One-Counter Nets"*,
  *31st International Conference on Concurrency Theory (CONCUR 2020)*,
  LIPIcs Vol. 171, Article 47 (`doi:10.4230/LIPIcs.CONCUR.2020.47`, full version `arXiv:2005.03435v2`).

## Main Components

1. **Pure-Integer Linear Dependence and Colcombet's Unary UFA Bound (`Lemma 29`):**
   - Self-contained fraction-free Gaussian elimination over `Int` proving that any list of more than
     `n` vectors in `Fin n -> Int` admits a non-trivial integer linear dependence
     (`exists_int_lin_dep_list`).
   - Matrix-recurrence universality lemma (`colcombet_matrix_all_one`) yielding Colcombet's exact
     `0 <= k <= |Q|` universality bound for both unary unambiguous `RS59NFA`s
     (`lem29_unary_ufa_univ_iff`) and underlying unambiguous unary one-counter nets
     (`lem29_unary_ocn_underlying_univ_iff`), together with a `1`-state sharpness witness
     (`lem29_unary_ufa_sharpness`).
2. **Unique Positive Simple Cycle and Unary UOCN Universality (`Lemma 30`, `Theorem 31`):**
   - Repaired single-loop decomposition (`lem30_unamb_single_positive_cycle`) fixing both the
     published exponent mismatch (`pi_4^(|pi_2| + 1)` rather than `pi_4^|pi_2|`, witnessed by
     `lem30_published_exponent_length_refutation`) and the equal-run commutation case via rotation
     uniqueness of simple cycles (`simpleCycle_eq_of_repeat_eq`).
   - Capped finite-state UFA reduction `capUFA` with repaired threshold
     `unambCapBound A c0 = c0 + 2 * |Q| * ||delta||`, proving language equivalence, unambiguity,
     and the Colcombet-bounded universality theorem (`thm31_unary_unamb_univ_iff`), paired with a
     `2`-state refutation of the published `B_0 = |Q| * ||delta||` threshold
     (`thm31_published_B0_refutation`).
3. **Structural Unambiguity and Initial-Value Universality (`Lemmas 32, 33`, `Theorem 34`):**
   - Exact equivalence between structural unambiguity and unambiguity of the underlying finite
     automaton (`lem32_structural_unamb_iff_underlying`).
   - Characterization of initial-value universality for trim structurally unambiguous OCNs via
     `CondAutUniversal /\ CondNNSimpleCycles` using the repaired lifting counter
     `c_1 = c_0 + (|pi_1| + k * |pi_2| + |pi_3|) * ||delta||` (`lem33_struct_unamb_init_univ_char`),
     with explicit negative controls when trimness is omitted (`lem33_untrimmed_refutation`) and
     for the published `c_0 + k * |pi_2| * ||delta||` counter (`lem33_published_c1_refutation`).
   - Combined algorithmic characterization (`thm34_struct_unamb_init_univ_decision`).
4. **Bounded Universality for Unambiguous OCNs (`Lemma 35`, `Theorem 36`):**
   - Absence of positive cycles on accepting runs of bounded-universal unambiguous OCNs
     (`lem35_unamb_bounded_univ_no_pos_cycle`).
   - Exact reduction to the `|Q| * (c_0 + |Q| * ||delta|| + 1)`-state bounded UFA `boundedUFA`
     over general alphabets (`thm36_unamb_bounded_univ_char`) and singleton alphabets via
     Colcombet's bound (`thm36_unary_unamb_bounded_univ_iff`).
-/

set_option autoImplicit false

namespace PNP.AlmagorBHT20UnambOCNCore

open PNP.Almagor24CounterNetDimensionCore
open PNP.AlmagorBHT20ParamOCNCore hiding ite_eq_left ite_eq_right
open PNP.AlmagorBHT20UnaryLinearFormsCore
open PNP.AlmagorBHT20DetOCNCore
open PNP.RS59FiniteAutomataCore

/-! ## Section 1: Pure-Integer Linear Dependence and Colcombet's Unary UFA Bound (Lemma 29) -/

/-- Coordinatewise integer linear combination of a list of vectors in `Fin n -> Int`. -/
def dotVec {n : Nat} : List Int -> List (Fin n -> Int) -> Fin n -> Int
  | [], _, _ => 0
  | _, [], _ => 0
  | c :: cs, v :: vs, j => c * v j + dotVec cs vs j

private theorem dotVec_append {n : Nat} :
    forall (cs1 cs2 : List Int) (vs1 vs2 : List (Fin n -> Int)) (j : Fin n),
      cs1.length = vs1.length ->
      dotVec (cs1 ++ cs2) (vs1 ++ vs2) j = dotVec cs1 vs1 j + dotVec cs2 vs2 j := by
  intro cs1
  induction cs1 with
  | nil =>
    intro cs2 vs1 vs2 j hlen
    cases vs1 with
    | nil => simp [dotVec]
    | cons _ _ => simp at hlen
  | cons c cs1 ih =>
    intro cs2 vs1 vs2 j hlen
    cases vs1 with
    | nil => simp at hlen
    | cons v vs1 =>
      simp only [List.length_cons] at hlen
      simp only [List.cons_append, dotVec, ih cs2 vs1 vs2 j (by omega)]
      omega

private theorem dotVec_map_scale {n : Nat} (s : Int) :
    forall (cs : List Int) (vs : List (Fin n -> Int)) (j : Fin n),
      dotVec (cs.map (fun d => s * d)) vs j = s * dotVec cs vs j := by
  intro cs
  induction cs with
  | nil =>
    intro vs j
    cases vs <;> simp [dotVec]
  | cons c cs ih =>
    intro vs j
    cases vs with
    | nil => simp [dotVec]
    | cons v vs =>
      simp only [List.map_cons, dotVec, ih vs j, Int.mul_add, Int.mul_assoc]

private theorem dotVec_zero_of_all_zero {n : Nat} :
    forall (cs : List Int) (vs : List (Fin n -> Int)) (j : Fin n),
      (forall v, Membership.mem vs v -> v j = 0) -> dotVec cs vs j = 0 := by
  intro cs
  induction cs with
  | nil => intro _ _ _; rfl
  | cons c cs ih =>
    intro vs j hall
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [dotVec, hall v List.mem_cons_self, Int.mul_zero, Int.zero_add]
      exact ih vs j (fun u hu => hall u (List.mem_cons_of_mem _ hu))

private theorem dotVec_tail_map {n : Nat} :
    forall (cs : List Int) (vs : List (Fin (n + 1) -> Int)) (j : Fin n),
      dotVec cs (vs.map (fun v k => v k.succ)) j = dotVec cs vs j.succ := by
  intro cs
  induction cs with
  | nil => intro vs j; cases vs <;> rfl
  | cons c cs ih =>
    intro vs j
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [List.map_cons, dotVec, ih vs j]

private theorem dotVec_elim {n : Nat} (p : Fin (n + 1) -> Int) :
    forall (ds : List Int) (vs : List (Fin (n + 1) -> Int)) (j : Fin n),
      dotVec ds (vs.map (fun u k => p (Fin.mk 0 (Nat.zero_lt_succ n)) * u k.succ -
        u (Fin.mk 0 (Nat.zero_lt_succ n)) * p k.succ)) j =
      p (Fin.mk 0 (Nat.zero_lt_succ n)) * dotVec ds vs j.succ -
        dotVec ds vs (Fin.mk 0 (Nat.zero_lt_succ n)) * p j.succ := by
  intro ds
  induction ds with
  | nil =>
    intro vs j
    cases vs <;> simp [dotVec]
  | cons d ds ih =>
    intro vs j
    cases vs with
    | nil => simp [dotVec]
    | cons v vs =>
      simp only [List.map_cons, dotVec, ih vs j]
      have h1 : d * (p (Fin.mk 0 (Nat.zero_lt_succ n)) * v j.succ -
          v (Fin.mk 0 (Nat.zero_lt_succ n)) * p j.succ) =
          p (Fin.mk 0 (Nat.zero_lt_succ n)) * (d * v j.succ) -
          (d * v (Fin.mk 0 (Nat.zero_lt_succ n))) * p j.succ := by
        rw [Int.mul_sub, Int.mul_left_comm d (p _) (v _), Int.mul_assoc d (v _) (p _)]
      rw [h1, Int.mul_add, Int.add_mul]
      omega

/-- **Pure-Integer Linear Dependence (Fraction-Free Gaussian Elimination):**
Any list `vs` of strictly more than `n` integer vectors in `Fin n -> Int` admits a non-zero
list of integer coefficients `cs` of the same length whose linear combination is identically zero. -/
theorem exists_int_lin_dep_list (n : Nat) :
    forall (vs : List (Fin n -> Int)), n < vs.length ->
      Exists fun cs : List Int =>
        cs.length = vs.length /\
        (Exists fun c : Int => Membership.mem cs c /\ Not (c = 0)) /\
        (forall j : Fin n, dotVec cs vs j = 0) := by
  induction n with
  | zero =>
    intro vs hlen
    cases vs with
    | nil => simp at hlen
    | cons v rest =>
      refine Exists.intro (1 :: List.replicate rest.length 0)
        (And.intro (by simp) (And.intro (Exists.intro 1 (And.intro List.mem_cons_self (by omega))) ?_))
      intro j
      exact Fin.elim0 j
  | succ n ih =>
    intro vs hlen
    let z0 : Fin (n + 1) := Fin.mk 0 (Nat.zero_lt_succ n)
    by_cases hall0 : forall v, Membership.mem vs v -> v z0 = 0
    . let vs' : List (Fin n -> Int) := vs.map (fun v k => v k.succ)
      have hlen' : n < vs'.length := by simp only [vs', List.length_map]; omega
      cases ih vs' hlen' with | intro cs hcs =>
        refine Exists.intro cs (And.intro (by simpa [vs'] using hcs.1) (And.intro hcs.2.1 ?_))
        intro j
        cases j using Fin.cases with
        | zero => exact dotVec_zero_of_all_zero cs vs z0 hall0
        | succ k =>
          have h0 := hcs.2.2 k
          rw [dotVec_tail_map] at h0
          exact h0
    . have hexNZ : Exists fun v => Membership.mem vs v /\ Not (v z0 = 0) := by
        apply Classical.byContradiction
        intro hno
        apply hall0
        intro v hv
        apply Classical.byContradiction
        intro hne
        exact hno (Exists.intro v (And.intro hv hne))
      cases hexNZ with | intro p hp =>
        cases List.mem_iff_append.mp hp.1 with | intro pre hpre =>
          cases hpre with | intro suf hsuf =>
            let rest := pre ++ suf
            let elim : (Fin (n + 1) -> Int) -> (Fin n -> Int) :=
              fun u k => p z0 * u k.succ - u z0 * p k.succ
            let rest' := rest.map elim
            have hrestLen : rest.length + 1 = vs.length := by
              rw [hsuf]; simp only [rest, List.length_append, List.length_cons]; omega
            have hlen' : n < rest'.length := by simp only [rest', List.length_map]; omega
            cases ih rest' hlen' with | intro ds hds =>
              have hdsLen : ds.length = pre.length + suf.length := by
                have h1 := hds.1
                simp only [rest', rest, List.length_map, List.length_append] at h1
                exact h1
              let ds1 := ds.take pre.length
              let ds2 := ds.drop pre.length
              have hds1Len : ds1.length = pre.length := by simp only [ds1, List.length_take]; omega
              have hds2Len : ds2.length = suf.length := by simp only [ds2, List.length_drop]; omega
              have hdsSplit : ds = ds1 ++ ds2 := (List.take_append_drop pre.length ds).symm
              let cp : Int := -(dotVec ds rest z0)
              let cs : List Int :=
                ds1.map (fun d => p z0 * d) ++ cp :: ds2.map (fun d => p z0 * d)
              have hcsLen : cs.length = vs.length := by
                rw [hsuf]
                simp only [cs, List.length_append, List.length_cons, List.length_map, hds1Len, hds2Len]
              have hcsNZ : Exists fun c : Int => Membership.mem cs c /\ Not (c = 0) := by
                cases hds.2.1 with | intro d hd =>
                  have hdMem : Membership.mem (ds1 ++ ds2) d := by rw [<- hdsSplit]; exact hd.1
                  have hprodNZ : Not (p z0 * d = 0) := Int.mul_ne_zero hp.2 hd.2
                  refine Exists.intro (p z0 * d) (And.intro ?_ hprodNZ)
                  simp only [cs, List.mem_append, List.mem_cons, List.mem_map]
                  cases List.mem_append.mp hdMem with
                  | inl h1 => exact Or.inl (Exists.intro d (And.intro h1 rfl))
                  | inr h2 => exact Or.inr (Or.inr (Exists.intro d (And.intro h2 rfl)))
              refine Exists.intro cs (And.intro hcsLen (And.intro hcsNZ ?_))
              intro j
              rw [hsuf]
              have hdot : dotVec cs (pre ++ p :: suf) j =
                  p z0 * dotVec ds rest j + cp * p j := by
                simp only [cs]
                rw [dotVec_append _ _ _ _ j (by simp [hds1Len])]
                simp only [dotVec, dotVec_map_scale]
                have hrestDot : dotVec ds rest j = dotVec ds1 pre j + dotVec ds2 suf j := by
                  conv => lhs; rw [hdsSplit]
                  exact dotVec_append ds1 ds2 pre suf j hds1Len
                rw [hrestDot, Int.mul_add]
                omega
              rw [hdot]
              cases j using Fin.cases with
              | zero =>
                have h0Eq : (0 : Fin (n + 1)) = z0 := rfl
                rw [h0Eq]
                simp only [cp]
                have hcomm : p z0 * dotVec ds rest z0 = dotVec ds rest z0 * p z0 := Int.mul_comm _ _
                rw [Int.neg_mul, hcomm]
                omega
              | succ k =>
                have h0 := hds.2.2 k
                have helim := dotVec_elim p ds rest k
                dsimp only [rest', elim, z0] at h0
                rw [helim] at h0
                simp only [cp, z0, Int.neg_mul]
                omega

/-- Sum of an integer function over `Fin n`. -/
def sumFin (n : Nat) (f : Fin n -> Int) : Int :=
  ((List.finRange n).map f).sum

private theorem list_sum_map_add {alpha : Type*} (xs : List alpha) (f g : alpha -> Int) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem list_sum_map_mul_left {alpha : Type*} (xs : List alpha) (c : Int) (f : alpha -> Int) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

private theorem list_sum_map_mul_right {alpha : Type*} (xs : List alpha) (f : alpha -> Int) (c : Int) :
    (xs.map (fun x => f x * c)).sum = (xs.map f).sum * c := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.add_mul]

private theorem list_sum_map_zero {alpha : Type*} (xs : List alpha) :
    (xs.map (fun _ => (0 : Int))).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons _ rest ih => simp only [List.map_cons, List.sum_cons, ih, Int.zero_add]

private theorem list_sum_map_swap {alpha beta : Type*} (xs : List alpha) (ys : List beta)
    (f : alpha -> beta -> Int) :
    (xs.map (fun x => (ys.map (fun y => f x y)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact (list_sum_map_zero ys).symm
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [list_sum_map_add]

/-- Row-vector power `u^T * M^k` over `Fin n -> Int`. -/
def matVecPow {n : Nat} (u : Fin n -> Int) (M : Fin n -> Fin n -> Int) : Nat -> Fin n -> Int
  | 0 => u
  | k + 1 => fun q => sumFin n (fun p => matVecPow u M k p * M p q)

/-- Scalar inner product `u^T * M^k * v` over `Fin n -> Int`. -/
def matAccCount {n : Nat} (u v : Fin n -> Int) (M : Fin n -> Fin n -> Int) (k : Nat) : Int :=
  sumFin n (fun q => matVecPow u M k q * v q)

private theorem dotVec_eq_sum_range {n : Nat} (f : Nat -> Fin n -> Int) :
    forall (cs : List Int) (offset : Nat) (j : Fin n),
      dotVec cs ((List.range cs.length).map (fun i => f (offset + i))) j =
        ((List.range cs.length).map (fun i => cs.getD i 0 * f (offset + i) j)).sum := by
  intro cs
  induction cs with
  | nil => intro _ _; rfl
  | cons c cs ih =>
    intro offset j
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      dotVec, List.sum_cons, List.getD_cons_zero, Nat.add_zero]
    have h1 : (List.range cs.length).map (Function.comp (fun i => f (offset + i)) Nat.succ) =
        (List.range cs.length).map (fun i => f (offset + 1 + i)) := by
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply]
      congr 1; omega
    have h2 : (List.range cs.length).map
        (Function.comp (fun i => (c :: cs).getD i 0 * f (offset + i) j) Nat.succ) =
        (List.range cs.length).map (fun i => cs.getD i 0 * f (offset + 1 + i) j) := by
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, List.getD_cons_succ]
      have heq : offset + Nat.succ i = offset + 1 + i := by omega
      rw [heq]
    rw [h1, h2, ih (offset + 1) j]

private theorem exists_last_nonzero_idx :
    forall (cs : List Int), (Exists fun c => Membership.mem cs c /\ Not (c = 0)) ->
      Exists fun m : Nat =>
        m < cs.length /\ Not (cs.getD m 0 = 0) /\
        forall i : Nat, m < i -> i < cs.length -> cs.getD i 0 = 0 := by
  intro cs
  induction cs with
  | nil =>
    intro h; cases h with | intro c hc => cases hc.1
  | cons c rest ih =>
    intro h
    by_cases hrest : Exists fun d => Membership.mem rest d /\ Not (d = 0)
    . cases ih hrest with | intro m hm =>
        refine Exists.intro (m + 1) (And.intro (by simp; omega) (And.intro ?_ ?_))
        . simpa [List.getD_cons_succ] using hm.2.1
        . intro i hgt hlt
          cases i with
          | zero => omega
          | succ i' =>
            simp only [List.length_cons] at hlt
            simpa [List.getD_cons_succ] using hm.2.2 i' (by omega) (by omega)
    . have hcNZ : Not (c = 0) := by
        cases h with | intro d hd =>
          cases List.mem_cons.mp hd.1 with
          | inl heq => subst heq; exact hd.2
          | inr htail => exact absurd (Exists.intro d (And.intro htail hd.2)) hrest
      refine Exists.intro 0 (And.intro (Nat.zero_lt_succ _) (And.intro (by simpa using hcNZ) ?_))
      intro i hgt hlt
      cases i with
      | zero => omega
      | succ i' =>
        simp only [List.length_cons] at hlt
        have hlt' : i' < rest.length := by omega
        have hmem : Membership.mem rest (rest[i']'hlt') := List.getElem_mem hlt'
        have hz : rest[i']'hlt' = 0 := by
          apply Classical.byContradiction
          intro hne
          exact hrest (Exists.intro (rest[i']'hlt') (And.intro hmem hne))
        rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt',
          Option.getD_some, hz]

private theorem sum_range_truncate (k m : Nat) (g : Nat -> Int) (hm : m < k)
    (hzero : forall i, m < i -> i < k -> g i = 0) :
    ((List.range k).map g).sum = ((List.range (m + 1)).map g).sum := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases heq : m = k
    . rw [heq]
    . have hlt : m < k := by omega
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      rw [hzero k hlt (Nat.lt_succ_self k), Int.add_zero]
      exact ih hlt (fun i h1 h2 => hzero i h1 (Nat.lt_succ_of_lt h2))

/-- **Colcombet's Linear-Algebra Universality Principle (Matrix Form, Lemma 29 Core):**
For any integer matrix `M : Fin n -> Fin n -> Int` and boundary vectors `u, v : Fin n -> Int`,
if `u^T * M^k * v = 1` for every `0 <= k <= n`, then `u^T * M^k * v = 1` for every `k : Nat`. -/
theorem colcombet_matrix_all_one {n : Nat} (u v : Fin n -> Int) (M : Fin n -> Fin n -> Int)
    (hshort : forall k : Nat, k <= n -> matAccCount u v M k = 1) :
    forall k : Nat, matAccCount u v M k = 1 := by
  let vs : List (Fin n -> Int) := (List.range (n + 1)).map (matVecPow u M)
  have hvsLen : n < vs.length := by simp [vs]
  cases exists_int_lin_dep_list n vs hvsLen with | intro cs hcs =>
    have hcsLen : cs.length = n + 1 := by simpa [vs] using hcs.1
    cases exists_last_nonzero_idx cs hcs.2.1 with | intro m hm =>
      have hmLe : m <= n := by omega
      have hvec0 : forall q : Fin n,
          ((List.range (m + 1)).map (fun j => cs.getD j 0 * matVecPow u M j q)).sum = 0 := by
        intro q
        have hdot := hcs.2.2 q
        have hrew := dotVec_eq_sum_range (matVecPow u M) cs 0 q
        have hvsEq : (List.range cs.length).map (fun i => matVecPow u M (0 + i)) = vs := by
          rw [hcsLen]
          apply List.map_congr_left
          intro i _; simp
        rw [hvsEq] at hrew
        rw [hrew] at hdot
        have htr := sum_range_truncate cs.length m
          (fun i => cs.getD i 0 * matVecPow u M (0 + i) q) hm.1 (by
            intro i hgt hlt
            rw [hm.2.2 i hgt hlt, Int.zero_mul])
        rw [htr] at hdot
        simpa using hdot
      have hvecShift : forall (d : Nat) (q : Fin n),
          ((List.range (m + 1)).map (fun j => cs.getD j 0 * matVecPow u M (j + d) q)).sum = 0 := by
        intro d
        induction d with
        | zero => intro q; simpa using hvec0 q
        | succ d ih =>
          intro q
          have hstep : ((List.range (m + 1)).map (fun j => cs.getD j 0 * matVecPow u M (j + (d + 1)) q)).sum =
              ((List.range (m + 1)).map (fun j =>
                ((List.finRange n).map (fun p => (cs.getD j 0 * matVecPow u M (j + d) p) * M p q)).sum)).sum := by
            congr 1
            apply List.map_congr_left
            intro j _
            have hidx : j + (d + 1) = (j + d) + 1 := by omega
            rw [hidx]
            simp only [matVecPow, sumFin]
            rw [<- list_sum_map_mul_left]
            congr 1
            apply List.map_congr_left
            intro p _
            exact (Int.mul_assoc _ _ _).symm
          rw [hstep, list_sum_map_swap]
          have hzeroEach : (List.finRange n).map (fun p =>
              ((List.range (m + 1)).map (fun j => (cs.getD j 0 * matVecPow u M (j + d) p) * M p q)).sum) =
              (List.finRange n).map (fun _ => (0 : Int)) := by
            apply List.map_congr_left
            intro p _
            rw [list_sum_map_mul_right, ih p, Int.zero_mul]
          rw [hzeroEach, list_sum_map_zero]
      have haccShift : forall d : Nat,
          ((List.range (m + 1)).map (fun j => cs.getD j 0 * matAccCount u v M (j + d))).sum = 0 := by
        intro d
        have hrew : ((List.range (m + 1)).map (fun j => cs.getD j 0 * matAccCount u v M (j + d))).sum =
            ((List.range (m + 1)).map (fun j =>
              ((List.finRange n).map (fun q => (cs.getD j 0 * matVecPow u M (j + d) q) * v q)).sum)).sum := by
          congr 1
          apply List.map_congr_left
          intro j _
          simp only [matAccCount, sumFin]
          rw [<- list_sum_map_mul_left]
          congr 1
          apply List.map_congr_left
          intro q _
          exact (Int.mul_assoc _ _ _).symm
        rw [hrew, list_sum_map_swap]
        have hzeroEach : (List.finRange n).map (fun q =>
            ((List.range (m + 1)).map (fun j => (cs.getD j 0 * matVecPow u M (j + d) q) * v q)).sum) =
            (List.finRange n).map (fun _ => (0 : Int)) := by
          apply List.map_congr_left
          intro q _
          rw [list_sum_map_mul_right, hvecShift d q, Int.zero_mul]
        rw [hzeroEach, list_sum_map_zero]
      have hsumCoeff : ((List.range (m + 1)).map (fun j => cs.getD j 0)).sum = 0 := by
        have h0 := haccShift 0
        have heq : (List.range (m + 1)).map (fun j => cs.getD j 0 * matAccCount u v M (j + 0)) =
            (List.range (m + 1)).map (fun j => cs.getD j 0) := by
          apply List.map_congr_left
          intro j hj
          have hjLt : j < m + 1 := List.mem_range.mp hj
          rw [Nat.add_zero, hshort j (by omega), Int.mul_one]
        rw [heq] at h0
        exact h0
      have hsplitCoeff : ((List.range m).map (fun j => cs.getD j 0)).sum + cs.getD m 0 = 0 := by
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hsumCoeff
        exact hsumCoeff
      intro k
      induction k using Nat.strongRecOn with
      | ind k ihk =>
        by_cases hle : k <= n
        . exact hshort k hle
        . let d := k - m
          have hmd : m + d = k := by omega
          have hrec := haccShift d
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hmd] at hrec
          have hpref : (List.range m).map (fun j => cs.getD j 0 * matAccCount u v M (j + d)) =
              (List.range m).map (fun j => cs.getD j 0) := by
            apply List.map_congr_left
            intro j hj
            have hjLt : j < m := List.mem_range.mp hj
            rw [ihk (j + d) (by omega), Int.mul_one]
          rw [hpref] at hrec
          have hprod0 : cs.getD m 0 * (matAccCount u v M k - 1) = 0 := by
            rw [Int.mul_sub, Int.mul_one]
            omega
          cases Int.mul_eq_zero.mp hprod0 with
          | inl hcm => exact absurd hcm hm.2.1
          | inr hdiff => omega

/-- Explicit state-sequence run predicate for `RS59NFA`. -/
inductive NFARun {alpha Q : Type} (N : RS59NFA Q alpha) : Q -> List alpha -> List Q -> Q -> Prop where
  | nil (q : Q) : NFARun N q [] [q] q
  | cons {p r q : Q} {a : alpha} {w : List alpha} {qs : List Q} :
      N.step p a r = true -> NFARun N r w qs q -> NFARun N p (a :: w) (p :: qs) q

/-- `NFARun` matches `RS59NFA.reaches`. -/
theorem nfaRun_iff_reaches {alpha Q : Type} (N : RS59NFA Q alpha) (p : Q) (w : List alpha) (q : Q) :
    (Exists fun qs => NFARun N p w qs q) <-> N.reaches p w q := by
  induction w generalizing p with
  | nil =>
    constructor
    . intro h; cases h with | intro qs hqs => cases hqs; rfl
    . intro h; subst h; exact Exists.intro [p] (NFARun.nil p)
  | cons a rest ih =>
    constructor
    . intro h
      cases h with | intro qs hqs =>
        cases hqs with | cons hst hrest =>
          exact Exists.intro _ (And.intro hst ((ih _).mp (Exists.intro _ hrest)))
    . intro h
      cases h with | intro r hr =>
        cases (ih r).mpr hr.2 with | intro qs hqs =>
          exact Exists.intro (p :: qs) (NFARun.cons hr.1 hqs)

/-- Unambiguity of an `RS59NFA`: every input word admits at most one accepting state-sequence run. -/
def IsUnambiguousNFA {alpha Q : Type} (N : RS59NFA Q alpha) : Prop :=
  forall (w : List alpha) (q0 q0' qf qf' : Q) (qs qs' : List Q),
    N.start q0 = true -> NFARun N q0 w qs qf -> N.accept qf = true ->
    N.start q0' = true -> NFARun N q0' w qs' qf' -> N.accept qf' = true ->
    qs = qs'

private theorem nfaRun_head_last {alpha Q : Type} {N : RS59NFA Q alpha}
    {p q : Q} {w : List alpha} {qs : List Q} (hr : NFARun N p w qs q) :
    qs.head? = some p /\ qs.getLast? = some q /\ qs.length = w.length + 1 := by
  induction hr with
  | nil q0 => exact And.intro rfl (And.intro rfl rfl)
  | @cons p0 r0 q0 a w0 qs0 _ hrest ih =>
    have hne : Not (qs0 = []) := by
      intro hnil; rw [hnil] at ih; simp at ih
    refine And.intro rfl (And.intro ?_ (by simp [ih.2.2]))
    rw [List.getLast?_cons_of_ne_nil hne]
    exact ih.2.1

private theorem nfaRun_snoc {alpha Q : Type} {N : RS59NFA Q alpha}
    {p r q : Q} {w : List alpha} {a : alpha} {qs : List Q}
    (hr : NFARun N p w qs r) (hst : N.step r a q = true) :
    NFARun N p (w ++ [a]) (qs ++ [q]) q := by
  induction hr with
  | nil q0 =>
    exact NFARun.cons hst (NFARun.nil q)
  | cons hstep _ ih =>
    exact NFARun.cons hstep (ih hst)

private theorem nfaRun_snoc_inv {alpha Q : Type} {N : RS59NFA Q alpha} :
    forall {p q : Q} {w : List alpha} {a : alpha} {qs : List Q},
      NFARun N p (w ++ [a]) qs q ->
      Exists fun r => Exists fun pre =>
        qs = pre ++ [q] /\ NFARun N p w pre r /\ N.step r a q = true := by
  intro p q w a
  induction w generalizing p with
  | nil =>
    intro qs hr
    cases hr with
    | cons hst hrest =>
      cases hrest with
      | nil _ =>
        exact Exists.intro p (Exists.intro [p] (And.intro rfl (And.intro (NFARun.nil p) hst)))
  | cons b rest ih =>
    intro qs hr
    cases hr with
    | cons hst hrest =>
      cases ih hrest with | intro r hr2 => cases hr2 with | intro pre hpre =>
        exact Exists.intro r (Exists.intro (p :: pre)
          (And.intro (by rw [hpre.1]; rfl) (And.intro (NFARun.cons hst hpre.2.1) hpre.2.2)))

private def finNFARunsTo {n : Nat} (N : RS59NFA (Fin n) Unit) :
    Nat -> Fin n -> List (List (Fin n))
  | 0, q => if N.start q then [[q]] else []
  | k + 1, q =>
    (List.finRange n).flatMap (fun p =>
      if N.step p () q then (finNFARunsTo N k p).map (fun qs => qs ++ [q]) else [])

private def finNFAAccRuns {n : Nat} (N : RS59NFA (Fin n) Unit) (k : Nat) : List (List (Fin n)) :=
  (List.finRange n).flatMap (fun q => if N.accept q then finNFARunsTo N k q else [])

private theorem list_nodup_flatMap {alpha beta : Type*} {xs : List alpha} {f : alpha -> List beta}
    (hnd : xs.Nodup)
    (heach : forall a, Membership.mem xs a -> (f a).Nodup)
    (hdisj : forall a b, Membership.mem xs a -> Membership.mem xs b -> Not (a = b) ->
      forall x, Membership.mem (f a) x -> Not (Membership.mem (f b) x)) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine And.intro (heach a List.mem_cons_self)
      (And.intro (ih hnd.2 (fun b hb => heach b (List.mem_cons_of_mem _ hb))
        (fun x y hx hy hne => hdisj x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy) hne)) ?_)
    intro x hx y hy hxy
    subst hxy
    cases List.mem_flatMap.mp hy with | intro b hb =>
      have hne : Not (a = b) := fun heq => hnd.1 (by rw [heq]; exact hb.1)
      exact hdisj a b List.mem_cons_self (List.mem_cons_of_mem _ hb.1) hne x hx hb.2

private theorem list_length_flatMap {alpha beta : Type*} (xs : List alpha) (f : alpha -> List beta) :
    ((xs.flatMap f).length : Int) = (xs.map (fun a => ((f a).length : Int))).sum := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, Nat.cast_add, List.map_cons, List.sum_cons, ih]

private theorem finNFARunsTo_spec {n : Nat} (N : RS59NFA (Fin n) Unit) :
    let u : Fin n -> Int := fun q => if N.start q then 1 else 0
    let M : Fin n -> Fin n -> Int := fun p q => if N.step p () q then 1 else 0
    forall (k : Nat) (q : Fin n),
      (forall qs, Membership.mem (finNFARunsTo N k q) qs <->
        Exists fun q0 => N.start q0 = true /\ NFARun N q0 (unaryWord k) qs q) /\
      (finNFARunsTo N k q).Nodup /\
      ((finNFARunsTo N k q).length : Int) = matVecPow u M k q := by
  intro u M k
  induction k with
  | zero =>
    intro q
    simp only [finNFARunsTo, matVecPow, u]
    by_cases hs : N.start q = true
    . rw [ite_eq_left hs, ite_eq_left hs]
      refine And.intro (fun qs => ?_) (And.intro (List.nodup_singleton [q]) rfl)
      simp only [List.mem_singleton]
      constructor
      . intro h; subst h; exact Exists.intro q (And.intro hs (NFARun.nil q))
      . intro h; cases h with | intro q0 hq0 => cases hq0.2; rfl
    . rw [ite_eq_right hs, ite_eq_right hs]
      refine And.intro (fun qs => ?_) (And.intro List.nodup_nil rfl)
      constructor
      . intro h; cases h
      . intro h; cases h with | intro q0 hq0 => cases hq0.2; exact absurd hq0.1 hs
  | succ k ih =>
    intro q
    have hunary : unaryWord (k + 1) = unaryWord k ++ [()] := by
      have haux : forall m : Nat, unaryWord (m + 1) = unaryWord m ++ [()] := by
        intro m
        induction m with
        | zero => rfl
        | succ m' ihm =>
          simp only [unaryWord, List.replicate_succ] at ihm
          simp only [unaryWord, List.replicate_succ, List.cons_append]
          rw [ihm]
      exact haux k
    have hmem : forall qs, Membership.mem (finNFARunsTo N (k + 1) q) qs <->
        Exists fun q0 => N.start q0 = true /\ NFARun N q0 (unaryWord (k + 1)) qs q := by
      intro qs
      simp only [finNFARunsTo, List.mem_flatMap]
      constructor
      . intro h
        cases h with | intro p hp =>
          by_cases hst : N.step p () q = true
          . rw [ite_eq_left hst, List.mem_map] at hp
            cases hp.2 with | intro pre hpre =>
              cases ((ih p).1 pre).mp hpre.1 with | intro q0 hq0 =>
                rw [<- hpre.2, hunary]
                exact Exists.intro q0 (And.intro hq0.1 (nfaRun_snoc hq0.2 hst))
          . rw [ite_eq_right hst] at hp; cases hp.2
      . intro h
        cases h with | intro q0 hq0 =>
          rw [hunary] at hq0
          cases nfaRun_snoc_inv hq0.2 with | intro p hp => cases hp with | intro pre hpre =>
            refine Exists.intro p (And.intro (List.mem_finRange p) ?_)
            rw [ite_eq_left hpre.2.2, List.mem_map]
            exact Exists.intro pre (And.intro (((ih p).1 pre).mpr (Exists.intro q0 (And.intro hq0.1 hpre.2.1)))
              hpre.1.symm)
    have hnd : (finNFARunsTo N (k + 1) q).Nodup := by
      simp only [finNFARunsTo]
      apply list_nodup_flatMap (List.nodup_finRange n)
      . intro p _
        by_cases hst : N.step p () q = true
        . rw [ite_eq_left hst]
          exact ((ih p).2.1).map (fun _ _ h => List.append_inj_left' h rfl)
        . rw [ite_eq_right hst]; exact List.nodup_nil
      . intro p1 p2 _ _ hne qs h1 h2
        by_cases hst1 : N.step p1 () q = true
        . rw [ite_eq_left hst1, List.mem_map] at h1
          by_cases hst2 : N.step p2 () q = true
          . rw [ite_eq_left hst2, List.mem_map] at h2
            cases h1 with | intro pre1 hpre1 => cases h2 with | intro pre2 hpre2 =>
              have hpreEq : pre1 = pre2 := List.append_inj_left' (hpre1.2.trans hpre2.2.symm) rfl
              subst hpreEq
              cases ((ih p1).1 pre1).mp hpre1.1 with | intro q01 hq01 =>
                cases ((ih p2).1 pre1).mp hpre2.1 with | intro q02 hq02 =>
                  have hl1 := (nfaRun_head_last hq01.2).2.1
                  have hl2 := (nfaRun_head_last hq02.2).2.1
                  have hpEq : some p1 = some p2 := hl1.symm.trans hl2
                  injection hpEq with hpEq'
                  exact hne hpEq'
          . rw [ite_eq_right hst2] at h2; cases h2
        . rw [ite_eq_right hst1] at h1; cases h1
    have hlen : ((finNFARunsTo N (k + 1) q).length : Int) = matVecPow u M (k + 1) q := by
      simp only [finNFARunsTo, list_length_flatMap, matVecPow, sumFin]
      congr 1
      apply List.map_congr_left
      intro p _
      by_cases hst : N.step p () q = true
      . rw [ite_eq_left hst]
        simp only [M, ite_eq_left hst, List.length_map, (ih p).2.2, Int.mul_one]
      . rw [ite_eq_right hst]
        simp only [M, ite_eq_right hst, List.length_nil, Nat.cast_zero, Int.mul_zero]
    exact And.intro hmem (And.intro hnd hlen)

private theorem lem29_unary_ufa_univ_fin {n : Nat} (N : RS59NFA (Fin n) Unit)
    (hU : IsUnambiguousNFA N) :
    (forall w : List Unit, N.accepts w) <->
      (forall k : Nat, k <= n -> N.accepts (unaryWord k)) := by
  let u : Fin n -> Int := fun q => if N.start q then 1 else 0
  let M : Fin n -> Fin n -> Int := fun p q => if N.step p () q then 1 else 0
  let v : Fin n -> Int := fun q => if N.accept q then 1 else 0
  have haccSpec : forall k : Nat,
      (forall qs, Membership.mem (finNFAAccRuns N k) qs <->
        Exists fun q0 => Exists fun qf =>
          N.start q0 = true /\ NFARun N q0 (unaryWord k) qs qf /\ N.accept qf = true) /\
      (finNFAAccRuns N k).Nodup /\
      ((finNFAAccRuns N k).length : Int) = matAccCount u v M k := by
    intro k
    have hspec := finNFARunsTo_spec N k
    refine And.intro ?_ (And.intro ?_ ?_)
    . intro qs
      simp only [finNFAAccRuns, List.mem_flatMap]
      constructor
      . intro h
        cases h with | intro q hq =>
          by_cases ha : N.accept q = true
          . rw [ite_eq_left ha] at hq
            cases ((hspec q).1 qs).mp hq.2 with | intro q0 hq0 =>
              exact Exists.intro q0 (Exists.intro q (And.intro hq0.1 (And.intro hq0.2 ha)))
          . rw [ite_eq_right ha] at hq; cases hq.2
      . intro h
        cases h with | intro q0 hq0 => cases hq0 with | intro qf hqf =>
          refine Exists.intro qf (And.intro (List.mem_finRange qf) ?_)
          rw [ite_eq_left hqf.2.2]
          exact ((hspec qf).1 qs).mpr (Exists.intro q0 (And.intro hqf.1 hqf.2.1))
    . simp only [finNFAAccRuns]
      apply list_nodup_flatMap (List.nodup_finRange n)
      . intro q _
        by_cases ha : N.accept q = true
        . rw [ite_eq_left ha]; exact (hspec q).2.1
        . rw [ite_eq_right ha]; exact List.nodup_nil
      . intro q1 q2 _ _ hne qs h1 h2
        by_cases ha1 : N.accept q1 = true
        . rw [ite_eq_left ha1] at h1
          by_cases ha2 : N.accept q2 = true
          . rw [ite_eq_left ha2] at h2
            cases ((hspec q1).1 qs).mp h1 with | intro q01 hq01 =>
              cases ((hspec q2).1 qs).mp h2 with | intro q02 hq02 =>
                have hl1 := (nfaRun_head_last hq01.2).2.1
                have hl2 := (nfaRun_head_last hq02.2).2.1
                have hEq : some q1 = some q2 := hl1.symm.trans hl2
                injection hEq with hEq'
                exact hne hEq'
          . rw [ite_eq_right ha2] at h2; cases h2
        . rw [ite_eq_right ha1] at h1; cases h1
    . simp only [finNFAAccRuns, list_length_flatMap, matAccCount, sumFin]
      congr 1
      apply List.map_congr_left
      intro q _
      by_cases ha : N.accept q = true
      . rw [ite_eq_left ha]
        simp only [v, ite_eq_left ha, (hspec q).2.2, Int.mul_one]
        rfl
      . rw [ite_eq_right ha]
        simp only [v, ite_eq_right ha, List.length_nil, Nat.cast_zero, Int.mul_zero]
  have haccIff : forall k : Nat, N.accepts (unaryWord k) <-> matAccCount u v M k = 1 := by
    intro k
    have hs := haccSpec k
    constructor
    . intro hacc
      cases hacc with | intro q0 hq0 => cases hq0 with | intro qf hqf =>
        cases (nfaRun_iff_reaches N q0 (unaryWord k) qf).mpr hqf.2.1 with | intro qs hqs =>
          have hmem : Membership.mem (finNFAAccRuns N k) qs :=
            (hs.1 qs).mpr (Exists.intro q0 (Exists.intro qf (And.intro hqf.1 (And.intro hqs hqf.2.2))))
          have hlen1 : (finNFAAccRuns N k).length = 1 := by
            cases hlist : finNFAAccRuns N k with
            | nil => rw [hlist] at hmem; cases hmem
            | cons a rest =>
              cases rest with
              | nil => rfl
              | cons b tail =>
                have hnd := hs.2.1
                rw [hlist, List.nodup_cons] at hnd
                have ha := (hs.1 a).mp (by rw [hlist]; exact List.mem_cons_self)
                have hb := (hs.1 b).mp (by rw [hlist]; exact List.mem_cons_of_mem _ List.mem_cons_self)
                cases ha with | intro p1 hp1 => cases hp1 with | intro f1 hf1 =>
                  cases hb with | intro p2 hp2 => cases hp2 with | intro f2 hf2 =>
                    have hab : a = b := hU (unaryWord k) p1 p2 f1 f2 a b
                      hf1.1 hf1.2.1 hf1.2.2 hf2.1 hf2.2.1 hf2.2.2
                    exact absurd (by rw [hab]; exact List.mem_cons_self) hnd.1
          rw [<- hs.2.2, hlen1]; rfl
    . intro h1
      have hne : Not (finNFAAccRuns N k = []) := by
        intro hnil; rw [hnil] at hs; simp at hs; omega
      cases hlist : finNFAAccRuns N k with
      | nil => exact absurd hlist hne
      | cons qs _ =>
        have hmem := (hs.1 qs).mp (by rw [hlist]; exact List.mem_cons_self)
        cases hmem with | intro q0 hq0 => cases hq0 with | intro qf hqf =>
          exact Exists.intro q0 (Exists.intro qf
            (And.intro hqf.1 (And.intro ((nfaRun_iff_reaches N q0 (unaryWord k) qf).mp
              (Exists.intro qs hqf.2.1)) hqf.2.2)))
  constructor
  . intro huniv k _; exact huniv (unaryWord k)
  . intro hshort w
    have hwEq : w = unaryWord w.length := by
      induction w with
      | nil => rfl
      | cons a rest ih =>
        cases a; simp only [List.length_cons, unaryWord, List.replicate_succ]
        exact congrArg (List.cons ()) ih
    rw [hwEq, haccIff]
    exact colcombet_matrix_all_one u v M (fun k hk => (haccIff k).mp (hshort k hk)) w.length

private def transportNFA {alpha Q1 Q2 : Type} (e : Equiv Q1 Q2) (N : RS59NFA Q1 alpha) :
    RS59NFA Q2 alpha where
  start := fun q => N.start (e.symm q)
  step := fun p a q => N.step (e.symm p) a (e.symm q)
  accept := fun q => N.accept (e.symm q)

private theorem transportNFA_run_fwd {alpha Q1 Q2 : Type} (e : Equiv Q1 Q2) (N : RS59NFA Q1 alpha) :
    forall {p : Q1} {w : List alpha} {qs : List Q1} {q : Q1},
      NFARun N p w qs q -> NFARun (transportNFA e N) (e p) w (qs.map e) (e q) := by
  intro p w qs q hr
  induction hr with
  | nil q0 => exact NFARun.nil (e q0)
  | @cons p0 r0 q0 a0 w0 qs0 hst _ ih =>
    have hst2 : (transportNFA e N).step (e p0) a0 (e r0) = true := by
      simpa [transportNFA] using hst
    exact NFARun.cons hst2 ih

private theorem transportNFA_run_bwd {alpha Q1 Q2 : Type} (e : Equiv Q1 Q2) (N : RS59NFA Q1 alpha) :
    forall {p : Q2} {w : List alpha} {qs : List Q2} {q : Q2},
      NFARun (transportNFA e N) p w qs q -> NFARun N (e.symm p) w (qs.map e.symm) (e.symm q) := by
  intro p w qs q hr
  induction hr with
  | nil q0 => exact NFARun.nil (e.symm q0)
  | cons hst _ ih =>
    exact NFARun.cons hst ih

/-- **Lemma 29 (Colcombet Unary UFA Universality Bound):**
A unary unambiguous finite automaton `N` over state type `Q` is universal if and only if it
accepts every unary word `unaryWord k` of length `0 <= k <= |Q|`. -/
theorem lem29_unary_ufa_univ_iff {Q : Type} [Fintype Q] (N : RS59NFA Q Unit)
    (hU : IsUnambiguousNFA N) :
    (forall w : List Unit, N.accepts w) <->
      (forall k : Nat, k <= Fintype.card Q -> N.accepts (unaryWord k)) := by
  let e : Equiv Q (Fin (Fintype.card Q)) := Fintype.equivFin Q
  let N' := transportNFA e N
  have haccIff : forall w : List Unit, N'.accepts w <-> N.accepts w := by
    intro w
    constructor
    . intro h
      cases h with | intro q0 hq0 => cases hq0 with | intro qf hqf =>
        cases (nfaRun_iff_reaches N' q0 w qf).mpr hqf.2.1 with | intro qs hqs =>
          have hr1 := transportNFA_run_bwd e N hqs
          exact Exists.intro (e.symm q0) (Exists.intro (e.symm qf)
            (And.intro hqf.1 (And.intro ((nfaRun_iff_reaches N _ w _).mp (Exists.intro _ hr1)) hqf.2.2)))
    . intro h
      cases h with | intro q0 hq0 => cases hq0 with | intro qf hqf =>
        cases (nfaRun_iff_reaches N q0 w qf).mpr hqf.2.1 with | intro qs hqs =>
          have hr2 := transportNFA_run_fwd e N hqs
          exact Exists.intro (e q0) (Exists.intro (e qf)
            (And.intro (by simpa [N', transportNFA] using hqf.1)
              (And.intro ((nfaRun_iff_reaches N' _ w _).mp (Exists.intro _ hr2))
                (by simpa [N', transportNFA] using hqf.2.2))))
  have hU' : IsUnambiguousNFA N' := by
    intro w q0 q0' qf qf' qs qs' hs1 hr1 ha1 hs2 hr2 ha2
    have hmap1 : (qs.map e.symm).map e = qs := by simp [List.map_map]
    have hmap2 : (qs'.map e.symm).map e = qs' := by simp [List.map_map]
    have hr1' := transportNFA_run_bwd e N hr1
    have hr2' := transportNFA_run_bwd e N hr2
    have heq := hU w (e.symm q0) (e.symm q0') (e.symm qf) (e.symm qf')
      (qs.map e.symm) (qs'.map e.symm) hs1 hr1' ha1 hs2 hr2' ha2
    rw [<- hmap1, <- hmap2, heq]
  have hfin := lem29_unary_ufa_univ_fin N' hU'
  constructor
  . intro huniv k _; exact huniv (unaryWord k)
  . intro hshort w
    exact (haccIff w).mp (hfin.mpr (fun k hk => (haccIff (unaryWord k)).mpr (hshort k hk)) w)

/-- Concrete `1`-state unary UFA with empty transition relation showing that Colcombet's
`0 <= k <= |Q|` bound is sharp (strict `< |Q|` fails at `k = 1`). -/
def sharpOneStateUFA : RS59NFA (Fin 1) Unit where
  start := fun _ => true
  step := fun _ _ _ => false
  accept := fun _ => true

/-- **Lemma 29 Sharpness (`|Q| = 1`):**
`sharpOneStateUFA` is unambiguous and accepts every unary word of length `< |Q| = 1`, yet rejects
`unaryWord |Q| = unaryWord 1`, proving that the upper bound `k <= |Q|` cannot be tightened to `< |Q|`. -/
theorem lem29_unary_ufa_sharpness :
    Fintype.card (Fin 1) = 1 /\
    IsUnambiguousNFA sharpOneStateUFA /\
    (forall k : Nat, k < Fintype.card (Fin 1) -> sharpOneStateUFA.accepts (unaryWord k)) /\
    Not (sharpOneStateUFA.accepts (unaryWord (Fintype.card (Fin 1)))) := by
  have hcard : Fintype.card (Fin 1) = 1 := Fintype.card_fin 1
  have hU : IsUnambiguousNFA sharpOneStateUFA := by
    intro w q0 q0' qf qf' qs qs' _ hr1 _ _ hr2 _
    cases hr1 with
    | nil _ =>
      cases hr2 with
      | nil _ =>
        have hq : q0 = q0' := Fin.ext (by omega)
        rw [hq]
    | cons hst _ => simp [sharpOneStateUFA] at hst
  have hlt : forall k : Nat, k < Fintype.card (Fin 1) -> sharpOneStateUFA.accepts (unaryWord k) := by
    intro k hk
    have hk0 : k = 0 := by rw [hcard] at hk; omega
    subst hk0
    exact Exists.intro (Fin.mk 0 (by decide)) (Exists.intro (Fin.mk 0 (by decide))
      (And.intro rfl (And.intro rfl rfl)))
  have hnot1 : Not (sharpOneStateUFA.accepts (unaryWord (Fintype.card (Fin 1)))) := by
    rw [hcard]
    intro hacc
    cases hacc with | intro q0 hq0 => cases hq0 with | intro qf hqf =>
      cases hqf.2.1 with | intro r hr => simp [sharpOneStateUFA] at hr
  exact And.intro hcard (And.intro hU (And.intro hlt hnot1))

/-- Underlying finite-automaton unambiguity of a one-counter net `A` from `s0` (ignoring counter
values): every word admits at most one accepting edge path in `A`. -/
def IsUnderlyingUnambiguous {alpha Q : Type*} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (s0 : Q) : Prop :=
  forall (w : List alpha) (q1 q2 : Q) (pi1 pi2 : List (OCNEdge alpha Q)),
    ValidPath A s0 pi1 q1 -> Membership.mem A.final q1 -> pathWord pi1 = w ->
    ValidPath A s0 pi2 q2 -> Membership.mem A.final q2 -> pathWord pi2 = w ->
    pi1 = pi2

private noncomputable def ocnEdgesFromTo {Q : Type} [Finite Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) (p q : Q) : List (OCNEdge Unit Q) :=
  (A.trans.toList.filter (fun t => decide (t.1 = p /\ t.2.2.2 = q))).map (fun t =>
    { src := t.1, sym := t.2.1, eff := t.2.2.1 (Fin.mk 0 Nat.zero_lt_one), dst := t.2.2.2 })

private theorem ocnEdgesFromTo_spec {Q : Type} [Finite Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) (p q : Q) :
    (forall e : OCNEdge Unit Q, Membership.mem (ocnEdgesFromTo A p q) e <->
      HasEdge A e /\ e.src = p /\ e.dst = q) /\
    (ocnEdgesFromTo A p q).Nodup := by
  refine And.intro ?_ ?_
  . intro e
    simp only [ocnEdgesFromTo, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    . intro h
      cases h with | intro t ht =>
        have htMem : Membership.mem A.trans t := Finset.mem_toList.mp ht.1.1
        have heq := ht.2
        have htEff : t.2.2.1 = eff1 (t.2.2.1 (Fin.mk 0 Nat.zero_lt_one)) := eq_eff1 t.2.2.1
        have htuple : (e.src, e.sym, eff1 e.eff, e.dst) = t := by
          rw [<- heq]
          cases t with | mk s1 r1 => cases r1 with | mk a1 r2 => cases r2 with | mk v1 d1 =>
            simp only [Prod.mk.injEq]
            exact And.intro trivial (And.intro trivial (And.intro htEff.symm trivial))
        refine And.intro (by simp only [HasEdge, htuple]; exact htMem) ?_
        rw [<- heq]; exact ht.1.2
    . intro h
      refine Exists.intro (e.src, e.sym, eff1 e.eff, e.dst)
        (And.intro (And.intro (Finset.mem_toList.mpr h.1) (And.intro h.2.1 h.2.2)) ?_)
      cases e; rfl
  . simp only [ocnEdgesFromTo]
    have hnd : (A.trans.toList.filter (fun t => decide (t.1 = p /\ t.2.2.2 = q))).Nodup :=
      (Finset.nodup_toList A.trans).filter _
    apply hnd.map
    intro t1 t2 hEq
    cases t1 with | mk s1 r1 => cases r1 with | mk a1 r2 => cases r2 with | mk v1 d1 =>
      cases t2 with | mk s2 r3 => cases r3 with | mk a2 r4 => cases r4 with | mk v2 d2 =>
        cases a1; cases a2
        simp only [OCNEdge.mk.injEq] at hEq
        have hv1 := eq_eff1 v1
        have hv2 := eq_eff1 v2
        have hv : v1 = v2 := by rw [hv1, hv2, hEq.2.2.1]
        rw [hEq.1, hv, hEq.2.2.2]

private noncomputable def ocnPathsTo {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) (eFin : Equiv Q (Fin (Fintype.card Q))) (s0 : Q) :
    Nat -> Fin (Fintype.card Q) -> List (List (OCNEdge Unit Q))
  | 0, q => if eFin.symm q = s0 then [[]] else []
  | k + 1, q =>
    (List.finRange (Fintype.card Q)).flatMap (fun p =>
      (ocnPathsTo A eFin s0 k p).flatMap (fun pi =>
        (ocnEdgesFromTo A (eFin.symm p) (eFin.symm q)).map (fun ed => pi ++ [ed])))

private theorem validPath_snoc_inv {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {p q : Q} {pi : List (OCNEdge alpha Q)} {ed : OCNEdge alpha Q}
    (hv : ValidPath A p (pi ++ [ed]) q) :
    ValidPath A p pi ed.src /\ HasEdge A ed /\ ed.dst = q := by
  cases validPath_append_iff.mp hv with | intro r hr =>
    cases hr.2 with
    | cons hs hd he hrest =>
      cases hrest with
      | nil _ =>
        subst hs; subst hd
        exact And.intro hr.1 (And.intro he rfl)

private theorem validPath_dst_unique {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {p q1 q2 : Q} {pi : List (OCNEdge alpha Q)}
    (h1 : ValidPath A p pi q1) (h2 : ValidPath A p pi q2) : q1 = q2 := by
  induction h1 generalizing q2 with
  | nil _ => cases h2; rfl
  | cons _ hd1 _ _ ih =>
    cases h2 with
    | cons _ hd2 _ hrest2 =>
      subst hd1; subst hd2; exact ih hrest2

/-- **Lemma 29 (Underlying Unary OCN Corollary via Colcombet's Bound):**
For any unary one-counter net `A` whose underlying automaton from `s0` is unambiguous,
`CondAutUniversal A s0` holds iff `UnaryNFALang A s0 k` holds for every `0 <= k <= |Q|`. -/
theorem lem29_unary_ocn_underlying_univ_iff {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) (s0 : Q) (hU : IsUnderlyingUnambiguous A s0) :
    CondAutUniversal A s0 <->
      (forall k : Nat, k <= Fintype.card Q -> UnaryNFALang A s0 k) := by
  let n := Fintype.card Q
  let eFin : Equiv Q (Fin n) := Fintype.equivFin Q
  let u : Fin n -> Int := fun q => if eFin.symm q = s0 then 1 else 0
  let M : Fin n -> Fin n -> Int := fun p q => ((ocnEdgesFromTo A (eFin.symm p) (eFin.symm q)).length : Int)
  let v : Fin n -> Int := fun q => if Membership.mem A.final (eFin.symm q) then 1 else 0
  have hpathsSpec : forall (k : Nat) (q : Fin n),
      (forall pi, Membership.mem (ocnPathsTo A eFin s0 k q) pi <->
        ValidPath A s0 pi (eFin.symm q) /\ pi.length = k) /\
      (ocnPathsTo A eFin s0 k q).Nodup /\
      ((ocnPathsTo A eFin s0 k q).length : Int) = matVecPow u M k q := by
    intro k
    induction k with
    | zero =>
      intro q
      simp only [ocnPathsTo, matVecPow, u]
      by_cases hs : eFin.symm q = s0
      . rw [ite_eq_left hs, ite_eq_left hs]
        refine And.intro (fun pi => ?_) (And.intro (List.nodup_singleton []) rfl)
        simp only [List.mem_singleton]
        constructor
        . intro h; subst h; rw [hs]; exact And.intro (ValidPath.nil s0) rfl
        . intro h; cases pi with | nil => rfl | cons _ _ => simp at h
      . rw [ite_eq_right hs, ite_eq_right hs]
        refine And.intro (fun pi => ?_) (And.intro List.nodup_nil rfl)
        constructor
        . intro h; cases h
        . intro h
          cases pi with
          | nil => cases h.1; exact absurd rfl hs
          | cons _ _ => simp at h
    | succ k ih =>
      intro q
      have hmem : forall pi, Membership.mem (ocnPathsTo A eFin s0 (k + 1) q) pi <->
          ValidPath A s0 pi (eFin.symm q) /\ pi.length = k + 1 := by
        intro pi
        simp only [ocnPathsTo, List.mem_flatMap, List.mem_map]
        constructor
        . intro h
          cases h with | intro p hp => cases hp.2 with | intro pre hpre => cases hpre.2 with | intro ed hed =>
            have hpreV := ((ih p).1 pre).mp hpre.1
            have hedSpec := ((ocnEdgesFromTo_spec A (eFin.symm p) (eFin.symm q)).1 ed).mp hed.1
            rw [<- hed.2]
            refine And.intro (validPath_append hpreV.1
              (ValidPath.cons hedSpec.2.1 hedSpec.2.2 hedSpec.1 (ValidPath.nil _))) ?_
            simp [hpreV.2]
        . intro h
          cases hpi : pi.reverse with
          | nil =>
            have hlen0 := congrArg List.length hpi
            simp [h.2] at hlen0
          | cons ed revPre =>
            have hcat : pi = revPre.reverse ++ [ed] := by
              have h1 := congrArg List.reverse hpi
              simpa using h1
            have hinv := validPath_snoc_inv (by rw [<- hcat]; exact h.1)
            have hlenPre : revPre.reverse.length = k := by
              have h1 := congrArg List.length hcat
              have hrev : revPre.reverse.length = revPre.length := List.length_reverse
              simp only [h.2, List.length_append, List.length_singleton] at h1
              omega
            refine Exists.intro (eFin ed.src) (And.intro (List.mem_finRange _)
              (Exists.intro revPre.reverse (And.intro (((ih (eFin ed.src)).1 revPre.reverse).mpr
                (And.intro (by simpa using hinv.1) hlenPre))
                (Exists.intro ed (And.intro (((ocnEdgesFromTo_spec A (eFin.symm (eFin ed.src)) (eFin.symm q)).1 ed).mpr
                  (And.intro hinv.2.1 (And.intro (by simp) hinv.2.2))) hcat.symm)))))
      have hnd : (ocnPathsTo A eFin s0 (k + 1) q).Nodup := by
        simp only [ocnPathsTo]
        apply list_nodup_flatMap (List.nodup_finRange n)
        . intro p _
          apply list_nodup_flatMap (ih p).2.1
          . intro pre _
            exact ((ocnEdgesFromTo_spec A (eFin.symm p) (eFin.symm q)).2).map
              (fun _ _ heq => List.singleton_inj.mp (List.append_inj_right' heq rfl))
          . intro pre1 pre2 _ _ hne xs h1 h2
            cases List.mem_map.mp h1 with | intro e1 he1 => cases List.mem_map.mp h2 with | intro e2 he2 =>
              have hcatEq : pre1 ++ [e1] = pre2 ++ [e2] := he1.2.trans he2.2.symm
              exact hne (List.append_inj_left' hcatEq rfl)
        . intro p1 p2 _ _ hne xs h1 h2
          cases List.mem_flatMap.mp h1 with | intro pre1 hpre1 =>
            cases List.mem_map.mp hpre1.2 with | intro e1 he1 =>
              cases List.mem_flatMap.mp h2 with | intro pre2 hpre2 =>
                cases List.mem_map.mp hpre2.2 with | intro e2 he2 =>
                  have hcatEq : pre1 ++ [e1] = pre2 ++ [e2] := he1.2.trans he2.2.symm
                  have heEq : e1 = e2 := List.singleton_inj.mp (List.append_inj_right' hcatEq rfl)
                  subst heEq
                  have hs1 := ((ocnEdgesFromTo_spec A (eFin.symm p1) (eFin.symm q)).1 e1).mp he1.1
                  have hs2 := ((ocnEdgesFromTo_spec A (eFin.symm p2) (eFin.symm q)).1 e1).mp he2.1
                  exact hne (eFin.symm.injective (hs1.2.1.symm.trans hs2.2.1))
      have hlen : ((ocnPathsTo A eFin s0 (k + 1) q).length : Int) = matVecPow u M (k + 1) q := by
        simp only [ocnPathsTo, list_length_flatMap, matVecPow, sumFin]
        congr 1
        apply List.map_congr_left
        intro p _
        have hinner : ((ocnPathsTo A eFin s0 k p).map (fun pi =>
            (((ocnEdgesFromTo A (eFin.symm p) (eFin.symm q)).map (fun ed => pi ++ [ed])).length : Int))).sum =
            ((ocnPathsTo A eFin s0 k p).length : Int) * M p q := by
          have hconst : forall (xs : List (List (OCNEdge Unit Q))) (c : Int),
              (xs.map (fun _ => c)).sum = (xs.length : Int) * c := by
            intro xs c
            induction xs with
            | nil => simp
            | cons _ rs ihr =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
                ihr, Int.add_mul, Int.one_mul]
              omega
          have hmapEq : (ocnPathsTo A eFin s0 k p).map (fun pi =>
              (((ocnEdgesFromTo A (eFin.symm p) (eFin.symm q)).map (fun ed => pi ++ [ed])).length : Int)) =
              (ocnPathsTo A eFin s0 k p).map (fun _ => M p q) := by
            apply List.map_congr_left
            intro pi _; simp [M]
          rw [hmapEq, hconst]
        rw [hinner, (ih p).2.2]
      exact And.intro hmem (And.intro hnd hlen)
  let accPaths : Nat -> List (List (OCNEdge Unit Q)) := fun k =>
    (List.finRange n).flatMap (fun q =>
      if Membership.mem A.final (eFin.symm q) then ocnPathsTo A eFin s0 k q else [])
  have haccSpec : forall k : Nat,
      (forall pi, Membership.mem (accPaths k) pi <->
        Exists fun qf => ValidPath A s0 pi qf /\ Membership.mem A.final qf /\ pi.length = k) /\
      (accPaths k).Nodup /\
      ((accPaths k).length : Int) = matAccCount u v M k := by
    intro k
    refine And.intro ?_ (And.intro ?_ ?_)
    . intro pi
      simp only [accPaths, List.mem_flatMap]
      constructor
      . intro h
        cases h with | intro q hq =>
          by_cases hf : Membership.mem A.final (eFin.symm q)
          . rw [ite_eq_left hf] at hq
            have hp := ((hpathsSpec k q).1 pi).mp hq.2
            exact Exists.intro (eFin.symm q) (And.intro hp.1 (And.intro hf hp.2))
          . rw [ite_eq_right hf] at hq; cases hq.2
      . intro h
        cases h with | intro qf hqf =>
          refine Exists.intro (eFin qf) (And.intro (List.mem_finRange _) ?_)
          have hf : Membership.mem A.final (eFin.symm (eFin qf)) := by simpa using hqf.2.1
          rw [ite_eq_left hf]
          exact ((hpathsSpec k (eFin qf)).1 pi).mpr (And.intro (by simpa using hqf.1) hqf.2.2)
    . simp only [accPaths]
      apply list_nodup_flatMap (List.nodup_finRange n)
      . intro q _
        by_cases hf : Membership.mem A.final (eFin.symm q)
        . rw [ite_eq_left hf]; exact (hpathsSpec k q).2.1
        . rw [ite_eq_right hf]; exact List.nodup_nil
      . intro q1 q2 _ _ hne pi h1 h2
        by_cases hf1 : Membership.mem A.final (eFin.symm q1)
        . rw [ite_eq_left hf1] at h1
          by_cases hf2 : Membership.mem A.final (eFin.symm q2)
          . rw [ite_eq_left hf2] at h2
            have hp1 := ((hpathsSpec k q1).1 pi).mp h1
            have hp2 := ((hpathsSpec k q2).1 pi).mp h2
            exact hne (eFin.symm.injective (validPath_dst_unique hp1.1 hp2.1))
          . rw [ite_eq_right hf2] at h2; cases h2
        . rw [ite_eq_right hf1] at h1; cases h1
    . simp only [accPaths, list_length_flatMap, matAccCount, sumFin]
      congr 1
      apply List.map_congr_left
      intro q _
      by_cases hf : Membership.mem A.final (eFin.symm q)
      . rw [ite_eq_left hf]
        simp only [v, ite_eq_left hf, (hpathsSpec k q).2.2, Int.mul_one]
      . rw [ite_eq_right hf]
        simp only [v, ite_eq_right hf, List.length_nil, Nat.cast_zero, Int.mul_zero]
  have haccIff : forall k : Nat, UnaryNFALang A s0 k <-> matAccCount u v M k = 1 := by
    intro k
    have hs := haccSpec k
    constructor
    . intro h
      cases h with | intro qf hqf => cases hqf with | intro pi hpi =>
        have hlen : pi.length = k := by
          have := congrArg List.length hpi.2.2
          rwa [pathWord_length, unaryWord_length] at this
        have hmem := (hs.1 pi).mpr (Exists.intro qf (And.intro hpi.1 (And.intro hpi.2.1 hlen)))
        have hlen1 : (accPaths k).length = 1 := by
          cases hlist : accPaths k with
          | nil => rw [hlist] at hmem; cases hmem
          | cons a rest =>
            cases rest with
            | nil => rfl
            | cons b tail =>
              have hnd := hs.2.1
              rw [hlist, List.nodup_cons] at hnd
              have ha := (hs.1 a).mp (by rw [hlist]; exact List.mem_cons_self)
              have hb := (hs.1 b).mp (by rw [hlist]; exact List.mem_cons_of_mem _ List.mem_cons_self)
              cases ha with | intro f1 hf1 => cases hb with | intro f2 hf2 =>
                have hab : a = b := hU (unaryWord k) f1 f2 a b hf1.1 hf1.2.1
                  (by rw [pathWord_unary, hf1.2.2]) hf2.1 hf2.2.1 (by rw [pathWord_unary, hf2.2.2])
                exact absurd (by rw [hab]; exact List.mem_cons_self) hnd.1
        rw [<- hs.2.2, hlen1]; rfl
    . intro h1
      have hne : Not (accPaths k = []) := by
        intro hnil; rw [hnil] at hs; simp at hs; omega
      cases hlist : accPaths k with
      | nil => exact absurd hlist hne
      | cons pi _ =>
        cases (hs.1 pi).mp (by rw [hlist]; exact List.mem_cons_self) with | intro qf hqf =>
          exact Exists.intro qf (Exists.intro pi
            (And.intro hqf.1 (And.intro hqf.2.1 (by rw [pathWord_unary, hqf.2.2]))))
  constructor
  . intro haut k _; exact haut (unaryWord k)
  . intro hshort w
    have hwEq : w = unaryWord w.length := by
      induction w with
      | nil => rfl
      | cons a rest ih =>
        cases a; simp only [List.length_cons, unaryWord, List.replicate_succ]
        exact congrArg (List.cons ()) ih
    rw [hwEq]
    exact (haccIff w.length).mpr
      (colcombet_matrix_all_one u v M (fun k hk => (haccIff k).mp (hshort k hk)) w.length)

/-! ## Section 2: Unique Positive Cycle and Unary UOCN Universality (Lemma 30 and Theorem 31) -/

private theorem repeatPath_succ_right {alpha Q : Type*} (k : Nat) (gamma : List (OCNEdge alpha Q)) :
    repeatPath (k + 1) gamma = repeatPath k gamma ++ gamma := by
  induction k with
  | zero => simp [repeatPath]
  | succ k ih =>
    simp only [repeatPath, List.append_assoc]
    rw [<- ih]
    rfl

private theorem repeatPath_rotate_comm {alpha Q : Type*} (u v : List (OCNEdge alpha Q)) :
    forall r : Nat, repeatPath r (u ++ v) ++ u = u ++ repeatPath r (v ++ u) := by
  intro r
  induction r with
  | zero => simp [repeatPath]
  | succ r ih =>
    simp only [repeatPath, List.append_assoc]
    rw [ih]

private theorem simpleCycle_eq_of_repeat_eq {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {q : Q} {c1 c2 : List (OCNEdge alpha Q)}
    (hs1 : IsSimpleCycle A q c1) (hs2 : IsSimpleCycle A q c2)
    {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (heq : repeatPath a c1 = repeatPath b c2) :
    c1 = c2 := by
  have hprefix_impossible : forall {x y : List (OCNEdge alpha Q)} {m1 m2 : Nat},
      IsSimpleCycle A q x -> IsSimpleCycle A q y -> 0 < m1 -> 0 < m2 ->
      repeatPath m1 x = repeatPath m2 y -> x.length < y.length -> False := by
    intro x y m1 m2 hx hy hm1 hm2 hrep hlt
    have hxPos : 0 < x.length := hx.2.1
    have htakeL : (repeatPath m1 x).take x.length = x := by
      cases m1 with
      | zero => omega
      | succ m1' => simp [repeatPath]
    have htakeR : (repeatPath m2 y).take x.length = y.take x.length := by
      cases m2 with
      | zero => omega
      | succ m2' =>
        simp only [repeatPath]
        rw [List.take_append_of_le_length (by omega)]
    have hxy : x = y.take x.length :=
      htakeL.symm.trans (by rw [hrep]; exact htakeR)
    have hySplit : y = x ++ y.drop x.length := by
      have htk := (List.take_append_drop x.length y).symm
      rw [<- hxy] at htk
      exact htk
    cases validPath_append_iff.mp (by rw [<- hySplit]; exact hy.1) with | intro mid hmid =>
      have hmidEq : mid = q := validPath_dst_unique hmid.1 hx.1
      rw [hmidEq] at hmid
      have hnd := hy.2.2
      have hdropSplit : (pathVerts q y).dropLast =
          (pathVerts q x).dropLast ++ (pathVerts q (y.drop x.length)).dropLast := by
        conv => lhs; rw [hySplit, pathVerts_append hmid.1]
        have hne : Not (pathVerts q (y.drop x.length) = []) := by
          cases y.drop x.length <;> simp [pathVerts]
        exact List.dropLast_append_of_ne_nil hne
      rw [hdropSplit, List.nodup_append] at hnd
      have hmemL : Membership.mem (pathVerts q x).dropLast q := by
        cases hxNil : x with
        | nil => rw [hxNil] at hxPos; simp at hxPos
        | cons e rs =>
          simp only [pathVerts]
          have hne : Not (pathVerts e.dst rs = []) := by cases rs <;> simp [pathVerts]
          rw [List.dropLast_cons_of_ne_nil hne]
          exact List.mem_cons_self
      have hmemR : Membership.mem (pathVerts q (y.drop x.length)).dropLast q := by
        cases hd : y.drop x.length with
        | nil =>
          have hdl0 := congrArg List.length hd
          simp only [List.length_drop, List.length_nil] at hdl0
          omega
        | cons e rs =>
          simp only [pathVerts]
          have hne : Not (pathVerts e.dst rs = []) := by cases rs <;> simp [pathVerts]
          rw [List.dropLast_cons_of_ne_nil hne]
          exact List.mem_cons_self
      exact hnd.2.2 q hmemL q hmemR rfl
  have hlenEq : c1.length = c2.length := by
    apply Classical.byContradiction
    intro hne
    by_cases hlt : c1.length < c2.length
    . exact hprefix_impossible hs1 hs2 ha hb heq hlt
    . exact hprefix_impossible hs2 hs1 hb ha heq.symm (by omega)
  have htakeL : (repeatPath a c1).take c1.length = c1 := by
    cases a with | zero => omega | succ a' => simp [repeatPath]
  have htakeR : (repeatPath b c2).take c1.length = c2 := by
    cases b with
    | zero => omega
    | succ b' =>
      rw [hlenEq]
      simp [repeatPath]
  rw [<- htakeL, heq, htakeR]

private theorem strip_prefix_repeat {alpha Q : Type} (pi2 : List (OCNEdge alpha Q)) (hpos : 0 < pi2.length) :
    forall (n : Nat) (pi3 : List (OCNEdge alpha Q)), pi3.length = n ->
      Exists fun k : Nat => Exists fun rho : List (OCNEdge alpha Q) =>
        pi3 = repeatPath k pi2 ++ rho /\ Not (Exists fun rest => rho = pi2 ++ rest) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro pi3 hlen
    by_cases hpref : Exists fun rest => pi3 = pi2 ++ rest
    . cases hpref with | intro rest hrest =>
        have hlt : rest.length < n := by
          have h1 := congrArg List.length hrest
          rw [List.length_append] at h1; omega
        cases ih rest.length hlt rest rfl with | intro k hk => cases hk with | intro rho hrho =>
          refine Exists.intro (k + 1) (Exists.intro rho (And.intro ?_ hrho.2))
          rw [hrest, hrho.1, repeatPath, List.append_assoc]
    . exact Exists.intro 0 (Exists.intro pi3 (And.intro rfl hpref))

/-- **Lemma 30 (Unique Positive Simple Cycle on Accepting Runs of a Unary UOCN):**
In a singleton-alphabet unambiguous one-counter net `(A, s0, c0)`, if an accepting run factors as
`pi1 ++ pi2 ++ pi3` where `pi2` is a positive simple cycle at `p`, then `pi3 = repeatPath k pi2 ++ pi4`
for some `k : Nat` and acyclic path `pi4` (`(pathVerts p pi4).Nodup`, hence `pi4.length < |Q|`). -/
theorem lem30_unamb_single_positive_cycle {Q : Type} [Fintype Q]
    {A : CounterNet Unit Q 1} {s0 p qf : Q} {c0 : Nat}
    (hU : IsUnambiguousFrom A s0 c0)
    {pi1 pi2 pi3 : List (OCNEdge Unit Q)}
    (hv1 : ValidPath A s0 pi1 p)
    (hs2 : IsSimpleCycle A p pi2)
    (hpos2 : 0 < pathEffect pi2)
    (hv3 : ValidPath A p pi3 qf)
    (hfin : Membership.mem A.final qf)
    (hex : ExecutableFrom c0 (pi1 ++ pi2 ++ pi3)) :
    Exists fun k : Nat => Exists fun pi4 : List (OCNEdge Unit Q) =>
      pi3 = repeatPath k pi2 ++ pi4 /\
      ValidPath A p pi4 qf /\
      (pathVerts p pi4).Nodup /\
      pi4.length < Fintype.card Q := by
  cases strip_prefix_repeat pi2 hs2.2.1 pi3.length pi3 rfl with | intro k hk =>
    cases hk with | intro rho hrho =>
      have hvRho : ValidPath A p rho qf := by
        cases validPath_append_iff.mp (by rw [<- hrho.1]; exact hv3) with | intro mid hmid =>
          have hmidEq : mid = p := validPath_dst_unique hmid.1 (validPath_repeatPath hs2.1 k)
          subst hmidEq; exact hmid.2
      have hnd : (pathVerts p rho).Nodup := by
        apply Classical.byContradiction
        intro hnotNd
        cases exists_simple_cycle_of_not_nodup hvRho hnotNd with | intro q hq =>
          cases hq with | intro alpha halpha => cases halpha with | intro pi4 hpi4 =>
            cases hpi4 with | intro beta hbeta =>
              have hrhoEq : rho = alpha ++ pi4 ++ beta := hbeta.1
              have hvAlpha : ValidPath A p alpha q := hbeta.2.1
              have hs4 : IsSimpleCycle A q pi4 := hbeta.2.2.1
              have hvBeta : ValidPath A q beta qf := hbeta.2.2.2
              let pi1' := pi1 ++ repeatPath k pi2
              have hv1' : ValidPath A s0 pi1' p := validPath_append hv1 (validPath_repeatPath hs2.1 k)
              have horigEq : pi1 ++ pi2 ++ pi3 = pi1' ++ pi2 ++ (alpha ++ pi4 ++ beta) := by
                rw [hrho.1, hrhoEq]
                have hcomm : pi2 ++ repeatPath k pi2 = repeatPath k pi2 ++ pi2 := by
                  have h1 : repeatPath (k + 1) pi2 = pi2 ++ repeatPath k pi2 := rfl
                  rw [<- h1, repeatPath_succ_right]
                simp only [pi1', List.append_assoc]
                have h2 : pi2 ++ (repeatPath k pi2 ++ (alpha ++ (pi4 ++ beta))) =
                    (pi2 ++ repeatPath k pi2) ++ (alpha ++ (pi4 ++ beta)) := by simp [List.append_assoc]
                rw [h2, hcomm]; simp [List.append_assoc]
              have hexOrig : ExecutableFrom c0 (pi1' ++ pi2 ++ (alpha ++ pi4 ++ beta)) := by
                rw [<- horigEq]; exact hex
              have hexSplit1 := (executableFrom_append c0 pi1' (pi2 ++ (alpha ++ pi4 ++ beta))).mp
                (by simpa [List.append_assoc] using hexOrig)
              let cA : Nat := ((c0 : Int) + pathEffect pi1').toNat
              have hcAEq : (c0 : Int) + pathEffect pi1' = (cA : Int) := by
                have h1 := hexSplit1.1
                have h2 := minPrefixEffect_le_pathEffect pi1'
                simp only [ExecutableFrom] at h1; omega
              have hexSplit2 := (executableFrom_append cA pi2 (alpha ++ pi4 ++ beta)).mp hexSplit1.2
              let tail2 := alpha ++ repeatPath (pi2.length + 1) pi4 ++ beta
              let m : Nat := 1 + pathDepth tail2
              let run1 := pi1' ++ repeatPath (pi4.length + m) pi2 ++ alpha ++ pi4 ++ beta
              let run2 := pi1' ++ repeatPath m pi2 ++ alpha ++ repeatPath (pi2.length + 1) pi4 ++ beta
              have hvRun1 : ValidPath A s0 run1 qf :=
                validPath_append (validPath_append (validPath_append
                  (validPath_append hv1' (validPath_repeatPath hs2.1 (pi4.length + m))) hvAlpha) hs4.1) hvBeta
              have hvRun2 : ValidPath A s0 run2 qf :=
                validPath_append (validPath_append (validPath_append
                  (validPath_append hv1' (validPath_repeatPath hs2.1 m)) hvAlpha)
                  (validPath_repeatPath hs4.1 (pi2.length + 1))) hvBeta
              have hnn2 : 0 <= pathEffect pi2 := by omega
              have hexRun1 : ExecutableFrom c0 run1 := by
                have hre : run1 = pi1' ++ (repeatPath (pi4.length + m) pi2 ++ (alpha ++ pi4 ++ beta)) := by
                  simp [run1, List.append_assoc]
                rw [hre, executableFrom_append]
                refine And.intro hexSplit1.1 ?_
                rw [executableFrom_append]
                have hmpRep : minPrefixEffect (repeatPath (pi4.length + m) pi2) = minPrefixEffect pi2 :=
                  repeatPath_minPrefixEffect_nonneg hnn2 (pi4.length + m) (by omega)
                refine And.intro (by
                  have h1 := hexSplit2.1
                  simp only [ExecutableFrom] at h1
                  simp only [ExecutableFrom, hmpRep]
                  omega) ?_
                have hcntGe : ((cA : Int) + pathEffect pi2).toNat <=
                    ((cA : Int) + pathEffect (repeatPath (pi4.length + m) pi2)).toNat := by
                  rw [repeatPath_effect]
                  have hmul : 1 * pathEffect pi2 <= ((pi4.length + m : Nat) : Int) * pathEffect pi2 :=
                    Int.mul_le_mul_of_nonneg_right (by omega) hnn2
                  omega
                exact executableFrom_mono hcntGe hexSplit2.2
              have hexRun2 : ExecutableFrom c0 run2 := by
                have hre : run2 = pi1' ++ (repeatPath m pi2 ++ tail2) := by
                  simp [run2, tail2, List.append_assoc]
                rw [hre, executableFrom_append]
                refine And.intro hexSplit1.1 ?_
                rw [executableFrom_append]
                have hmpRep : minPrefixEffect (repeatPath m pi2) = minPrefixEffect pi2 :=
                  repeatPath_minPrefixEffect_nonneg hnn2 m (by omega)
                refine And.intro (by
                  have h1 := hexSplit2.1
                  simp only [ExecutableFrom] at h1
                  simp only [ExecutableFrom, hmpRep]
                  omega) ?_
                simp only [ExecutableFrom]
                rw [repeatPath_effect, <- neg_pathDepth_eq_minPrefixEffect]
                have hmul : (m : Int) * 1 <= (m : Int) * pathEffect pi2 :=
                  Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg m)
                have hmDef : (m : Int) = 1 + (pathDepth tail2 : Int) := by simp [m]
                omega
              have hlenEq : run1.length = run2.length := by
                simp only [run1, run2, List.length_append, repeatPath_length, Nat.add_mul, Nat.one_mul]
                have hcomm : pi4.length * pi2.length = pi2.length * pi4.length := Nat.mul_comm _ _
                omega
              have hrunsEq : run1 = run2 :=
                hU (unaryWord run1.length) qf qf run1 run2
                  hvRun1 hfin (by rw [pathWord_unary]) hexRun1
                  hvRun2 hfin (by rw [pathWord_unary, hlenEq]) hexRun2
              -- Cancel common prefix `pi1' ++ repeatPath m pi2` and common suffix `pi4 ++ beta`.
              have hcommEq : repeatPath pi4.length pi2 ++ alpha = alpha ++ repeatPath pi2.length pi4 := by
                have hL : run1 = (pi1' ++ repeatPath m pi2) ++
                    ((repeatPath pi4.length pi2 ++ alpha) ++ (pi4 ++ beta)) := by
                  simp only [run1]
                  have hadd : repeatPath (pi4.length + m) pi2 =
                      repeatPath m pi2 ++ repeatPath pi4.length pi2 := by
                    rw [Nat.add_comm, <- repeatPath_add]
                  rw [hadd]; simp [List.append_assoc]
                have hR : run2 = (pi1' ++ repeatPath m pi2) ++
                    ((alpha ++ repeatPath pi2.length pi4) ++ (pi4 ++ beta)) := by
                  simp only [run2, repeatPath_succ_right]; simp [List.append_assoc]
                rw [hL, hR] at hrunsEq
                have hmid := List.append_cancel_left hrunsEq
                exact List.append_cancel_right hmid
              by_cases hle : pi2.length <= alpha.length
              . have htakeL : (repeatPath pi4.length pi2 ++ alpha).take pi2.length = pi2 := by
                  cases h4 : pi4.length with
                  | zero => have := hs4.2.1; omega
                  | succ r4 =>
                    simp only [repeatPath, List.append_assoc]
                    exact List.take_left
                have htakeR : (alpha ++ repeatPath pi2.length pi4).take pi2.length = alpha.take pi2.length :=
                  List.take_append_of_le_length hle
                have hpi2Pref : alpha = pi2 ++ alpha.drop pi2.length := by
                  have h1 : pi2 = alpha.take pi2.length :=
                    htakeL.symm.trans (by rw [hcommEq]; exact htakeR)
                  have htk := (List.take_append_drop pi2.length alpha).symm
                  rw [<- h1] at htk
                  exact htk
                apply hrho.2
                exact Exists.intro (alpha.drop pi2.length ++ pi4 ++ beta)
                  (by rw [hrhoEq, hpi2Pref]; simp [List.append_assoc])
              . let u := pi2.take alpha.length
                let v := pi2.drop alpha.length
                have huv : pi2 = u ++ v := (List.take_append_drop alpha.length pi2).symm
                have huLen : u.length = alpha.length := by simp only [u, List.length_take]; omega
                have huEq : u = alpha := by
                  have htakeL : (repeatPath pi4.length pi2 ++ alpha).take alpha.length = u := by
                    cases h4 : pi4.length with
                    | zero => have := hs4.2.1; omega
                    | succ r4 =>
                      simp only [repeatPath, List.append_assoc]
                      rw [List.take_append_of_le_length (by omega)]
                  have htakeR : (alpha ++ repeatPath pi2.length pi4).take alpha.length = alpha :=
                    List.take_left
                  rw [<- htakeL, hcommEq, htakeR]
                have hrepEq : repeatPath pi4.length (v ++ u) = repeatPath pi2.length pi4 := by
                  have h1 : repeatPath pi4.length (u ++ v) ++ u = u ++ repeatPath pi2.length pi4 := by
                    rw [<- huv, huEq]; exact hcommEq
                  rw [repeatPath_rotate_comm u v pi4.length] at h1
                  exact List.append_cancel_left h1
                cases validPath_append_iff.mp (by rw [<- huv]; exact hs2.1) with | intro mid hmid =>
                  have hmidEq : mid = q := validPath_dst_unique (by rw [<- huEq]; exact hmid.1) hvAlpha
                  rw [hmidEq] at hmid
                  have hsRot : IsSimpleCycle A q (v ++ u) :=
                    isSimpleCycle_rotate (by rw [<- huv]; exact hs2) hmid.1 hmid.2
                  have hrotEq : v ++ u = pi4 :=
                    simpleCycle_eq_of_repeat_eq hsRot hs4 hs4.2.1 hs2.2.1 hrepEq
                  apply hrho.2
                  refine Exists.intro (u ++ beta) ?_
                  rw [hrhoEq, <- huEq, <- hrotEq, huv]
                  simp [List.append_assoc]
      have hlenLt : rho.length < Fintype.card Q := by
        have hc := hnd.length_le_card
        rw [pathVerts_length] at hc; omega
      exact Exists.intro k (Exists.intro rho (And.intro hrho.1 (And.intro hvRho (And.intro hnd hlenLt))))

/-- **Lemma 30 Published Exponent-Length Refutation:**
For any positive simple-cycle lengths `|pi2| >= 1, |pi4| >= 1` and multiplier `c`, the published
second run exponent `pi4^|pi2|` produces a run strictly shorter by `|pi4|` than
`pi2^(|pi4| + c * |pi2|) ... pi4`, whereas the repaired exponent `|pi2| + 1` equalizes lengths. -/
theorem lem30_published_exponent_length_refutation
    (l1 l2 l3 l4 l5 c : Nat) (hl4 : 0 < l4) :
    let pubLen1 := l1 + (l4 + c * l2) * l2 + l3 + l4 + l5
    let pubLen2 := l1 + (c * l2) * l2 + l3 + l2 * l4 + l5
    let repLen2 := l1 + (c * l2) * l2 + l3 + (l2 + 1) * l4 + l5
    pubLen2 < pubLen1 /\ pubLen1 - pubLen2 = l4 /\ pubLen1 = repLen2 := by
  have hcomm : l4 * l2 = l2 * l4 := Nat.mul_comm l4 l2
  refine And.intro ?_ (And.intro ?_ ?_)
  . simp only [Nat.add_mul, hcomm]; omega
  . simp only [Nat.add_mul, hcomm]; omega
  . simp only [Nat.add_mul, Nat.one_mul, hcomm]; omega

/-- Repaired counter cap `B_0 = c_0 + 2 * |Q| * ||delta||` for Theorem 31. -/
def unambCapBound {Q : Type} [Fintype Q] (A : CounterNet Unit Q 1) (c0 : Nat) : Nat :=
  c0 + 2 * Fintype.card Q * maxAbsEffect A

/-- State type of the capped finite automaton for Theorem 31: `(q, some c)` tracks exact counter
`0 <= c <= B0`, while `(q, none)` records that the counter has exceeded `B0`. -/
abbrev CapState (Q : Type) (B0 : Nat) : Type := Prod Q (Option (Fin (B0 + 1)))

/-- Single-edge deterministic transition update on `CapState Q B0`. -/
def capStepEdge {Q : Type} [DecidableEq Q] (B0 : Nat) (st : CapState Q B0) (e : OCNEdge Unit Q) :
    Option (CapState Q B0) :=
  if st.1 = e.src then
    match st.2 with
    | none => some (e.dst, none)
    | some c =>
      let nxt : Int := (c.val : Int) + e.eff
      if nxt < 0 then none
      else if hle : nxt <= (B0 : Int) then
        some (e.dst, some (Fin.mk nxt.toNat (by omega)))
      else some (e.dst, none)
  else none

/-- Capped finite automaton `capUFA A s0 c0 B0` tracking counter values in `0..B0` and switching
to a counter-blind copy of the underlying automaton once counter exceeds `B0`. -/
noncomputable def capUFA {Q : Type} [Finite Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) (s0 : Q) (c0 B0 : Nat) (hc0 : c0 <= B0) :
    RS59NFA (CapState Q B0) Unit where
  start := fun st => decide (st = (s0, some (Fin.mk c0 (Nat.lt_succ_of_le hc0))))
  step := fun st _ st' =>
    A.trans.toList.any (fun t =>
      let e : OCNEdge Unit Q :=
        { src := t.1, sym := t.2.1, eff := t.2.2.1 (Fin.mk 0 Nat.zero_lt_one), dst := t.2.2.2 }
      decide (capStepEdge B0 st e = some st'))
  accept := fun st => decide (Membership.mem A.final st.1)

/-- Exact state count of `capUFA`: `|Q| * (B0 + 2)`. -/
theorem capUFA_card {Q : Type} [Fintype Q] (B0 : Nat) :
    Fintype.card (CapState Q B0) = Fintype.card Q * (B0 + 2) := by
  simp only [CapState, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]

private theorem capUFA_step_iff {Q : Type} [Finite Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) (s0 : Q) (c0 B0 : Nat) (hc0 : c0 <= B0)
    (st st' : CapState Q B0) :
    (capUFA A s0 c0 B0 hc0).step st () st' = true <->
      Exists fun e : OCNEdge Unit Q => HasEdge A e /\ capStepEdge B0 st e = some st' := by
  simp only [capUFA, List.any_eq_true, decide_eq_true_eq]
  constructor
  . intro h
    cases h with | intro t ht =>
      let e : OCNEdge Unit Q :=
        { src := t.1, sym := t.2.1, eff := t.2.2.1 (Fin.mk 0 Nat.zero_lt_one), dst := t.2.2.2 }
      have he : HasEdge A e := by
        have htMem := Finset.mem_toList.mp ht.1
        have htEff := eq_eff1 t.2.2.1
        have htuple : (e.src, e.sym, eff1 e.eff, e.dst) = t := by
          cases t with | mk s1 r1 => cases r1 with | mk a1 r2 => cases r2 with | mk v1 d1 =>
            simp only [e, Prod.mk.injEq]
            exact And.intro trivial (And.intro trivial (And.intro htEff.symm trivial))
        simp only [HasEdge, htuple]; exact htMem
      exact Exists.intro e (And.intro he ht.2)
  . intro h
    cases h with | intro e he =>
      refine Exists.intro (e.src, e.sym, eff1 e.eff, e.dst) (And.intro (Finset.mem_toList.mpr he.1) ?_)
      have heEq : ({ src := e.src, sym := e.sym, eff := eff1 e.eff (Fin.mk 0 Nat.zero_lt_one), dst := e.dst } :
          OCNEdge Unit Q) = e := by cases e; rfl
      rw [heEq]; exact he.2

private theorem dif_eq_left {alpha : Type*} {p : Prop} [h : Decidable p]
    {a : p -> alpha} {b : Not p -> alpha} (hp : p) :
    (if h' : p then a h' else b h') = a hp := by
  cases h with
  | isTrue _ => rfl
  | isFalse hnp => exact absurd hp hnp

private theorem dif_eq_right {alpha : Type*} {p : Prop} [h : Decidable p]
    {a : p -> alpha} {b : Not p -> alpha} (hnp : Not p) :
    (if h' : p then a h' else b h') = b hnp := by
  cases h with
  | isTrue hp => exact absurd hp hnp
  | isFalse _ => rfl

/-- Deterministic state trace induced on `CapState Q B0` by an edge path `pi` from state `st`. -/
private def capTrace {Q : Type} [DecidableEq Q] (B0 : Nat) :
    CapState Q B0 -> List (OCNEdge Unit Q) -> Option (List (CapState Q B0))
  | st, [] => some [st]
  | st, e :: rest =>
    match capStepEdge B0 st e with
    | none => none
    | some st' =>
      match capTrace B0 st' rest with
      | none => none
      | some qs => some (st :: qs)

private theorem capTrace_of_nfaRun {Q : Type} [Finite Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) (s0 : Q) (c0 B0 : Nat) (hc0 : c0 <= B0)
    {st stEnd : CapState Q B0} {w : List Unit} {qs : List (CapState Q B0)}
    (hr : NFARun (capUFA A s0 c0 B0 hc0) st w qs stEnd) :
    Exists fun pi : List (OCNEdge Unit Q) =>
      ValidPath A st.1 pi stEnd.1 /\
      pi.length = w.length /\
      capTrace B0 st pi = some qs := by
  induction hr with
  | nil q0 =>
    exact Exists.intro [] (And.intro (ValidPath.nil q0.1) (And.intro rfl rfl))
  | @cons s1 s2 sEnd a w0 qs0 hst hrest ih =>
    cases a
    cases (capUFA_step_iff A s0 c0 B0 hc0 s1 s2).mp hst with | intro e he =>
      have hsrc : e.src = s1.1 := by
        unfold capStepEdge at he
        by_cases h1 : s1.1 = e.src
        . exact h1.symm
        . rw [ite_eq_right h1] at he; cases he.2
      have hdst : e.dst = s2.1 := by
        unfold capStepEdge at he
        rw [ite_eq_left hsrc.symm] at he
        cases hs1 : s1.2 with
        | none =>
          rw [hs1] at he; simp only [Option.some.injEq] at he
          exact congrArg Prod.fst he.2
        | some c =>
          rw [hs1] at he
          dsimp only at he
          by_cases hn : (c.val : Int) + e.eff < 0
          . rw [ite_eq_left hn] at he; cases he.2
          . rw [ite_eq_right hn] at he
            by_cases hb : (c.val : Int) + e.eff <= (B0 : Int)
            . rw [dif_eq_left hb] at he
              simp only [Option.some.injEq] at he; exact congrArg Prod.fst he.2
            . rw [dif_eq_right hb] at he
              simp only [Option.some.injEq] at he; exact congrArg Prod.fst he.2
      cases ih with | intro pi hpi =>
        refine Exists.intro (e :: pi)
          (And.intro (ValidPath.cons hsrc hdst he.1 hpi.1) (And.intro (by simp [hpi.2.1]) ?_))
        simp only [capTrace, he.2, hpi.2.2]

private theorem capUFA_run_of_executable {Q : Type} [Finite Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) (s0 : Q) (c0 B0 : Nat) (hc0 : c0 <= B0) :
    forall {p q : Q} {pi : List (OCNEdge Unit Q)},
      ValidPath A p pi q ->
      (forall (c : Nat) (hc : c <= B0), ExecutableFrom c pi ->
        Exists fun stEnd : CapState Q B0 => Exists fun qs =>
          stEnd.1 = q /\ NFARun (capUFA A s0 c0 B0 hc0) (p, some (Fin.mk c (Nat.lt_succ_of_le hc)))
            (unaryWord pi.length) qs stEnd) /\
      (Exists fun qs =>
        NFARun (capUFA A s0 c0 B0 hc0) (p, none) (unaryWord pi.length) qs (q, none)) := by
  intro p q pi hv
  induction hv with
  | nil p0 =>
    refine And.intro ?_ (Exists.intro [(p0, none)] (NFARun.nil (p0, none)))
    intro c hc _
    exact Exists.intro (p0, some (Fin.mk c (Nat.lt_succ_of_le hc)))
      (Exists.intro [(p0, some (Fin.mk c (Nat.lt_succ_of_le hc)))] (And.intro rfl (NFARun.nil _)))
  | @cons p0 r0 q0 e rest hs hd he hrest ih =>
    have hstepHigh : (capUFA A s0 c0 B0 hc0).step (p0, none) () (r0, none) = true := by
      rw [capUFA_step_iff]
      refine Exists.intro e (And.intro he ?_)
      simp only [capStepEdge, ite_eq_left hs.symm, hd]
    have hhigh : Exists fun qs =>
        NFARun (capUFA A s0 c0 B0 hc0) (p0, none) (unaryWord (e :: rest).length) qs (q0, none) := by
      cases ih.2 with | intro qs hqs =>
        exact Exists.intro ((p0, none) :: qs) (NFARun.cons hstepHigh hqs)
    refine And.intro ?_ hhigh
    intro c hc hex
    simp only [ExecutableFrom, minPrefixEffect] at hex
    have hmp := minPrefixEffect_nonpos rest
    have hnonneg : 0 <= (c : Int) + e.eff := by omega
    let cNext : Nat := ((c : Int) + e.eff).toNat
    have hcNextEq : (c : Int) + e.eff = (cNext : Int) := by omega
    have hexRest : ExecutableFrom cNext rest := by simp only [ExecutableFrom]; omega
    by_cases hle : (c : Int) + e.eff <= (B0 : Int)
    . have hcNextLe : cNext <= B0 := by omega
      have hst : (capUFA A s0 c0 B0 hc0).step
          (p0, some (Fin.mk c (Nat.lt_succ_of_le hc))) ()
          (r0, some (Fin.mk cNext (Nat.lt_succ_of_le hcNextLe))) = true := by
        rw [capUFA_step_iff]
        refine Exists.intro e (And.intro he ?_)
        simp only [capStepEdge, ite_eq_left hs.symm, ite_eq_right (by omega : Not ((c : Int) + e.eff < 0)),
          dif_eq_left hle, hd]
        rfl
      cases ih.1 cNext hcNextLe hexRest with | intro stEnd hstEnd => cases hstEnd with | intro qs hqs =>
        exact Exists.intro stEnd (Exists.intro ((p0, some (Fin.mk c (Nat.lt_succ_of_le hc))) :: qs)
          (And.intro hqs.1 (NFARun.cons hst hqs.2)))
    . have hst : (capUFA A s0 c0 B0 hc0).step
          (p0, some (Fin.mk c (Nat.lt_succ_of_le hc))) () (r0, none) = true := by
        rw [capUFA_step_iff]
        refine Exists.intro e (And.intro he ?_)
        simp only [capStepEdge, ite_eq_left hs.symm, ite_eq_right (by omega : Not ((c : Int) + e.eff < 0)),
          dif_eq_right hle, hd]
      cases ih.2 with | intro qs hqs =>
        exact Exists.intro (q0, none) (Exists.intro ((p0, some (Fin.mk c (Nat.lt_succ_of_le hc))) :: qs)
          (And.intro rfl (NFARun.cons hst hqs)))

private theorem capTrace_decompose {Q : Type} [Finite Q] [DecidableEq Q]
    {A : CounterNet Unit Q 1} {B0 : Nat} :
    forall {p q : Q} {pi : List (OCNEdge Unit Q)} {c : Nat} (hc : c <= B0) {qs : List (CapState Q B0)},
      ValidPath A p pi q ->
      capTrace B0 (p, some (Fin.mk c (Nat.lt_succ_of_le hc))) pi = some qs ->
      ExecutableFrom c pi \/
        Exists fun r : Q => Exists fun sig1 : List (OCNEdge Unit Q) =>
          Exists fun sig2 : List (OCNEdge Unit Q) =>
            pi = sig1 ++ sig2 /\ ValidPath A p sig1 r /\ ValidPath A r sig2 q /\
            ExecutableFrom c sig1 /\ (B0 : Int) < (c : Int) + pathEffect sig1 := by
  intro p q pi
  induction pi generalizing p with
  | nil =>
    intro c hc qs _ _
    exact Or.inl (by simp [ExecutableFrom, minPrefixEffect])
  | cons e rest ih =>
    intro c hc qs hv htr
    cases hv with
    | @cons _ r0 _ _ _ hs hd he hrest =>
      simp only [capTrace] at htr
      have hstep : capStepEdge B0 (p, some (Fin.mk c (Nat.lt_succ_of_le hc))) e =
          if (c : Int) + e.eff < 0 then none
          else if hle : (c : Int) + e.eff <= (B0 : Int) then
            some (r0, some (Fin.mk ((c : Int) + e.eff).toNat (by omega)))
          else some (r0, none) := by
        simp only [capStepEdge, ite_eq_left hs.symm, hd]
      rw [hstep] at htr
      by_cases hn : (c : Int) + e.eff < 0
      . rw [ite_eq_left hn] at htr; cases htr
      . rw [ite_eq_right hn] at htr
        by_cases hle : (c : Int) + e.eff <= (B0 : Int)
        . rw [dif_eq_left hle] at htr
          dsimp only at htr
          let cNext := ((c : Int) + e.eff).toNat
          have hcNextLe : cNext <= B0 := by omega
          have hcNextEq : (c : Int) + e.eff = (cNext : Int) := by omega
          cases htrRest : capTrace B0 (r0, some (Fin.mk cNext (Nat.lt_succ_of_le hcNextLe))) rest with
          | none =>
            have htrNone : capTrace B0 (r0, some (Fin.mk ((c : Int) + e.eff).toNat (by omega))) rest = none := htrRest
            rw [htrNone] at htr; cases htr
          | some qsRest =>
            cases ih hcNextLe hrest htrRest with
            | inl hexRest =>
              left
              simp only [ExecutableFrom, minPrefixEffect]
              simp only [ExecutableFrom] at hexRest
              omega
            | inr hsw =>
              right
              cases hsw with | intro r hr => cases hr with | intro s1 hs1 => cases hs1 with | intro s2 hs2 =>
                refine Exists.intro r (Exists.intro (e :: s1) (Exists.intro s2
                  (And.intro (by rw [hs2.1]; rfl) (And.intro (ValidPath.cons hs hd he hs2.2.1)
                    (And.intro hs2.2.2.1 (And.intro ?_ ?_))))))
                . simp only [ExecutableFrom, minPrefixEffect]
                  have h1 := hs2.2.2.2.1
                  simp only [ExecutableFrom] at h1; omega
                . simp only [pathEffect]; have h2 := hs2.2.2.2.2; omega
        . rw [dif_eq_right hle] at htr
          right
          refine Exists.intro r0 (Exists.intro [e] (Exists.intro rest
            (And.intro rfl (And.intro (ValidPath.cons hs hd he (ValidPath.nil r0))
              (And.intro hrest (And.intro ?_ ?_))))))
          . simp only [ExecutableFrom, minPrefixEffect]; omega
          . simp only [pathEffect]; omega

private theorem exists_last_visit_split {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} (x : Q) :
    forall {a b : Q} {pi : List (OCNEdge alpha Q)},
      ValidPath A a pi b -> Membership.mem (pathVerts a pi) x ->
      Exists fun u : List (OCNEdge alpha Q) => Exists fun v : List (OCNEdge alpha Q) =>
        pi = u ++ v /\ ValidPath A a u x /\ ValidPath A x v b /\
        (forall e rest, v = e :: rest -> Not (Membership.mem (pathVerts e.dst rest) x)) := by
  intro a b pi hv
  induction hv with
  | nil a0 =>
    intro hm
    simp only [pathVerts, List.mem_singleton] at hm
    subst hm
    exact Exists.intro [] (Exists.intro [] (And.intro rfl
      (And.intro (ValidPath.nil x) (And.intro (ValidPath.nil x) (fun _ _ h => by cases h)))))
  | @cons a0 r0 b0 e rest hs hd he hrest ih =>
    subst hd
    intro hm
    by_cases htail : Membership.mem (pathVerts e.dst rest) x
    . cases ih htail with | intro u hu => cases hu with | intro v hv2 =>
        exact Exists.intro (e :: u) (Exists.intro v (And.intro (by rw [hv2.1]; rfl)
          (And.intro (ValidPath.cons hs rfl he hv2.2.1) (And.intro hv2.2.2.1 hv2.2.2.2))))
    . simp only [pathVerts, List.mem_cons] at hm
      cases hm with
      | inl heq =>
        subst heq
        refine Exists.intro [] (Exists.intro (e :: rest)
          (And.intro rfl (And.intro (ValidPath.nil x)
            (And.intro (ValidPath.cons hs rfl he hrest) ?_))))
        intro e0 r1 hcons
        injection hcons with he0 hr1
        subst he0; subst hr1; exact htail
      | inr ht => exact absurd ht htail

private theorem pathEffect_le_of_no_contiguous_pos_cycle {alpha Q : Type} [Finite alpha] [Finite Q]
    [DecidableEq Q] {A : CounterNet alpha Q 1} :
    forall (k : Nat) {p q : Q} {pi : List (OCNEdge alpha Q)} (S : Finset Q),
      ValidPath A p pi q ->
      (forall v, Membership.mem (pathVerts p pi) v -> Membership.mem S v) ->
      S.card <= k ->
      (forall r pre gamma suf, pi = pre ++ gamma ++ suf ->
        ValidPath A p pre r -> ValidPath A r gamma r -> 0 < gamma.length -> pathEffect gamma <= 0) ->
      pathEffect pi <= ((k * maxAbsEffect A : Nat) : Int) := by
  intro k
  induction k with
  | zero =>
    intro p q pi S _ hsub hcard _
    have hpMem : Membership.mem S p := hsub p (by cases pi <;> simp [pathVerts])
    have hpos : 0 < S.card := Finset.card_pos.mpr (Exists.intro p hpMem)
    omega
  | succ k ih =>
    intro p q pi S hv hsub hcard hnocyc
    have hpVert : Membership.mem (pathVerts p pi) p := by cases pi <;> simp [pathVerts]
    cases exists_last_visit_split p hv hpVert with | intro pre hpre =>
      cases hpre with | intro suf hsuf =>
        have hpreNonpos : pathEffect pre <= 0 := by
          cases hpreNil : pre with
          | nil => exact Int.le_refl 0
          | cons e0 r0 =>
            have hcat : pi = [] ++ (e0 :: r0) ++ suf := by rw [hsuf.1, hpreNil]; rfl
            exact hnocyc p [] (e0 :: r0) suf hcat (ValidPath.nil p)
              (by rw [<- hpreNil]; exact hsuf.2.1) (Nat.zero_lt_succ _)
        cases hsn : suf with
        | nil =>
          have hpiEq : pi = pre := by rw [hsuf.1, hsn, List.append_nil]
          rw [hpiEq]
          omega
        | cons e rest =>
          have hvSuf : ValidPath A p (e :: rest) q := by rw [<- hsn]; exact hsuf.2.2.1
          cases hvSuf with
          | @cons _ r0 _ _ _ hs hd he hrest =>
            subst hd
            have hpNotMem : Not (Membership.mem (pathVerts e.dst rest) p) := hsuf.2.2.2 e rest hsn
            have hsubRest : forall v, Membership.mem (pathVerts e.dst rest) v ->
                Membership.mem (S.erase p) v := by
              intro v hvmem
              apply Finset.mem_erase.mpr
              refine And.intro (fun hvp => hpNotMem (by rw [<- hvp]; exact hvmem)) ?_
              apply hsub v
              rw [hsuf.1, pathVerts_append hsuf.2.1, hsn]
              apply List.mem_append_right
              simp only [pathVerts, List.mem_cons]
              exact Or.inr hvmem
            have hcardErase : (S.erase p).card <= k := by
              have h1 := Finset.card_erase_of_mem (hsub p hpVert)
              omega
            have hnocycRest : forall r pre2 gamma suf2, rest = pre2 ++ gamma ++ suf2 ->
                ValidPath A e.dst pre2 r -> ValidPath A r gamma r -> 0 < gamma.length ->
                pathEffect gamma <= 0 := by
              intro r pre2 gamma suf2 hcat2 hvpre2 hvgam hposg
              have hcatFull : pi = (pre ++ [e] ++ pre2) ++ gamma ++ suf2 := by
                rw [hsuf.1, hsn, hcat2]; simp [List.append_assoc]
              have hvpreFull : ValidPath A p (pre ++ [e] ++ pre2) r :=
                validPath_append (validPath_append hsuf.2.1
                  (ValidPath.cons hs rfl he (ValidPath.nil e.dst))) hvpre2
              exact hnocyc r (pre ++ [e] ++ pre2) gamma suf2 hcatFull hvpreFull hvgam hposg
            have hrestLe := ih (S.erase p) hrest hsubRest hcardErase hnocycRest
            have heLe : e.eff <= ((maxAbsEffect A : Nat) : Int) := by
              have habs := hasEdge_abs_le he; omega
            have heffPi : pathEffect pi = pathEffect pre + e.eff + pathEffect rest := by
              rw [hsuf.1, hsn, pathEffect_append, pathEffect]; omega
            simp only [Nat.succ_mul, Nat.cast_add]
            omega

private theorem exists_contiguous_pos_cycle_of_effect_gt {alpha Q : Type} [Finite alpha] [Fintype Q]
    [DecidableEq Q] {A : CounterNet alpha Q 1} {p q : Q} {pi : List (OCNEdge alpha Q)}
    (hv : ValidPath A p pi q)
    (hgt : ((Fintype.card Q * maxAbsEffect A : Nat) : Int) < pathEffect pi) :
    Exists fun r => Exists fun pre : List (OCNEdge alpha Q) =>
      Exists fun gamma : List (OCNEdge alpha Q) => Exists fun suf : List (OCNEdge alpha Q) =>
        pi = pre ++ gamma ++ suf /\ ValidPath A p pre r /\ ValidPath A r gamma r /\
        0 < gamma.length /\ 0 < pathEffect gamma /\ ValidPath A r suf q := by
  apply Classical.byContradiction
  intro hno
  have hle := pathEffect_le_of_no_contiguous_pos_cycle (Fintype.card Q) Finset.univ hv
    (fun v _ => Finset.mem_univ v) (Nat.le_refl _) (by
      intro r pre gamma suf hcat hvpre hvgam hpos
      apply Classical.byContradiction
      intro hposEff
      have hvFull : ValidPath A p (pre ++ gamma ++ suf) q := by rw [<- hcat]; exact hv
      cases validPath_append_iff.mp hvFull with | intro m hm =>
        have hmEq : m = r := validPath_dst_unique hm.1 (validPath_append hvpre hvgam)
        rw [hmEq] at hm
        exact hno (Exists.intro r (Exists.intro pre (Exists.intro gamma (Exists.intro suf
          (And.intro hcat (And.intro hvpre (And.intro hvgam (And.intro hpos (And.intro (by omega) hm.2))))))))))
  omega

/-- Every accepting run of `capUFA` at the repaired threshold `unambCapBound A c0` corresponds to an
executable accepting run of the unary unambiguous OCN `(A, s0, c0)`. -/
private theorem capUFA_sound_executable {Q : Type} [Fintype Q] [DecidableEq Q]
    {A : CounterNet Unit Q 1} {s0 qf : Q} {c0 : Nat}
    (hU : IsUnambiguousFrom A s0 c0)
    {pi : List (OCNEdge Unit Q)} {qs : List (CapState Q (unambCapBound A c0))}
    (hv : ValidPath A s0 pi qf) (hfin : Membership.mem A.final qf)
    (htr : capTrace (unambCapBound A c0)
      (s0, some (Fin.mk c0 (Nat.lt_succ_of_le (Nat.le_add_right c0 _)))) pi = some qs) :
    ExecutableFrom c0 pi := by
  let nQ := Fintype.card Q
  let M := maxAbsEffect A
  let B0 := unambCapBound A c0
  cases capTrace_decompose (Nat.le_add_right c0 _) hv htr with
  | inl hex => exact hex
  | inr hsw =>
    cases hsw with | intro pSw hpSw => cases hpSw with | intro sig1 hsig1 =>
      cases hsig1 with | intro sig2 hsig2 =>
        have hpiEq : pi = sig1 ++ sig2 := hsig2.1
        have hv1 : ValidPath A s0 sig1 pSw := hsig2.2.1
        have hv2 : ValidPath A pSw sig2 qf := hsig2.2.2.1
        have hex1 : ExecutableFrom c0 sig1 := hsig2.2.2.2.1
        have hgtB0 : (B0 : Int) < (c0 : Int) + pathEffect sig1 := hsig2.2.2.2.2
        have hgtQM : ((nQ * M : Nat) : Int) < pathEffect sig1 := by
          have h2 : nQ * M <= 2 * nQ * M := Nat.mul_le_mul_right M (by omega)
          dsimp only [B0, unambCapBound, nQ, M] at hgtB0 h2
          dsimp only [nQ, M]
          omega
        cases exists_contiguous_pos_cycle_of_effect_gt hv1 hgtQM with
        | intro r hr => cases hr with | intro pre hpre => cases hpre with | intro gamma hgam =>
          cases hgam with | intro alpha halpha =>
            have hsig1Eq : sig1 = pre ++ gamma ++ alpha := halpha.1
            have hvPre : ValidPath A s0 pre r := halpha.2.1
            have hvGam : ValidPath A r gamma r := halpha.2.2.1
            have hgamLen : 0 < gamma.length := halpha.2.2.2.1
            have hgamPos : 0 < pathEffect gamma := halpha.2.2.2.2.1
            have hvAlpha : ValidPath A r alpha pSw := halpha.2.2.2.2.2
            cases exists_simple_cycle_in_cycle gamma.length rfl hvGam hgamLen with
            | intro x hx => cases hx with | intro g1 hg1 => cases hg1 with | intro cSimp hcSimp =>
              cases hcSimp with | intro g2 hg2 =>
                have hgamSplit : gamma = g1 ++ cSimp ++ g2 := hg2.1
                have hvG1 : ValidPath A r g1 x := hg2.2.1
                have hsSimp : IsSimpleCycle A x cSimp := hg2.2.2.1
                have hvG2 : ValidPath A x g2 r := hg2.2.2.2
                have hexPreGam : ExecutableFrom c0 (pre ++ gamma) := by
                  have h1 := hex1
                  rw [hsig1Eq, executableFrom_append] at h1
                  exact h1.1
                have hexPreSplit := (executableFrom_append c0 pre gamma).mp hexPreGam
                let cR : Nat := ((c0 : Int) + pathEffect pre).toNat
                have hcREq : (c0 : Int) + pathEffect pre = (cR : Int) := by
                  have h1 := hexPreSplit.1; have h2 := minPrefixEffect_le_pathEffect pre
                  simp only [ExecutableFrom] at h1; omega
                -- Prove `0 < pathEffect cSimp` using unambiguity and `pathEffect` cancellation.
                have hcSimpPos : 0 < pathEffect cSimp := by
                  apply Classical.byContradiction
                  intro hnonpos
                  let tail1 := gamma ++ alpha ++ sig2
                  let tail2 := g1 ++ repeatPath (gamma.length + 1) cSimp ++ g2 ++ alpha ++ sig2
                  let m : Nat := 1 + pathDepth tail1 + pathDepth tail2
                  let r1 := pre ++ repeatPath (cSimp.length + m) gamma ++ gamma ++ alpha ++ sig2
                  let r2 := pre ++ repeatPath m gamma ++ g1 ++ repeatPath (gamma.length + 1) cSimp ++
                    g2 ++ alpha ++ sig2
                  have hvR1 : ValidPath A s0 r1 qf :=
                    validPath_append (validPath_append (validPath_append (validPath_append
                      hvPre (validPath_repeatPath hvGam (cSimp.length + m))) hvGam) hvAlpha) hv2
                  have hvR2 : ValidPath A s0 r2 qf :=
                    validPath_append (validPath_append (validPath_append (validPath_append
                      (validPath_append (validPath_append hvPre (validPath_repeatPath hvGam m)) hvG1)
                      (validPath_repeatPath hsSimp.1 (gamma.length + 1))) hvG2) hvAlpha) hv2
                  have hnnGam : 0 <= pathEffect gamma := by omega
                  have hexR1 : ExecutableFrom c0 r1 := by
                    have hre : r1 = pre ++ (repeatPath (cSimp.length + m) gamma ++ tail1) := by
                      simp [r1, tail1, List.append_assoc]
                    rw [hre, executableFrom_append]
                    refine And.intro hexPreSplit.1 ?_
                    rw [executableFrom_append]
                    have hmp := repeatPath_minPrefixEffect_nonneg hnnGam (cSimp.length + m) (by omega)
                    refine And.intro (by simpa [ExecutableFrom, hmp] using hexPreSplit.2) ?_
                    simp only [ExecutableFrom]
                    rw [repeatPath_effect, <- neg_pathDepth_eq_minPrefixEffect]
                    have hmul : ((cSimp.length + m : Nat) : Int) * 1 <=
                        ((cSimp.length + m : Nat) : Int) * pathEffect gamma :=
                      Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
                    have hmDef : (m : Int) = 1 + (pathDepth tail1 : Int) + (pathDepth tail2 : Int) := by
                      simp [m]
                    omega
                  have hexR2 : ExecutableFrom c0 r2 := by
                    have hre : r2 = pre ++ (repeatPath m gamma ++ tail2) := by
                      simp [r2, tail2, List.append_assoc]
                    rw [hre, executableFrom_append]
                    refine And.intro hexPreSplit.1 ?_
                    rw [executableFrom_append]
                    have hmp := repeatPath_minPrefixEffect_nonneg hnnGam m (by omega)
                    refine And.intro (by simpa [ExecutableFrom, hmp] using hexPreSplit.2) ?_
                    simp only [ExecutableFrom]
                    rw [repeatPath_effect, <- neg_pathDepth_eq_minPrefixEffect]
                    have hmul : (m : Int) * 1 <= (m : Int) * pathEffect gamma :=
                      Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg m)
                    have hmDef : (m : Int) = 1 + (pathDepth tail1 : Int) + (pathDepth tail2 : Int) := by
                      simp [m]
                    omega
                  have hlenEq : r1.length = r2.length := by
                    have hgLen : gamma.length = g1.length + cSimp.length + g2.length := by
                      rw [hgamSplit, List.length_append, List.length_append]
                    simp only [r1, r2, List.length_append, repeatPath_length, Nat.add_mul, Nat.one_mul]
                    have hcomm : cSimp.length * gamma.length = gamma.length * cSimp.length := Nat.mul_comm _ _
                    omega
                  have hrEq : r1 = r2 :=
                    hU (unaryWord r1.length) qf qf r1 r2
                      hvR1 hfin (by rw [pathWord_unary]) hexR1
                      hvR2 hfin (by rw [pathWord_unary, hlenEq]) hexR2
                  have hcommEq : repeatPath cSimp.length gamma ++ g1 =
                      g1 ++ repeatPath gamma.length cSimp := by
                    have hL : r1 = (pre ++ repeatPath m gamma) ++
                        ((repeatPath cSimp.length gamma ++ g1) ++ (cSimp ++ g2 ++ alpha ++ sig2)) := by
                      have hadd : repeatPath (cSimp.length + m) gamma =
                          repeatPath m gamma ++ repeatPath cSimp.length gamma := by
                        rw [Nat.add_comm, <- repeatPath_add]
                      have hstep1 : r1 = (pre ++ repeatPath (cSimp.length + m) gamma) ++
                          (gamma ++ (alpha ++ sig2)) := by simp [r1, List.append_assoc]
                      rw [hstep1, hadd]
                      have htailEq : gamma ++ (alpha ++ sig2) =
                          g1 ++ (cSimp ++ g2 ++ alpha ++ sig2) := by
                        rw [hgamSplit]; simp [List.append_assoc]
                      rw [htailEq]; simp [List.append_assoc]
                    have hR : r2 = (pre ++ repeatPath m gamma) ++
                        ((g1 ++ repeatPath gamma.length cSimp) ++ (cSimp ++ g2 ++ alpha ++ sig2)) := by
                      simp only [r2, repeatPath_succ_right]; simp [List.append_assoc]
                    rw [hL, hR] at hrEq
                    exact List.append_cancel_right (List.append_cancel_left hrEq)
                  have heffEq := congrArg pathEffect hcommEq
                  simp only [pathEffect_append, repeatPath_effect] at heffEq
                  have hposL : 0 < (cSimp.length : Int) * pathEffect gamma :=
                    Int.mul_pos (by have := hsSimp.2.1; omega) hgamPos
                  have hnonposR : (gamma.length : Int) * pathEffect cSimp <= 0 :=
                    Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (by omega)
                  omega
                -- Now `cSimp` is a positive simple cycle in `sig1 = (pre ++ g1) ++ cSimp ++ (g2 ++ alpha)`.
                let pi1 := pre ++ g1
                let alpha' := g2 ++ alpha
                have hsig1Alt : sig1 = pi1 ++ cSimp ++ alpha' := by
                  rw [hsig1Eq, hgamSplit]; simp [pi1, alpha', List.append_assoc]
                have hvPi1 : ValidPath A s0 pi1 x := validPath_append hvPre hvG1
                have hvAlpha' : ValidPath A x alpha' pSw := validPath_append hvG2 hvAlpha
                have hexPi1C : ExecutableFrom c0 (pi1 ++ cSimp) := by
                  have h1 := hex1
                  rw [hsig1Alt, executableFrom_append] at h1
                  exact h1.1
                have hexPi1Split := (executableFrom_append c0 pi1 cSimp).mp hexPi1C
                let K : Nat := 1 + pathDepth (alpha' ++ sig2)
                let tilde := (pi1 ++ repeatPath (K - 1) cSimp) ++ cSimp ++ (alpha' ++ sig2)
                have hvTilde : ValidPath A s0 tilde qf :=
                  validPath_append (validPath_append (validPath_append hvPi1
                    (validPath_repeatPath hsSimp.1 (K - 1))) hsSimp.1) (validPath_append hvAlpha' hv2)
                have hnnSimp : 0 <= pathEffect cSimp := by omega
                have hexTilde : ExecutableFrom c0 tilde := by
                  have hre : tilde = pi1 ++ (repeatPath K cSimp ++ (alpha' ++ sig2)) := by
                    simp only [tilde, List.append_assoc]
                    have hrep : repeatPath (K - 1) cSimp ++ cSimp = repeatPath K cSimp := by
                      have hK : K = (K - 1) + 1 := by omega
                      conv => rhs; rw [hK, repeatPath_succ_right]
                    have h1 : repeatPath (K - 1) cSimp ++ (cSimp ++ (alpha' ++ sig2)) =
                        (repeatPath (K - 1) cSimp ++ cSimp) ++ (alpha' ++ sig2) := by
                      simp [List.append_assoc]
                    rw [h1, hrep]
                  rw [hre, executableFrom_append]
                  refine And.intro hexPi1Split.1 ?_
                  rw [executableFrom_append]
                  have hmp := repeatPath_minPrefixEffect_nonneg hnnSimp K (by omega)
                  refine And.intro (by simpa [ExecutableFrom, hmp] using hexPi1Split.2) ?_
                  simp only [ExecutableFrom]
                  rw [repeatPath_effect, <- neg_pathDepth_eq_minPrefixEffect]
                  have hmul : (K : Int) * 1 <= (K : Int) * pathEffect cSimp :=
                    Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg K)
                  have hKDef : (K : Int) = 1 + (pathDepth (alpha' ++ sig2) : Int) := by simp [K]
                  omega
                cases lem30_unamb_single_positive_cycle hU
                    (validPath_append hvPi1 (validPath_repeatPath hsSimp.1 (K - 1)))
                    hsSimp hcSimpPos (validPath_append hvAlpha' hv2) hfin hexTilde with
                | intro rRep hrRep => cases hrRep with | intro pi4 hpi4 =>
                  have hdecomp : alpha' ++ sig2 = repeatPath rRep cSimp ++ pi4 := hpi4.1
                  have hvPi4 : ValidPath A x pi4 qf := hpi4.2.1
                  have hpi4Lt : pi4.length < nQ := hpi4.2.2.2
                  have hminSig2 : -((2 * nQ * M : Nat) : Int) <= minPrefixEffect sig2 := by
                    by_cases hle : rRep * cSimp.length <= alpha'.length
                    . have hsig2Drop : sig2 = pi4.drop (alpha'.length - rRep * cSimp.length) := by
                        have h1 := congrArg (List.drop alpha'.length) hdecomp
                        rw [List.drop_left] at h1
                        rw [h1, List.drop_append,
                          List.drop_eq_nil_of_le (by rw [repeatPath_length]; exact hle),
                          List.nil_append, repeatPath_length]
                      have hsig2Len : sig2.length <= nQ := by
                        rw [hsig2Drop, List.length_drop]; omega
                      have hbd := validPath_effect_bounds hv2
                      have hmul : sig2.length * M <= 2 * nQ * M := by
                        have h1 : sig2.length * M <= nQ * M := Nat.mul_le_mul_right M hsig2Len
                        have h2 : nQ * M <= 2 * nQ * M := Nat.mul_le_mul_right M (by omega)
                        omega
                      have hminBd := hbd.1
                      dsimp only [M, nQ] at hmul hminBd
                      dsimp only [M, nQ]
                      omega
                    . have hcPos : 0 < cSimp.length := hsSimp.2.1
                      let qDiv := alpha'.length / cSimp.length
                      let rem := alpha'.length % cSimp.length
                      have hremLt : rem < cSimp.length := Nat.mod_lt _ hcPos
                      have hdivEq : qDiv * cSimp.length + rem = alpha'.length := by
                        have h1 := Nat.div_add_mod alpha'.length cSimp.length
                        rw [Nat.mul_comm] at h1; exact h1
                      have hqLt : qDiv < rRep := by
                        apply Classical.byContradiction
                        intro hge
                        have h1 : rRep * cSimp.length <= qDiv * cSimp.length :=
                          Nat.mul_le_mul_right _ (by omega)
                        omega
                      have hrSplit : rRep = qDiv + 1 + (rRep - qDiv - 1) := by omega
                      have hrepSplit : repeatPath rRep cSimp =
                          (repeatPath qDiv cSimp ++ cSimp.take rem) ++
                          (cSimp.drop rem ++ repeatPath (rRep - qDiv - 1) cSimp) := by
                        have hstep1 : repeatPath rRep cSimp =
                            repeatPath qDiv cSimp ++ (cSimp ++ repeatPath (rRep - qDiv - 1) cSimp) := by
                          conv => lhs; rw [hrSplit, <- repeatPath_add, <- repeatPath_add]
                          simp only [repeatPath, List.append_nil, List.append_assoc]
                        have hmid : cSimp ++ repeatPath (rRep - qDiv - 1) cSimp =
                            cSimp.take rem ++ (cSimp.drop rem ++ repeatPath (rRep - qDiv - 1) cSimp) := by
                          rw [<- List.append_assoc, List.take_append_drop]
                        rw [hstep1, hmid, List.append_assoc]
                      have hdecomp2 : alpha' ++ sig2 =
                          (repeatPath qDiv cSimp ++ cSimp.take rem) ++
                          (cSimp.drop rem ++ repeatPath (rRep - qDiv - 1) cSimp ++ pi4) := by
                        rw [hdecomp, hrepSplit]; simp
                      have hprefLen : alpha'.length = (repeatPath qDiv cSimp ++ cSimp.take rem).length := by
                        simp only [List.length_append, repeatPath_length, List.length_take]; omega
                      have hsig2Eq : sig2 = cSimp.drop rem ++ repeatPath (rRep - qDiv - 1) cSimp ++ pi4 :=
                        (List.append_inj hdecomp2 hprefLen).2
                      let vTail := cSimp.drop rem
                      have hvV : Exists fun y => ValidPath A y vTail x := by
                        cases validPath_append_iff.mp (by rw [List.take_append_drop rem cSimp]; exact hsSimp.1) with
                        | intro y hy => exact Exists.intro y hy.2
                      cases hvV with | intro y hyV =>
                        have hsimpLen : cSimp.length <= nQ := isSimpleCycle_length_le hsSimp
                        have hvLen : vTail.length <= nQ := by
                          simp only [vTail, List.length_drop]; omega
                        have hbdV := validPath_effect_bounds hyV
                        have hbdC := validPath_effect_bounds hsSimp.1
                        have hbd4 := validPath_effect_bounds hvPi4
                        have hmulV : vTail.length * M <= nQ * M := Nat.mul_le_mul_right M hvLen
                        have hmulC : cSimp.length * M <= nQ * M := Nat.mul_le_mul_right M hsimpLen
                        have hmul4 : pi4.length * M <= nQ * M := Nat.mul_le_mul_right M (by omega)
                        have hminRep : -((nQ * M : Nat) : Int) <=
                            minPrefixEffect (repeatPath (rRep - qDiv - 1) cSimp) := by
                          cases hrrem : rRep - qDiv - 1 with
                          | zero =>
                            simp only [repeatPath, minPrefixEffect]
                            have := Int.natCast_nonneg (nQ * M); omega
                          | succ r' =>
                            rw [repeatPath_minPrefixEffect_nonneg hnnSimp (r' + 1) (Nat.succ_pos _)]
                            have h1 := hbdC.1
                            dsimp only [M, nQ] at hmulC h1
                            dsimp only [M, nQ]
                            omega
                        have heffRep : 0 <= pathEffect (repeatPath (rRep - qDiv - 1) cSimp) := by
                          rw [repeatPath_effect]
                          exact Int.mul_nonneg (Int.natCast_nonneg _) hnnSimp
                        rw [hsig2Eq, minPrefixEffect_append, minPrefixEffect_append, pathEffect_append]
                        have h1 := hbdV.1; have h2 := hbdV.2.2.1; have h3 := hbd4.1
                        have h2nQ : ((2 * nQ * M : Nat) : Int) = ((nQ * M : Nat) : Int) + ((nQ * M : Nat) : Int) := by
                          have : 2 * nQ * M = nQ * M + nQ * M := by
                            rw [Nat.mul_assoc, Nat.two_mul]
                          rw [this, Nat.cast_add]
                        dsimp only [vTail, M, nQ] at hmulV hmulC hmul4 h2nQ h1 h2 h3 hminRep
                        dsimp only [M, nQ]
                        omega
                  rw [hpiEq, executableFrom_append]
                  refine And.intro hex1 ?_
                  simp only [ExecutableFrom]
                  have h1 := minPrefixEffect_le_pathEffect sig1
                  simp only [ExecutableFrom] at hex1
                  dsimp only [B0, unambCapBound, nQ, M] at hgtB0 hminSig2
                  omega

/-- Exact language equivalence of `capUFA` at the repaired threshold `unambCapBound A c0`
for any unary unambiguous one-counter net `(A, s0, c0)`. -/
theorem capUFA_accepts_iff {Q : Type} [Fintype Q] [DecidableEq Q]
    {A : CounterNet Unit Q 1} {s0 : Q} {c0 : Nat}
    (hU : IsUnambiguousFrom A s0 c0) (n : Nat) :
    (capUFA A s0 c0 (unambCapBound A c0) (Nat.le_add_right c0 _)).accepts (unaryWord n) <->
      UnaryLangFrom A s0 c0 n := by
  let B0 := unambCapBound A c0
  let hc0 : c0 <= B0 := Nat.le_add_right c0 _
  let N := capUFA A s0 c0 B0 hc0
  constructor
  . intro hacc
    cases hacc with | intro st0 hst0 => cases hst0 with | intro stEnd hstEnd =>
      have hst0Eq : st0 = (s0, some (Fin.mk c0 (Nat.lt_succ_of_le hc0))) := by
        simpa [N, capUFA] using hstEnd.1
      subst hst0Eq
      have hfin : Membership.mem A.final stEnd.1 := by
        simpa [N, capUFA] using hstEnd.2.2
      cases (nfaRun_iff_reaches N _ (unaryWord n) stEnd).mpr hstEnd.2.1 with | intro qs hqs =>
        cases capTrace_of_nfaRun A s0 c0 B0 hc0 hqs with | intro pi hpi =>
          have hlen : pi.length = n := by rw [hpi.2.1, unaryWord_length]
          have hex : ExecutableFrom c0 pi := capUFA_sound_executable hU hpi.1 hfin hpi.2.2
          rw [unaryLangFrom_iff]
          exact Exists.intro stEnd.1 (Exists.intro pi (And.intro hpi.1 (And.intro hfin (And.intro hex hlen))))
  . intro hlang
    rw [unaryLangFrom_iff] at hlang
    cases hlang with | intro qf hqf => cases hqf with | intro pi hpi =>
      cases (capUFA_run_of_executable A s0 c0 B0 hc0 hpi.1).1 c0 hc0 hpi.2.2.1 with
      | intro stEnd hstEnd => cases hstEnd with | intro qs hqs =>
        refine Exists.intro (s0, some (Fin.mk c0 (Nat.lt_succ_of_le hc0)))
          (Exists.intro stEnd (And.intro (by simp [capUFA]) (And.intro ?_ ?_)))
        . rw [<- hpi.2.2.2]
          exact (nfaRun_iff_reaches N _ _ _).mp (Exists.intro qs hqs.2)
        . simp only [capUFA, decide_eq_true_eq, hqs.1]
          exact hpi.2.1

/-- `capUFA` at the repaired threshold `unambCapBound A c0` is an unambiguous finite automaton. -/
theorem capUFA_unambiguous {Q : Type} [Fintype Q] [DecidableEq Q]
    {A : CounterNet Unit Q 1} {s0 : Q} {c0 : Nat}
    (hU : IsUnambiguousFrom A s0 c0) :
    IsUnambiguousNFA (capUFA A s0 c0 (unambCapBound A c0) (Nat.le_add_right c0 _)) := by
  let B0 := unambCapBound A c0
  let hc0 : c0 <= B0 := Nat.le_add_right c0 _
  intro w st0 st0' stEnd stEnd' qs qs' hs1 hr1 ha1 hs2 hr2 ha2
  have hst0Eq : st0 = (s0, some (Fin.mk c0 (Nat.lt_succ_of_le hc0))) := by simpa [capUFA] using hs1
  have hst0Eq' : st0' = (s0, some (Fin.mk c0 (Nat.lt_succ_of_le hc0))) := by simpa [capUFA] using hs2
  subst hst0Eq; subst hst0Eq'
  have hfin1 : Membership.mem A.final stEnd.1 := by simpa [capUFA] using ha1
  have hfin2 : Membership.mem A.final stEnd'.1 := by simpa [capUFA] using ha2
  cases capTrace_of_nfaRun A s0 c0 B0 hc0 hr1 with | intro pi1 hpi1 =>
    cases capTrace_of_nfaRun A s0 c0 B0 hc0 hr2 with | intro pi2 hpi2 =>
      have hex1 := capUFA_sound_executable hU hpi1.1 hfin1 hpi1.2.2
      have hex2 := capUFA_sound_executable hU hpi2.1 hfin2 hpi2.2.2
      have hpiEq : pi1 = pi2 :=
        hU (unaryWord w.length) stEnd.1 stEnd'.1 pi1 pi2
          hpi1.1 hfin1 (by rw [pathWord_unary, hpi1.2.1]) hex1
          hpi2.1 hfin2 (by rw [pathWord_unary, hpi2.2.1]) hex2
      have hoptEq : some qs = some qs' := by
        rw [<- hpi1.2.2, hpiEq, hpi2.2.2]
      injection hoptEq

/-- **Theorem 31 (Unary Unambiguous OCN Universality Reduction with Repaired Cap `B_0`):**
For any unary unambiguous one-counter net `(A, s0, c0)` with repaired counter threshold
`B_0 = c_0 + 2 * |Q| * ||delta||`, `IsUniversalFrom A s0 c0` holds iff the `|Q| * (B_0 + 2)`-state
UFA `capUFA A s0 c0 B_0` is universal, iff `UnaryLangFrom A s0 c0 k` holds for every
`0 <= k <= |Q| * (B_0 + 2)` (giving an `NL` decision procedure under unary weights). -/
theorem thm31_unary_unamb_univ_iff {Q : Type} [Fintype Q] [DecidableEq Q]
    {A : CounterNet Unit Q 1} {s0 : Q} {c0 : Nat}
    (hU : IsUnambiguousFrom A s0 c0) :
    let B0 := unambCapBound A c0
    let N := capUFA A s0 c0 B0 (Nat.le_add_right c0 _)
    IsUnambiguousNFA N /\
    Fintype.card (CapState Q B0) = Fintype.card Q * (B0 + 2) /\
    (IsUniversalFrom A s0 c0 <-> forall w : List Unit, N.accepts w) /\
    (IsUniversalFrom A s0 c0 <->
      forall k : Nat, k <= Fintype.card Q * (B0 + 2) -> UnaryLangFrom A s0 c0 k) := by
  let B0 := unambCapBound A c0
  let hc0 : c0 <= B0 := Nat.le_add_right c0 _
  let N := capUFA A s0 c0 B0 hc0
  have hNU : IsUnambiguousNFA N := capUFA_unambiguous hU
  have hcard : Fintype.card (CapState Q B0) = Fintype.card Q * (B0 + 2) := capUFA_card B0
  have hwUnary : forall w : List Unit, w = unaryWord w.length := by
    intro w
    induction w with
    | nil => rfl
    | cons a rest ih =>
      cases a; simp only [List.length_cons, unaryWord, List.replicate_succ]
      exact congrArg (List.cons ()) ih
  have heqUFA : IsUniversalFrom A s0 c0 <-> forall w : List Unit, N.accepts w := by
    constructor
    . intro huniv w
      rw [hwUnary w, capUFA_accepts_iff hU]
      exact huniv (unaryWord w.length)
    . intro huniv w
      rw [hwUnary w]
      exact (capUFA_accepts_iff hU w.length).mp (huniv (unaryWord w.length))
  have heqColc : IsUniversalFrom A s0 c0 <->
      forall k : Nat, k <= Fintype.card Q * (B0 + 2) -> UnaryLangFrom A s0 c0 k := by
    rw [heqUFA, lem29_unary_ufa_univ_iff N hNU, hcard]
    constructor
    . intro h k hk; exact (capUFA_accepts_iff hU k).mp (h k hk)
    . intro h k hk; exact (capUFA_accepts_iff hU k).mpr (h k hk)
  exact And.intro hNU (And.intro hcard (And.intro heqUFA heqColc))

/-- Concrete `2`-state unary deterministic (hence unambiguous) OCN refuting the published
threshold `B_0 = |Q| * ||delta||` in Theorem 31 (`0 --(+1)--> 1`, `1 --(-1)--> 1`, `c_0 = 2`). -/
private def refThm31OCN : CounterNet Unit (Fin 2) 1 where
  init := {Fin.mk 0 (by decide)}
  final := {Fin.mk 0 (by decide), Fin.mk 1 (by decide)}
  trans :=
    {(Fin.mk 0 (by decide), (), eff1 1, Fin.mk 1 (by decide)),
     (Fin.mk 1 (by decide), (), eff1 (-1), Fin.mk 1 (by decide))}

/-- **Theorem 31 Published `B_0 = |Q| * ||delta||` Refutation Witness (`|Q| = 2, ||delta|| = 1, c_0 = 2`):**
In `refThm31OCN`, the OCN is unambiguous from `(0, 2)` and `c_0 = 2 <= |Q| * ||delta|| = 2`,
yet: (1) the accepting run on `unaryWord 4` exceeds `|Q| * ||delta|| = 2` (reaching `3`) and still
drops to `0`; (2) `capUFA` at the published threshold `B_0 = 2` falsely accepts `unaryWord 5`
(in fact every word), while `refThm31OCN` rejects `unaryWord 5`; and (3) `capUFA` at the repaired
threshold `unambCapBound refThm31OCN 2 = 6` correctly rejects `unaryWord 5`. -/
theorem thm31_published_B0_refutation :
    let q0 : Fin 2 := Fin.mk 0 (by decide)
    let pubB0 : Nat := Fintype.card (Fin 2) * maxAbsEffect refThm31OCN
    pubB0 = 2 /\
    IsUnambiguousFrom refThm31OCN q0 2 /\
    (capUFA refThm31OCN q0 2 2 (Nat.le_refl 2)).accepts (unaryWord 5) /\
    Not (UnaryLangFrom refThm31OCN q0 2 5) /\
    Not ((capUFA refThm31OCN q0 2 (unambCapBound refThm31OCN 2) (Nat.le_add_right 2 _)).accepts
      (unaryWord 5)) := by
  let q0 : Fin 2 := Fin.mk 0 (by decide)
  let q1 : Fin 2 := Fin.mk 1 (by decide)
  let e01 : OCNEdge Unit (Fin 2) := { src := q0, sym := (), eff := 1, dst := q1 }
  let e11 : OCNEdge Unit (Fin 2) := { src := q1, sym := (), eff := -1, dst := q1 }
  have he01 : HasEdge refThm31OCN e01 := by simp [HasEdge, refThm31OCN, e01, q0, q1]
  have he11 : HasEdge refThm31OCN e11 := by simp [HasEdge, refThm31OCN, e11, q1]
  have hM : maxAbsEffect refThm31OCN = 1 := by simp only [maxAbsEffect, refThm31OCN]; decide
  have hpub : Fintype.card (Fin 2) * maxAbsEffect refThm31OCN = 2 := by
    rw [Fintype.card_fin, hM]
  have hedgeCases : forall e : OCNEdge Unit (Fin 2), HasEdge refThm31OCN e -> e = e01 \/ e = e11 := by
    intro e he
    cases e with | mk s a f d =>
      cases a
      simp only [HasEdge, refThm31OCN, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he
      cases he with
      | inl h =>
        have hf := eff1_inj h.2.2.1
        left; rw [h.1, hf, h.2.2.2]
      | inr h =>
        have hf := eff1_inj h.2.2.1
        right; rw [h.1, hf, h.2.2.2]
  have hdet : IsDeterministicOCN refThm31OCN := by
    refine And.intro ?_ ?_
    . intro q a; cases a
      by_cases hq0 : q = q0
      . subst hq0; exact Exists.intro e01 (And.intro he01 (And.intro rfl rfl))
      . have hq1 : q = q1 := Fin.ext (by
          have hne : Not (q.val = 0) := fun h0 => hq0 (Fin.ext h0)
          have hlt := q.isLt
          change q.val = 1
          omega)
        subst hq1; exact Exists.intro e11 (And.intro he11 (And.intro rfl rfl))
    . intro e1 e2 h1 h2 hs _
      cases hedgeCases e1 h1 with
      | inl h1a =>
        cases hedgeCases e2 h2 with
        | inl h2a => rw [h1a, h2a]
        | inr h2b => rw [h1a, h2b] at hs; simp [e01, e11, q0, q1] at hs
      | inr h1b =>
        cases hedgeCases e2 h2 with
        | inl h2a => rw [h1b, h2a] at hs; simp [e01, e11, q0, q1] at hs
        | inr h2b => rw [h1b, h2b]
  have hU : IsUnambiguousFrom refThm31OCN q0 2 := by
    intro w f1 f2 p1 p2 hv1 _ hw1 _ hv2 _ hw2 _
    exact (det_validPath_unique hdet hv1 hv2 (hw1.trans hw2.symm)).1
  have hpubAcc5 : (capUFA refThm31OCN q0 2 2 (Nat.le_refl 2)).accepts (unaryWord 5) := by
    let Np := capUFA refThm31OCN q0 2 2 (Nat.le_refl 2)
    have hst0 : Np.step (q0, some (Fin.mk 2 (by decide))) () (q1, none) = true := by
      rw [capUFA_step_iff]
      refine Exists.intro e01 (And.intro he01 ?_)
      simp [capStepEdge, e01, q0, q1]
    have hstH : Np.step (q1, none) () (q1, none) = true := by
      rw [capUFA_step_iff]
      refine Exists.intro e11 (And.intro he11 ?_)
      simp [capStepEdge, e11, q1]
    have hrun : NFARun Np (q0, some (Fin.mk 2 (by decide))) (unaryWord 5)
        [(q0, some (Fin.mk 2 (by decide))), (q1, none), (q1, none), (q1, none), (q1, none), (q1, none)]
        (q1, none) :=
      NFARun.cons hst0 (NFARun.cons hstH (NFARun.cons hstH (NFARun.cons hstH
        (NFARun.cons hstH (NFARun.nil _)))))
    exact Exists.intro (q0, some (Fin.mk 2 (by decide))) (Exists.intro (q1, none)
      (And.intro (by simp [capUFA]) (And.intro ((nfaRun_iff_reaches Np _ _ _).mp (Exists.intro _ hrun))
        (by simp [capUFA, refThm31OCN, q1]))))
  have hnot5 : Not (UnaryLangFrom refThm31OCN q0 2 5) := by
    intro h
    rw [unaryLangFrom_iff] at h
    cases h with | intro qf hqf => cases hqf with | intro pi hpi =>
      let pi5 : List (OCNEdge Unit (Fin 2)) := [e01, e11, e11, e11, e11]
      have hv5 : ValidPath refThm31OCN q0 pi5 q1 :=
        ValidPath.cons rfl rfl he01 (ValidPath.cons rfl rfl he11
          (ValidPath.cons rfl rfl he11 (ValidPath.cons rfl rfl he11
            (ValidPath.cons rfl rfl he11 (ValidPath.nil q1)))))
      have hEq := (det_validPath_unique hdet hpi.1 hv5 (by rw [pathWord_unary, pathWord_unary, hpi.2.2.2]; rfl)).1
      have hex := hpi.2.2.1
      rw [hEq] at hex
      simp [ExecutableFrom, pi5, minPrefixEffect, e01, e11] at hex
  have hrepNot5 : Not ((capUFA refThm31OCN q0 2 (unambCapBound refThm31OCN 2) (Nat.le_add_right 2 _)).accepts
      (unaryWord 5)) := by
    intro hacc
    exact hnot5 ((capUFA_accepts_iff hU 5).mp hacc)
  exact And.intro hpub (And.intro hU (And.intro hpubAcc5 (And.intro hnot5 hrepNot5)))

/-! ## Section 3: Structural Unambiguity and Initial-Value Universality (Lemmas 32, 33 and Theorem 34) -/

/-- **Lemma 32 (Structural Unambiguity Equivalence):**
An OCN `(A, s0)` is structurally unambiguous iff its underlying finite automaton is unambiguous. -/
theorem lem32_structural_unamb_iff_underlying {alpha Q : Type} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (s0 : Q) :
    IsStructurallyUnambiguous A s0 <-> IsUnderlyingUnambiguous A s0 := by
  constructor
  . intro hsu w q1 q2 pi1 pi2 hv1 hf1 hw1 hv2 hf2 hw2
    let c0 := (pi1.length + pi2.length) * maxAbsEffect A
    have hbd1 := validPath_effect_bounds hv1
    have hbd2 := validPath_effect_bounds hv2
    have hmul1 : pi1.length * maxAbsEffect A <= c0 :=
      Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    have hmul2 : pi2.length * maxAbsEffect A <= c0 :=
      Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    have hex1 : ExecutableFrom c0 pi1 := by
      simp only [ExecutableFrom]; have := hbd1.1; omega
    have hex2 : ExecutableFrom c0 pi2 := by
      simp only [ExecutableFrom]; have := hbd2.1; omega
    exact hsu c0 w q1 q2 pi1 pi2 hv1 hf1 hw1 hex1 hv2 hf2 hw2 hex2
  . intro hu c0 w q1 q2 pi1 pi2 hv1 hf1 hw1 _ hv2 hf2 hw2 _
    exact hu w q1 q2 pi1 pi2 hv1 hf1 hw1 hv2 hf2 hw2

/-- Co-reachability of a state `q`: there is a valid path from `q` to some accepting state. -/
def IsCoReachable {alpha Q : Type} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (q : Q) : Prop :=
  Exists fun qf => Exists fun pi => ValidPath A q pi qf /\ Membership.mem A.final qf

/-- Trimness from `s0`: every state reachable from `s0` is co-reachable (can reach `A.final`). -/
def IsTrimFrom {alpha Q : Type} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (s0 : Q) : Prop :=
  forall q : Q, IsReachableFrom A s0 q -> IsCoReachable A q

private theorem exists_simple_path_le_effect_unamb {alpha Q : Type} [Finite alpha] [Fintype Q]
    {A : CounterNet alpha Q 1} {s0 : Q} (hnn : CondNNSimpleCycles A s0) :
    forall (n : Nat) {q : Q} {pi : List (OCNEdge alpha Q)},
      pi.length = n -> ValidPath A s0 pi q ->
      Exists fun tau => ValidPath A s0 tau q /\ tau.length < Fintype.card Q /\
        pathEffect tau <= pathEffect pi := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro q pi hlen hv
    by_cases hlt : pi.length < Fintype.card Q
    . exact Exists.intro pi (And.intro hv (And.intro hlt (Int.le_refl _)))
    . cases exists_simple_cycle_of_len_ge hv (by omega) with | intro x hx =>
        cases hx with | intro pre hpre => cases hpre with | intro cyc hcyc =>
          cases hcyc with | intro suf hsuf =>
            have hcycNN : 0 <= pathEffect cyc :=
              hnn x cyc (Exists.intro pre hsuf.2.1) hsuf.2.2.1
            have hshort : (pre ++ suf).length < n := by
              have h1 : pi.length = pre.length + cyc.length + suf.length := by
                rw [hsuf.1, List.length_append, List.length_append]
              have hpos := hsuf.2.2.1.2.1
              simp only [List.length_append]; omega
            cases ih (pre ++ suf).length hshort rfl (validPath_append hsuf.2.1 hsuf.2.2.2) with
            | intro tau htau =>
              refine Exists.intro tau (And.intro htau.1 (And.intro htau.2.1 ?_))
              have heq : pathEffect pi = pathEffect (pre ++ suf) + pathEffect cyc := by
                rw [hsuf.1, pathEffect_append, pathEffect_append, pathEffect_append]; omega
              omega

private theorem exists_take_eq_min_and_max_unamb {alpha Q : Type} (pi : List (OCNEdge alpha Q)) :
    (Exists fun i => i <= pi.length /\ pathEffect (pi.take i) = minPrefixEffect pi) /\
    (Exists fun j => j <= pi.length /\ pathEffect (pi.take j) = maxPrefixEffect pi) := by
  induction pi with
  | nil =>
    exact And.intro (Exists.intro 0 (And.intro (Nat.le_refl 0) rfl))
      (Exists.intro 0 (And.intro (Nat.le_refl 0) rfl))
  | cons e rest ih =>
    refine And.intro ?_ ?_
    . cases ih.1 with | intro i hi =>
        simp only [minPrefixEffect]
        by_cases hle : 0 <= e.eff + minPrefixEffect rest
        . exact Exists.intro 0 (And.intro (Nat.zero_le _) (by simp [pathEffect]; omega))
        . refine Exists.intro (i + 1) (And.intro (by simp; omega) ?_)
          simp only [List.take_succ_cons, pathEffect, hi.2]; omega
    . cases ih.2 with | intro j hj =>
        simp only [maxPrefixEffect]
        by_cases hle : e.eff + maxPrefixEffect rest <= 0
        . exact Exists.intro 0 (And.intro (Nat.zero_le _) (by simp [pathEffect]; omega))
        . refine Exists.intro (j + 1) (And.intro (by simp; omega) ?_)
          simp only [List.take_succ_cons, pathEffect, hj.2]; omega

/-- **Lemma 33 (Initial-Value Universality Characterization for Trim Structurally Unambiguous OCNs):**
For a trim structurally unambiguous one-counter net `(A, s0)`, `IsInitialValUniversal A s0` holds
iff `CondAutUniversal A s0 /\ CondNNSimpleCycles A s0` (with explicit universal threshold
`c_0 = |Q| * ||delta||`, and using the repaired lifting counter
`c_1 = c_0 + (|pi_1| + k * |pi_2| + |pi_3|) * ||delta||` in the necessity proof). -/
theorem lem33_struct_unamb_init_univ_char {alpha Q : Type} [Finite alpha] [Fintype Q]
    {A : CounterNet alpha Q 1} {s0 : Q}
    (hsu : IsStructurallyUnambiguous A s0)
    (htrim : IsTrimFrom A s0) :
    IsInitialValUniversal A s0 <->
      CondAutUniversal A s0 /\ CondNNSimpleCycles A s0 := by
  let M := maxAbsEffect A
  let nQ := Fintype.card Q
  constructor
  . intro hiv
    cases hiv with | intro c0 hc0 =>
      have haut : CondAutUniversal A s0 := by
        intro w
        have hlang := hc0 w
        rw [langFrom_iff_path] at hlang
        cases hlang with | intro qf hqf => cases hqf with | intro pi hpi =>
          exact Exists.intro qf (Exists.intro pi (And.intro hpi.1 (And.intro hpi.2.1 hpi.2.2.1)))
      refine And.intro haut ?_
      intro q pi2 hreach hsimp
      apply Classical.byContradiction
      intro hneg
      cases hreach with | intro pi1 hpi1 =>
        cases htrim q (Exists.intro pi1 hpi1) with | intro qf hqf =>
          cases hqf with | intro pi3 hpi3 =>
            let k : Nat := c0 + (pi1.length + pi3.length) * M + 1
            let cand := pi1 ++ repeatPath k pi2 ++ pi3
            have hvCand : ValidPath A s0 cand qf :=
              validPath_append (validPath_append hpi1 (validPath_repeatPath hsimp.1 k)) hpi3.1
            have hnotExecC0 : Not (ExecutableFrom c0 cand) := by
              intro hex
              have hle := minPrefixEffect_le_pathEffect cand
              have hbd1 := validPath_effect_bounds hpi1
              have hbd3 := validPath_effect_bounds hpi3.1
              have hmul : (k : Int) * pathEffect pi2 <= -(k : Int) := by
                have h1 : (k : Int) * pathEffect pi2 <= (k : Int) * (-1) :=
                  Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg k)
                omega
              simp only [ExecutableFrom, cand, pathEffect_append, repeatPath_effect] at hex hle
              have h1 := hbd1.2.2.2; have h3 := hbd3.2.2.2
              have hkDef : (k : Int) = (c0 : Int) + ((pi1.length * M : Nat) : Int) +
                  ((pi3.length * M : Nat) : Int) + 1 := by
                simp only [k, Nat.add_mul, Nat.cast_add]; omega
              dsimp only [M] at hkDef; omega
            have hlang := hc0 (pathWord cand)
            rw [langFrom_iff_path] at hlang
            cases hlang with | intro qf4 hqf4 => cases hqf4 with | intro pi4 hpi4 =>
              have hne : Not (pi4 = cand) := fun heq => hnotExecC0 (by rw [<- heq]; exact hpi4.2.2.2)
              -- Repaired lifting counter `c_1 = c_0 + (|pi1| + k * |pi2| + |pi3|) * M`.
              let c1 : Nat := c0 + (pi1.length + k * pi2.length + pi3.length) * M
              have hex4C1 : ExecutableFrom c1 pi4 :=
                executableFrom_mono (Nat.le_add_right c0 _) hpi4.2.2.2
              have hexCandC1 : ExecutableFrom c1 cand := by
                have hbd := validPath_effect_bounds hvCand
                have hlenCand : cand.length = pi1.length + k * pi2.length + pi3.length := by
                  simp [cand, repeatPath_length, Nat.add_assoc]
                simp only [ExecutableFrom, c1]
                have h1 := hbd.1; rw [hlenCand] at h1; dsimp only [M]; omega
              exact hne (hsu c1 (pathWord cand) qf4 qf pi4 cand
                hpi4.1 hpi4.2.1 hpi4.2.2.1 hex4C1 hvCand hpi3.2 rfl hexCandC1)
  . intro h
    refine Exists.intro (nQ * M) (fun w => ?_)
    cases h.1 w with | intro qf hqf => cases hqf with | intro pi hpi =>
      have hex : ExecutableFrom (nQ * M) pi := by
        cases (exists_take_eq_min_and_max_unamb pi).1 with | intro i hi =>
          have hsp := validPath_append_iff.mp (by rw [List.take_append_drop i pi]; exact hpi.1)
          cases hsp with | intro r hr =>
            cases exists_simple_path_le_effect_unamb h.2 (pi.take i).length rfl hr.1 with
            | intro tau htau =>
              have htauBd := validPath_effect_bounds htau.1
              have hmul : tau.length * M <= nQ * M := Nat.mul_le_mul_right M (by omega)
              have hlow := htauBd.2.2.1
              simp only [ExecutableFrom, <- hi.2]
              dsimp only [M, nQ] at hmul hlow
              dsimp only [M, nQ]
              omega
      rw [langFrom_iff_path]
      exact Exists.intro qf (Exists.intro pi (And.intro hpi.1 (And.intro hpi.2.1 (And.intro hpi.2.2 hex))))

/-- Concrete `2`-state untrimmed structurally unambiguous OCN with a dead negative self-loop on
state `1`, demonstrating that trimness (`IsTrimFrom`) is strictly required in Lemma 33. -/
private def refUntrimmedOCN : CounterNet Unit (Fin 2) 1 where
  init := {Fin.mk 0 (by decide)}
  final := {Fin.mk 0 (by decide)}
  trans :=
    {(Fin.mk 0 (by decide), (), eff1 0, Fin.mk 0 (by decide)),
     (Fin.mk 0 (by decide), (), eff1 0, Fin.mk 1 (by decide)),
     (Fin.mk 1 (by decide), (), eff1 (-1), Fin.mk 1 (by decide))}

/-- **Lemma 33 Trimness Negative Control (`|Q| = 2`):**
`refUntrimmedOCN` is structurally unambiguous and initial-value universal (already universal at
`c_0 = 0`), yet violates `IsTrimFrom` and fails `CondNNSimpleCycles` due to the unreachable-from-final
negative self-loop on state `1`. -/
theorem lem33_untrimmed_refutation :
    let q0 : Fin 2 := Fin.mk 0 (by decide)
    IsStructurallyUnambiguous refUntrimmedOCN q0 /\
    Not (IsTrimFrom refUntrimmedOCN q0) /\
    IsInitialValUniversal refUntrimmedOCN q0 /\
    Not (CondNNSimpleCycles refUntrimmedOCN q0) := by
  let q0 : Fin 2 := Fin.mk 0 (by decide)
  let q1 : Fin 2 := Fin.mk 1 (by decide)
  let e00 : OCNEdge Unit (Fin 2) := { src := q0, sym := (), eff := 0, dst := q0 }
  let e01 : OCNEdge Unit (Fin 2) := { src := q0, sym := (), eff := 0, dst := q1 }
  let e11 : OCNEdge Unit (Fin 2) := { src := q1, sym := (), eff := -1, dst := q1 }
  have he00 : HasEdge refUntrimmedOCN e00 := by simp [HasEdge, refUntrimmedOCN, e00, q0]
  have he01 : HasEdge refUntrimmedOCN e01 := by simp [HasEdge, refUntrimmedOCN, e01, q0, q1]
  have he11 : HasEdge refUntrimmedOCN e11 := by simp [HasEdge, refUntrimmedOCN, e11, q1]
  have hedgeCases : forall e : OCNEdge Unit (Fin 2),
      HasEdge refUntrimmedOCN e -> e = e00 \/ e = e01 \/ e = e11 := by
    intro e he
    cases e with | mk s a f d =>
      cases a
      simp only [HasEdge, refUntrimmedOCN, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he
      rcases he with h | h | h
      . left; rw [h.1, eff1_inj h.2.2.1, h.2.2.2]
      . right; left; rw [h.1, eff1_inj h.2.2.1, h.2.2.2]
      . right; right; rw [h.1, eff1_inj h.2.2.1, h.2.2.2]
  have htrap : forall pi q, ValidPath refUntrimmedOCN q1 pi q -> q = q1 := by
    intro pi
    induction pi with
    | nil => intro q hv; cases hv; rfl
    | cons e rest ih =>
      intro q hv
      cases hv with | cons hs hd he hrest =>
        rcases hedgeCases e he with h | h | h
        . rw [h] at hs; simp [e00, q0, q1] at hs
        . rw [h] at hs; simp [e01, q0, q1] at hs
        . rw [h] at hd; subst hd; exact ih q hrest
  have hpath0 : forall pi, ValidPath refUntrimmedOCN q0 pi q0 -> pi = repeatPath pi.length [e00] := by
    intro pi
    induction pi with
    | nil => intro _; rfl
    | cons e rest ih =>
      intro hv
      cases hv with | cons hs hd he hrest =>
        rcases hedgeCases e he with h | h | h
        . subst h
          have hr : e00.dst = q0 := rfl
          rw [hr] at hd; subst hd
          have hrestEq := ih hrest
          simp only [List.length_cons, repeatPath]
          rw [<- hrestEq]; rfl
        . subst h
          have hr : e01.dst = q1 := rfl
          rw [hr] at hd; subst hd
          have hq := htrap rest q0 hrest
          simp [q0, q1] at hq
        . rw [h] at hs; simp [e11, q0, q1] at hs
  have hsu : IsStructurallyUnambiguous refUntrimmedOCN q0 := by
    rw [lem32_structural_unamb_iff_underlying]
    intro w f1 f2 p1 p2 hv1 hf1 hw1 hv2 hf2 hw2
    have hf1Eq : f1 = q0 := by simpa [refUntrimmedOCN, q0] using hf1
    have hf2Eq : f2 = q0 := by simpa [refUntrimmedOCN, q0] using hf2
    subst hf1Eq; subst hf2Eq
    have hlen : p1.length = p2.length := by
      have h1 := congrArg List.length (hw1.trans hw2.symm)
      simpa [pathWord_length] using h1
    rw [hpath0 p1 hv1, hpath0 p2 hv2, hlen]
  have hnotTrim : Not (IsTrimFrom refUntrimmedOCN q0) := by
    intro ht
    have hr1 : IsReachableFrom refUntrimmedOCN q0 q1 :=
      Exists.intro [e01] (ValidPath.cons rfl rfl he01 (ValidPath.nil q1))
    cases ht q1 hr1 with | intro qf hqf => cases hqf with | intro pi hpi =>
      have hqEq := htrap pi qf hpi.1
      have hfEq : qf = q0 := by simpa [refUntrimmedOCN, q0] using hpi.2
      rw [hqEq] at hfEq; simp [q0, q1] at hfEq
  have hiv : IsInitialValUniversal refUntrimmedOCN q0 := by
    refine Exists.intro 0 (fun w => ?_)
    rw [langFrom_iff_path]
    refine Exists.intro q0 (Exists.intro (repeatPath w.length [e00])
      (And.intro (validPath_repeatPath (ValidPath.cons rfl rfl he00 (ValidPath.nil q0)) w.length)
        (And.intro (by simp [refUntrimmedOCN, q0]) (And.intro ?_ ?_))))
    . rw [pathWord_unary, repeatPath_length, List.length_singleton, Nat.mul_one]
      induction w with
      | nil => rfl
      | cons u rest ih =>
        cases u; simp only [List.length_cons, unaryWord, List.replicate_succ]
        exact congrArg (List.cons ()) ih
    . cases hw : w.length with
      | zero => simp [repeatPath, ExecutableFrom, minPrefixEffect]
      | succ k =>
        have hzb := repeatPath_zero_bounds (gamma := [e00]) rfl (k + 1) (Nat.succ_pos k)
        simp only [ExecutableFrom, hzb.1]; decide
  have hnotNN : Not (CondNNSimpleCycles refUntrimmedOCN q0) := by
    intro hnn
    have hr1 : IsReachableFrom refUntrimmedOCN q0 q1 :=
      Exists.intro [e01] (ValidPath.cons rfl rfl he01 (ValidPath.nil q1))
    have hsimp1 : IsSimpleCycle refUntrimmedOCN q1 [e11] :=
      And.intro (ValidPath.cons rfl rfl he11 (ValidPath.nil q1))
        (And.intro (by decide) (by simp [pathVerts]))
    have h0 := hnn q1 [e11] hr1 hsimp1
    simp [pathEffect, e11] at h0
  exact And.intro hsu (And.intro hnotTrim (And.intro hiv hnotNN))

/-- **Lemma 33 Published `c_0 + k * |pi_2| * ||delta||` Lifting-Counter Refutation:**
For a prefix `pi_1` of effect `-1` and negative cycle `pi_2` of effect `-1` (`M = 1, c_0 = 0, k = 1`),
the published counter `c_0 + k * |pi_2| * M = 1` fails to execute `pi_1 ++ pi_2^k`, whereas the
repaired counter `c_1 = c_0 + (|pi_1| + k * |pi_2| + |pi_3|) * M = 2` succeeds. -/
theorem lem33_published_c1_refutation :
    let q0 : Fin 2 := Fin.mk 0 (by decide)
    let q1 : Fin 2 := Fin.mk 1 (by decide)
    let pi1 : List (OCNEdge Unit (Fin 2)) := [{ src := q0, sym := (), eff := -1, dst := q1 }]
    let pi2 : List (OCNEdge Unit (Fin 2)) := [{ src := q1, sym := (), eff := -1, dst := q1 }]
    let pi3 : List (OCNEdge Unit (Fin 2)) := []
    let M : Nat := 1
    let c0 : Nat := 0
    let k : Nat := 1
    let pubC1 : Nat := c0 + k * pi2.length * M
    let repC1 : Nat := c0 + (pi1.length + k * pi2.length + pi3.length) * M
    Not (ExecutableFrom pubC1 (pi1 ++ repeatPath k pi2 ++ pi3)) /\
    ExecutableFrom repC1 (pi1 ++ repeatPath k pi2 ++ pi3) := by
  simp [ExecutableFrom, repeatPath, minPrefixEffect]

/-- **Theorem 34 (Initial-Value Universality Decision Characterization for Structurally Unambiguous OCNs):**
For any trim structurally unambiguous OCN `(A, s0)`:
1. Over a general alphabet `alpha`, `IsInitialValUniversal A s0` holds iff `CondAutUniversal A s0`
   and all reachable diagonal entries of `minPlusPowSq states (minPlusAdj edges) k` for
   `1 <= k <= |Q|` are non-negative (placing the problem in `NC^2`).
2. Over a singleton alphabet `Unit`, `CondAutUniversal A s0` additionally reduces via Colcombet's
   bound (`Lemma 29`) to checking `UnaryNFALang A s0 k` for `0 <= k <= |Q|` (placing the problem
   in `NL` under unary weights). -/
theorem thm34_struct_unamb_init_univ_decision {alpha Q : Type} [Finite alpha] [Fintype Q]
    [DecidableEq Q] {A : CounterNet alpha Q 1}
    {edges : List (OCNEdge alpha Q)} {states : List Q}
    (hEdges : forall e, Membership.mem edges e <-> HasEdge A e)
    (hStates : forall q, Membership.mem states q)
    {s0 : Q} (hsu : IsStructurallyUnambiguous A s0) (htrim : IsTrimFrom A s0) :
    IsInitialValUniversal A s0 <->
      CondAutUniversal A s0 /\
      (forall (q : Q) (k : Nat), IsReachableFrom A s0 q -> 1 <= k -> k <= Fintype.card Q ->
        forall z : Int, minPlusPowSq states (minPlusAdj edges) k q q = some z -> 0 <= z) := by
  rw [lem33_struct_unamb_init_univ_char hsu htrim, lem24_minPlus_nnSimpleCycles_iff hEdges hStates s0]
  constructor
  . intro h
    refine And.intro h.1 (fun q k hr h1 h2 z hz => ?_)
    rw [minPlusPowSq_eq_minPlusPow hStates] at hz
    exact h.2 q k hr h1 h2 z hz
  . intro h
    refine And.intro h.1 (fun q k hr h1 h2 z hz => ?_)
    rw [<- minPlusPowSq_eq_minPlusPow hStates] at hz
    exact h.2 q k hr h1 h2 z hz

/-- **Theorem 34 (Singleton-Alphabet `NL` Specialization):**
For any trim structurally unambiguous unary OCN `(A, s0)`, `IsInitialValUniversal A s0` holds iff
`UnaryNFALang A s0 k` holds for all `0 <= k <= |Q|` and all reachable `1 <= k <= |Q|` min-plus
diagonal powers are non-negative. -/
theorem thm34_unary_struct_unamb_init_univ_decision {Q : Type} [Fintype Q] [DecidableEq Q]
    {A : CounterNet Unit Q 1} {edges : List (OCNEdge Unit Q)} {states : List Q}
    (hEdges : forall e, Membership.mem edges e <-> HasEdge A e)
    (hStates : forall q, Membership.mem states q)
    {s0 : Q} (hsu : IsStructurallyUnambiguous A s0) (htrim : IsTrimFrom A s0) :
    IsInitialValUniversal A s0 <->
      (forall k : Nat, k <= Fintype.card Q -> UnaryNFALang A s0 k) /\
      (forall (q : Q) (k : Nat), IsReachableFrom A s0 q -> 1 <= k -> k <= Fintype.card Q ->
        forall z : Int, minPlusPowSq states (minPlusAdj edges) k q q = some z -> 0 <= z) := by
  have hu : IsUnderlyingUnambiguous A s0 := (lem32_structural_unamb_iff_underlying A s0).mp hsu
  rw [thm34_struct_unamb_init_univ_decision hEdges hStates hsu htrim,
    lem29_unary_ocn_underlying_univ_iff A s0 hu]

/-! ## Section 4: Bounded Universality of Unambiguous OCNs (Lemma 35 and Theorem 36) -/

/-- **Lemma 35 (Absence of Positive Cycles on Accepting Runs of Bounded-Universal Unambiguous OCNs):**
If an unambiguous one-counter net `(A, s0, c0)` is bounded universal, then no accepting run from
`(s0, c0)` contains any cycle of strictly positive counter effect. -/
theorem lem35_unamb_bounded_univ_no_pos_cycle {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {s0 q qf : Q} {c0 : Nat}
    (hU : IsUnambiguousFrom A s0 c0)
    (hbu : IsBoundedUniversal A s0 c0)
    {pi1 pi2 pi3 : List (OCNEdge alpha Q)}
    (hv1 : ValidPath A s0 pi1 q)
    (hv2 : ValidPath A q pi2 q)
    (hv3 : ValidPath A q pi3 qf)
    (hfin : Membership.mem A.final qf)
    (hex : ExecutableFrom c0 (pi1 ++ pi2 ++ pi3)) :
    pathEffect pi2 <= 0 := by
  apply Classical.byContradiction
  intro hpos
  cases hbu with | intro b hb =>
    have hex1 := (executableFrom_append c0 pi1 (pi2 ++ pi3)).mp (by simpa [List.append_assoc] using hex)
    let c1 : Nat := ((c0 : Int) + pathEffect pi1).toNat
    have hc1Eq : (c0 : Int) + pathEffect pi1 = (c1 : Int) := by
      have h1 := hex1.1; have h2 := minPrefixEffect_le_pathEffect pi1
      simp only [ExecutableFrom] at h1; omega
    have hex2 := (executableFrom_append c1 pi2 pi3).mp hex1.2
    let k : Nat := b + 1
    let pi' := pi1 ++ repeatPath k pi2 ++ pi3
    have hv' : ValidPath A s0 pi' qf :=
      validPath_append (validPath_append hv1 (validPath_repeatPath hv2 k)) hv3
    have hnn2 : 0 <= pathEffect pi2 := by omega
    have hex' : ExecutableFrom c0 pi' := by
      have hre : pi' = pi1 ++ (repeatPath k pi2 ++ pi3) := by simp [pi', List.append_assoc]
      rw [hre, executableFrom_append]
      refine And.intro hex1.1 ?_
      rw [executableFrom_append]
      have hmp := repeatPath_minPrefixEffect_nonneg hnn2 k (by omega)
      refine And.intro (by
        have h1 := hex2.1
        simp only [ExecutableFrom] at h1
        simp only [ExecutableFrom, hmp]
        omega) ?_
      have hcntGe : ((c1 : Int) + pathEffect pi2).toNat <=
          ((c1 : Int) + pathEffect (repeatPath k pi2)).toNat := by
        rw [repeatPath_effect]
        have hmul : 1 * pathEffect pi2 <= (k : Int) * pathEffect pi2 :=
          Int.mul_le_mul_of_nonneg_right (by omega) hnn2
        omega
      exact executableFrom_mono hcntGe hex2.2
    have hbw := hb (pathWord pi')
    rw [boundedLangFrom_iff_path] at hbw
    cases hbw with | intro qf' hqf' => cases hqf' with | intro pi'' hpi'' =>
      have hEq : pi' = pi'' :=
        hU (pathWord pi') qf qf' pi' pi'' hv' hfin rfl hex'
          hpi''.1 hpi''.2.1 hpi''.2.2.1 hpi''.2.2.2.1
      have hmaxLe : (c0 : Int) + maxPrefixEffect pi' <= (b : Int) := by
        rw [hEq]; exact hpi''.2.2.2.2
      have hmaxGe : pathEffect (pi1 ++ repeatPath k pi2) <= maxPrefixEffect pi' := by
        have hcat : pi' = (pi1 ++ repeatPath k pi2) ++ pi3 := rfl
        rw [hcat, maxPrefixEffect_append]
        have h1 := pathEffect_le_maxPrefixEffect (pi1 ++ repeatPath k pi2)
        have h2 : maxPrefixEffect (pi1 ++ repeatPath k pi2) <=
            max (maxPrefixEffect (pi1 ++ repeatPath k pi2))
              (pathEffect (pi1 ++ repeatPath k pi2) + maxPrefixEffect pi3) := Int.le_max_left _ _
        omega
      have hmul : (k : Int) * 1 <= (k : Int) * pathEffect pi2 :=
        Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg k)
      rw [pathEffect_append, repeatPath_effect] at hmaxGe
      have hkDef : (k : Int) = (b : Int) + 1 := by simp [k]
      omega

/-- Exact counter ceiling `b_1 = c_0 + |Q| * ||delta||` for Theorem 36. -/
def unambBoundedCeiling {alpha Q : Type} [Finite alpha] [Fintype Q]
    (A : CounterNet alpha Q 1) (c0 : Nat) : Nat :=
  c0 + Fintype.card Q * maxAbsEffect A

/-- Finite-state automaton `boundedUFA A s0 c0 b` tracking counter values in `[0, b]` in the state
space `Prod Q (Fin (b + 1))`. -/
noncomputable def boundedUFA {alpha Q : Type} [Finite alpha] [Finite Q]
    [DecidableEq alpha] [DecidableEq Q]
    (A : CounterNet alpha Q 1) (s0 : Q) (c0 b : Nat) (hc0 : c0 <= b) :
    RS59NFA (Prod Q (Fin (b + 1))) alpha where
  start := fun st => decide (st = (s0, Fin.mk c0 (Nat.lt_succ_of_le hc0)))
  step := fun st a st' =>
    A.trans.toList.any (fun t =>
      decide (t.1 = st.1 /\ t.2.1 = a /\ t.2.2.2 = st'.1 /\
        (st.2.val : Int) + t.2.2.1 (Fin.mk 0 Nat.zero_lt_one) = (st'.2.val : Int)))
  accept := fun st => decide (Membership.mem A.final st.1)

/-- Exact state count of `boundedUFA`: `|Q| * (b + 1)`. -/
theorem boundedUFA_card {Q : Type} [Fintype Q] (b : Nat) :
    Fintype.card (Prod Q (Fin (b + 1))) = Fintype.card Q * (b + 1) := by
  simp only [Fintype.card_prod, Fintype.card_fin]

private theorem boundedUFA_step_iff {alpha Q : Type} [Finite alpha] [Finite Q]
    [DecidableEq alpha] [DecidableEq Q]
    (A : CounterNet alpha Q 1) (s0 : Q) (c0 b : Nat) (hc0 : c0 <= b)
    (st st' : Prod Q (Fin (b + 1))) (a : alpha) :
    (boundedUFA A s0 c0 b hc0).step st a st' = true <->
      HasEdge A { src := st.1, sym := a, eff := (st'.2.val : Int) - (st.2.val : Int), dst := st'.1 } := by
  simp only [boundedUFA, List.any_eq_true, decide_eq_true_eq]
  constructor
  . intro h
    cases h with | intro t ht =>
      have htMem := Finset.mem_toList.mp ht.1
      have htEff := eq_eff1 t.2.2.1
      have heffVal : t.2.2.1 (Fin.mk 0 Nat.zero_lt_one) = (st'.2.val : Int) - (st.2.val : Int) := by
        have := ht.2.2.2.2; omega
      have htuple : (st.1, a, eff1 ((st'.2.val : Int) - (st.2.val : Int)), st'.1) = t := by
        cases t with | mk s1 r1 => cases r1 with | mk a1 r2 => cases r2 with | mk v1 d1 =>
          simp only [Prod.mk.injEq]
          simp only at ht heffVal htEff
          refine And.intro ht.2.1.symm (And.intro ht.2.2.1.symm (And.intro ?_ ht.2.2.2.1.symm))
          rw [<- heffVal, <- htEff]
      simp only [HasEdge, htuple]; exact htMem
  . intro he
    refine Exists.intro (st.1, a, eff1 ((st'.2.val : Int) - (st.2.val : Int)), st'.1)
      (And.intro (Finset.mem_toList.mpr he) (And.intro rfl (And.intro rfl (And.intro rfl ?_))))
    simp only [eff1]; omega

private def boundedTrace {alpha Q : Type} (b : Nat) :
    Prod Q (Fin (b + 1)) -> List (OCNEdge alpha Q) -> Option (List (Prod Q (Fin (b + 1))))
  | st, [] => some [st]
  | st, e :: rest =>
    let nxt : Int := (st.2.val : Int) + e.eff
    if h1 : 0 <= nxt /\ nxt <= (b : Int) then
      match boundedTrace b (e.dst, Fin.mk nxt.toNat (by omega)) rest with
      | none => none
      | some qs => some (st :: qs)
    else none

private theorem boundedTrace_of_nfaRun {alpha Q : Type} [Finite alpha] [Finite Q]
    [DecidableEq alpha] [DecidableEq Q]
    (A : CounterNet alpha Q 1) (s0 : Q) (c0 b : Nat) (hc0 : c0 <= b) :
    forall {st stEnd : Prod Q (Fin (b + 1))} {w : List alpha} {qs : List (Prod Q (Fin (b + 1)))},
      NFARun (boundedUFA A s0 c0 b hc0) st w qs stEnd ->
      Exists fun pi : List (OCNEdge alpha Q) =>
        ValidPath A st.1 pi stEnd.1 /\
        pathWord pi = w /\
        BoundedExecutable st.2.val b pi /\
        boundedTrace b st pi = some qs := by
  intro st stEnd w qs hr
  induction hr with
  | nil q0 =>
    refine Exists.intro [] (And.intro (ValidPath.nil q0.1) (And.intro rfl (And.intro ?_ rfl)))
    have hle : q0.2.val <= b := by have := q0.2.isLt; omega
    simp only [BoundedExecutable, ExecutableFrom, minPrefixEffect, maxPrefixEffect]
    omega
  | @cons s1 s2 sEnd a w0 qs0 hst hrest ih =>
    have he := (boundedUFA_step_iff A s0 c0 b hc0 s1 s2 a).mp hst
    let e : OCNEdge alpha Q :=
      { src := s1.1, sym := a, eff := (s2.2.val : Int) - (s1.2.val : Int), dst := s2.1 }
    cases ih with | intro pi hpi =>
      have hs1Le : s1.2.val <= b := by have := s1.2.isLt; omega
      have hs2Le : s2.2.val <= b := by have := s2.2.isLt; omega
      have hnxt : (s1.2.val : Int) + e.eff = (s2.2.val : Int) := by simp [e]
      have hok : 0 <= (s1.2.val : Int) + e.eff /\ (s1.2.val : Int) + e.eff <= (b : Int) := by omega
      have hfinEq : (e.dst, Fin.mk ((s1.2.val : Int) + e.eff).toNat (by omega)) = s2 := by
        cases s2 with | mk q2 c2 =>
          simp only [Prod.mk.injEq, e]
          exact And.intro trivial (Fin.ext (by dsimp only; omega))
      refine Exists.intro (e :: pi)
        (And.intro (ValidPath.cons rfl rfl he hpi.1) (And.intro (by
          have hw0 : pathWord pi = w0 := hpi.2.1
          simp only [pathWord, List.map_cons, e]
          exact congrArg (List.cons a) hw0)
          (And.intro ?_ ?_)))
      . have hbi := hpi.2.2.1
        simp only [BoundedExecutable, ExecutableFrom] at hbi
        simp only [BoundedExecutable, ExecutableFrom, minPrefixEffect, maxPrefixEffect]
        omega
      . simp only [boundedTrace]
        rw [dif_eq_left hok, hfinEq, hpi.2.2.2]

private theorem boundedUFA_run_of_bounded {alpha Q : Type} [Finite alpha] [Finite Q]
    [DecidableEq alpha] [DecidableEq Q]
    (A : CounterNet alpha Q 1) (s0 : Q) (c0 b : Nat) (hc0 : c0 <= b) :
    forall {p q : Q} {pi : List (OCNEdge alpha Q)} {c : Nat} (hc : c <= b),
      ValidPath A p pi q -> BoundedExecutable c b pi ->
      Exists fun cf : Fin (b + 1) => Exists fun qs =>
        NFARun (boundedUFA A s0 c0 b hc0) (p, Fin.mk c (Nat.lt_succ_of_le hc))
          (pathWord pi) qs (q, cf) := by
  intro p q pi
  induction pi generalizing p with
  | nil =>
    intro c hc hv _
    cases hv
    exact Exists.intro (Fin.mk c (Nat.lt_succ_of_le hc))
      (Exists.intro [(q, Fin.mk c (Nat.lt_succ_of_le hc))] (NFARun.nil _))
  | cons e rest ih =>
    intro c hc hv hbd
    cases hv with
    | @cons _ r0 _ _ _ hs hd he hrest =>
      have hex := hbd.1; have hmax := hbd.2
      simp only [ExecutableFrom, minPrefixEffect] at hex
      simp only [maxPrefixEffect] at hmax
      have hmp := minPrefixEffect_nonpos rest
      have hmx := maxPrefixEffect_nonneg rest
      have hnonneg : 0 <= (c : Int) + e.eff := by omega
      let cNext : Nat := ((c : Int) + e.eff).toNat
      have hcNextEq : (c : Int) + e.eff = (cNext : Int) := by omega
      have hcNextLe : cNext <= b := by omega
      have hbdRest : BoundedExecutable cNext b rest := by
        refine And.intro ?_ ?_
        . simp only [ExecutableFrom]; omega
        . omega
      have hst : (boundedUFA A s0 c0 b hc0).step
          (p, Fin.mk c (Nat.lt_succ_of_le hc)) e.sym
          (r0, Fin.mk cNext (Nat.lt_succ_of_le hcNextLe)) = true := by
        rw [boundedUFA_step_iff]
        have heEq : ({ src := p, sym := e.sym, eff := (cNext : Int) - (c : Int), dst := r0 } :
            OCNEdge alpha Q) = e := by
          cases e with | mk es esym eeff ed =>
            simp only [OCNEdge.mk.injEq] at *
            refine And.intro hs.symm (And.intro trivial (And.intro ?_ hd.symm))
            omega
        rw [heEq]; exact he
      cases ih hcNextLe hrest hbdRest with | intro cf hcf => cases hcf with | intro qs hqs =>
        exact Exists.intro cf (Exists.intro ((p, Fin.mk c (Nat.lt_succ_of_le hc)) :: qs)
          (NFARun.cons hst hqs))

/-- Exact language equivalence of `boundedUFA`: `(boundedUFA A s0 c0 b hc0).accepts w` holds iff
`BoundedLangFrom A s0 c0 b w`. -/
theorem boundedUFA_accepts_iff {alpha Q : Type} [Finite alpha] [Finite Q]
    [DecidableEq alpha] [DecidableEq Q]
    (A : CounterNet alpha Q 1) (s0 : Q) (c0 b : Nat) (hc0 : c0 <= b) (w : List alpha) :
    (boundedUFA A s0 c0 b hc0).accepts w <-> BoundedLangFrom A s0 c0 b w := by
  let N := boundedUFA A s0 c0 b hc0
  rw [boundedLangFrom_iff_path]
  constructor
  . intro hacc
    cases hacc with | intro st0 hst0 => cases hst0 with | intro stEnd hstEnd =>
      have hst0Eq : st0 = (s0, Fin.mk c0 (Nat.lt_succ_of_le hc0)) := by simpa [N, boundedUFA] using hstEnd.1
      subst hst0Eq
      have hfin : Membership.mem A.final stEnd.1 := by simpa [N, boundedUFA] using hstEnd.2.2
      cases (nfaRun_iff_reaches N _ w stEnd).mpr hstEnd.2.1 with | intro qs hqs =>
        cases boundedTrace_of_nfaRun A s0 c0 b hc0 hqs with | intro pi hpi =>
          exact Exists.intro stEnd.1 (Exists.intro pi
            (And.intro hpi.1 (And.intro hfin (And.intro hpi.2.1 hpi.2.2.1))))
  . intro h
    cases h with | intro qf hqf => cases hqf with | intro pi hpi =>
      cases boundedUFA_run_of_bounded A s0 c0 b hc0 hc0 hpi.1 hpi.2.2.2 with
      | intro cf hcf => cases hcf with | intro qs hqs =>
        refine Exists.intro (s0, Fin.mk c0 (Nat.lt_succ_of_le hc0))
          (Exists.intro (qf, cf) (And.intro (by simp [boundedUFA]) (And.intro ?_ ?_)))
        . rw [<- hpi.2.2.1]
          exact (nfaRun_iff_reaches N _ _ _).mp (Exists.intro qs hqs)
        . simp only [boundedUFA, decide_eq_true_eq]
          exact hpi.2.1

/-- `boundedUFA A s0 c0 b` preserves unambiguity from `IsUnambiguousFrom A s0 c0`. -/
theorem boundedUFA_unambiguous {alpha Q : Type} [Finite alpha] [Finite Q]
    [DecidableEq alpha] [DecidableEq Q]
    {A : CounterNet alpha Q 1} {s0 : Q} {c0 b : Nat} (hc0 : c0 <= b)
    (hU : IsUnambiguousFrom A s0 c0) :
    IsUnambiguousNFA (boundedUFA A s0 c0 b hc0) := by
  intro w st0 st0' stEnd stEnd' qs qs' hs1 hr1 ha1 hs2 hr2 ha2
  have hst0Eq : st0 = (s0, Fin.mk c0 (Nat.lt_succ_of_le hc0)) := by simpa [boundedUFA] using hs1
  have hst0Eq' : st0' = (s0, Fin.mk c0 (Nat.lt_succ_of_le hc0)) := by simpa [boundedUFA] using hs2
  subst hst0Eq; subst hst0Eq'
  have hfin1 : Membership.mem A.final stEnd.1 := by simpa [boundedUFA] using ha1
  have hfin2 : Membership.mem A.final stEnd'.1 := by simpa [boundedUFA] using ha2
  cases boundedTrace_of_nfaRun A s0 c0 b hc0 hr1 with | intro pi1 hpi1 =>
    cases boundedTrace_of_nfaRun A s0 c0 b hc0 hr2 with | intro pi2 hpi2 =>
      have hpiEq : pi1 = pi2 :=
        hU w stEnd.1 stEnd'.1 pi1 pi2
          hpi1.1 hfin1 hpi1.2.1 hpi1.2.2.1.1
          hpi2.1 hfin2 hpi2.2.1 hpi2.2.2.1.1
      have hoptEq : some qs = some qs' := by
        rw [<- hpi1.2.2.2, hpiEq, hpi2.2.2.2]
      injection hoptEq

/-- **Theorem 36 (Bounded Universality Characterization for Unambiguous OCNs, General Alphabet):**
For any unambiguous one-counter net `(A, s0, c0)` over an arbitrary finite alphabet `alpha`,
letting `b_1 = unambBoundedCeiling A c0 = c_0 + |Q| * ||delta||`:
1. `boundedUFA A s0 c0 b_1` is an unambiguous finite automaton with `|Q| * (b_1 + 1)` states.
2. `IsBoundedUniversal A s0 c0` holds iff `forall w, BoundedLangFrom A s0 c0 b_1 w`, iff
   `boundedUFA A s0 c0 b_1` is universal (placing unary-weight bounded universality in `NC^2`
   and binary-weight bounded universality in `PSPACE`). -/
theorem thm36_unamb_bounded_univ_char {alpha Q : Type} [Finite alpha] [Fintype Q]
    [DecidableEq alpha] [DecidableEq Q]
    {A : CounterNet alpha Q 1} {s0 : Q} {c0 : Nat}
    (hU : IsUnambiguousFrom A s0 c0) :
    let b1 := unambBoundedCeiling A c0
    let N := boundedUFA A s0 c0 b1 (Nat.le_add_right c0 _)
    IsUnambiguousNFA N /\
    Fintype.card (Prod Q (Fin (b1 + 1))) = Fintype.card Q * (b1 + 1) /\
    (IsBoundedUniversal A s0 c0 <-> forall w : List alpha, BoundedLangFrom A s0 c0 b1 w) /\
    (IsBoundedUniversal A s0 c0 <-> forall w : List alpha, N.accepts w) := by
  let b1 := unambBoundedCeiling A c0
  let hc0 : c0 <= b1 := Nat.le_add_right c0 _
  let N := boundedUFA A s0 c0 b1 hc0
  have hNU : IsUnambiguousNFA N := boundedUFA_unambiguous hc0 hU
  have hcard : Fintype.card (Prod Q (Fin (b1 + 1))) = Fintype.card Q * (b1 + 1) :=
    boundedUFA_card b1
  have hlangIff : IsBoundedUniversal A s0 c0 <-> forall w : List alpha, BoundedLangFrom A s0 c0 b1 w := by
    constructor
    . intro hbu w
      cases hbu with | intro b hb =>
        have hbw := hb w
        rw [boundedLangFrom_iff_path] at hbw
        rw [boundedLangFrom_iff_path]
        cases hbw with | intro qf hqf => cases hqf with | intro pi hpi =>
          have hmaxLe : (c0 : Int) + maxPrefixEffect pi <= (b1 : Int) := by
            cases (exists_take_eq_min_and_max_unamb pi).2 with | intro j hj =>
              have hsp := validPath_append_iff.mp (by rw [List.take_append_drop j pi]; exact hpi.1)
              cases hsp with | intro r hr =>
                have hnoPos : forall x pre gamma suf,
                    pi.take j = pre ++ gamma ++ suf ->
                    ValidPath A s0 pre x -> ValidPath A x gamma x -> 0 < gamma.length ->
                    pathEffect gamma <= 0 := by
                  intro x pre gamma suf hcat hvPre hvGam _
                  have hvSuf : ValidPath A x (suf ++ pi.drop j) qf := by
                    cases validPath_append_iff.mp (by rw [<- hcat]; exact hr.1) with | intro m hm =>
                      have hmEq : m = x := validPath_dst_unique hm.1 (validPath_append hvPre hvGam)
                      subst hmEq
                      exact validPath_append hm.2 hr.2
                  have hpiSplit : pi = pre ++ gamma ++ (suf ++ pi.drop j) := by
                    conv => lhs; rw [<- List.take_append_drop j pi, hcat]
                    simp [List.append_assoc]
                  exact lem35_unamb_bounded_univ_no_pos_cycle hU (Exists.intro b hb)
                    hvPre hvGam hvSuf hpi.2.1 (by rw [<- hpiSplit]; exact hpi.2.2.2.1)
                have hle := pathEffect_le_of_no_contiguous_pos_cycle (Fintype.card Q) Finset.univ
                  hr.1 (fun v _ => Finset.mem_univ v) (Nat.le_refl _) hnoPos
                simp only [b1, unambBoundedCeiling, <- hj.2]; omega
          exact Exists.intro qf (Exists.intro pi
            (And.intro hpi.1 (And.intro hpi.2.1 (And.intro hpi.2.2.1
              (And.intro hpi.2.2.2.1 hmaxLe)))))
    . intro h; exact Exists.intro b1 h
  have hufaIff : IsBoundedUniversal A s0 c0 <-> forall w : List alpha, N.accepts w := by
    rw [hlangIff]
    constructor
    . intro h w; exact (boundedUFA_accepts_iff A s0 c0 b1 hc0 w).mpr (h w)
    . intro h w; exact (boundedUFA_accepts_iff A s0 c0 b1 hc0 w).mp (h w)
  exact And.intro hNU (And.intro hcard (And.intro hlangIff hufaIff))

/-- **Theorem 36 (Singleton-Alphabet `NL` Specialization via Colcombet's Bound):**
For a singleton-alphabet unambiguous OCN `(A, s0, c0)`, `IsBoundedUniversal A s0 c0` holds iff
every unary word of length `0 <= k <= |Q| * (c_0 + |Q| * ||delta|| + 1)` lies in
`BoundedLangFrom A s0 c0 (c_0 + |Q| * ||delta||)`. -/
theorem thm36_unary_unamb_bounded_univ_iff {Q : Type} [Fintype Q] [DecidableEq Q]
    {A : CounterNet Unit Q 1} {s0 : Q} {c0 : Nat}
    (hU : IsUnambiguousFrom A s0 c0) :
    let b1 := unambBoundedCeiling A c0
    IsBoundedUniversal A s0 c0 <->
      forall k : Nat, k <= Fintype.card Q * (b1 + 1) ->
        BoundedLangFrom A s0 c0 b1 (unaryWord k) := by
  let b1 := unambBoundedCeiling A c0
  let hc0 : c0 <= b1 := Nat.le_add_right c0 _
  let N := boundedUFA A s0 c0 b1 hc0
  have h36 := thm36_unamb_bounded_univ_char hU
  rw [h36.2.2.2, lem29_unary_ufa_univ_iff N h36.1, h36.2.1]
  constructor
  . intro h k hk; exact (boundedUFA_accepts_iff A s0 c0 b1 hc0 (unaryWord k)).mp (h k hk)
  . intro h k hk; exact (boundedUFA_accepts_iff A s0 c0 b1 hc0 (unaryWord k)).mpr (h k hk)

end PNP.AlmagorBHT20UnambOCNCore


