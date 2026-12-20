/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AlmagorBHT20UnaryLinearFormsCore

/-!
# Singleton-Alphabet One-Counter Net Universality and Initial-Value Universality

This module formalizes Sections 4.1 and 4.2 (`Lemmas 7, 8, 9, 13, 14` and `Theorems 10, 12, 15`) of:

- Shaull Almagor, Udi Boker, Piotr Hofman, and Patrick Totzke,
  *"Parametrized Universality Problems for One-Counter Nets"*,
  *31st International Conference on Concurrency Theory (CONCUR 2020)*,
  LIPIcs Vol. 171, Article 47 (`doi:10.4230/LIPIcs.CONCUR.2020.47`, full version `arXiv:2005.03435v2`).

## Main Components

1. **Unary `RS59DFA` Witness Bounds and Pump-State Linear Forms (`Lemma 7`):**
   - Finite-state unary `RS59DFA` eventual periodicity and witness-interval equivalence
     (`unaryDFA_eventually_periodic`, `unaryDFA_infinite_iff_witness`,
     `piInterDFA_infinite_of_periodic_ge`).
   - Explicit polynomial clamping bounds `dMaxBound` and `boundB1`, and exact reduction of every run
     visiting a pump state `r` to a short prefix-pump-suffix form `eta1 ++ gamma_r^t ++ eta2`
     (`lem7_linear_form_with_pump_state`).
2. **Pump-State Lasso DFAs and Small/Large Witness Characterization (`Lemmas 8, 9`):**
   - Explicit sound periodicity prefix `pumpPrefixBound` and DFA size ceiling `boundB2`,
     constructing a unary lasso `RS59DFA` accepting `UnaryLangVia A s0 c0 r`
     (`lem8_pump_state_lasso_dfa`) with fast constant-division evaluation (`lassoAcceptsFast`).
   - Product-lasso witness characterization (`boundB3`, `lem9_unary_witness_bound`) reducing
     non-universality to either a short witness `< boundB2` or a non-pump witness in
     `[boundB3, 2 * boundB3)`.
3. **Unary-Weight and Binary-Weight Complexity Certificates (`Theorems 10, 12`):**
   - Executable max-counter dynamic program `maxCounterDP` / `dpAcceptsUnary` and coNP witness
     certificate for unary-encoded weights (`thm10_unary_univ_cert`).
   - Visit-doubled OCN construction `visitOCN` preserving `UnaryLangVia` and polynomial-size
     linear-form verifier certificate for binary-encoded weights
     (`thm12_unary_binary_nonuniv_sigma2_cert`).
4. **Unary Initial-Value Universality (`Lemmas 13, 14`, `Theorem 15`):**
   - Zero-weight OCN reduction `zeroWeightOCN` (`maxAbsEffect = 0`) yielding weight-independent NFA
     pump-state lasso DFAs of size at most `boundB4` (`lem14_init_univ_nfa_pump_dfa`).
   - Exact NFA-universality plus cofinite-pump characterization (`lem13_init_univ_char`) and
     encoding-independent coNP witness characterization (`thm15_init_univ_witness_bound`).
-/

set_option autoImplicit false

namespace PNP.AlmagorBHT20UnaryUnivCore

open PNP.Almagor24CounterNetDimensionCore
open PNP.AlmagorBHT20ParamOCNCore hiding ite_eq_left ite_eq_right
open PNP.AlmagorBHT20UnaryLinearFormsCore
open PNP.RS59FiniteAutomataCore

/-! ## Section 1: Unary DFA Witness Bounds and Pump-State Linear Forms (Lemma 7) -/

/-- Every finite-state unary `RS59DFA` is eventually periodic with `prefix + period <= |Q|`. -/
theorem unaryDFA_eventually_periodic {Q : Type} [Fintype Q] (D : RS59DFA Q Unit) :
    Exists fun pref : Nat => Exists fun per : Nat =>
      pref + per <= Fintype.card Q /\ 1 <= per /\
      forall n, pref <= n -> D.eval (unaryWord (n + per)) = D.eval (unaryWord n) := by
  let f : Fin (Fintype.card Q + 1) -> Q := fun t => D.eval (unaryWord t.val)
  have hlt : Fintype.card Q < Fintype.card (Fin (Fintype.card Q + 1)) := by
    rw [Fintype.card_fin]; omega
  cases Fintype.exists_ne_map_eq_of_card_lt f hlt with | intro a ha =>
    cases ha with | intro b hab =>
      have hne : Not (a.val = b.val) := fun h => hab.1 (Fin.ext h)
      have hstep : forall (i j : Nat), i < j -> j <= Fintype.card Q ->
          D.eval (unaryWord i) = D.eval (unaryWord j) ->
          Exists fun pref : Nat => Exists fun per : Nat =>
            pref + per <= Fintype.card Q /\ 1 <= per /\
            forall n, pref <= n -> D.eval (unaryWord (n + per)) = D.eval (unaryWord n) := by
        intro i j hij hj heq
        refine Exists.intro i (Exists.intro (j - i) (And.intro (by omega) (And.intro (by omega) ?_)))
        intro n hn
        have h1 : n + (j - i) = j + (n - i) := by omega
        have h2 : n = i + (n - i) := by omega
        rw [h1, unaryWord_append, RS59DFA.eval_append, <- heq]
        conv => rhs; rw [h2, unaryWord_append, RS59DFA.eval_append]
      by_cases hltAB : a.val < b.val
      . exact hstep a.val b.val hltAB (by omega) hab.2
      . exact hstep b.val a.val (by omega) (by omega) hab.2.symm

/-- Exact witness characterization for infinitude of the unary language of any finite `RS59DFA`:
for every `M >= |Q|`, infinitude is equivalent to accepting some length `>= |Q|`, to accepting
some length in `[M, 2 * M)`, and to accepting some length in `(M, 2 * M]`. -/
theorem unaryDFA_infinite_iff_witness {Q : Type} [Fintype Q] (D : RS59DFA Q Unit)
    {M : Nat} (hM : Fintype.card Q <= M) :
    ((forall K, Exists fun n => K <= n /\ D.accepts (unaryWord n)) <->
      (Exists fun n => Fintype.card Q <= n /\ D.accepts (unaryWord n))) /\
    ((forall K, Exists fun n => K <= n /\ D.accepts (unaryWord n)) <->
      (Exists fun n => M <= n /\ n < 2 * M /\ D.accepts (unaryWord n))) /\
    ((forall K, Exists fun n => K <= n /\ D.accepts (unaryWord n)) <->
      (Exists fun n => M < n /\ n <= 2 * M /\ D.accepts (unaryWord n))) := by
  have hQpos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr (Nonempty.intro D.start)
  cases unaryDFA_eventually_periodic D with | intro pref hp =>
    cases hp with | intro per hpp =>
      have hshift : forall (t m : Nat), pref <= m ->
          D.eval (unaryWord (m + t * per)) = D.eval (unaryWord m) := by
        intro t
        induction t with
        | zero => intro m _; simp
        | succ t ih =>
          intro m hm
          have h1 : m + (t + 1) * per = (m + t * per) + per := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          rw [h1, hpp.2.2 (m + t * per) (by omega), ih m hm]
      have hgeToInf : (Exists fun n => Fintype.card Q <= n /\ D.accepts (unaryWord n)) ->
          forall K, Exists fun n => K <= n /\ D.accepts (unaryWord n) := by
        intro hex K
        cases hex with | intro n hn =>
          refine Exists.intro (n + K * per) (And.intro ?_ ?_)
          . have h1 : K <= K * per := Nat.le_mul_of_pos_right K hpp.2.1
            omega
          . simp only [RS59DFA.accepts] at hn
            simp only [RS59DFA.accepts]
            rw [hshift K n (by omega)]
            exact hn.2
      have hgeToBase : (Exists fun n => Fintype.card Q <= n /\ D.accepts (unaryWord n)) ->
          Exists fun base => pref <= base /\ base < Fintype.card Q /\ D.accepts (unaryWord base) := by
        intro hex
        cases hex with | intro n hn =>
          let r := (n - pref) % per
          have hr : r < per := Nat.mod_lt (n - pref) hpp.2.1
          have hdiv : per * ((n - pref) / per) + r = n - pref := Nat.div_add_mod (n - pref) per
          let base := pref + r
          have hneq : n = base + ((n - pref) / per) * per := by
            rw [Nat.mul_comm]; dsimp only [base]; omega
          refine Exists.intro base (And.intro (by dsimp only [base]; omega)
            (And.intro (by dsimp only [base]; omega) ?_))
          simp only [RS59DFA.accepts] at hn
          simp only [RS59DFA.accepts]
          rw [hneq, hshift ((n - pref) / per) base (by dsimp only [base]; omega)] at hn
          exact hn.2
      refine And.intro (Iff.intro (fun hinf => hinf (Fintype.card Q)) hgeToInf)
        (And.intro (Iff.intro ?_ (fun h => hgeToInf (by
          cases h with | intro n hn => exact Exists.intro n (And.intro (by omega) hn.2.2))))
        (Iff.intro ?_ (fun h => hgeToInf (by
          cases h with | intro n hn => exact Exists.intro n (And.intro (by omega) hn.2.2)))))
      . intro hinf
        cases hgeToBase (hinf (Fintype.card Q)) with | intro base hb =>
          let t := (M - base + per - 1) / per
          have hdiv := Nat.div_add_mod (M - base + per - 1) per
          have hrem := Nat.mod_lt (M - base + per - 1) hpp.2.1
          have hmul : t * per = per * ((M - base + per - 1) / per) := Nat.mul_comm _ _
          refine Exists.intro (base + t * per) (And.intro ?_ (And.intro ?_ ?_))
          . omega
          . omega
          . simp only [RS59DFA.accepts] at hb
            simp only [RS59DFA.accepts]
            rw [hshift t base hb.1]
            exact hb.2.2
      . intro hinf
        cases hgeToBase (hinf (Fintype.card Q)) with | intro base hb =>
          let t := (M - base) / per + 1
          have hdiv := Nat.div_add_mod (M - base) per
          have hrem := Nat.mod_lt (M - base) hpp.2.1
          have hmul : t * per = per * ((M - base) / per) + per := by
            dsimp only [t]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
          refine Exists.intro (base + t * per) (And.intro ?_ (And.intro ?_ ?_))
          . omega
          . omega
          . simp only [RS59DFA.accepts] at hb
            simp only [RS59DFA.accepts]
            rw [hshift t base hb.1]
            exact hb.2.2

/-- If every component of `piInterDFA D` is eventually periodic from common prefix `P` with positive
period `per i`, then accepting any length `n0 >= P` forces `piInterDFA D` to accept infinitely
many lengths (via the common period product `prod_i per i`). -/
theorem piInterDFA_infinite_of_periodic_ge {k : Nat} {S : Fin k -> Type}
    (D : forall i : Fin k, RS59DFA (S i) Unit) (P : Nat) (per : Fin k -> Nat)
    (hperPos : forall i : Fin k, 1 <= per i)
    (hper : forall i : Fin k, forall n, P <= n ->
      ((D i).accepts (unaryWord (n + per i)) <-> (D i).accepts (unaryWord n)))
    {n0 : Nat} (hn0 : P <= n0) (hacc : (piInterDFA D).accepts (unaryWord n0)) :
    forall K, Exists fun n => K <= n /\ (piInterDFA D).accepts (unaryWord n) := by
  let L := (List.finRange k).foldr (fun i acc => per i * acc) 1
  have hLaux : forall (l : List (Fin k)),
      1 <= l.foldr (fun i acc => per i * acc) 1 /\
      forall i, Membership.mem l i ->
        Exists fun q : Nat => l.foldr (fun j acc => per j * acc) 1 = q * per i := by
    intro l
    induction l with
    | nil => exact And.intro (Nat.le_refl 1) (fun _ h => by cases h)
    | cons a rest ih =>
      simp only [List.foldr_cons]
      have hpa := hperPos a
      have hpos : 1 <= per a * rest.foldr (fun i acc => per i * acc) 1 :=
        Nat.mul_pos hpa ih.1
      refine And.intro hpos ?_
      intro i hi
      cases List.mem_cons.mp hi with
      | inl heq =>
        subst heq
        exact Exists.intro (rest.foldr (fun j acc => per j * acc) 1) (Nat.mul_comm _ _)
      | inr hmem =>
        cases ih.2 i hmem with | intro q hq =>
          refine Exists.intro (per a * q) ?_
          rw [hq, Nat.mul_assoc]
  have hL := hLaux (List.finRange k)
  have hshiftI : forall (i : Fin k) (t m : Nat), P <= m ->
      ((D i).accepts (unaryWord (m + t * per i)) <-> (D i).accepts (unaryWord m)) := by
    intro i t
    induction t with
    | zero => intro m _; simp
    | succ t ih =>
      intro m hm
      have h1 : m + (t + 1) * per i = (m + t * per i) + per i := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [h1]
      exact Iff.trans (hper i (m + t * per i) (by omega)) (ih m hm)
  intro K
  refine Exists.intro (n0 + K * L) (And.intro ?_ ?_)
  . have h1 : K <= K * L := Nat.le_mul_of_pos_right K hL.1
    omega
  . rw [piInterDFA_accepts] at hacc
    rw [piInterDFA_accepts]
    intro i
    cases hL.2 i (List.mem_finRange i) with | intro q hq =>
      have heq : n0 + K * L = n0 + (K * q) * per i := by
        dsimp only [L]
        rw [hq, Nat.mul_assoc]
      rw [heq]
      exact (hshiftI i (K * q) n0 hn0).mpr (hacc i)

/-- Maximum possible negative counter drop across the clamped prefix and suffix linear forms
excluding positive cycles (`2 * (|Q| + 1) * (|Q|^3 + 3 * |Q|^2) * M`). -/
def dMaxBound (nQ M : Nat) : Nat :=
  2 * (nQ + 1) * (nQ ^ 3 + 3 * nQ ^ 2) * M

/-- Explicit polynomial bound `B_1(|Q|, M)` for the short prefix and suffix paths `eta1, eta2`
in Lemma 7. Note `boundB1 nQ 0 = (nQ + 1) * (nQ^3 + 3 * nQ^2)` is independent of edge weights. -/
def boundB1 (nQ M : Nat) : Nat :=
  (dMaxBound nQ M + nQ + 1) * (nQ ^ 3 + 3 * nQ ^ 2)

/-- Clamps a single linear-form block's exponent modulo `L`: non-positive cycles clamp to `e % L`,
while strictly positive cycles clamp to `e` if `e <= K` and `K + (e - K) % L` otherwise. -/
private def clampBlock {alpha Q : Type} (L K : Nat) (b : LinearCycleSeg alpha Q) :
    LinearCycleSeg alpha Q :=
  let newExp :=
    if pathEffect b.cycle <= 0 then
      b.exp % L
    else if b.exp <= K then
      b.exp
    else
      K + (b.exp - K) % L
  { pivot := b.pivot, cycle := b.cycle, exp := newExp, tail := b.tail }

/-- Number of copies of a length-`L` pump cycle transferred out of a single clamped block. -/
private def transferCount {alpha Q : Type} (L K : Nat) (b : LinearCycleSeg alpha Q) : Nat :=
  let q :=
    if pathEffect b.cycle <= 0 then
      b.exp / L
    else if b.exp <= K then
      0
    else
      (b.exp - K) / L
  q * b.cycle.length

/-- Clamps all blocks in a linear form modulo `L` with positive-cycle threshold `K`. -/
private def clampBlocks {alpha Q : Type} (L K : Nat)
    (bs : List (LinearCycleSeg alpha Q)) : List (LinearCycleSeg alpha Q) :=
  bs.map (clampBlock L K)

/-- Total pump-cycle copies transferred out of a list of linear-form blocks. -/
private def totalTransfer {alpha Q : Type} (L K : Nat)
    (bs : List (LinearCycleSeg alpha Q)) : Nat :=
  (bs.map (transferCount L K)).sum

/-- Total non-positive-cycle and connector edges in a list of blocks (bounding total counter drop). -/
private def negEdgeCount {alpha Q : Type} (bs : List (LinearCycleSeg alpha Q)) : Nat :=
  (bs.map (fun b => (if pathEffect b.cycle <= 0 then b.exp * b.cycle.length else 0) + b.tail.length)).sum

private theorem clampBlock_length_transfer {alpha Q : Type} (L K : Nat)
    (b : LinearCycleSeg alpha Q) :
    (clampBlock L K b).exp * b.cycle.length + transferCount L K b * L = b.exp * b.cycle.length := by
  simp only [clampBlock, transferCount]
  by_cases hnp : pathEffect b.cycle <= 0
  . rw [ite_eq_left hnp, ite_eq_left hnp]
    have hdiv : L * (b.exp / L) + b.exp % L = b.exp := Nat.div_add_mod b.exp L
    have h1 : b.exp / L * b.cycle.length * L = (L * (b.exp / L)) * b.cycle.length := by
      rw [Nat.mul_right_comm, Nat.mul_comm (b.exp / L) L]
    rw [h1, <- Nat.add_mul, Nat.add_comm (b.exp % L), hdiv]
  . rw [ite_eq_right hnp, ite_eq_right hnp]
    by_cases hle : b.exp <= K
    . rw [ite_eq_left hle, ite_eq_left hle]; simp
    . rw [ite_eq_right hle, ite_eq_right hle]
      have hdiv : L * ((b.exp - K) / L) + (b.exp - K) % L = b.exp - K := Nat.div_add_mod (b.exp - K) L
      have h1 : (b.exp - K) / L * b.cycle.length * L = (L * ((b.exp - K) / L)) * b.cycle.length := by
        rw [Nat.mul_right_comm, Nat.mul_comm ((b.exp - K) / L) L]
      have h2 : K + (b.exp - K) % L + L * ((b.exp - K) / L) = b.exp := by omega
      rw [h1, <- Nat.add_mul, h2]

private theorem clampBlock_exp_lt {alpha Q : Type} (L K : Nat) (hL : 0 < L)
    (b : LinearCycleSeg alpha Q) :
    (clampBlock L K b).exp < K + L /\
    (pathEffect b.cycle <= 0 -> (clampBlock L K b).exp < L) := by
  simp only [clampBlock]
  by_cases hnp : pathEffect b.cycle <= 0
  . rw [ite_eq_left hnp]
    have hm := Nat.mod_lt b.exp hL
    exact And.intro (by omega) (fun _ => hm)
  . rw [ite_eq_right hnp]
    refine And.intro ?_ (fun h => absurd h hnp)
    by_cases hle : b.exp <= K
    . rw [ite_eq_left hle]; omega
    . rw [ite_eq_right hle]
      have hm := Nat.mod_lt (b.exp - K) hL
      omega

private theorem clampBlocks_valid {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {L K : Nat} {cur target : Q}
    {bs : List (LinearCycleSeg alpha Q)}
    (hv : LinearCycleSeg.IsValidList A cur bs target) :
    LinearCycleSeg.IsValidList A cur (clampBlocks L K bs) target := by
  induction bs generalizing cur with
  | nil => exact hv
  | cons b rest ih =>
    simp only [clampBlocks, List.map_cons, LinearCycleSeg.IsValidList]
    simp only [LinearCycleSeg.IsValidList] at hv
    simp only [clampBlock]
    cases hv.2.2.2 with | intro next hn =>
      exact And.intro hv.1 (And.intro hv.2.1 (And.intro hv.2.2.1
        (Exists.intro next (And.intro hn.1 (ih hn.2)))))

private theorem clampBlocks_length_transfer {alpha Q : Type} (L K : Nat)
    (bs : List (LinearCycleSeg alpha Q)) :
    (LinearCycleSeg.expandList (clampBlocks L K bs)).length + totalTransfer L K bs * L =
      (LinearCycleSeg.expandList bs).length := by
  induction bs with
  | nil => simp [clampBlocks, totalTransfer, LinearCycleSeg.expandList]
  | cons b rest ih =>
    dsimp only [clampBlocks, totalTransfer] at ih
    simp only [clampBlocks, List.map_cons, totalTransfer, List.sum_cons,
      LinearCycleSeg.expandList, List.length_append, repeatPath_length, Nat.add_mul]
    have hb := clampBlock_length_transfer L K b
    have hcb : (clampBlock L K b).cycle = b.cycle := rfl
    have htb : (clampBlock L K b).tail = b.tail := rfl
    rw [hcb, htb]
    omega

private theorem clampBlocks_expand_length_le {alpha Q : Type} (L K : Nat) (hL : 0 < L)
    (bs : List (LinearCycleSeg alpha Q)) :
    (LinearCycleSeg.expandList (clampBlocks L K bs)).length <=
      (K + L + 1) * (LinearCycleSeg.underlyingList bs).length := by
  induction bs with
  | nil => simp [clampBlocks, LinearCycleSeg.expandList, LinearCycleSeg.underlyingList]
  | cons b rest ih =>
    dsimp only [clampBlocks] at ih
    simp only [clampBlocks, List.map_cons, LinearCycleSeg.expandList, LinearCycleSeg.underlyingList,
      List.length_append, repeatPath_length]
    have hlt := (clampBlock_exp_lt L K hL b).1
    have hcb : (clampBlock L K b).cycle = b.cycle := rfl
    have htb : (clampBlock L K b).tail = b.tail := rfl
    rw [hcb, htb]
    have h1 : (clampBlock L K b).exp * b.cycle.length <= (K + L + 1) * b.cycle.length :=
      Nat.mul_le_mul_right b.cycle.length (by omega)
    have h2 : b.tail.length <= (K + L + 1) * b.tail.length :=
      Nat.le_mul_of_pos_left b.tail.length (by omega)
    rw [Nat.mul_add, Nat.mul_add]
    omega

private theorem clampBlocks_negEdgeCount_le {alpha Q : Type} (L K : Nat) (hL : 0 < L)
    (bs : List (LinearCycleSeg alpha Q)) :
    negEdgeCount (clampBlocks L K bs) <= (L + 1) * (LinearCycleSeg.underlyingList bs).length := by
  induction bs with
  | nil => simp [clampBlocks, negEdgeCount, LinearCycleSeg.underlyingList]
  | cons b rest ih =>
    dsimp only [clampBlocks, negEdgeCount] at ih
    simp only [clampBlocks, List.map_cons, negEdgeCount, List.sum_cons,
      LinearCycleSeg.underlyingList, List.length_append]
    have hcb : (clampBlock L K b).cycle = b.cycle := rfl
    have htb : (clampBlock L K b).tail = b.tail := rfl
    rw [hcb, htb]
    have hcyc : (if pathEffect b.cycle <= 0 then (clampBlock L K b).exp * b.cycle.length else 0) <=
        (L + 1) * b.cycle.length := by
      by_cases hnp : pathEffect b.cycle <= 0
      . rw [ite_eq_left hnp]
        have hlt := (clampBlock_exp_lt L K hL b).2 hnp
        exact Nat.mul_le_mul_right b.cycle.length (by omega)
      . rw [ite_eq_right hnp]; exact Nat.zero_le _
    have htail : b.tail.length <= (L + 1) * b.tail.length :=
      Nat.le_mul_of_pos_left b.tail.length (by omega)
    rw [Nat.mul_add, Nat.mul_add]
    omega

/-- Two-mode clamping invariant: if at entry either `cOrig <= cClamp` OR `cClamp` already covers
the entire remaining negative-drop capacity `negEdgeCount * M + remCap` (with `K >= that capacity`),
then the clamped block list is executable and exits maintaining the same two-mode invariant. -/
private theorem clampBlocks_exec_two_mode {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {L K : Nat} :
    forall (bs : List (LinearCycleSeg alpha Q)) (cur target : Q) (cOrig cClamp : Int) (remCap : Nat),
      LinearCycleSeg.IsValidList A cur bs target ->
      (forall b, Membership.mem bs b -> IsNadirCycle A b.pivot b.cycle) ->
      (negEdgeCount (clampBlocks L K bs) * maxAbsEffect A + remCap <= K) ->
      0 <= cOrig + minPrefixEffect (LinearCycleSeg.expandList bs) ->
      (cOrig <= cClamp \/ ((negEdgeCount (clampBlocks L K bs) * maxAbsEffect A + remCap : Nat) : Int) <= cClamp) ->
      0 <= cClamp + minPrefixEffect (LinearCycleSeg.expandList (clampBlocks L K bs)) /\
      (cOrig + pathEffect (LinearCycleSeg.expandList bs) <=
          cClamp + pathEffect (LinearCycleSeg.expandList (clampBlocks L K bs)) \/
        (remCap : Int) <= cClamp + pathEffect (LinearCycleSeg.expandList (clampBlocks L K bs))) := by
  intro bs
  induction bs with
  | nil =>
    intro cur target cOrig cClamp remCap _ _ _ hOrig hMode
    simp only [LinearCycleSeg.expandList, minPrefixEffect, Int.add_zero] at hOrig
    simp only [clampBlocks, List.map_nil, negEdgeCount, List.sum_nil, Nat.zero_mul,
      Nat.zero_add] at hMode
    simp only [clampBlocks, List.map_nil, LinearCycleSeg.expandList, minPrefixEffect, pathEffect,
      Int.add_zero]
    cases hMode with
    | inl hle => exact And.intro (by omega) (Or.inl hle)
    | inr hcap => exact And.intro (by omega) (Or.inr hcap)
  | cons b rest ih =>
    intro cur target cOrig cClamp remCap hv hnadir hK hOrig hMode
    simp only [LinearCycleSeg.IsValidList] at hv
    cases hv.2.2.2 with | intro next hn =>
      have hbNadir : IsNadirCycle A b.pivot b.cycle := hnadir b List.mem_cons_self
      have hrestNadir : forall x, Membership.mem rest x -> IsNadirCycle A x.pivot x.cycle :=
        fun x hx => hnadir x (List.mem_cons_of_mem b hx)
      let b' := clampBlock L K b
      have hb'c : b'.cycle = b.cycle := rfl
      have hb't : b'.tail = b.tail := rfl
      have htailBd := validPath_effect_bounds hn.1
      have hcycBd := validPath_effect_bounds hv.2.1.1
      let capB := (if pathEffect b.cycle <= 0 then b'.exp * b.cycle.length else 0) + b.tail.length
      have hcapEq : negEdgeCount (clampBlocks L K (b :: rest)) =
          capB + negEdgeCount (clampBlocks L K rest) := by
        simp only [clampBlocks, List.map_cons, negEdgeCount, List.sum_cons, capB, b']
        rfl
      have hKrest : negEdgeCount (clampBlocks L K rest) * maxAbsEffect A + remCap <= K := by
        rw [hcapEq, Nat.add_mul] at hK; omega
      simp only [LinearCycleSeg.expandList, minPrefixEffect_append, pathEffect_append] at hOrig
      have hOrigCyc : 0 <= cOrig + minPrefixEffect (repeatPath b.exp b.cycle) := by omega
      have hOrigTail : 0 <= cOrig + pathEffect (repeatPath b.exp b.cycle) + minPrefixEffect b.tail := by omega
      have hOrigRest : 0 <= (cOrig + pathEffect (repeatPath b.exp b.cycle) + pathEffect b.tail) +
          minPrefixEffect (LinearCycleSeg.expandList rest) := by omega
      have hcOrigGe0 : 0 <= cOrig := by
        have := minPrefixEffect_nonpos (repeatPath b.exp b.cycle); omega
      -- Compute exact cycle bounds for `b'`
      have hstepBounds :
          0 <= cClamp + minPrefixEffect (repeatPath b'.exp b.cycle) /\
          0 <= cClamp + pathEffect (repeatPath b'.exp b.cycle) + minPrefixEffect b.tail /\
          (cOrig + pathEffect (repeatPath b.exp b.cycle) + pathEffect b.tail <=
              cClamp + pathEffect (repeatPath b'.exp b.cycle) + pathEffect b.tail \/
            ((negEdgeCount (clampBlocks L K rest) * maxAbsEffect A + remCap : Nat) : Int) <=
              cClamp + pathEffect (repeatPath b'.exp b.cycle) + pathEffect b.tail) := by
        have htailMin : -((b.tail.length * maxAbsEffect A : Nat) : Int) <= minPrefixEffect b.tail := htailBd.1
        have htailEff : -((b.tail.length * maxAbsEffect A : Nat) : Int) <= pathEffect b.tail := htailBd.2.2.1
        have hcycNegBound : forall (e : Nat), pathEffect b.cycle < 0 ->
            minPrefixEffect (repeatPath e b.cycle) = pathEffect (repeatPath e b.cycle) /\
            -((e * b.cycle.length * maxAbsEffect A : Nat) : Int) <= pathEffect (repeatPath e b.cycle) := by
          intro e hneg
          have hmpe : minPrefixEffect b.cycle = pathEffect b.cycle := by
            have h1 := hbNadir.2
            simp only [Int.min_def] at h1
            rw [ite_eq_right (by omega : Not (0 <= pathEffect b.cycle))] at h1; exact h1
          have h1 : minPrefixEffect (repeatPath e b.cycle) = pathEffect (repeatPath e b.cycle) := by
            cases e with
            | zero => rfl
            | succ e' =>
              rw [repeatPath_minPrefixEffect_neg hneg (e' + 1) (Nat.succ_pos _), hmpe,
                repeatPath_effect]
              simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
              rw [Int.add_mul, Int.one_mul]
          have h2 : -((e * b.cycle.length * maxAbsEffect A : Nat) : Int) <=
              pathEffect (repeatPath e b.cycle) := by
            rw [repeatPath_effect]
            have h3 := hcycBd.2.2.1
            have hmul := Int.mul_le_mul_of_nonneg_left h3 (Int.natCast_nonneg e)
            have hcast : ((e * b.cycle.length * maxAbsEffect A : Nat) : Int) =
                (e : Int) * ((b.cycle.length * maxAbsEffect A : Nat) : Int) := by
              rw [Nat.mul_assoc, Nat.cast_mul]
            rw [Int.mul_neg] at hmul
            omega
          exact And.intro h1 h2
        have hcycGood : 0 <= pathEffect b.cycle ->
            forall (e : Nat), minPrefixEffect (repeatPath e b.cycle) = 0 /\
              0 <= pathEffect (repeatPath e b.cycle) := by
          intro hnn e
          have hgd := hv.2.2.1 hnn
          exact And.intro (repeatPath_minPrefixEffect_good hnn hgd.2.2 e)
            (by rw [repeatPath_effect]; exact Int.mul_nonneg (Int.natCast_nonneg e) hnn)
        cases hMode with
        | inr hcap =>
          -- Already in high-counter mode: counter covers all remaining drops
          rw [hcapEq, Nat.add_mul, Nat.add_assoc, Nat.cast_add] at hcap
          have hcapBMul : ((capB * maxAbsEffect A : Nat) : Int) =
              (((if pathEffect b.cycle <= 0 then b'.exp * b.cycle.length else 0) * maxAbsEffect A : Nat) : Int) +
              ((b.tail.length * maxAbsEffect A : Nat) : Int) := by
            simp only [capB, Nat.add_mul, Nat.cast_add]
          by_cases hnn : 0 <= pathEffect b.cycle
          . have hg := hcycGood hnn b'.exp
            refine And.intro (by omega) (And.intro (by omega) (Or.inr (by omega)))
          . have hneg : pathEffect b.cycle < 0 := by omega
            have hnp : pathEffect b.cycle <= 0 := by omega
            rw [ite_eq_left hnp] at hcapBMul
            have hnb := hcycNegBound b'.exp hneg
            refine And.intro (by omega) (And.intro (by omega) (Or.inr (by omega)))
        | inl hle =>
          -- Tracking mode (`cOrig <= cClamp`)
          by_cases hnp : pathEffect b.cycle <= 0
          . have hexpLe : b'.exp <= b.exp := by
              simp only [b', clampBlock, ite_eq_left hnp]
              exact Nat.mod_le b.exp L
            by_cases hz : pathEffect b.cycle = 0
            . have hg1 := hcycGood (by omega) b.exp
              have hg2 := hcycGood (by omega) b'.exp
              have he1 : pathEffect (repeatPath b.exp b.cycle) = 0 := by rw [repeatPath_effect, hz]; simp
              have he2 : pathEffect (repeatPath b'.exp b.cycle) = 0 := by rw [repeatPath_effect, hz]; simp
              refine And.intro (by omega) (And.intro (by omega) (Or.inl (by omega)))
            . have hneg : pathEffect b.cycle < 0 := by omega
              have hnb1 := hcycNegBound b.exp hneg
              have hnb2 := hcycNegBound b'.exp hneg
              have heffGe : pathEffect (repeatPath b.exp b.cycle) <= pathEffect (repeatPath b'.exp b.cycle) := by
                rw [repeatPath_effect, repeatPath_effect]
                have hdiff : (b'.exp : Int) <= (b.exp : Int) := by omega
                have hnegPos : 0 <= -pathEffect b.cycle := by omega
                have hm := Int.mul_le_mul_of_nonneg_right hdiff hnegPos
                rw [Int.mul_neg, Int.mul_neg] at hm; omega
              refine And.intro (by omega) (And.intro (by omega) (Or.inl (by omega)))
          . have hpos : 0 < pathEffect b.cycle := by omega
            have hg1 := hcycGood (by omega) b.exp
            have hg2 := hcycGood (by omega) b'.exp
            by_cases hkle : b.exp <= K
            . have hexpEq : b'.exp = b.exp := by
                simp only [b', clampBlock, ite_eq_right hnp, ite_eq_left hkle]
              rw [hexpEq]
              refine And.intro (by omega) (And.intro (by omega) (Or.inl (by omega)))
            . -- First reduced positive block! Transitions cleanly to high-counter mode!
              have hexpGe : K <= b'.exp := by
                simp only [b', clampBlock, ite_eq_right hnp, ite_eq_right hkle]; omega
              have heffGeK : (K : Int) <= pathEffect (repeatPath b'.exp b.cycle) := by
                rw [repeatPath_effect]
                have h1 : (K : Int) * 1 <= (b'.exp : Int) * pathEffect b.cycle :=
                  Int.mul_le_mul (by omega) (by omega) (by omega) (Int.natCast_nonneg _)
                omega
              have hcapSplit : ((b.tail.length * maxAbsEffect A : Nat) : Int) +
                  ((negEdgeCount (clampBlocks L K rest) * maxAbsEffect A + remCap : Nat) : Int) <=
                  (K : Int) := by
                rw [hcapEq, Nat.add_mul] at hK
                have hcb0 : capB = b.tail.length := by
                  simp only [capB, ite_eq_right hnp, Nat.zero_add]
                rw [hcb0] at hK
                omega
              refine And.intro (by omega) (And.intro (by omega) (Or.inr (by omega)))
      have hih := ih next target
        (cOrig + pathEffect (repeatPath b.exp b.cycle) + pathEffect b.tail)
        (cClamp + pathEffect (repeatPath b'.exp b.cycle) + pathEffect b.tail)
        remCap hn.2 hrestNadir hKrest hOrigRest hstepBounds.2.2
      dsimp only [clampBlocks] at hih
      simp only [clampBlocks, List.map_cons, LinearCycleSeg.expandList, minPrefixEffect_append,
        pathEffect_append]
      have hcbEq : clampBlock L K b = b' := rfl
      rw [hcbEq, hb'c, hb't]
      refine And.intro ?_ ?_
      . have h1 := hstepBounds.1; have h2 := hstepBounds.2.1; have h3 := hih.1; omega
      . cases hih.2 with
        | inl hl => exact Or.inl (by omega)
        | inr hr => exact Or.inr (by omega)

/-- **Lemma 7 (Almagor, Boker, Hofman, and Totzke 2020):**
For any pump state `r` with good cycle `gamma_r`, every word length `n` accepted via a run visiting
`r` has an accepting run `eta1 ++ repeatPath t gamma_r ++ eta2` with `eta1.length <= boundB1 |Q| M`
and `eta2.length <= boundB1 |Q| M`. -/
theorem lem7_linear_form_with_pump_state {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) {s0 r : Q} {c0 n : Nat}
    {gamma_r : List (OCNEdge Unit Q)} (hgood : IsGoodCycle A r gamma_r)
    (hvia : UnaryLangVia A s0 c0 r n) :
    Exists fun qf => Exists fun eta1 => Exists fun eta2 => Exists fun t : Nat =>
      ValidPath A s0 eta1 r /\ ValidPath A r eta2 qf /\
      Membership.mem A.final qf /\
      eta1.length <= boundB1 (Fintype.card Q) (maxAbsEffect A) /\
      eta2.length <= boundB1 (Fintype.card Q) (maxAbsEffect A) /\
      ExecutableFrom c0 (eta1 ++ repeatPath t gamma_r ++ eta2) /\
      eta1.length + t * gamma_r.length + eta2.length = n := by
  let nQ := Fintype.card Q
  let M := maxAbsEffect A
  let L := gamma_r.length
  let K := dMaxBound nQ M
  have hLpos : 0 < L := hgood.1.2.1
  have hLle : L <= nQ := isSimpleCycle_length_le hgood.1
  cases hvia with | intro qf h1 => cases h1 with | intro pi1 h2 => cases h2 with | intro pi2 h3 =>
    have hv1 := h3.1
    have hv2 := h3.2.1
    have hfin := h3.2.2.1
    have hex12 := h3.2.2.2.1
    have hlen12 := h3.2.2.2.2
    have hsp := (executableFrom_append c0 pi1 pi2).mp hex12
    cases lem5_linear_form_of_path A hv1 hsp.1 with | intro lf1 hlf1 =>
      cases lem5_linear_form_of_path A hv2 hsp.2 with | intro lf2 hlf2 =>
        -- Clamp both linear forms modulo `L` with positive threshold `K`
        let lf1' : LinearForm Unit Q := { prefixPath := lf1.prefixPath, blocks := clampBlocks L K lf1.blocks }
        let lf2' : LinearForm Unit Q := { prefixPath := lf2.prefixPath, blocks := clampBlocks L K lf2.blocks }
        let t := totalTransfer L K lf1.blocks + totalTransfer L K lf2.blocks
        have hvalid1 : ValidPath A s0 lf1'.expand r := by
          apply LinearForm.validPath_expand
          cases hlf1.1 with | intro m1 hm1 =>
            exact Exists.intro m1 (And.intro hm1.1 (clampBlocks_valid hm1.2))
        have hvalid2 : ValidPath A r lf2'.expand qf := by
          apply LinearForm.validPath_expand
          cases hlf2.1 with | intro m2 hm2 =>
            exact Exists.intro m2 (And.intro hm2.1 (clampBlocks_valid hm2.2))
        -- Length bounds on `lf1'.expand` and `lf2'.expand`
        have hlenBound : forall (lf : LinearForm Unit Q),
            lf.underlyingLength <= nQ ^ 3 + 3 * nQ ^ 2 ->
            (lf.prefixPath ++ LinearCycleSeg.expandList (clampBlocks L K lf.blocks)).length <=
              boundB1 nQ M := by
          intro lf hul
          have hcb := clampBlocks_expand_length_le L K hLpos lf.blocks
          have hKL : K + L + 1 <= K + nQ + 1 := by omega
          have h1 : (K + L + 1) * (LinearCycleSeg.underlyingList lf.blocks).length <=
              (K + nQ + 1) * (LinearCycleSeg.underlyingList lf.blocks).length :=
            Nat.mul_le_mul_right _ hKL
          have h2 : lf.prefixPath.length <= (K + nQ + 1) * lf.prefixPath.length :=
            Nat.le_mul_of_pos_left _ (by omega)
          have h3 : (K + nQ + 1) * lf.underlyingLength <= (K + nQ + 1) * (nQ ^ 3 + 3 * nQ ^ 2) :=
            Nat.mul_le_mul_left _ hul
          simp only [LinearForm.underlyingLength, LinearForm.underlying, List.length_append] at h3
          rw [Nat.mul_add] at h3
          simp only [List.length_append, boundB1]
          dsimp only [K] at hcb h3 h1 h2
          dsimp only [K]
          omega
        have hlen1Le : lf1'.expand.length <= boundB1 nQ M := hlenBound lf1 hlf1.2.2.2.2.2.2
        have hlen2Le : lf2'.expand.length <= boundB1 nQ M := hlenBound lf2 hlf2.2.2.2.2.2.2
        -- Exact length conservation
        have hlenEq : lf1'.expand.length + t * L + lf2'.expand.length = n := by
          have ht1 := clampBlocks_length_transfer L K lf1.blocks
          have ht2 := clampBlocks_length_transfer L K lf2.blocks
          have h1 : lf1.expand.length = pi1.length := hlf1.2.2.1
          have h2 : lf2.expand.length = pi2.length := hlf2.2.2.1
          simp only [LinearForm.expand, List.length_append] at h1 h2
          simp only [lf1', lf2', LinearForm.expand, List.length_append, t, Nat.add_mul]
          omega
        -- Negative-drop capacity fits inside `K = dMaxBound nQ M`
        have hcapLf : forall (lf : LinearForm Unit Q),
            lf.underlyingLength <= nQ ^ 3 + 3 * nQ ^ 2 ->
            (lf.prefixPath.length + negEdgeCount (clampBlocks L K lf.blocks)) <=
              (nQ + 1) * (nQ ^ 3 + 3 * nQ ^ 2) := by
          intro lf hul
          have hn := clampBlocks_negEdgeCount_le L K hLpos lf.blocks
          have h1 : (L + 1) * (LinearCycleSeg.underlyingList lf.blocks).length <=
              (nQ + 1) * (LinearCycleSeg.underlyingList lf.blocks).length :=
            Nat.mul_le_mul_right _ (by omega)
          have h2 : lf.prefixPath.length <= (nQ + 1) * lf.prefixPath.length :=
            Nat.le_mul_of_pos_left _ (by omega)
          have h3 : (nQ + 1) * lf.underlyingLength <= (nQ + 1) * (nQ ^ 3 + 3 * nQ ^ 2) :=
            Nat.mul_le_mul_left _ hul
          simp only [LinearForm.underlyingLength, LinearForm.underlying, List.length_append] at h3
          rw [Nat.mul_add] at h3
          omega
        have hcap1 := hcapLf lf1 hlf1.2.2.2.2.2.2
        have hcap2 := hcapLf lf2 hlf2.2.2.2.2.2.2
        let rem2 := (lf2.prefixPath.length + negEdgeCount (clampBlocks L K lf2.blocks)) * M
        have hK1 : negEdgeCount (clampBlocks L K lf1.blocks) * M + rem2 <= K := by
          have hsum : negEdgeCount (clampBlocks L K lf1.blocks) +
              (lf2.prefixPath.length + negEdgeCount (clampBlocks L K lf2.blocks)) <=
              2 * (nQ + 1) * (nQ ^ 3 + 3 * nQ ^ 2) := by
            rw [Nat.mul_assoc, Nat.two_mul]; omega
          have hm := Nat.mul_le_mul_right M hsum
          simp only [rem2, K, dMaxBound]
          rw [Nat.add_mul] at hm; exact hm
        have hK2 : negEdgeCount (clampBlocks L K lf2.blocks) * M + 0 <= K := by
          have hsum : negEdgeCount (clampBlocks L K lf2.blocks) <=
              2 * (nQ + 1) * (nQ ^ 3 + 3 * nQ ^ 2) := by
            rw [Nat.mul_assoc, Nat.two_mul]; omega
          have hm := Nat.mul_le_mul_right M hsum
          simp only [K, dMaxBound, Nat.add_zero]; exact hm
        -- Executability via two-mode clamping across `lf1'`, `repeatPath t gamma_r`, and `lf2'`
        have hexFull : ExecutableFrom c0 (lf1'.expand ++ repeatPath t gamma_r ++ lf2'.expand) := by
          cases hlf1.1 with | intro m1 hm1 =>
            cases hlf2.1 with | intro m2 hm2 =>
              have hexLf1 : ExecutableFrom c0 lf1.expand := hlf1.2.2.2.1
              simp only [ExecutableFrom, LinearForm.expand, minPrefixEffect_append] at hexLf1
              have hpre1Exec : 0 <= (c0 : Int) + minPrefixEffect lf1.prefixPath := by omega
              have hbl1Orig : 0 <= ((c0 : Int) + pathEffect lf1.prefixPath) +
                  minPrefixEffect (LinearCycleSeg.expandList lf1.blocks) := by omega
              have hmode1 := clampBlocks_exec_two_mode (A := A) (L := L) (K := K)
                lf1.blocks m1 r ((c0 : Int) + pathEffect lf1.prefixPath)
                ((c0 : Int) + pathEffect lf1.prefixPath) rem2 hm1.2 hlf1.2.1 hK1 hbl1Orig
                (Or.inl (Int.le_refl _))
              have hrepMin : minPrefixEffect (repeatPath t gamma_r) = 0 :=
                repeatPath_minPrefixEffect_good hgood.2.1 hgood.2.2 t
              have hrepEff : 0 <= pathEffect (repeatPath t gamma_r) := by
                rw [repeatPath_effect]; exact Int.mul_nonneg (Int.natCast_nonneg t) hgood.2.1
              let cMidOrig := (c0 : Int) + pathEffect lf1.expand
              let cMidClamp := (c0 : Int) + pathEffect lf1'.expand + pathEffect (repeatPath t gamma_r)
              have hcMidMode : cMidOrig <= cMidClamp \/ (rem2 : Int) <= cMidClamp := by
                have h1 := hmode1.2
                simp only [cMidOrig, cMidClamp, lf1', LinearForm.expand, pathEffect_append]
                cases h1 with
                | inl hl => exact Or.inl (by omega)
                | inr hr => exact Or.inr (by omega)
              have hpre2Bd := validPath_effect_bounds hm2.1
              have hexLf2Orig : 0 <= cMidOrig + minPrefixEffect lf2.expand := by
                have h1 : ExecutableFrom ((c0 : Int) + pathEffect pi1).toNat lf2.expand := hlf2.2.2.2.1
                have hpi1Le : pathEffect pi1 <= pathEffect lf1.expand := hlf1.2.2.2.2.1
                have hc1nn : 0 <= (c0 : Int) + pathEffect pi1 := by
                  have := minPrefixEffect_le_pathEffect pi1
                  have he1 := hsp.1
                  simp only [ExecutableFrom] at he1; omega
                simp only [ExecutableFrom] at h1
                simp only [cMidOrig]
                omega
              simp only [LinearForm.expand, minPrefixEffect_append] at hexLf2Orig
              have hpre2Exec : 0 <= cMidClamp + minPrefixEffect lf2.prefixPath /\
                  (cMidOrig + pathEffect lf2.prefixPath <= cMidClamp + pathEffect lf2.prefixPath \/
                    ((negEdgeCount (clampBlocks L K lf2.blocks) * maxAbsEffect A + 0 : Nat) : Int) <=
                      cMidClamp + pathEffect lf2.prefixPath) := by
                cases hcMidMode with
                | inl hl => exact And.intro (by omega) (Or.inl (by omega))
                | inr hr =>
                  have hremSplit : (rem2 : Int) = ((lf2.prefixPath.length * maxAbsEffect A : Nat) : Int) +
                      ((negEdgeCount (clampBlocks L K lf2.blocks) * maxAbsEffect A : Nat) : Int) := by
                    simp only [rem2, M, Nat.add_mul, Nat.cast_add]
                  have h1 := hpre2Bd.1; have h2 := hpre2Bd.2.2.1
                  simp only [Nat.add_zero]
                  exact And.intro (by omega) (Or.inr (by omega))
              have hmode2 := clampBlocks_exec_two_mode (A := A) (L := L) (K := K)
                lf2.blocks m2 qf (cMidOrig + pathEffect lf2.prefixPath)
                (cMidClamp + pathEffect lf2.prefixPath) 0 hm2.2 hlf2.2.1 hK2 (by omega) hpre2Exec.2
              simp only [ExecutableFrom, minPrefixEffect_append, pathEffect_append, hrepMin,
                lf1', lf2', LinearForm.expand]
              have h1 := hmode1.1
              have h2 := hpre2Exec.1
              have h3 := hmode2.1
              have hleBl1 := minPrefixEffect_le_pathEffect (LinearCycleSeg.expandList (clampBlocks L K lf1.blocks))
              simp only [cMidClamp, lf1', LinearForm.expand, pathEffect_append] at h2 h3
              omega
        exact Exists.intro qf (Exists.intro lf1'.expand (Exists.intro lf2'.expand (Exists.intro t
          (And.intro hvalid1 (And.intro hvalid2 (And.intro hfin
            (And.intro hlen1Le (And.intro hlen2Le (And.intro hexFull hlenEq)))))))))

/-! ## Section 2: Pump-State Lasso DFAs and Small/Large Witness Bounds (Lemmas 8, 9) -/

/-- Prefix length `P(|Q|, M) = 2 * B_1 + B_1 * M * |Q|` ensuring that for any `n >= P`, removing
one copy of `gamma_r` from `eta1 ++ gamma_r^t ++ eta2` (of length `n + |gamma_r|`) leaves at least
`B_1 * M` copies of `gamma_r` and therefore preserves executability even when `effect(gamma_r) > 0`. -/
def pumpPrefixBound (nQ M : Nat) : Nat :=
  2 * boundB1 nQ M + boundB1 nQ M * M * nQ

/-- Explicit polynomial state-count ceiling `B_2(|Q|, M)` for the pump-state lasso DFA in Lemma 8. -/
def boundB2 (nQ M : Nat) : Nat :=
  pumpPrefixBound nQ M + nQ

/-- Fast `O(log n)`-arithmetic evaluation of a unary lasso DFA via direct `lassoPos` indexing. -/
def lassoAcceptsFast (pref per : Nat) (hper : 0 < per)
    (acc : Fin (pref + per) -> Bool) (n : Nat) : Bool :=
  acc (lassoPos pref per hper n)

/-- `lassoAcceptsFast` agrees identically with `(lassoDFA pref per hper acc).acceptsBool (unaryWord n)`. -/
theorem lassoAcceptsFast_eq_acceptsBool (pref per : Nat) (hper : 0 < per)
    (acc : Fin (pref + per) -> Bool) (n : Nat) :
    lassoAcceptsFast pref per hper acc n = (lassoDFA pref per hper acc).acceptsBool (unaryWord n) := by
  simp only [lassoAcceptsFast, RS59DFA.acceptsBool]
  rw [lassoDFA_eval_unary]
  rfl

/-- Eventual periodicity of `UnaryLangVia A s0 c0 r` with prefix `pumpPrefixBound |Q| M` and period
`gamma_r.length` for any good cycle `gamma_r` on `r`. -/
theorem unaryLangVia_eventually_periodic {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) {s0 r : Q} {c0 : Nat}
    {gamma_r : List (OCNEdge Unit Q)} (hgood : IsGoodCycle A r gamma_r)
    {n : Nat} (hn : pumpPrefixBound (Fintype.card Q) (maxAbsEffect A) <= n) :
    UnaryLangVia A s0 c0 r (n + gamma_r.length) <-> UnaryLangVia A s0 c0 r n := by
  let nQ := Fintype.card Q
  let M := maxAbsEffect A
  let L := gamma_r.length
  let B1 := boundB1 nQ M
  have hLpos : 0 < L := hgood.1.2.1
  have hLle : L <= nQ := isSimpleCycle_length_le hgood.1
  constructor
  . intro hadd
    cases lem7_linear_form_with_pump_state A hgood hadd with
    | intro qf h1 => cases h1 with | intro eta1 h2 => cases h2 with | intro eta2 h3 =>
      cases h3 with | intro t ht =>
        have hv1 := ht.1
        have hv2 := ht.2.1
        have hfin := ht.2.2.1
        have hlen1 := ht.2.2.2.1
        have hlen2 := ht.2.2.2.2.1
        have hex := ht.2.2.2.2.2.1
        have hlenEq := ht.2.2.2.2.2.2
        have hBMmul : B1 * M * L <= B1 * M * nQ := Nat.mul_le_mul_left (B1 * M) hLle
        have htLge : (B1 * M + 1) * L <= t * L := by
          rw [Nat.add_mul, Nat.one_mul]
          simp only [pumpPrefixBound] at hn
          dsimp only [nQ, M, L, B1] at hBMmul
          dsimp only [nQ, M, L, B1]
          omega
        have htGe : B1 * M + 1 <= t := Nat.le_of_mul_le_mul_right htLge hLpos
        have hexDrop : ExecutableFrom c0 (eta1 ++ repeatPath (t - 1) gamma_r ++ eta2) := by
          have hrep1 := repeatPath_minPrefixEffect_good hgood.2.1 hgood.2.2 t
          have hrep2 := repeatPath_minPrefixEffect_good hgood.2.1 hgood.2.2 (t - 1)
          simp only [ExecutableFrom, minPrefixEffect_append, pathEffect_append, hrep1,
            repeatPath_effect] at hex
          simp only [ExecutableFrom, minPrefixEffect_append, pathEffect_append, hrep2,
            repeatPath_effect]
          by_cases hz : pathEffect gamma_r = 0
          . rw [hz] at hex; rw [hz]; omega
          . have hpos : 1 <= pathEffect gamma_r := by have := hgood.2.1; omega
            have heta2Bd := validPath_effect_bounds hv2
            have heta1MinLe : minPrefixEffect eta1 <= pathEffect eta1 := minPrefixEffect_le_pathEffect eta1
            have hc1nn : 0 <= (c0 : Int) + pathEffect eta1 := by omega
            have hgain : ((B1 * M : Nat) : Int) <= ((t - 1 : Nat) : Int) * pathEffect gamma_r := by
              have h1 : ((B1 * M : Nat) : Int) * 1 <= ((t - 1 : Nat) : Int) * pathEffect gamma_r :=
                Int.mul_le_mul (by omega) hpos (by omega) (Int.natCast_nonneg _)
              omega
            have heta2Min : -((B1 * M : Nat) : Int) <= minPrefixEffect eta2 := by
              have h1 := heta2Bd.1
              have h2 : eta2.length * M <= B1 * M := Nat.mul_le_mul_right M hlen2
              dsimp only [nQ, M, B1] at h2
              dsimp only [nQ, M, B1]
              omega
            dsimp only [nQ, M, B1] at hgain heta2Min
            omega
        refine Exists.intro qf (Exists.intro eta1 (Exists.intro (repeatPath (t - 1) gamma_r ++ eta2)
          (And.intro hv1 (And.intro (validPath_append (validPath_repeatPath hgood.1.1 (t - 1)) hv2)
            (And.intro hfin (And.intro ?_ ?_))))))
        . rw [<- List.append_assoc]; exact hexDrop
        . simp only [List.length_append, repeatPath_length]
          have hsub : (t - 1) * L + L = t * L := by
            have : t = (t - 1) + 1 := by omega
            conv => rhs; rw [this, Nat.add_mul, Nat.one_mul]
          dsimp only [L] at hsub
          omega
  . intro hcur
    cases hcur with | intro qf h1 => cases h1 with | intro pi1 h2 => cases h2 with | intro pi2 h3 =>
      refine Exists.intro qf (Exists.intro pi1 (Exists.intro (gamma_r ++ pi2)
        (And.intro h3.1 (And.intro (validPath_append hgood.1.1 h3.2.1)
          (And.intro h3.2.2.1 (And.intro ?_ ?_))))))
      . have hex := h3.2.2.2.1
        have hle1 := minPrefixEffect_le_pathEffect pi1
        simp only [ExecutableFrom, minPrefixEffect_append] at hex
        simp only [ExecutableFrom, minPrefixEffect_append, hgood.2.2]
        have hnn := hgood.2.1
        omega
      . simp only [List.length_append]; omega

/-- **Lemma 8 (Almagor, Boker, Hofman, and Totzke 2020):**
For every pump state `r` with good cycle `gamma_r`, there exists a unary lasso `RS59DFA` with
prefix `pumpPrefixBound |Q| M`, period `gamma_r.length`, and total state count `<= boundB2 |Q| M`
that accepts `UnaryLangVia A s0 c0 r`. -/
theorem lem8_pump_state_lasso_dfa {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) (s0 r : Q) (c0 : Nat)
    {gamma_r : List (OCNEdge Unit Q)} (hgood : IsGoodCycle A r gamma_r) :
    let pref := pumpPrefixBound (Fintype.card Q) (maxAbsEffect A)
    let per := gamma_r.length
    Exists fun acc : Fin (pref + per) -> Bool =>
      Fintype.card (Fin (pref + per)) <= boundB2 (Fintype.card Q) (maxAbsEffect A) /\
      forall n, (lassoDFA pref per hgood.1.2.1 acc).accepts (unaryWord n) <->
        UnaryLangVia A s0 c0 r n := by
  let pref := pumpPrefixBound (Fintype.card Q) (maxAbsEffect A)
  let per := gamma_r.length
  classical
  let acc : Fin (pref + per) -> Bool := fun q => decide (UnaryLangVia A s0 c0 r q.val)
  refine Exists.intro acc (And.intro ?_ ?_)
  . rw [lassoDFA_card]
    have hle : per <= Fintype.card Q := isSimpleCycle_length_le hgood.1
    simp only [boundB2]; omega
  . intro n
    exact lassoDFA_accepts_unary_iff pref per hgood.1.2.1 acc (UnaryLangVia A s0 c0 r)
      (fun q => by simp [acc]) (fun m hm => unaryLangVia_eventually_periodic A hgood hm) n

/-- Exponential product-DFA size ceiling `B_3(|Q|, M) = boundB2(|Q|, M)^|Q|` for Lemma 9. -/
def boundB3 (nQ M : Nat) : Nat :=
  boundB2 nQ M ^ nQ

/-- Helper enumerating all pump states of `A` as an explicit list of length `<= |Q|`. -/
private theorem exists_pump_state_list {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) :
    Exists fun ps : List Q =>
      ps.length <= Fintype.card Q /\
      forall r : Q, Membership.mem ps r <-> IsPumpState A r := by
  classical
  let s := Finset.univ.filter (fun r : Q => IsPumpState A r)
  refine Exists.intro s.toList (And.intro ?_ ?_)
  . rw [Finset.length_toList]
    exact Finset.card_le_univ s
  . intro r
    simp [s]

/-- Helper establishing `1 <= boundB2 nQ M` whenever `0 < nQ`. -/
private theorem one_le_boundB2 {nQ M : Nat} (hpos : 0 < nQ) : 1 <= boundB2 nQ M := by
  simp only [boundB2, pumpPrefixBound]; omega

/-- **Lemma 9 (Almagor, Boker, Hofman, and Totzke 2020):**
A unary one-counter net fails universality from `(s0, c0)` iff either there exists a short
counterexample `n < boundB2 |Q| M` outside `UnaryLangFrom A s0 c0`, or there exists a large
witness `n` in `[boundB3 |Q| M, 2 * boundB3 |Q| M)` outside `PumpLangFrom A s0 c0`. -/
theorem lem9_unary_witness_bound {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) (s0 : Q) (c0 : Nat) :
    let nQ := Fintype.card Q
    let M := maxAbsEffect A
    Not (IsUniversalFrom A s0 c0) <->
      (Exists fun n => n < boundB2 nQ M /\ Not (UnaryLangFrom A s0 c0 n)) \/
      (Exists fun n => boundB3 nQ M <= n /\ n < 2 * boundB3 nQ M /\
        Not (PumpLangFrom A s0 c0 n)) := by
  let nQ := Fintype.card Q
  let M := maxAbsEffect A
  let pref := pumpPrefixBound nQ M
  have hQpos : 0 < nQ := Fintype.card_pos_iff.mpr (Nonempty.intro s0)
  have hB2pos : 1 <= boundB2 nQ M := one_le_boundB2 hQpos
  classical
  cases exists_pump_state_list A with | intro ps hps =>
    let k := ps.length
    have hkLe : k <= nQ := hps.1
    have hgamma : forall i : Fin k, Exists fun g => IsGoodCycle A (ps[i.val]'i.isLt) g :=
      fun i => (hps.2 (ps[i.val]'i.isLt)).mp (List.getElem_mem i.isLt)
    let gammas : Fin k -> List (OCNEdge Unit Q) := fun i => Classical.choose (hgamma i)
    have hgamGood : forall i : Fin k, IsGoodCycle A (ps[i.val]'i.isLt) (gammas i) :=
      fun i => Classical.choose_spec (hgamma i)
    let pers : Fin k -> Nat := fun i => (gammas i).length
    let S : Fin k -> Type := fun i => Fin (pref + pers i)
    let accs : forall i : Fin k, S i -> Bool :=
      fun i => Classical.choose (lem8_pump_state_lasso_dfa A s0 (ps[i.val]'i.isLt) c0 (hgamGood i))
    have haccSpec : forall i : Fin k,
        Fintype.card (S i) <= boundB2 nQ M /\
        forall n, (lassoDFA pref (pers i) (hgamGood i).1.2.1 (accs i)).accepts (unaryWord n) <->
          UnaryLangVia A s0 c0 (ps[i.val]'i.isLt) n :=
      fun i => Classical.choose_spec (lem8_pump_state_lasso_dfa A s0 (ps[i.val]'i.isLt) c0 (hgamGood i))
    let compD : forall i : Fin k, RS59DFA (S i) Unit :=
      fun i => RS59DFA.complementDFA (lassoDFA pref (pers i) (hgamGood i).1.2.1 (accs i))
    let D := piInterDFA compD
    have hDacc : forall n, D.accepts (unaryWord n) <-> Not (PumpLangFrom A s0 c0 n) := by
      intro n
      rw [piInterDFA_accepts]
      constructor
      . intro hAll hPump
        cases hPump with | intro r hr =>
          have hmem : Membership.mem ps r := (hps.2 r).mpr hr.1
          cases List.mem_iff_getElem.mp hmem with | intro idx hidx =>
            cases hidx with | intro hilt heq =>
              let i : Fin k := Fin.mk idx hilt
              have hi := hAll i
              simp only [compD] at hi
              rw [RS59DFA.complementDFA_accepts, (haccSpec i).2 n] at hi
              have hrEq : ps[i.val]'i.isLt = r := heq
              rw [hrEq] at hi
              exact hi hr.2
      . intro hNotP i
        simp only [compD]
        rw [RS59DFA.complementDFA_accepts, (haccSpec i).2 n]
        intro hvia
        exact hNotP (Exists.intro (ps[i.val]'i.isLt)
          (And.intro ((hps.2 _).mp (List.getElem_mem i.isLt)) hvia))
    have hDcard : Fintype.card (forall i : Fin k, S i) <= boundB3 nQ M := by
      have h1 : Fintype.card (forall i : Fin k, S i) <= boundB2 nQ M ^ k :=
        piInterDFA_card_le (boundB2 nQ M) (fun i => (haccSpec i).1)
      have h2 : boundB2 nQ M ^ k <= boundB2 nQ M ^ nQ := Nat.pow_le_pow_right hB2pos hkLe
      exact Nat.le_trans h1 h2
    have hwit := (unaryDFA_infinite_iff_witness D hDcard).2.1
    rw [isUniversalFrom_unary_iff]
    constructor
    . intro hNotU
      have hEx : Exists fun n => Not (UnaryLangFrom A s0 c0 n) := by
        apply Classical.byContradiction
        intro hno
        exact hNotU (fun n => Classical.byContradiction (fun h => hno (Exists.intro n h)))
      cases hEx with | intro n0 hn0 =>
        by_cases hlt : n0 < boundB2 nQ M
        . exact Or.inl (Exists.intro n0 (And.intro hlt hn0))
        . right
          have hnotP : Not (PumpLangFrom A s0 c0 n0) := fun hp => hn0 (pumpLangFrom_sub_unaryLangFrom hp)
          have hD0 : D.accepts (unaryWord n0) := (hDacc n0).mpr hnotP
          have hper : forall i : Fin k, forall m, pref <= m ->
              ((compD i).accepts (unaryWord (m + pers i)) <-> (compD i).accepts (unaryWord m)) := by
            intro i m hm
            simp only [compD, RS59DFA.complementDFA_accepts]
            exact not_congr (lassoDFA_eventually_periodic pref (pers i) (hgamGood i).1.2.1 (accs i) hm)
          have hgePref : pref <= n0 := by simp only [boundB2] at hlt; omega
          have hinf := piInterDFA_infinite_of_periodic_ge compD pref pers
            (fun i => (hgamGood i).1.2.1) hper hgePref hD0
          cases hwit.mp hinf with | intro m hm =>
            exact Exists.intro m (And.intro hm.1 (And.intro hm.2.1 ((hDacc m).mp hm.2.2)))
    . intro hDisj hUniv
      cases hDisj with
      | inl hSmall =>
        cases hSmall with | intro n hn => exact hn.2 (hUniv n)
      | inr hLarge =>
        cases hLarge with | intro m hm =>
          have hDm : D.accepts (unaryWord m) := (hDacc m).mpr hm.2.2
          have hinf := hwit.mpr (Exists.intro m (And.intro hm.1 (And.intro hm.2.1 hDm)))
          cases hinf (noPumpLenBound A c0) with | intro n hn =>
            have hnotP : Not (PumpLangFrom A s0 c0 n) := (hDacc n).mp hn.2
            exact hnotP (unaryLangFrom_imp_pumpLangFrom_of_ge (hUniv n) hn.1)

/-! ## Section 3: Unary-Weight and Binary-Weight Complexity Certificates (Theorems 10, 12) -/

/-- Option maximum combining two optional counter values. -/
def optMax (a b : Option Nat) : Option Nat :=
  match a, b with
  | none, y => y
  | some x, none => some x
  | some x, some y => some (max x y)

/-- Single-step max-counter dynamic programming update over a transition edge list `edges`. -/
def dpStep {Q : Type} [DecidableEq Q] (edges : List (OCNEdge Unit Q))
    (prev : Q -> Option Nat) (q : Q) : Option Nat :=
  edges.foldr (fun e acc =>
    if e.dst = q then
      match prev e.src with
      | none => acc
      | some c =>
        if 0 <= (c : Int) + e.eff then
          optMax (some ((c : Int) + e.eff).toNat) acc
        else acc
    else acc) none

/-- Executable `n`-step max-counter dynamic program tracking the maximum reachable counter value
at every control state after consuming `unaryWord n` from `(s0, c0)`. -/
def maxCounterDP {Q : Type} [DecidableEq Q] (edges : List (OCNEdge Unit Q))
    (s0 : Q) (c0 : Nat) : Nat -> Q -> Option Nat
  | 0 => fun q => if q = s0 then some c0 else none
  | n + 1 => dpStep edges (maxCounterDP edges s0 c0 n)

/-- Executable Boolean acceptance predicate using `maxCounterDP` over state list `states`. -/
def dpAcceptsUnary {Q : Type} [DecidableEq Q] (edges : List (OCNEdge Unit Q))
    (isFinal : Q -> Bool) (states : List Q) (s0 : Q) (c0 n : Nat) : Bool :=
  states.any (fun q => isFinal q && (maxCounterDP edges s0 c0 n q).isSome)

private theorem validPath_split_last {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {s0 q : Q} {n : Nat} {pi : List (OCNEdge alpha Q)}
    (hv : ValidPath A s0 pi q) (hlen : pi.length = n + 1) :
    Exists fun pi' => Exists fun e =>
      pi = pi' ++ [e] /\ ValidPath A s0 pi' e.src /\ e.dst = q /\ HasEdge A e /\ pi'.length = n := by
  induction hv generalizing n with
  | nil _ => cases hlen
  | @cons p r q0 e0 rest hs hd he hrest ih =>
    cases rest with
    | nil =>
      cases hrest
      simp only [List.length_singleton] at hlen
      have hn0 : n = 0 := by omega
      subst hn0; subst hs; subst hd
      exact Exists.intro [] (Exists.intro e0
        (And.intro rfl (And.intro (ValidPath.nil _) (And.intro rfl (And.intro he rfl)))))
    | cons e1 rest1 =>
      simp only [List.length_cons] at hlen
      cases n with
      | zero => omega
      | succ n' =>
        cases ih (n := n') (by simp only [List.length_cons]; omega) with | intro pi' h1 =>
          cases h1 with | intro eLast h2 =>
            refine Exists.intro (e0 :: pi') (Exists.intro eLast
              (And.intro (by rw [h2.1]; rfl)
                (And.intro (ValidPath.cons hs hd he h2.2.1)
                  (And.intro h2.2.2.1 (And.intro h2.2.2.2.1 (by simp [h2.2.2.2.2]))))))

private theorem executableFrom_append_singleton {alpha Q : Type} (c0 : Nat)
    (pi : List (OCNEdge alpha Q)) (e : OCNEdge alpha Q) :
    ExecutableFrom c0 (pi ++ [e]) <->
      ExecutableFrom c0 pi /\ 0 <= (c0 : Int) + pathEffect pi + e.eff := by
  have hle := minPrefixEffect_le_pathEffect pi
  simp only [ExecutableFrom, minPrefixEffect_append, minPrefixEffect, Int.add_zero]
  constructor
  . intro h; exact And.intro (by omega) (by omega)
  . intro h; omega

private theorem dpStep_cons {Q : Type} [DecidableEq Q]
    (e0 : OCNEdge Unit Q) (rest : List (OCNEdge Unit Q))
    (prev : Q -> Option Nat) (q : Q) :
    dpStep (e0 :: rest) prev q =
      if e0.dst = q then
        match prev e0.src with
        | none => dpStep rest prev q
        | some c =>
          if 0 <= (c : Int) + e0.eff then
            optMax (some ((c : Int) + e0.eff).toNat) (dpStep rest prev q)
          else dpStep rest prev q
      else dpStep rest prev q := rfl

private theorem dpStep_spec {Q : Type} [DecidableEq Q]
    (edges : List (OCNEdge Unit Q)) (prev : Q -> Option Nat) (q : Q) :
    match dpStep edges prev q with
    | none =>
      forall e c, Membership.mem edges e -> e.dst = q -> prev e.src = some c ->
        Not (0 <= (c : Int) + e.eff)
    | some cMax =>
      (Exists fun e => Exists fun c =>
        Membership.mem edges e /\ e.dst = q /\ prev e.src = some c /\
        0 <= (c : Int) + e.eff /\ ((c : Int) + e.eff).toNat = cMax) /\
      (forall e c, Membership.mem edges e -> e.dst = q -> prev e.src = some c ->
        0 <= (c : Int) + e.eff -> (c : Int) + e.eff <= (cMax : Int)) := by
  induction edges with
  | nil => intro e c hm; cases hm
  | cons e0 rest ih =>
    rw [dpStep_cons]
    by_cases hdst : e0.dst = q
    . rw [ite_eq_left hdst]
      cases hprev : prev e0.src with
      | none =>
        dsimp only
        cases hrest : dpStep rest prev q with
        | none =>
          rw [hrest] at ih; dsimp only at ih
          intro e c hm hd hp
          cases List.mem_cons.mp hm with
          | inl heq => subst heq; rw [hprev] at hp; cases hp
          | inr hr => exact ih e c hr hd hp
        | some m =>
          rw [hrest] at ih; dsimp only at ih
          refine And.intro ?_ ?_
          . cases ih.1 with | intro e he => cases he with | intro c hc =>
              exact Exists.intro e (Exists.intro c
                (And.intro (List.mem_cons_of_mem e0 hc.1) hc.2))
          . intro e c hm hd hp hnn
            cases List.mem_cons.mp hm with
            | inl heq => subst heq; rw [hprev] at hp; cases hp
            | inr hr => exact ih.2 e c hr hd hp hnn
      | some c0 =>
        dsimp only
        by_cases hnn0 : 0 <= (c0 : Int) + e0.eff
        . rw [ite_eq_left hnn0]
          cases hrest : dpStep rest prev q with
          | none =>
            rw [hrest] at ih; dsimp only at ih
            simp only [optMax]
            refine And.intro (Exists.intro e0 (Exists.intro c0
              (And.intro List.mem_cons_self (And.intro hdst (And.intro hprev
                (And.intro hnn0 rfl)))))) ?_
            intro e c hm hd hp hnn
            cases List.mem_cons.mp hm with
            | inl heq =>
              subst heq; rw [hprev] at hp; cases hp; omega
            | inr hr => exact absurd hnn (ih e c hr hd hp)
          | some m =>
            rw [hrest] at ih; dsimp only at ih
            simp only [optMax]
            refine And.intro ?_ ?_
            . by_cases hge : ((c0 : Int) + e0.eff).toNat <= m
              . have hmax : max ((c0 : Int) + e0.eff).toNat m = m := Nat.max_eq_right hge
                rw [hmax]
                cases ih.1 with | intro e he => cases he with | intro c hc =>
                  exact Exists.intro e (Exists.intro c
                    (And.intro (List.mem_cons_of_mem e0 hc.1) hc.2))
              . have hmax : max ((c0 : Int) + e0.eff).toNat m = ((c0 : Int) + e0.eff).toNat :=
                  Nat.max_eq_left (by omega)
                rw [hmax]
                exact Exists.intro e0 (Exists.intro c0
                  (And.intro List.mem_cons_self (And.intro hdst (And.intro hprev
                    (And.intro hnn0 rfl)))))
            . intro e c hm hd hp hnn
              cases List.mem_cons.mp hm with
              | inl heq =>
                subst heq; rw [hprev] at hp; cases hp; omega
              | inr hr =>
                have h1 := ih.2 e c hr hd hp hnn
                omega
        . rw [ite_eq_right hnn0]
          cases hrest : dpStep rest prev q with
          | none =>
            rw [hrest] at ih; dsimp only at ih
            intro e c hm hd hp
            cases List.mem_cons.mp hm with
            | inl heq => subst heq; rw [hprev] at hp; cases hp; exact hnn0
            | inr hr => exact ih e c hr hd hp
          | some m =>
            rw [hrest] at ih; dsimp only at ih
            refine And.intro ?_ ?_
            . cases ih.1 with | intro e he => cases he with | intro c hc =>
                exact Exists.intro e (Exists.intro c
                  (And.intro (List.mem_cons_of_mem e0 hc.1) hc.2))
            . intro e c hm hd hp hnn
              cases List.mem_cons.mp hm with
              | inl heq => subst heq; rw [hprev] at hp; cases hp; exact absurd hnn hnn0
              | inr hr => exact ih.2 e c hr hd hp hnn
    . rw [ite_eq_right hdst]
      cases hrest : dpStep rest prev q with
      | none =>
        rw [hrest] at ih; dsimp only at ih
        intro e c hm hd hp
        cases List.mem_cons.mp hm with
        | inl heq => subst heq; exact absurd hd hdst
        | inr hr => exact ih e c hr hd hp
      | some m =>
        rw [hrest] at ih; dsimp only at ih
        refine And.intro ?_ ?_
        . cases ih.1 with | intro e he => cases he with | intro c hc =>
            exact Exists.intro e (Exists.intro c
              (And.intro (List.mem_cons_of_mem e0 hc.1) hc.2))
        . intro e c hm hd hp hnn
          cases List.mem_cons.mp hm with
          | inl heq => subst heq; exact absurd hd hdst
          | inr hr => exact ih.2 e c hr hd hp hnn

/-- Exact soundness and optimality of `maxCounterDP`: at step `n` and state `q`, returns `some cMax`
iff `q` is reachable in `n` steps from `(s0, c0)` and `cMax` is the exact maximum reachable counter. -/
theorem maxCounterDP_spec {Q : Type} [Finite Q] [DecidableEq Q]
    {A : CounterNet Unit Q 1} {edges : List (OCNEdge Unit Q)}
    (hEdges : forall e, Membership.mem edges e <-> HasEdge A e)
    (s0 : Q) (c0 : Nat) (n : Nat) (q : Q) :
    match maxCounterDP edges s0 c0 n q with
    | none =>
      Not (Exists fun pi => ValidPath A s0 pi q /\ ExecutableFrom c0 pi /\ pi.length = n)
    | some cMax =>
      (Exists fun pi => ValidPath A s0 pi q /\ ExecutableFrom c0 pi /\ pi.length = n /\
        (c0 : Int) + pathEffect pi = (cMax : Int)) /\
      (forall pi, ValidPath A s0 pi q -> ExecutableFrom c0 pi -> pi.length = n ->
        (c0 : Int) + pathEffect pi <= (cMax : Int)) := by
  induction n generalizing q with
  | zero =>
    simp only [maxCounterDP]
    by_cases hq : q = s0
    . rw [ite_eq_left hq]; subst hq
      refine And.intro (Exists.intro [] (And.intro (ValidPath.nil _)
        (And.intro (by simp [ExecutableFrom, minPrefixEffect]) (And.intro rfl (by simp [pathEffect]))))) ?_
      intro pi hv _ hlen
      cases pi with
      | nil => simp [pathEffect]
      | cons _ _ => cases hlen
    . rw [ite_eq_right hq]
      intro hex
      cases hex with | intro pi hpi =>
        cases pi with
        | nil => cases hpi.1; exact hq rfl
        | cons _ _ => cases hpi.2.2
  | succ n ih =>
    simp only [maxCounterDP]
    have hsp := dpStep_spec edges (maxCounterDP edges s0 c0 n) q
    cases hd : dpStep edges (maxCounterDP edges s0 c0 n) q with
    | none =>
      rw [hd] at hsp
      intro hex
      cases hex with | intro pi hpi =>
        cases validPath_split_last hpi.1 hpi.2.2 with | intro pi' h1 =>
          cases h1 with | intro e h2 =>
            have hpiEq := h2.1
            have hexSplit := (executableFrom_append_singleton c0 pi' e).mp (by rw [<- hpiEq]; exact hpi.2.1)
            have hih := ih e.src
            cases hprev : maxCounterDP edges s0 c0 n e.src with
            | none =>
              rw [hprev] at hih
              exact hih (Exists.intro pi' (And.intro h2.2.1 (And.intro hexSplit.1 h2.2.2.2.2)))
            | some cPrev =>
              rw [hprev] at hih
              have hle := hih.2 pi' h2.2.1 hexSplit.1 h2.2.2.2.2
              have hno := hsp e cPrev ((hEdges e).mpr h2.2.2.2.1) h2.2.2.1 hprev
              omega
    | some cMax =>
      rw [hd] at hsp
      refine And.intro ?_ ?_
      . cases hsp.1 with | intro e he => cases he with | intro cPrev hc =>
          have hih := ih e.src
          rw [hc.2.2.1] at hih
          cases hih.1 with | intro pi' hpi' =>
            refine Exists.intro (pi' ++ [e]) (And.intro
              (validPath_append hpi'.1 (ValidPath.cons rfl hc.2.1 ((hEdges e).mp hc.1) (ValidPath.nil _)))
              (And.intro ?_ (And.intro (by simp [hpi'.2.2.1]) ?_)))
            . rw [executableFrom_append_singleton]
              exact And.intro hpi'.2.1 (by omega)
            . rw [pathEffect_append]; simp only [pathEffect, Int.add_zero]; omega
      . intro pi hv hex hlen
        cases validPath_split_last hv hlen with | intro pi' h1 =>
          cases h1 with | intro e h2 =>
            have hpiEq := h2.1
            have hexSplit := (executableFrom_append_singleton c0 pi' e).mp (by rw [<- hpiEq]; exact hex)
            have hih := ih e.src
            cases hprev : maxCounterDP edges s0 c0 n e.src with
            | none =>
              rw [hprev] at hih
              exact absurd (Exists.intro pi' (And.intro h2.2.1 (And.intro hexSplit.1 h2.2.2.2.2))) hih
            | some cPrev =>
              rw [hprev] at hih
              have hle := hih.2 pi' h2.2.1 hexSplit.1 h2.2.2.2.2
              have hmax := hsp.2 e cPrev ((hEdges e).mpr h2.2.2.2.1) h2.2.2.1 hprev (by omega)
              rw [hpiEq, pathEffect_append]; simp only [pathEffect, Int.add_zero]
              omega

/-- Counter values stored by `maxCounterDP` at step `n` never exceed `c0 + n * maxAbsEffect A`. -/
theorem maxCounterDP_le {Q : Type} [Finite Q] [DecidableEq Q]
    {A : CounterNet Unit Q 1} {edges : List (OCNEdge Unit Q)}
    (hEdges : forall e, Membership.mem edges e <-> HasEdge A e)
    {s0 q : Q} {c0 n cMax : Nat}
    (h : maxCounterDP edges s0 c0 n q = some cMax) :
    cMax <= c0 + n * maxAbsEffect A := by
  have hsp := maxCounterDP_spec hEdges s0 c0 n q
  rw [h] at hsp
  cases hsp.1 with | intro pi hpi =>
    have hbd := validPath_effect_bounds hpi.1
    have hle := hbd.2.2.2
    rw [hpi.2.2.1] at hle
    omega

/-- `dpAcceptsUnary` decides `UnaryLangFrom A s0 c0 n` exactly. -/
theorem dpAcceptsUnary_iff {Q : Type} [Finite Q] [DecidableEq Q]
    {A : CounterNet Unit Q 1} {edges : List (OCNEdge Unit Q)}
    {isFinal : Q -> Bool} {states : List Q}
    (hEdges : forall e, Membership.mem edges e <-> HasEdge A e)
    (hFinal : forall q, isFinal q = true <-> Membership.mem A.final q)
    (hStates : forall q, Membership.mem states q)
    (s0 : Q) (c0 n : Nat) :
    dpAcceptsUnary edges isFinal states s0 c0 n = true <-> UnaryLangFrom A s0 c0 n := by
  simp only [dpAcceptsUnary, List.any_eq_true, Bool.and_eq_true]
  rw [unaryLangFrom_iff]
  constructor
  . intro h
    cases h with | intro qf hqf =>
      have hsp := maxCounterDP_spec hEdges s0 c0 n qf
      cases hd : maxCounterDP edges s0 c0 n qf with
      | none => rw [hd] at hqf; cases hqf.2.2
      | some cMax =>
        rw [hd] at hsp
        cases hsp.1 with | intro pi hpi =>
          exact Exists.intro qf (Exists.intro pi
            (And.intro hpi.1 (And.intro ((hFinal qf).mp hqf.2.1) (And.intro hpi.2.1 hpi.2.2.1))))
  . intro h
    cases h with | intro qf hqf => cases hqf with | intro pi hpi =>
      refine Exists.intro qf (And.intro (hStates qf) (And.intro ((hFinal qf).mpr hpi.2.1) ?_))
      have hsp := maxCounterDP_spec hEdges s0 c0 n qf
      cases hd : maxCounterDP edges s0 c0 n qf with
      | none =>
        rw [hd] at hsp
        exact absurd (Exists.intro pi (And.intro hpi.1 (And.intro hpi.2.2.1 hpi.2.2.2))) hsp
      | some _ => rfl

/-- **Theorem 10 (Unary-Encoding coNP Certificate, Almagor-Boker-Hofman-Totzke 2020):**
Non-universality of a unary-weight singleton-alphabet OCN admits an explicit two-branch certificate:
either a small witness `n < boundB2 |Q| M` rejected by the polynomial-time `maxCounterDP` table, or
a binary-encoded witness `n in [boundB3 |Q| M, 2 * boundB3 |Q| M)` rejected by all `k <= |Q|`
polynomial-size pump-state lasso DFAs via `lassoAcceptsFast`. -/
theorem thm10_unary_univ_cert {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) {edges : List (OCNEdge Unit Q)}
    {isFinal : Q -> Bool} {states : List Q}
    (hEdges : forall e, Membership.mem edges e <-> HasEdge A e)
    (hFinal : forall q, isFinal q = true <-> Membership.mem A.final q)
    (hStates : forall q, Membership.mem states q)
    (s0 : Q) (c0 : Nat) :
    let nQ := Fintype.card Q
    let M := maxAbsEffect A
    let pref := pumpPrefixBound nQ M
    Exists fun k : Nat => Exists fun pers : Fin k -> Nat => Exists fun hperPos : forall i, 0 < pers i =>
      Exists fun accs : forall i : Fin k, Fin (pref + pers i) -> Bool =>
        k <= nQ /\
        (forall i : Fin k, pref + pers i <= boundB2 nQ M) /\
        (Not (IsUniversalFrom A s0 c0) <->
          (Exists fun n => n < boundB2 nQ M /\ dpAcceptsUnary edges isFinal states s0 c0 n = false) \/
          (Exists fun n => boundB3 nQ M <= n /\ n < 2 * boundB3 nQ M /\
            forall i : Fin k, lassoAcceptsFast pref (pers i) (hperPos i) (accs i) n = false)) := by
  let nQ := Fintype.card Q
  let M := maxAbsEffect A
  let pref := pumpPrefixBound nQ M
  classical
  cases exists_pump_state_list A with | intro ps hps =>
    let k := ps.length
    have hgamma : forall i : Fin k, Exists fun g => IsGoodCycle A (ps[i.val]'i.isLt) g :=
      fun i => (hps.2 (ps[i.val]'i.isLt)).mp (List.getElem_mem i.isLt)
    let gammas : Fin k -> List (OCNEdge Unit Q) := fun i => Classical.choose (hgamma i)
    have hgamGood : forall i : Fin k, IsGoodCycle A (ps[i.val]'i.isLt) (gammas i) :=
      fun i => Classical.choose_spec (hgamma i)
    let pers : Fin k -> Nat := fun i => (gammas i).length
    let hperPos : forall i : Fin k, 0 < pers i := fun i => (hgamGood i).1.2.1
    let accs : forall i : Fin k, Fin (pref + pers i) -> Bool :=
      fun i => Classical.choose (lem8_pump_state_lasso_dfa A s0 (ps[i.val]'i.isLt) c0 (hgamGood i))
    have haccSpec : forall i : Fin k,
        Fintype.card (Fin (pref + pers i)) <= boundB2 nQ M /\
        forall n, (lassoDFA pref (pers i) (hperPos i) (accs i)).accepts (unaryWord n) <->
          UnaryLangVia A s0 c0 (ps[i.val]'i.isLt) n :=
      fun i => Classical.choose_spec (lem8_pump_state_lasso_dfa A s0 (ps[i.val]'i.isLt) c0 (hgamGood i))
    refine Exists.intro k (Exists.intro pers (Exists.intro hperPos (Exists.intro accs
      (And.intro hps.1 (And.intro ?_ ?_)))))
    . intro i
      have h1 := (haccSpec i).1
      rw [lassoDFA_card] at h1; exact h1
    . have hlem9 := lem9_unary_witness_bound A s0 c0
      dsimp only at hlem9
      rw [hlem9]
      have hsmall : (Exists fun n => n < boundB2 nQ M /\ Not (UnaryLangFrom A s0 c0 n)) <->
          (Exists fun n => n < boundB2 nQ M /\ dpAcceptsUnary edges isFinal states s0 c0 n = false) := by
        constructor
        . intro h; cases h with | intro n hn =>
            refine Exists.intro n (And.intro hn.1 ?_)
            cases hd : dpAcceptsUnary edges isFinal states s0 c0 n with
            | false => rfl
            | true => exact absurd ((dpAcceptsUnary_iff hEdges hFinal hStates s0 c0 n).mp hd) hn.2
        . intro h; cases h with | intro n hn =>
            refine Exists.intro n (And.intro hn.1 ?_)
            intro hu
            have htr := (dpAcceptsUnary_iff hEdges hFinal hStates s0 c0 n).mpr hu
            rw [hn.2] at htr; cases htr
      have hlarge : (Exists fun n => boundB3 nQ M <= n /\ n < 2 * boundB3 nQ M /\
            Not (PumpLangFrom A s0 c0 n)) <->
          (Exists fun n => boundB3 nQ M <= n /\ n < 2 * boundB3 nQ M /\
            forall i : Fin k, lassoAcceptsFast pref (pers i) (hperPos i) (accs i) n = false) := by
        have hpumpIff : forall n, Not (PumpLangFrom A s0 c0 n) <->
            forall i : Fin k, lassoAcceptsFast pref (pers i) (hperPos i) (accs i) n = false := by
          intro n
          constructor
          . intro hnp i
            cases hf : lassoAcceptsFast pref (pers i) (hperPos i) (accs i) n with
            | false => rfl
            | true =>
              rw [lassoAcceptsFast_eq_acceptsBool] at hf
              have hvia := ((haccSpec i).2 n).mp hf
              exact absurd (Exists.intro (ps[i.val]'i.isLt)
                (And.intro ((hps.2 _).mp (List.getElem_mem i.isLt)) hvia)) hnp
          . intro hall hp
            cases hp with | intro r hr =>
              have hmem := (hps.2 r).mpr hr.1
              cases List.mem_iff_getElem.mp hmem with | intro idx hidx =>
                cases hidx with | intro hilt heq =>
                  let i : Fin k := Fin.mk idx hilt
                  have hf := hall i
                  rw [lassoAcceptsFast_eq_acceptsBool] at hf
                  have htr : (lassoDFA pref (pers i) (hperPos i) (accs i)).accepts (unaryWord n) := by
                    rw [(haccSpec i).2 n]
                    have hrEq : ps[i.val]'i.isLt = r := heq
                    rw [hrEq]; exact hr.2
                  have htrB : (lassoDFA pref (pers i) (hperPos i) (accs i)).acceptsBool (unaryWord n) = true :=
                    htr
                  rw [hf] at htrB; cases htrB
        constructor
        . intro h; cases h with | intro n hn =>
            exact Exists.intro n (And.intro hn.1 (And.intro hn.2.1 ((hpumpIff n).mp hn.2.2)))
        . intro h; cases h with | intro n hn =>
            exact Exists.intro n (And.intro hn.1 (And.intro hn.2.1 ((hpumpIff n).mpr hn.2.2)))
      exact or_congr hsmall hlarge

/-- Visit-doubled one-counter net `A^r` over state space `Prod Q Bool` whose accepted language from
`((s0, decide (s0 = r)), c0)` equals `UnaryLangVia A s0 c0 r`. -/
def visitOCN {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) (r : Q) : CounterNet Unit (Prod Q Bool) 1 where
  init := A.init.image (fun q => (q, decide (q = r)))
  final := A.final.image (fun q => (q, true))
  trans :=
    Union.union
      (A.trans.image (fun t => ((t.1, false), t.2.1, t.2.2.1, (t.2.2.2, decide (t.2.2.2 = r)))))
      (A.trans.image (fun t => ((t.1, true), t.2.1, t.2.2.1, (t.2.2.2, true))))

/-- Projects an edge of `visitOCN A r` back to an edge of `A`. -/
def projVisitEdge {Q : Type} (e : OCNEdge Unit (Prod Q Bool)) : OCNEdge Unit Q :=
  { src := e.src.1, sym := e.sym, eff := e.eff, dst := e.dst.1 }

/-- Executable edge predicate for `visitOCN A r` derived from an edge predicate `hasE` for `A`. -/
def visitHasEdgeBool {Q : Type} [DecidableEq Q]
    (hasE : OCNEdge Unit Q -> Bool) (r : Q) (e : OCNEdge Unit (Prod Q Bool)) : Bool :=
  hasE (projVisitEdge e) && decide (e.dst.2 = (e.src.2 || decide (e.dst.1 = r)))

/-- Exact characterization of `HasEdge (visitOCN A r)`. -/
theorem hasEdge_visitOCN_iff {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) (r : Q) (e : OCNEdge Unit (Prod Q Bool)) :
    HasEdge (visitOCN A r) e <->
      HasEdge A (projVisitEdge e) /\ e.dst.2 = (e.src.2 || decide (e.dst.1 = r)) := by
  cases e with | mk es esym eeff ed =>
    cases es with | mk es1 es2 =>
      cases ed with | mk ed1 ed2 =>
        simp only [HasEdge, visitOCN, projVisitEdge, Finset.mem_union, Finset.mem_image]
        constructor
        . intro h
          cases h with
          | inl hl =>
            cases hl with | intro t ht =>
              cases t with | mk t1 tr => cases tr with | mk t2 tr2 => cases tr2 with | mk t3 t4 =>
                cases esym; cases t2
                simp only [Prod.mk.injEq] at ht
                have hs1 := ht.2.1.1; have hs2 := ht.2.1.2
                have heff := ht.2.2.2.1
                have hd1 := ht.2.2.2.2.1; have hd2 := ht.2.2.2.2.2
                subst hs1; subst hs2; subst heff; subst hd1; subst hd2
                exact And.intro ht.1 (by simp)
          | inr hr =>
            cases hr with | intro t ht =>
              cases t with | mk t1 tr => cases tr with | mk t2 tr2 => cases tr2 with | mk t3 t4 =>
                cases esym; cases t2
                simp only [Prod.mk.injEq] at ht
                have hs1 := ht.2.1.1; have hs2 := ht.2.1.2
                have heff := ht.2.2.2.1
                have hd1 := ht.2.2.2.2.1; have hd2 := ht.2.2.2.2.2
                subst hs1; subst hs2; subst heff; subst hd1; subst hd2
                exact And.intro ht.1 (by simp)
        . intro h
          cases es2 with
          | false =>
            left
            have hdst : ed2 = decide (ed1 = r) := by simpa using h.2
            subst hdst
            exact Exists.intro (es1, esym, eff1 eeff, ed1) (And.intro h.1 rfl)
          | true =>
            right
            have hdst : ed2 = true := by simpa using h.2
            subst hdst
            exact Exists.intro (es1, esym, eff1 eeff, ed1) (And.intro h.1 rfl)

/-- `visitHasEdgeBool` decides `HasEdge (visitOCN A r)`. -/
theorem visitHasEdgeBool_iff {Q : Type} [Fintype Q] [DecidableEq Q]
    {A : CounterNet Unit Q 1} {hasE : OCNEdge Unit Q -> Bool}
    (hE : forall e, hasE e = true <-> HasEdge A e) (r : Q) (e : OCNEdge Unit (Prod Q Bool)) :
    visitHasEdgeBool hasE r e = true <-> HasEdge (visitOCN A r) e := by
  simp only [visitHasEdgeBool, Bool.and_eq_true, decide_eq_true_eq, hasEdge_visitOCN_iff, hE]

/-- Lifts a path of `A` into `visitOCN A r` tracking whether state `r` has been visited. -/
private def liftVisitPath {Q : Type} [DecidableEq Q] (r : Q) :
    Bool -> List (OCNEdge Unit Q) -> List (OCNEdge Unit (Prod Q Bool))
  | _, [] => []
  | b, e :: rest =>
    let b' := b || decide (e.dst = r)
    { src := (e.src, b), sym := e.sym, eff := e.eff, dst := (e.dst, b') } :: liftVisitPath r b' rest

private theorem liftVisitPath_spec {Q : Type} [Fintype Q] [DecidableEq Q]
    {A : CounterNet Unit Q 1} {r p q : Q} {pi : List (OCNEdge Unit Q)}
    (hv : ValidPath A p pi q) :
    forall (b : Bool),
      (p = r -> b = true) ->
      let bEnd := b || decide (Membership.mem (pathVerts p pi) r)
      ValidPath (visitOCN A r) (p, b) (liftVisitPath r b pi) (q, bEnd) /\
      (liftVisitPath r b pi).length = pi.length /\
      minPrefixEffect (liftVisitPath r b pi) = minPrefixEffect pi /\
      pathEffect (liftVisitPath r b pi) = pathEffect pi := by
  induction hv with
  | nil p0 =>
    intro b hb
    have hEq : (b || decide (Membership.mem (pathVerts p0 ([] : List (OCNEdge Unit Q))) r)) = b := by
      simp only [pathVerts, List.mem_singleton]
      by_cases hpr : p0 = r
      . rw [hb hpr]; rfl
      . have hne : Not (r = p0) := fun h => hpr h.symm
        simp only [hne, decide_false, Bool.or_false]
    dsimp only
    rw [hEq]
    exact And.intro (ValidPath.nil _) (And.intro rfl (And.intro rfl rfl))
  | @cons p0 r0 q0 e rest hs hd he hrest ih =>
    intro b hb
    subst hs; subst hd
    let b' := b || decide (e.dst = r)
    have hb' : e.dst = r -> b' = true := fun h => by simp [b', h]
    have hih := ih b' hb'
    have hEdge : HasEdge (visitOCN A r)
        { src := (e.src, b), sym := e.sym, eff := e.eff, dst := (e.dst, b') } := by
      rw [hasEdge_visitOCN_iff]
      exact And.intro he rfl
    have hEndEq : (b' || decide (Membership.mem (pathVerts e.dst rest) r)) =
        (b || decide (Membership.mem (pathVerts e.src (e :: rest)) r)) := by
      simp only [pathVerts, List.mem_cons, b']
      by_cases hsrc : r = e.src
      . rw [hb hsrc.symm]; simp
      . by_cases hdst : e.dst = r
        . subst hdst
          have hmem : Membership.mem (pathVerts e.dst rest) e.dst := by
            cases rest with
            | nil => simp [pathVerts]
            | cons _ _ => simp [pathVerts]
          simp [hmem]
        . simp [hsrc, hdst]
    dsimp only
    rw [<- hEndEq]
    simp only [liftVisitPath, List.length_cons, minPrefixEffect, pathEffect]
    exact And.intro (ValidPath.cons rfl rfl hEdge hih.1)
      (And.intro (by rw [hih.2.1]) (And.intro (by rw [hih.2.2.1]) (by rw [hih.2.2.2])))

private theorem projVisitPath_spec {Q : Type} [Fintype Q] [DecidableEq Q]
    {A : CounterNet Unit Q 1} {r : Q} {pb qb : Prod Q Bool}
    {piV : List (OCNEdge Unit (Prod Q Bool))}
    (hv : ValidPath (visitOCN A r) pb piV qb) :
    ValidPath A pb.1 (piV.map projVisitEdge) qb.1 /\
    (piV.map projVisitEdge).length = piV.length /\
    minPrefixEffect (piV.map projVisitEdge) = minPrefixEffect piV /\
    pathEffect (piV.map projVisitEdge) = pathEffect piV /\
    (qb.2 = true -> pb.2 = true \/ Membership.mem (pathVerts pb.1 (piV.map projVisitEdge)) r) := by
  induction hv with
  | nil p0 =>
    exact And.intro (ValidPath.nil _) (And.intro rfl (And.intro rfl (And.intro rfl (fun h => Or.inl h))))
  | @cons p0 r0 q0 e rest hs hd he hrest ih =>
    have hhe := (hasEdge_visitOCN_iff A r e).mp he
    have hs1 : (projVisitEdge e).src = p0.1 := congrArg Prod.fst hs
    have hd1 : (projVisitEdge e).dst = r0.1 := congrArg Prod.fst hd
    simp only [List.map_cons, List.length_cons, minPrefixEffect, pathEffect]
    refine And.intro (ValidPath.cons hs1 hd1 hhe.1 ih.1)
      (And.intro (by rw [ih.2.1]) (And.intro (by rw [ih.2.2.1]; rfl)
        (And.intro (by rw [ih.2.2.2.1]; rfl) ?_)))
    intro hq2
    cases ih.2.2.2.2 hq2 with
    | inr hmem =>
      right
      simp only [pathVerts, List.mem_cons]
      rw [hd1]
      exact Or.inr hmem
    | inl hr0 =>
      have hbit : r0.2 = (p0.2 || decide (r0.1 = r)) := by
        rw [<- hd, <- hs]; exact hhe.2
      rw [hr0] at hbit
      cases hp0 : p0.2 with
      | true => exact Or.inl rfl
      | false =>
        rw [hp0, Bool.false_or] at hbit
        have hrEq : r0.1 = r := of_decide_eq_true hbit.symm
        right
        simp only [pathVerts, List.mem_cons]
        rw [hd1, hrEq]
        cases rest with
        | nil => simp [pathVerts]
        | cons _ _ => simp [pathVerts]

/-- Exact language equivalence `UnaryLangFrom (visitOCN A r) (s0, decide (s0 = r)) c0 n <->
UnaryLangVia A s0 c0 r n`. -/
theorem unaryLangFrom_visitOCN_iff {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) (s0 r : Q) (c0 n : Nat) :
    UnaryLangFrom (visitOCN A r) (s0, decide (s0 = r)) c0 n <-> UnaryLangVia A s0 c0 r n := by
  rw [unaryLangFrom_iff]
  constructor
  . intro h
    cases h with | intro qb hqb => cases hqb with | intro piV hpiV =>
      have hfin := hpiV.2.1
      simp only [visitOCN, Finset.mem_image] at hfin
      cases hfin with | intro qf hqf =>
        have hqbEq : (qf, true) = qb := hqf.2
        subst hqbEq
        have hproj := projVisitPath_spec hpiV.1
        have hmemR : Membership.mem (pathVerts s0 (piV.map projVisitEdge)) r := by
          cases hproj.2.2.2.2 rfl with
          | inr hm => exact hm
          | inl hs0 =>
            have hsr : s0 = r := of_decide_eq_true hs0
            subst hsr
            cases piV with
            | nil => simp [pathVerts]
            | cons _ _ => simp [pathVerts]
        cases validPath_split_of_mem_pathVerts hproj.1 hmemR with | intro pi1 h1 =>
          cases h1 with | intro pi2 h2 =>
            refine Exists.intro qf (Exists.intro pi1 (Exists.intro pi2
              (And.intro h2.2.1 (And.intro h2.2.2 (And.intro hqf.1 (And.intro ?_ ?_))))))
            . rw [<- h2.1]
              have hex := hpiV.2.2.1
              simp only [ExecutableFrom] at hex
              simp only [ExecutableFrom, hproj.2.2.1]; exact hex
            . rw [<- List.length_append, <- h2.1, hproj.2.1, hpiV.2.2.2]
  . intro h
    cases h with | intro qf h1 => cases h1 with | intro pi1 h2 => cases h2 with | intro pi2 h3 =>
      have hv12 : ValidPath A s0 (pi1 ++ pi2) qf := validPath_append h3.1 h3.2.1
      have hmemR : Membership.mem (pathVerts s0 (pi1 ++ pi2)) r := by
        rw [pathVerts_append h3.1, List.mem_append]
        right
        cases pi2 with
        | nil => simp [pathVerts]
        | cons _ _ => simp [pathVerts]
      have hlift := liftVisitPath_spec hv12 (decide (s0 = r)) (fun hs => decide_eq_true hs)
      dsimp only at hlift
      simp only [hmemR, decide_true, Bool.or_true] at hlift
      have hfinV : Membership.mem (visitOCN A r).final (qf, true) := by
        simp only [visitOCN, Finset.mem_image]
        exact Exists.intro qf (And.intro h3.2.2.1 rfl)
      refine Exists.intro (qf, true) (Exists.intro (liftVisitPath r (decide (s0 = r)) (pi1 ++ pi2))
        (And.intro hlift.1 (And.intro hfinV (And.intro ?_ ?_))))
      . have hex := h3.2.2.2.1
        simp only [ExecutableFrom] at hex
        simp only [ExecutableFrom, hlift.2.2.1]; exact hex
      . rw [hlift.2.1, List.length_append, h3.2.2.2.2]

/-- Polynomial-time Boolean certificate verifier for binary-encoded unary OCN acceptance (Lemma 11
plus Lemma 5 bounds): checks final state, `<= 2 * |Q|^2` blocks, `<= |Q|^3 + 3 * |Q|^2` underlying
edges, `b.exp <= n` for every block, exact expanded length `n`, valid underlying transitions, and
linear-pass executability from `c0`. -/
def verifyLinearFormCert {Q : Type} [Fintype Q] [DecidableEq Q]
    (hasE : OCNEdge Unit Q -> Bool) (isFinal : Q -> Bool)
    (s0 : Q) (c0 n : Nat) (qf : Q) (lf : LinearForm Unit Q) : Bool :=
  isFinal qf &&
  decide (lf.blocks.length <= 2 * Fintype.card Q * Fintype.card Q) &&
  decide (lf.underlyingLength <= Fintype.card Q ^ 3 + 3 * Fintype.card Q ^ 2) &&
  lf.blocks.all (fun b => decide (b.exp <= n)) &&
  decide (linearFormExpandLen lf = n) &&
  checkLinearFormPathValid hasE s0 qf lf &&
  checkLinearFormExec c0 lf

/-- `UnaryLangFrom A s0 c0 n` holds iff some short `LinearForm` certificate passes
`verifyLinearFormCert`. -/
theorem verifyLinearFormCert_iff {Q : Type} [Fintype Q] [DecidableEq Q]
    {A : CounterNet Unit Q 1} {hasE : OCNEdge Unit Q -> Bool} {isFinal : Q -> Bool}
    (hE : forall e, hasE e = true <-> HasEdge A e)
    (hFinal : forall q, isFinal q = true <-> Membership.mem A.final q)
    (s0 : Q) (c0 n : Nat) :
    UnaryLangFrom A s0 c0 n <->
      Exists fun qf => Exists fun lf => verifyLinearFormCert hasE isFinal s0 c0 n qf lf = true := by
  rw [unaryLangFrom_iff]
  constructor
  . intro h
    cases h with | intro qf hqf => cases hqf with | intro pi hpi =>
      cases lem5_linear_form_of_path A hpi.1 hpi.2.2.1 with | intro lf hlf =>
        have hexpLe : forall b, Membership.mem lf.blocks b -> b.exp <= n := by
          have haux : forall (bs : List (LinearCycleSeg Unit Q)) (cur : Q),
              LinearCycleSeg.IsValidList A cur bs qf ->
              forall b, Membership.mem bs b -> b.exp <= (LinearCycleSeg.expandList bs).length := by
            intro bs
            induction bs with
            | nil => intro _ _ _ hm; cases hm
            | cons hd tl ih =>
              intro cur hv b hm
              simp only [LinearCycleSeg.IsValidList] at hv
              cases hv.2.2.2 with | intro next hn =>
                simp only [LinearCycleSeg.expandList, List.length_append, repeatPath_length]
                cases List.mem_cons.mp hm with
                | inl heq =>
                  subst heq
                  have h1 : b.exp <= b.exp * b.cycle.length :=
                    Nat.le_mul_of_pos_right b.exp hv.2.1.2.1
                  omega
                | inr hmem =>
                  have h1 := ih next hn.2 b hmem
                  omega
          intro b hb
          cases hlf.1 with | intro mid hm =>
            have h1 := haux lf.blocks mid hm.2 b hb
            have h2 : lf.expand.length = n := by rw [hlf.2.2.1, hpi.2.2.2]
            simp only [LinearForm.expand, List.length_append] at h2
            omega
        refine Exists.intro qf (Exists.intro lf ?_)
        simp only [verifyLinearFormCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine And.intro (And.intro (And.intro (And.intro (And.intro (And.intro
          ((hFinal qf).mpr hpi.2.1) hlf.2.2.2.2.2.1) hlf.2.2.2.2.2.2)
          (fun b hb => hexpLe b hb))
          (by rw [linearFormExpandLen_eq, hlf.2.2.1, hpi.2.2.2]))
          (lem11_checkLinearFormPathValid_of_isValid hE hlf.1))
          ((lem11_checkLinearFormExec_iff c0 lf).mpr hlf.2.2.2.1)
  . intro h
    cases h with | intro qf hqf => cases hqf with | intro lf hlf =>
      simp only [verifyLinearFormCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hlf
      have hv := lem11_checkLinearFormPathValid_sound hE hlf.1.2
      have hex := (lem11_checkLinearFormExec_iff c0 lf).mp hlf.2
      have hlen : lf.expand.length = n := by rw [<- linearFormExpandLen_eq]; exact hlf.1.1.2
      exact Exists.intro qf (Exists.intro lf.expand
        (And.intro hv (And.intro ((hFinal qf).mp hlf.1.1.1.1.1.1) (And.intro hex hlen))))

/-- **Theorem 12 (Binary-Encoding `NP^NP` / `coNP^NP` Certificate, Almagor-Boker-Hofman-Totzke 2020):**
For binary-encoded weights, non-universality of a singleton-alphabet OCN holds iff either some
binary length `n < boundB2 |Q| M` admits no passing short `LinearForm` certificate in `A`, or some
binary length `n in [boundB3 |Q| M, 2 * boundB3 |Q| M)` admits no passing short `LinearForm`
certificate in `visitOCN A r` for any pump state `r`. -/
theorem thm12_unary_binary_nonuniv_sigma2_cert {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) {hasE : OCNEdge Unit Q -> Bool} {isFinal : Q -> Bool}
    (hE : forall e, hasE e = true <-> HasEdge A e)
    (hFinal : forall q, isFinal q = true <-> Membership.mem A.final q)
    (s0 : Q) (c0 : Nat) :
    let nQ := Fintype.card Q
    let M := maxAbsEffect A
    Not (IsUniversalFrom A s0 c0) <->
      (Exists fun n => n < boundB2 nQ M /\
        forall qf lf, verifyLinearFormCert hasE isFinal s0 c0 n qf lf = false) \/
      (Exists fun n => boundB3 nQ M <= n /\ n < 2 * boundB3 nQ M /\
        forall r : Q, IsPumpState A r ->
          forall qf lf,
            verifyLinearFormCert (visitHasEdgeBool hasE r) (fun qb => isFinal qb.1 && qb.2)
              (s0, decide (s0 = r)) c0 n qf lf = false) := by
  let nQ := Fintype.card Q
  let M := maxAbsEffect A
  have hlem9 := lem9_unary_witness_bound A s0 c0
  dsimp only at hlem9
  rw [hlem9]
  have hsmall : (Exists fun n => n < boundB2 nQ M /\ Not (UnaryLangFrom A s0 c0 n)) <->
      (Exists fun n => n < boundB2 nQ M /\
        forall qf lf, verifyLinearFormCert hasE isFinal s0 c0 n qf lf = false) := by
    constructor
    . intro h; cases h with | intro n hn =>
        refine Exists.intro n (And.intro hn.1 (fun qf lf => ?_))
        cases hv : verifyLinearFormCert hasE isFinal s0 c0 n qf lf with
        | false => rfl
        | true =>
          exact absurd ((verifyLinearFormCert_iff hE hFinal s0 c0 n).mpr
            (Exists.intro qf (Exists.intro lf hv))) hn.2
    . intro h; cases h with | intro n hn =>
        refine Exists.intro n (And.intro hn.1 (fun hu => ?_))
        cases (verifyLinearFormCert_iff hE hFinal s0 c0 n).mp hu with | intro qf hqf =>
          cases hqf with | intro lf hlf =>
            rw [hn.2 qf lf] at hlf; cases hlf
  have hlarge : (Exists fun n => boundB3 nQ M <= n /\ n < 2 * boundB3 nQ M /\
        Not (PumpLangFrom A s0 c0 n)) <->
      (Exists fun n => boundB3 nQ M <= n /\ n < 2 * boundB3 nQ M /\
        forall r : Q, IsPumpState A r ->
          forall qf lf,
            verifyLinearFormCert (visitHasEdgeBool hasE r) (fun qb => isFinal qb.1 && qb.2)
              (s0, decide (s0 = r)) c0 n qf lf = false) := by
    have hfinV : forall (r : Q) (qb : Prod Q Bool),
        (isFinal qb.1 && qb.2) = true <-> Membership.mem (visitOCN A r).final qb := by
      intro r qb
      simp only [visitOCN, Finset.mem_image, Bool.and_eq_true, hFinal]
      constructor
      . intro h; exact Exists.intro qb.1 (And.intro h.1 (by cases qb with | mk q1 b1 => simp only at h; rw [h.2]))
      . intro h; cases h with | intro q0 hq0 =>
          have h1 := hq0.2; subst h1; exact And.intro hq0.1 rfl
    have hnotPump : forall n, Not (PumpLangFrom A s0 c0 n) <->
        forall r : Q, IsPumpState A r ->
          forall qf lf,
            verifyLinearFormCert (visitHasEdgeBool hasE r) (fun qb => isFinal qb.1 && qb.2)
              (s0, decide (s0 = r)) c0 n qf lf = false := by
      intro n
      constructor
      . intro hnp r hr qf lf
        cases hv : verifyLinearFormCert (visitHasEdgeBool hasE r) (fun qb => isFinal qb.1 && qb.2)
            (s0, decide (s0 = r)) c0 n qf lf with
        | false => rfl
        | true =>
          have huV := (verifyLinearFormCert_iff (visitHasEdgeBool_iff hE r) (hfinV r)
            (s0, decide (s0 = r)) c0 n).mpr (Exists.intro qf (Exists.intro lf hv))
          have hvia := (unaryLangFrom_visitOCN_iff A s0 r c0 n).mp huV
          exact absurd (Exists.intro r (And.intro hr hvia)) hnp
      . intro hall hp
        cases hp with | intro r hr =>
          have huV := (unaryLangFrom_visitOCN_iff A s0 r c0 n).mpr hr.2
          cases (verifyLinearFormCert_iff (visitHasEdgeBool_iff hE r) (hfinV r)
              (s0, decide (s0 = r)) c0 n).mp huV with | intro qf hqf =>
            cases hqf with | intro lf hlf =>
              rw [hall r hr.1 qf lf] at hlf; cases hlf
    constructor
    . intro h; cases h with | intro n hn =>
        exact Exists.intro n (And.intro hn.1 (And.intro hn.2.1 ((hnotPump n).mp hn.2.2)))
    . intro h; cases h with | intro n hn =>
        exact Exists.intro n (And.intro hn.1 (And.intro hn.2.1 ((hnotPump n).mpr hn.2.2)))
  exact or_congr hsmall hlarge

/-! ## Section 4: Unary Initial-Value Universality (Lemmas 13, 14 and Theorem 15) -/

/-- Zero-weight copy of an OCN `A` preserving control states, accepting states, and underlying NFA
transitions while replacing every edge weight with `0`. -/
def zeroWeightOCN {alpha Q : Type} [Finite alpha] [Finite Q] [DecidableEq alpha] [DecidableEq Q]
    (A : CounterNet alpha Q 1) : CounterNet alpha Q 1 where
  init := A.init
  final := A.final
  trans := A.trans.image (fun t => (t.1, t.2.1, eff1 0, t.2.2.2))

/-- Replaces an edge's counter effect by `0`. -/
def zeroEdge {alpha Q : Type} (e : OCNEdge alpha Q) : OCNEdge alpha Q :=
  { src := e.src, sym := e.sym, eff := 0, dst := e.dst }

/-- `zeroWeightOCN A` has `maxAbsEffect = 0`. -/
theorem maxAbsEffect_zeroWeightOCN {alpha Q : Type} [Finite alpha] [Finite Q]
    [DecidableEq alpha] [DecidableEq Q] (A : CounterNet alpha Q 1) :
    maxAbsEffect (zeroWeightOCN A) = 0 := by
  apply Nat.eq_zero_of_le_zero
  simp only [maxAbsEffect, zeroWeightOCN]
  apply Finset.sup_le
  intro t ht
  simp only [Finset.mem_image] at ht
  cases ht with | intro t0 ht0 =>
    rw [<- ht0.2]; simp [eff1]

/-- Exact characterization of `HasEdge (zeroWeightOCN A)`. -/
theorem hasEdge_zeroWeightOCN_iff {alpha Q : Type} [Finite alpha] [Finite Q]
    [DecidableEq alpha] [DecidableEq Q] (A : CounterNet alpha Q 1) (e : OCNEdge alpha Q) :
    HasEdge (zeroWeightOCN A) e <->
      e.eff = 0 /\ Exists fun e0 : Int => HasEdge A { e with eff := e0 } := by
  simp only [HasEdge, zeroWeightOCN, Finset.mem_image]
  constructor
  . intro h
    cases h with | intro t ht =>
      have h1 := ht.2
      have hs : t.1 = e.src := congrArg Prod.fst h1
      have ha : t.2.1 = e.sym := congrArg (fun x => x.2.1) h1
      have heff : eff1 0 = eff1 e.eff := congrArg (fun x => x.2.2.1) h1
      have hd : t.2.2.2 = e.dst := congrArg (fun x => x.2.2.2) h1
      have he0 : e.eff = 0 := (eff1_inj heff).symm
      refine And.intro he0 (Exists.intro (t.2.2.1 (Fin.mk 0 Nat.zero_lt_one)) ?_)
      have hteq : (e.src, e.sym, eff1 (t.2.2.1 (Fin.mk 0 Nat.zero_lt_one)), e.dst) = t := by
        cases t with | mk t1 tr => cases tr with | mk t2 tr2 => cases tr2 with | mk t3 t4 =>
          simp only at hs ha hd
          rw [<- hs, <- ha, <- hd, <- eq_eff1 t3]
      rw [hteq]; exact ht.1
  . intro h
    cases h.2 with | intro e0 he0 =>
      refine Exists.intro (e.src, e.sym, eff1 e0, e.dst) (And.intro he0 ?_)
      rw [h.1]

/-- Zeroing edge weights maps valid paths of `A` to valid paths of `zeroWeightOCN A`. -/
theorem validPath_zeroWeightOCN_of_validPath {alpha Q : Type} [Finite alpha] [Finite Q]
    [DecidableEq alpha] [DecidableEq Q] {A : CounterNet alpha Q 1} {p q : Q}
    {pi : List (OCNEdge alpha Q)} (hv : ValidPath A p pi q) :
    ValidPath (zeroWeightOCN A) p (pi.map zeroEdge) q := by
  induction hv with
  | nil _ => exact ValidPath.nil _
  | @cons p0 r0 q0 e rest hs hd he _ ih =>
    have hz : HasEdge (zeroWeightOCN A) (zeroEdge e) :=
      (hasEdge_zeroWeightOCN_iff A (zeroEdge e)).mpr (And.intro rfl (Exists.intro e.eff he))
    exact ValidPath.cons hs hd hz ih

/-- Every valid path of `zeroWeightOCN A` lifts back to a valid path of `A` of the same length. -/
theorem exists_validPath_of_zeroWeightOCN {alpha Q : Type} [Finite alpha] [Finite Q]
    [DecidableEq alpha] [DecidableEq Q] {A : CounterNet alpha Q 1} {p q : Q}
    {pi0 : List (OCNEdge alpha Q)} (hv : ValidPath (zeroWeightOCN A) p pi0 q) :
    Exists fun pi => ValidPath A p pi q /\ pi.length = pi0.length := by
  induction hv with
  | nil _ => exact Exists.intro [] (And.intro (ValidPath.nil _) rfl)
  | @cons p0 r0 q0 e rest hs hd he _ ih =>
    cases ((hasEdge_zeroWeightOCN_iff A e).mp he).2 with | intro e0 he0 =>
      cases ih with | intro piRest hpi =>
        exact Exists.intro ({ e with eff := e0 } :: piRest)
          (And.intro (ValidPath.cons hs hd he0 hpi.1) (by simp [hpi.2]))

/-- Every valid path of `zeroWeightOCN A` has zero effect, zero depth, and is executable from `0`. -/
theorem executableFrom_zeroWeightOCN {alpha Q : Type} [Finite alpha] [Finite Q]
    [DecidableEq alpha] [DecidableEq Q] {A : CounterNet alpha Q 1} {p q : Q}
    {pi0 : List (OCNEdge alpha Q)} (hv : ValidPath (zeroWeightOCN A) p pi0 q) :
    pathEffect pi0 = 0 /\ minPrefixEffect pi0 = 0 /\ ExecutableFrom 0 pi0 := by
  have hbd := validPath_effect_bounds hv
  rw [maxAbsEffect_zeroWeightOCN] at hbd
  simp only [Nat.mul_zero, Nat.cast_zero, Int.neg_zero] at hbd
  have hm := minPrefixEffect_nonpos pi0
  refine And.intro (by omega) (And.intro (by omega) ?_)
  simp only [ExecutableFrom]; omega

/-- Zeroing edge weights preserves `pathVerts`. -/
private theorem pathVerts_map_zeroEdge {alpha Q : Type} (p : Q) (pi : List (OCNEdge alpha Q)) :
    pathVerts p (pi.map zeroEdge) = pathVerts p pi := by
  induction pi generalizing p with
  | nil => rfl
  | cons e rest ih => simp only [List.map_cons, pathVerts, zeroEdge, ih]

/-- Every good cycle of `A` maps to a good cycle of `zeroWeightOCN A` of the same length. -/
theorem isGoodCycle_zeroWeightOCN_of_isGoodCycle {alpha Q : Type} [Finite alpha] [Finite Q]
    [DecidableEq alpha] [DecidableEq Q] {A : CounterNet alpha Q 1} {r : Q}
    {gamma : List (OCNEdge alpha Q)} (hg : IsGoodCycle A r gamma) :
    IsGoodCycle (zeroWeightOCN A) r (gamma.map zeroEdge) := by
  have hv0 := validPath_zeroWeightOCN_of_validPath hg.1.1
  have hex0 := executableFrom_zeroWeightOCN hv0
  have hsimp : IsSimpleCycle (zeroWeightOCN A) r (gamma.map zeroEdge) := by
    refine And.intro hv0 (And.intro (by simp [hg.1.2.1]) ?_)
    rw [pathVerts_map_zeroEdge]; exact hg.1.2.2
  exact And.intro hsimp (And.intro (by omega) hex0.2.1)

/-- `UnaryLangVia (zeroWeightOCN A) s0 0 r n` coincides with `UnaryNFALangVia A s0 r n`. -/
theorem unaryLangVia_zeroWeightOCN_iff {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) (s0 r : Q) (n : Nat) :
    UnaryLangVia (zeroWeightOCN A) s0 0 r n <-> UnaryNFALangVia A s0 r n := by
  constructor
  . intro h
    cases h with | intro qf h1 => cases h1 with | intro pi1 h2 => cases h2 with | intro pi2 h3 =>
      cases exists_validPath_of_zeroWeightOCN h3.1 with | intro p1 hp1 =>
        cases exists_validPath_of_zeroWeightOCN h3.2.1 with | intro p2 hp2 =>
          exact Exists.intro qf (Exists.intro p1 (Exists.intro p2
            (And.intro hp1.1 (And.intro hp2.1 (And.intro h3.2.2.1 (by omega))))))
  . intro h
    cases h with | intro qf h1 => cases h1 with | intro pi1 h2 => cases h2 with | intro pi2 h3 =>
      have hv1 := validPath_zeroWeightOCN_of_validPath h3.1
      have hv2 := validPath_zeroWeightOCN_of_validPath h3.2.1
      have hex := (executableFrom_zeroWeightOCN (validPath_append hv1 hv2)).2.2
      exact Exists.intro qf (Exists.intro (pi1.map zeroEdge) (Exists.intro (pi2.map zeroEdge)
        (And.intro hv1 (And.intro hv2 (And.intro h3.2.2.1
          (And.intro hex (by simp [h3.2.2.2])))))))

/-- Weight-independent polynomial state-count ceiling `B_4(|Q|) = boundB2(|Q|, 0)` for Lemma 14. -/
def boundB4 (nQ : Nat) : Nat :=
  boundB2 nQ 0

/-- Weight-independent product-DFA ceiling `M_4(|Q|) = boundB4(|Q|)^|Q|` for Theorem 15. -/
def boundM4 (nQ : Nat) : Nat :=
  boundB4 nQ ^ nQ

/-- **Lemma 14 (Almagor, Boker, Hofman, and Totzke 2020):**
For every pump state `r` with good cycle `gamma_r`, there exists a weight-independent unary lasso
`RS59DFA` of size at most `boundB4 |Q|` (polynomial in `|Q|` alone) accepting `UnaryNFALangVia A s0 r`. -/
theorem lem14_init_univ_nfa_pump_dfa {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) (s0 r : Q)
    {gamma_r : List (OCNEdge Unit Q)} (hgood : IsGoodCycle A r gamma_r) :
    let pref := pumpPrefixBound (Fintype.card Q) 0
    let per := gamma_r.length
    Exists fun acc : Fin (pref + per) -> Bool =>
      Fintype.card (Fin (pref + per)) <= boundB4 (Fintype.card Q) /\
      forall n, (lassoDFA pref per hgood.1.2.1 acc).accepts (unaryWord n) <->
        UnaryNFALangVia A s0 r n := by
  have hg0 := isGoodCycle_zeroWeightOCN_of_isGoodCycle hgood
  have hlem8 := lem8_pump_state_lasso_dfa (zeroWeightOCN A) s0 r 0 hg0
  rw [maxAbsEffect_zeroWeightOCN] at hlem8
  have hlenEq : (gamma_r.map zeroEdge).length = gamma_r.length := by simp
  have hperEq : forall n,
      (lassoDFA (pumpPrefixBound (Fintype.card Q) 0) (gamma_r.map zeroEdge).length hg0.1.2.1
        (Classical.choose hlem8)).accepts (unaryWord n) <-> UnaryNFALangVia A s0 r n := by
    intro n
    exact Iff.trans ((Classical.choose_spec hlem8).2 n) (unaryLangVia_zeroWeightOCN_iff A s0 r n)
  let acc0 := Classical.choose hlem8
  let acc : Fin (pumpPrefixBound (Fintype.card Q) 0 + gamma_r.length) -> Bool :=
    fun q => acc0 (Fin.mk q.val (by rw [hlenEq]; exact q.isLt))
  refine Exists.intro acc (And.intro ?_ ?_)
  . rw [lassoDFA_card]
    have h1 := (Classical.choose_spec hlem8).1
    rw [lassoDFA_card, hlenEq] at h1
    exact h1
  . intro n
    rw [<- hperEq n]
    simp only [RS59DFA.accepts]
    rw [lassoDFA_eval_unary, lassoDFA_eval_unary]
    dsimp only [lassoDFA, acc]
    have hposEq : Fin.mk (lassoPos (pumpPrefixBound (Fintype.card Q) 0) gamma_r.length hgood.1.2.1 n).val
        (by rw [hlenEq]; exact (lassoPos _ _ _ _).isLt) =
        lassoPos (pumpPrefixBound (Fintype.card Q) 0) (gamma_r.map zeroEdge).length hg0.1.2.1 n := by
      apply Fin.ext
      by_cases hlt : n < pumpPrefixBound (Fintype.card Q) 0
      . simp only [lassoPos, hlt, dite_true]
      . simp only [lassoPos, hlt, dite_false, hlenEq]
    rw [hposEq]
    exact Iff.rfl

/-- **Lemma 13 (Almagor, Boker, Hofman, and Totzke 2020):**
A singleton-alphabet one-counter net is initial-value universal from `s0` iff its underlying NFA
is universal (`forall n, UnaryNFALang A s0 n`) and `N \ PumpNFALang A s0` is finite. -/
theorem lem13_init_univ_char {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) (s0 : Q) :
    IsInitialValUniversal A s0 <->
      (forall n, UnaryNFALang A s0 n) /\
      (Exists fun N0 => forall n, N0 <= n -> PumpNFALang A s0 n) := by
  rw [isInitialValUniversal_unary_iff]
  constructor
  . intro h
    cases h with | intro c0 hc0 =>
      refine And.intro (fun n => unaryLangFrom_sub_unaryNFALang (hc0 n))
        (Exists.intro (noPumpLenBound A c0) (fun n hn => ?_))
      cases unaryLangFrom_imp_pumpLangFrom_of_ge (hc0 n) hn with | intro r hr =>
        exact Exists.intro r (And.intro hr.1 (unaryLangVia_sub_unaryNFALangVia hr.2))
  . intro h
    cases h.2 with | intro N0 hN0 =>
      let M := maxAbsEffect A
      let B1 := boundB1 (Fintype.card Q) 0
      let c0 := max (N0 * M) (2 * B1 * M)
      refine Exists.intro c0 (fun n => ?_)
      by_cases hlt : n < N0
      . have hnfa := h.1 n
        rw [unaryNFALang_iff] at hnfa
        rw [unaryLangFrom_iff]
        cases hnfa with | intro qf hqf => cases hqf with | intro pi hpi =>
          have hbd := validPath_effect_bounds hpi.1
          have hmul : pi.length * M <= N0 * M := Nat.mul_le_mul_right M (by omega)
          have hex : ExecutableFrom c0 pi := by
            simp only [ExecutableFrom]
            have h1 := hbd.1
            dsimp only [c0, M] at hmul
            dsimp only [c0, M]
            omega
          exact Exists.intro qf (Exists.intro pi
            (And.intro hpi.1 (And.intro hpi.2.1 (And.intro hex hpi.2.2))))
      . cases hN0 n (by omega) with | intro r hr =>
          cases hr.1 with | intro gamma_r hgood =>
            have hg0 := isGoodCycle_zeroWeightOCN_of_isGoodCycle hgood
            have hvia0 := (unaryLangVia_zeroWeightOCN_iff A s0 r n).mpr hr.2
            cases lem7_linear_form_with_pump_state (zeroWeightOCN A) hg0 hvia0 with
            | intro qf h1 => cases h1 with | intro eta1_0 h2 => cases h2 with | intro eta2_0 h3 =>
              cases h3 with | intro t ht =>
                rw [maxAbsEffect_zeroWeightOCN] at ht
                cases exists_validPath_of_zeroWeightOCN ht.1 with | intro eta1 he1 =>
                  cases exists_validPath_of_zeroWeightOCN ht.2.1 with | intro eta2 he2 =>
                    let pi := eta1 ++ repeatPath t gamma_r ++ eta2
                    have hvPi : ValidPath A s0 pi qf :=
                      validPath_append (validPath_append he1.1 (validPath_repeatPath hgood.1.1 t)) he2.1
                    have hlenPi : pi.length = n := by
                      simp only [pi, List.length_append, repeatPath_length]
                      have hgl : (gamma_r.map zeroEdge).length = gamma_r.length := by simp
                      have hteq := ht.2.2.2.2.2.2
                      rw [hgl] at hteq
                      omega
                    have hexPi : ExecutableFrom c0 pi := by
                      have hbd1 := validPath_effect_bounds he1.1
                      have hbd2 := validPath_effect_bounds he2.1
                      have hrepMin := repeatPath_minPrefixEffect_good hgood.2.1 hgood.2.2 t
                      have hrepEff : 0 <= pathEffect (repeatPath t gamma_r) := by
                        rw [repeatPath_effect]
                        exact Int.mul_nonneg (Int.natCast_nonneg t) hgood.2.1
                      have hm1 : eta1.length * M <= B1 * M := Nat.mul_le_mul_right M (by omega)
                      have hm2 : eta2.length * M <= B1 * M := Nat.mul_le_mul_right M (by omega)
                      have h2mul : 2 * B1 * M = B1 * M + B1 * M := by
                        rw [Nat.two_mul, Nat.add_mul]
                      simp only [ExecutableFrom, pi, minPrefixEffect_append, pathEffect_append, hrepMin]
                      have h1 := hbd1.1; have h2 := hbd1.2.2.1; have h3 := hbd2.1
                      dsimp only [c0, M, B1] at hm1 hm2 h2mul
                      dsimp only [c0, M, B1]
                      omega
                    rw [unaryLangFrom_iff]
                    exact Exists.intro qf (Exists.intro pi
                      (And.intro hvPi (And.intro ht.2.2.1 (And.intro hexPi hlenPi))))

/-- **Theorem 15 (Encoding-Independent coNP Witness Bound, Almagor-Boker-Hofman-Totzke 2020):**
Initial-value universality of a singleton-alphabet OCN holds iff its underlying NFA is universal
and no length `n` in the weight-independent window `(boundM4 |Q|, 2 * boundM4 |Q|]` lies outside
`PumpNFALang A s0`. -/
theorem thm15_init_univ_witness_bound {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) (s0 : Q) :
    let nQ := Fintype.card Q
    IsInitialValUniversal A s0 <->
      (forall n, UnaryNFALang A s0 n) /\
      Not (Exists fun n => boundM4 nQ < n /\ n <= 2 * boundM4 nQ /\ Not (PumpNFALang A s0 n)) := by
  let nQ := Fintype.card Q
  let pref := pumpPrefixBound nQ 0
  have hQpos : 0 < nQ := Fintype.card_pos_iff.mpr (Nonempty.intro s0)
  have hB4pos : 1 <= boundB4 nQ := one_le_boundB2 hQpos
  rw [lem13_init_univ_char A s0]
  classical
  cases exists_pump_state_list A with | intro ps hps =>
    let k := ps.length
    have hkLe : k <= nQ := hps.1
    have hgamma : forall i : Fin k, Exists fun g => IsGoodCycle A (ps[i.val]'i.isLt) g :=
      fun i => (hps.2 (ps[i.val]'i.isLt)).mp (List.getElem_mem i.isLt)
    let gammas : Fin k -> List (OCNEdge Unit Q) := fun i => Classical.choose (hgamma i)
    have hgamGood : forall i : Fin k, IsGoodCycle A (ps[i.val]'i.isLt) (gammas i) :=
      fun i => Classical.choose_spec (hgamma i)
    let pers : Fin k -> Nat := fun i => (gammas i).length
    let S : Fin k -> Type := fun i => Fin (pref + pers i)
    let accs : forall i : Fin k, S i -> Bool :=
      fun i => Classical.choose (lem14_init_univ_nfa_pump_dfa A s0 (ps[i.val]'i.isLt) (hgamGood i))
    have haccSpec : forall i : Fin k,
        Fintype.card (S i) <= boundB4 nQ /\
        forall n, (lassoDFA pref (pers i) (hgamGood i).1.2.1 (accs i)).accepts (unaryWord n) <->
          UnaryNFALangVia A s0 (ps[i.val]'i.isLt) n :=
      fun i => Classical.choose_spec (lem14_init_univ_nfa_pump_dfa A s0 (ps[i.val]'i.isLt) (hgamGood i))
    let compD : forall i : Fin k, RS59DFA (S i) Unit :=
      fun i => RS59DFA.complementDFA (lassoDFA pref (pers i) (hgamGood i).1.2.1 (accs i))
    let D := piInterDFA compD
    have hDacc : forall n, D.accepts (unaryWord n) <-> Not (PumpNFALang A s0 n) := by
      intro n
      rw [piInterDFA_accepts]
      constructor
      . intro hAll hPump
        cases hPump with | intro r hr =>
          have hmem : Membership.mem ps r := (hps.2 r).mpr hr.1
          cases List.mem_iff_getElem.mp hmem with | intro idx hidx =>
            cases hidx with | intro hilt heq =>
              let i : Fin k := Fin.mk idx hilt
              have hi := hAll i
              simp only [compD] at hi
              rw [RS59DFA.complementDFA_accepts, (haccSpec i).2 n] at hi
              have hrEq : ps[i.val]'i.isLt = r := heq
              rw [hrEq] at hi
              exact hi hr.2
      . intro hNotP i
        simp only [compD]
        rw [RS59DFA.complementDFA_accepts, (haccSpec i).2 n]
        intro hvia
        exact hNotP (Exists.intro (ps[i.val]'i.isLt)
          (And.intro ((hps.2 _).mp (List.getElem_mem i.isLt)) hvia))
    have hDcard : Fintype.card (forall i : Fin k, S i) <= boundM4 nQ := by
      have h1 : Fintype.card (forall i : Fin k, S i) <= boundB4 nQ ^ k :=
        piInterDFA_card_le (boundB4 nQ) (fun i => (haccSpec i).1)
      have h2 : boundB4 nQ ^ k <= boundB4 nQ ^ nQ := Nat.pow_le_pow_right hB4pos hkLe
      exact Nat.le_trans h1 h2
    have hwit := (unaryDFA_infinite_iff_witness D hDcard).2.2
    have hfinIff : (Exists fun N0 => forall n, N0 <= n -> PumpNFALang A s0 n) <->
        Not (Exists fun n => boundM4 nQ < n /\ n <= 2 * boundM4 nQ /\ Not (PumpNFALang A s0 n)) := by
      constructor
      . intro hCof hEx
        cases hCof with | intro N0 hN0 =>
          cases hEx with | intro m hm =>
            have hinf := hwit.mpr (Exists.intro m (And.intro hm.1 (And.intro hm.2.1 ((hDacc m).mpr hm.2.2))))
            cases hinf N0 with | intro n hn =>
              exact ((hDacc n).mp hn.2) (hN0 n hn.1)
      . intro hNoWit
        apply Classical.byContradiction
        intro hNotCof
        have hinf : forall K, Exists fun n => K <= n /\ D.accepts (unaryWord n) := by
          intro K
          apply Classical.byContradiction
          intro hNoK
          apply hNotCof
          refine Exists.intro K (fun n hn => Classical.byContradiction (fun hnotP => ?_))
          exact hNoK (Exists.intro n (And.intro hn ((hDacc n).mpr hnotP)))
        cases hwit.mp hinf with | intro m hm =>
          exact hNoWit (Exists.intro m (And.intro hm.1 (And.intro hm.2.1 ((hDacc m).mp hm.2.2))))
    exact and_congr Iff.rfl hfinIff

