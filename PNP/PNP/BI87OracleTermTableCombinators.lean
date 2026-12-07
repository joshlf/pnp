/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.BI87FiniteConditionsAndGenericForcingCore

/-!
# Blum & Impagliazzo (1987): Oracle-Free `OracleTerm` Table Combinators and Query Compiler

This module supplies the reusable oracle-free `OracleTerm` programming library and exact
query-substitution compilers used across the Blum–Impagliazzo (1987) and Fenner–Fortnow–Kurtz–Li
(2003) generic-oracle formalization:

1. **Word, Pairing, Arithmetic, and Finite-Table Combinators (`Section 1`):**
   - `revTerm`, `appendTerm`, self-delimiting bit-doubling pairing `encPair` / `decFst` / `decSnd`
     with `encPairTerm`, `decFstTerm`, `decSndTerm`, `isPrefixTerm`, `checkLenLeTerm`,
     `checkLenEqTerm`, and `polyUnaryTerm`.
   - Self-delimiting finite query-answer table codec `encodeTable` / `decodeTable` / `tableLookup`
     / `TableConsistent` / `tableWellFormedAux`, together with oracle-free terms
     `lookupTableRawTerm`, `checkTableConsistentTerm`, and `tableWellFormedTerm`.
2. **Environment Reindexing & Finite-Condition Hardcoding (`Section 2`):**
   - `reindexEnv` for zero-overhead binding-context shifts across all 15 `OracleTerm` constructors.
   - `hardcodeTerm`: compiles any `OracleTerm` with a finite condition `σ₀ : FinCond` hardcoded
     into `ctx` (`evalTerm_hardcodeTerm`), preserving exact semantics for `σ₀.toOracle`.
-/

set_option autoImplicit false

namespace PNP.BI87OracleTermTableCombinators

open PNP.BI87FiniteConditionsAndGenericForcingCore

/-! ## Section 1: Oracle-Free `OracleTerm` Word, Pairing, and Table Combinators -/

/-- Helper lemma running `evalIter2` cleanly when every single iteration satisfies `RunsWithin`
for `s₁` and `s₂` with uniform step budget `stepCost`. -/
theorem evalIter2_runsWithin {A : Oracle} {ctx : Word} {env : List Word}
    {s₁ s₂ : OracleTerm} (stepCost : Nat)
    (P : Nat → Word → Word → Prop)
    (hstep : ∀ k acc1 acc2, P (k + 1) acc1 acc2 →
      ∃ v₁ v₂ c₁ c₂, c₁ + c₂ + 1 ≤ stepCost ∧
        RunsWithin A c₁ ctx (acc1 :: acc2 :: env) s₁ (.ok v₁) [] ∧
        RunsWithin A c₂ ctx (acc1 :: acc2 :: env) s₂ (.ok v₂) [] ∧
        P k v₁ v₂) :
    ∀ k acc1 acc2, P k acc1 acc2 →
      ∃ fin1 fin2 r, P 0 fin1 fin2 ∧
        evalIter2 A (k * stepCost) ctx env s₁ s₂ k acc1 acc2 = (.ok fin2, r, []) := by
  intro k
  induction k with
  | zero =>
    intro acc1 acc2 hP
    exact ⟨acc1, acc2, 0, hP, by simp [evalIter2]⟩
  | succ k' ih =>
    intro acc1 acc2 hP
    obtain ⟨v₁, v₂, c₁, c₂, hle, h1, h2, hP'⟩ := hstep k' acc1 acc2 hP
    have hfuel : (k' + 1) * stepCost = (k' * stepCost + (stepCost - 1)) + 1 := by
      rw [Nat.succ_mul]; omega
    rw [hfuel]
    obtain ⟨r₁, hr₁ge, hr₁le, heq₁⟩ :=
      h1.eval_ge (by omega : c₁ ≤ k' * stepCost + (stepCost - 1))
    obtain ⟨r₂, hr₂ge, hr₂le, heq₂⟩ := h2.eval_ge (by omega : c₂ ≤ r₁)
    obtain ⟨fin1, fin2, r₃, hP0, heq₃⟩ := ih v₁ v₂ hP'
    have hadd := (evalTerm_and_iter_fuel_add A (r₂ - k' * stepCost) (k' * stepCost)).2
      ctx env s₁ s₂ k' v₁ v₂ (.ok fin2) r₃ [] (ok_ne_timeout _) heq₃
    have hr₂eq : k' * stepCost + (r₂ - k' * stepCost) = r₂ := by omega
    rw [hr₂eq] at hadd
    refine ⟨fin1, fin2, r₃ + (r₂ - k' * stepCost), hP0, ?_⟩
    simp only [evalIter2, bindEval, heq₁, Nat.min_eq_left hr₁le, heq₂, Nat.min_eq_left hr₂le,
      hadd, List.nil_append]

/-- `RunsWithin` wrapper for `OracleTerm.iter2` when all subterms are oracle-free. -/
theorem runsWithin_iter2_oracleFree {A : Oracle} {cc c₁ c₂ cloop : Nat}
    {ctx : Word} {env : List Word} {cnt i₁ i₂ s₁ s₂ : OracleTerm}
    {wc w₁ w₂ wout : Word}
    (hc : RunsWithin A cc ctx env cnt (.ok wc) [])
    (hi₁ : RunsWithin A c₁ ctx env i₁ (.ok w₁) [])
    (hi₂ : RunsWithin A c₂ ctx env i₂ (.ok w₂) [])
    (hloop : ∃ r, evalIter2 A cloop ctx env s₁ s₂ wc.length w₁ w₂ = (.ok wout, r, [])) :
    RunsWithin A (cc + c₁ + c₂ + cloop + 1) ctx env (.iter2 cnt i₁ i₂ s₁ s₂) (.ok wout) [] := by
  obtain ⟨r₁, hr₁ge, hr₁le, heq₁⟩ := hc.eval_ge (by omega : cc ≤ cc + c₁ + c₂ + cloop)
  obtain ⟨r₂, hr₂ge, hr₂le, heq₂⟩ := hi₁.eval_ge (by omega : c₁ ≤ r₁)
  obtain ⟨r₃, hr₃ge, hr₃le, heq₃⟩ := hi₂.eval_ge (by omega : c₂ ≤ r₂)
  obtain ⟨rl, heql⟩ := hloop
  have hadd := (evalTerm_and_iter_fuel_add A (r₃ - cloop) cloop).2
    ctx env s₁ s₂ wc.length w₁ w₂ (.ok wout) rl [] (ok_ne_timeout _) heql
  have hr₃eq : cloop + (r₃ - cloop) = r₃ := by omega
  rw [hr₃eq] at hadd
  refine ⟨ok_ne_timeout _, rl + (r₃ - cloop), ?_⟩
  simp only [evalTerm, bindEval, heq₁, Nat.min_eq_left hr₁le, heq₂, Nat.min_eq_left hr₂le,
    heq₃, Nat.min_eq_left hr₃le, hadd, List.nil_append]

/-- Oracle-free `OracleTerm` reversing `var 0` (expects `env = [u, ...]`). -/
def revTerm : OracleTerm :=
  .iter2 (.var 0) (.var 0) (.constWord [])
    (.tailWord (.var 0))
    (.ite (.eqWord (.headBit (.var 0)) (.constWord [true]))
      (.consBit true (.var 1))
      (.consBit false (.var 1)))

/-- `revTerm` is oracle-free. -/
theorem isOracleFree_revTerm : revTerm.isOracleFree = true := by decide

/-- Exact specification and linear fuel bound `12 * u.length + 5` for `revTerm`. -/
theorem runsWithin_revTerm (A : Oracle) (ctx : Word) (u : Word) (rest : List Word) :
    RunsWithin A (12 * u.length + 5) ctx (u :: rest) revTerm (.ok u.reverse) [] := by
  let s₁ : OracleTerm := .tailWord (.var 0)
  let s₂ : OracleTerm :=
    .ite (.eqWord (.headBit (.var 0)) (.constWord [true]))
      (.consBit true (.var 1)) (.consBit false (.var 1))
  have hloop : ∃ r, evalIter2 A (u.length * 12) ctx (u :: rest) s₁ s₂ u.length u [] =
      (.ok u.reverse, r, []) := by
    have h := evalIter2_runsWithin (A := A) (ctx := ctx) (env := u :: rest)
      (s₁ := s₁) (s₂ := s₂) 12
      (fun k a1 a2 => a1.length = k ∧ a1.reverse ++ a2 = u.reverse)
      (fun k a1 a2 ⟨hlen, hinv⟩ => by
        cases a1 with
        | nil => simp at hlen
        | cons b bs =>
          refine ⟨bs, b :: a2, 2, 8, by omega, ?_, ?_, ?_⟩
          · exact runsWithin_tailWord (runsWithin_var A ctx ((b :: bs) :: a2 :: u :: rest) 0)
          · have hv0 : RunsWithin A 1 ctx ((b :: bs) :: a2 :: u :: rest) (.var 0)
                (.ok (b :: bs)) [] := runsWithin_var A ctx _ 0
            have hv1 : RunsWithin A 1 ctx ((b :: bs) :: a2 :: u :: rest) (.var 1) (.ok a2) [] :=
              runsWithin_var A ctx _ 1
            cases b with
            | true =>
              have hcond : RunsWithin A 4 ctx ((true :: bs) :: a2 :: u :: rest)
                  (.eqWord (.headBit (.var 0)) (.constWord [true])) (.ok [true]) [] := by
                simpa using runsWithin_eqWord (runsWithin_headBit hv0)
                  (runsWithin_constWord A ctx _ [true])
              have hbr := runsWithin_consBit true hv1
              exact (runsWithin_ite (e := .consBit false (.var 1)) hcond hbr).mono (by omega)
            | false =>
              have hcond : RunsWithin A 4 ctx ((false :: bs) :: a2 :: u :: rest)
                  (.eqWord (.headBit (.var 0)) (.constWord [true])) (.ok []) [] := by
                simpa using runsWithin_eqWord (runsWithin_headBit hv0)
                  (runsWithin_constWord A ctx _ [true])
              have hbr := runsWithin_consBit false hv1
              exact (runsWithin_ite (t := .consBit true (.var 1)) hcond hbr).mono (by omega)
          · simp only [List.length_cons] at hlen
            exact ⟨by omega, by simpa [List.reverse_cons, List.append_assoc] using hinv⟩)
      u.length u [] ⟨rfl, by simp⟩
    rcases h with ⟨fin1, fin2, r, ⟨h0, hinv⟩, heq⟩
    have hnil : fin1 = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil; simp at hinv; subst hinv
    exact ⟨r, heq⟩
  have htot := runsWithin_iter2_oracleFree
    (runsWithin_var A ctx (u :: rest) 0)
    (runsWithin_var A ctx (u :: rest) 0)
    (runsWithin_constWord A ctx (u :: rest) []) hloop
  have hmul : 1 + 1 + 1 + u.length * 12 + 1 ≤ 12 * u.length + 5 := by omega
  exact htot.mono hmul

/-- Oracle-free `OracleTerm` appending `var 0` and `var 1` (`u ++ v`). -/
def appendTerm : OracleTerm :=
  .letIn (.call1 (.var 0) revTerm)
    (.iter2 (.var 0) (.var 0) (.var 2)
      (.tailWord (.var 0))
      (.ite (.eqWord (.headBit (.var 0)) (.constWord [true]))
        (.consBit true (.var 1))
        (.consBit false (.var 1))))

/-- `appendTerm` is oracle-free. -/
theorem isOracleFree_appendTerm : appendTerm.isOracleFree = true := by decide

/-- Exact specification and linear fuel bound `24 * u.length + 14` for `appendTerm`. -/
theorem runsWithin_appendTerm (A : Oracle) (ctx : Word) (u v : Word) (rest : List Word) :
    RunsWithin A (24 * u.length + 14) ctx (u :: v :: rest) appendTerm (.ok (u ++ v)) [] := by
  have hrev := runsWithin_call1 (runsWithin_var A ctx (u :: v :: rest) 0)
    (runsWithin_revTerm A ctx u [[]])
  let s₁ : OracleTerm := .tailWord (.var 0)
  let s₂ : OracleTerm :=
    .ite (.eqWord (.headBit (.var 0)) (.constWord [true]))
      (.consBit true (.var 1)) (.consBit false (.var 1))
  have hloop : ∃ r, evalIter2 A (u.reverse.length * 12) ctx (u.reverse :: u :: v :: rest)
      s₁ s₂ u.reverse.length u.reverse v = (.ok (u ++ v), r, []) := by
    have h := evalIter2_runsWithin (A := A) (ctx := ctx) (env := u.reverse :: u :: v :: rest)
      (s₁ := s₁) (s₂ := s₂) 12
      (fun k a1 a2 => a1.length = k ∧ a1.reverse ++ a2 = u ++ v)
      (fun k a1 a2 ⟨hlen, hinv⟩ => by
        cases a1 with
        | nil => simp at hlen
        | cons b bs =>
          refine ⟨bs, b :: a2, 2, 8, by omega, ?_, ?_, ?_⟩
          · exact runsWithin_tailWord (runsWithin_var A ctx _ 0)
          · have hv0 : RunsWithin A 1 ctx ((b :: bs) :: a2 :: u.reverse :: u :: v :: rest)
                (.var 0) (.ok (b :: bs)) [] := runsWithin_var A ctx _ 0
            have hv1 : RunsWithin A 1 ctx ((b :: bs) :: a2 :: u.reverse :: u :: v :: rest)
                (.var 1) (.ok a2) [] := runsWithin_var A ctx _ 1
            cases b with
            | true =>
              have hcond : RunsWithin A 4 ctx ((true :: bs) :: a2 :: u.reverse :: u :: v :: rest)
                  (.eqWord (.headBit (.var 0)) (.constWord [true])) (.ok [true]) [] := by
                simpa using runsWithin_eqWord (runsWithin_headBit hv0)
                  (runsWithin_constWord A ctx _ [true])
              exact (runsWithin_ite (e := .consBit false (.var 1))
                hcond (runsWithin_consBit true hv1)).mono (by omega)
            | false =>
              have hcond : RunsWithin A 4 ctx ((false :: bs) :: a2 :: u.reverse :: u :: v :: rest)
                  (.eqWord (.headBit (.var 0)) (.constWord [true])) (.ok []) [] := by
                simpa using runsWithin_eqWord (runsWithin_headBit hv0)
                  (runsWithin_constWord A ctx _ [true])
              exact (runsWithin_ite (t := .consBit true (.var 1))
                hcond (runsWithin_consBit false hv1)).mono (by omega)
          · simp only [List.length_cons] at hlen
            exact ⟨by omega, by simpa [List.reverse_cons, List.append_assoc] using hinv⟩)
      u.reverse.length u.reverse v ⟨rfl, by simp⟩
    rcases h with ⟨fin1, fin2, r, ⟨h0, hinv⟩, heq⟩
    have hnil : fin1 = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil; simp at hinv; subst hinv
    exact ⟨r, heq⟩
  have hiter := runsWithin_iter2_oracleFree
    (runsWithin_var A ctx (u.reverse :: u :: v :: rest) 0)
    (runsWithin_var A ctx (u.reverse :: u :: v :: rest) 0)
    (runsWithin_var A ctx (u.reverse :: u :: v :: rest) 2) hloop
  have htot := runsWithin_letIn hrev hiter
  simp only [List.length_reverse, List.nil_append] at htot
  exact htot.mono (by omega)

/-- Bit-doubling map: `[] ↦ []`, `b :: w ↦ b :: b :: doubleBits w`. -/
def doubleBits : Word → Word
  | [] => []
  | b :: w => b :: b :: doubleBits w

/-- Length of `doubleBits u` is `2 * u.length`. -/
@[simp] theorem doubleBits_length : ∀ u : Word, (doubleBits u).length = 2 * u.length
  | [] => rfl
  | _ :: u => by simp [doubleBits, doubleBits_length u]; omega

/-- `doubleBits` distributes over `++`. -/
theorem doubleBits_append : ∀ u v : Word, doubleBits (u ++ v) = doubleBits u ++ doubleBits v
  | [], _ => rfl
  | b :: u, v => by simp [doubleBits, doubleBits_append u v]

/-- Self-delimiting bit-doubling pairing `encPair u v := doubleBits u ++ [false, true] ++ v`. -/
def encPair (u v : Word) : Word :=
  doubleBits u ++ [false, true] ++ v

/-- Exact length of `encPair u v`: `2 * u.length + 2 + v.length`. -/
@[simp] theorem encPair_length (u v : Word) :
    (encPair u v).length = 2 * u.length + 2 + v.length := by
  simp [encPair]; omega

/-- One step of the bit-pair scanner extracting the suffix after the first `[false, true]`. -/
def decSndStep : Word × Word → Word × Word
  | (rem, []) =>
    match rem with
    | false :: true :: rest => (rem, true :: rest)
    | _ :: _ :: rest => (rest, [])
    | _ => ([], [])
  | (rem, found) => (rem, found)

/-- Iterated scanner returning `true :: rest` iff a `[false, true]` delimiter is encountered at an
even bit offset, or `[]` otherwise. -/
def decSndRaw (s : Word) : Word :=
  (Nat.iterate decSndStep s.length (s, [])).2

/-- Total second-projection decoder: returns `rest` if `decSndRaw s = true :: rest`, else `[]`. -/
def decSnd (s : Word) : Word :=
  (decSndRaw s).tail

/-- Exact specification of `decSndStep` on `encPair u v`. -/
private theorem iterate_decSndStep_encPair (u v : Word) :
    ∀ k : Nat, u.length + 1 ≤ k →
      Nat.iterate decSndStep k (encPair u v, []) = (false :: true :: v, true :: v) := by
  induction u with
  | nil =>
    intro k hk
    simp only [List.length_nil, Nat.zero_add] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    rw [Nat.add_comm 1 m]
    induction m with
    | zero => simp [encPair, doubleBits, decSndStep]
    | succ m ih =>
      rw [Nat.add_assoc, Function.iterate_succ_apply', ih]
      rfl
  | cons b us ih =>
    intro k hk
    simp only [List.length_cons] at hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    have hstep : decSndStep (encPair (b :: us) v, []) = (encPair us v, []) := by
      cases b <;> rfl
    rw [hstep]
    exact ih k' (by omega)

/-- `decSndRaw (encPair u v) = true :: v`. -/
theorem decSndRaw_encPair (u v : Word) : decSndRaw (encPair u v) = true :: v := by
  unfold decSndRaw
  have hle : u.length + 1 ≤ (encPair u v).length := by simp; omega
  rw [iterate_decSndStep_encPair u v _ hle]

/-- Exact roundtrip for second projection: `decSnd (encPair u v) = v`. -/
@[simp] theorem decSnd_encPair (u v : Word) : decSnd (encPair u v) = v := by
  simp [decSnd, decSndRaw_encPair]

/-- Length decrease lemma: whenever `decSndRaw s = true :: rest`, `rest.length + 2 ≤ s.length`. -/
theorem decSndRaw_length_lt (s rest : Word) (h : decSndRaw s = true :: rest) :
    rest.length + 2 ≤ s.length := by
  have hinv : ∀ k rem acc,
      (acc = [] → ∀ r', (Nat.iterate decSndStep k (rem, acc)).2 = true :: r' →
        r'.length + 2 ≤ rem.length) := by
    intro k
    induction k with
    | zero => intro rem acc ha r' h'; rw [ha] at h'; simp at h'
    | succ k' ih =>
      intro rem acc ha r' h'
      subst ha
      rw [Function.iterate_succ_apply] at h'
      cases rem with
      | nil =>
        have hstay : ∀ m, (Nat.iterate decSndStep m ([], [])).2 = [] := by
          intro m; induction m with | zero => rfl | succ m ihm =>
            rw [Function.iterate_succ_apply]; exact ihm
        simp only [decSndStep] at h'; rw [hstay k'] at h'; cases h'
      | cons b1 t1 =>
        cases t1 with
        | nil =>
          have hstay : ∀ m, (Nat.iterate decSndStep m ([], [])).2 = [] := by
            intro m; induction m with | zero => rfl | succ m ihm =>
              rw [Function.iterate_succ_apply]; exact ihm
          simp only [decSndStep] at h'; rw [hstay k'] at h'; cases h'
        | cons b2 t2 =>
          cases b1 with
          | false =>
            cases b2 with
            | true =>
              simp only [decSndStep] at h'
              have hfix : ∀ m, (Nat.iterate decSndStep m (false :: true :: t2, true :: t2)).2 =
                  true :: t2 := by
                intro m; induction m with | zero => rfl | succ m ihm =>
                  rw [Function.iterate_succ_apply]; exact ihm
              rw [hfix k'] at h'
              cases h'; simp
            | false =>
              simp only [decSndStep] at h'
              have := ih t2 [] rfl r' h'; simp; omega
          | true =>
            simp only [decSndStep] at h'
            have := ih t2 [] rfl r' h'; simp; omega
  exact hinv s.length s [] rfl rest h

/-- One step of the bit-pair scanner extracting the first component `u` before `[false, true]`.
`acc2` is tagged with `false :: revU` while scanning and `true :: revU` once `[false, true]` is hit. -/
def decFstStep : Word × Word → Word × Word
  | (rem, true :: revU) => (rem, true :: revU)
  | (rem, false :: revU) =>
    match rem with
    | false :: true :: _ => (rem, true :: revU)
    | true :: _ :: rest => (rest, false :: true :: revU)
    | false :: _ :: rest => (rest, false :: false :: revU)
    | _ => ([], false :: revU)
  | (rem, []) => (rem, [])

/-- Total first-projection decoder recovering `u` from `encPair u v`. -/
def decFst (s : Word) : Word :=
  ((Nat.iterate decFstStep s.length (s, [false])).2).tail.reverse

/-- Exact specification of `decFstStep` on `encPair u v`. -/
private theorem iterate_decFstStep_encPair (v : Word) :
    ∀ (u acc : Word) (k : Nat), u.length + 1 ≤ k →
      (Nat.iterate decFstStep k (encPair u v, false :: acc)).2 = true :: (u.reverse ++ acc) := by
  intro u
  induction u with
  | nil =>
    intro acc k hk
    simp only [List.length_nil, Nat.zero_add] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm 1 m]
    have hfix : ∀ m, (Nat.iterate decFstStep m (false :: true :: v, true :: acc)).2 = true :: acc := by
      intro m; induction m with | zero => rfl | succ m ihm =>
        rw [Function.iterate_succ_apply]; exact ihm
    simp only [encPair, doubleBits, List.nil_append, List.reverse_nil]
    rw [Function.iterate_succ_apply]
    simpa [decFstStep] using hfix m
  | cons b us ih =>
    intro acc k hk
    simp only [List.length_cons] at hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    cases b with
    | false =>
      have hstep : decFstStep (encPair (false :: us) v, false :: acc) =
          (encPair us v, false :: false :: acc) := rfl
      rw [hstep, ih (false :: acc) k' (by omega)]
      simp [List.reverse_cons, List.append_assoc]
    | true =>
      have hstep : decFstStep (encPair (true :: us) v, false :: acc) =
          (encPair us v, false :: true :: acc) := rfl
      rw [hstep, ih (true :: acc) k' (by omega)]
      simp [List.reverse_cons, List.append_assoc]

/-- Exact roundtrip for first projection: `decFst (encPair u v) = u`. -/
@[simp] theorem decFst_encPair (u v : Word) : decFst (encPair u v) = u := by
  unfold decFst
  have hle : u.length + 1 ≤ (encPair u v).length := by simp; omega
  rw [iterate_decFstStep_encPair v u [] _ hle]
  simp

/-- Oracle-free `OracleTerm` computing `encPair (var 0) (var 1)`. -/
def encPairTerm : OracleTerm :=
  .letIn (.call1 (.var 0) revTerm)
    (.iter2 (.var 0) (.var 0) (.consBit false (.consBit true (.var 2)))
      (.tailWord (.var 0))
      (.ite (.eqWord (.headBit (.var 0)) (.constWord [true]))
        (.consBit true (.consBit true (.var 1)))
        (.consBit false (.consBit false (.var 1)))))

/-- `encPairTerm` is oracle-free. -/
theorem isOracleFree_encPairTerm : encPairTerm.isOracleFree = true := by decide

/-- Exact specification and linear fuel bound `26 * u.length + 18` for `encPairTerm`. -/
theorem runsWithin_encPairTerm (A : Oracle) (ctx : Word) (u v : Word) (rest : List Word) :
    RunsWithin A (26 * u.length + 18) ctx (u :: v :: rest) encPairTerm (.ok (encPair u v)) [] := by
  have hrev := runsWithin_call1 (runsWithin_var A ctx (u :: v :: rest) 0)
    (runsWithin_revTerm A ctx u [[]])
  let s₁ : OracleTerm := .tailWord (.var 0)
  let s₂ : OracleTerm :=
    .ite (.eqWord (.headBit (.var 0)) (.constWord [true]))
      (.consBit true (.consBit true (.var 1)))
      (.consBit false (.consBit false (.var 1)))
  have hloop : ∃ r, evalIter2 A (u.reverse.length * 14) ctx (u.reverse :: u :: v :: rest)
      s₁ s₂ u.reverse.length u.reverse (false :: true :: v) = (.ok (encPair u v), r, []) := by
    have h := evalIter2_runsWithin (A := A) (ctx := ctx) (env := u.reverse :: u :: v :: rest)
      (s₁ := s₁) (s₂ := s₂) 14
      (fun k a1 a2 => a1.length = k ∧ doubleBits a1.reverse ++ a2 = encPair u v)
      (fun k a1 a2 ⟨hlen, hinv⟩ => by
        cases a1 with
        | nil => simp at hlen
        | cons b bs =>
          refine ⟨bs, b :: b :: a2, 2, 10, by omega, ?_, ?_, ?_⟩
          · exact runsWithin_tailWord (runsWithin_var A ctx _ 0)
          · have hv0 : RunsWithin A 1 ctx ((b :: bs) :: a2 :: u.reverse :: u :: v :: rest)
                (.var 0) (.ok (b :: bs)) [] := runsWithin_var A ctx _ 0
            have hv1 : RunsWithin A 1 ctx ((b :: bs) :: a2 :: u.reverse :: u :: v :: rest)
                (.var 1) (.ok a2) [] := runsWithin_var A ctx _ 1
            cases b with
            | true =>
              have hcond : RunsWithin A 4 ctx ((true :: bs) :: a2 :: u.reverse :: u :: v :: rest)
                  (.eqWord (.headBit (.var 0)) (.constWord [true])) (.ok [true]) [] := by
                simpa using runsWithin_eqWord (runsWithin_headBit hv0)
                  (runsWithin_constWord A ctx _ [true])
              exact (runsWithin_ite (e := .consBit false (.consBit false (.var 1)))
                hcond (runsWithin_consBit true (runsWithin_consBit true hv1))).mono (by omega)
            | false =>
              have hcond : RunsWithin A 4 ctx ((false :: bs) :: a2 :: u.reverse :: u :: v :: rest)
                  (.eqWord (.headBit (.var 0)) (.constWord [true])) (.ok []) [] := by
                simpa using runsWithin_eqWord (runsWithin_headBit hv0)
                  (runsWithin_constWord A ctx _ [true])
              exact (runsWithin_ite (t := .consBit true (.consBit true (.var 1)))
                hcond (runsWithin_consBit false (runsWithin_consBit false hv1))).mono (by omega)
          · simp only [List.length_cons] at hlen
            refine ⟨by omega, ?_⟩
            rw [List.reverse_cons, doubleBits_append, List.append_assoc] at hinv
            simpa [doubleBits] using hinv)
      u.reverse.length u.reverse (false :: true :: v)
      ⟨rfl, by simp [encPair, List.append_assoc]⟩
    rcases h with ⟨fin1, fin2, r, ⟨h0, hinv⟩, heq⟩
    have hnil : fin1 = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil; simp [doubleBits] at hinv; subst hinv
    exact ⟨r, heq⟩
  have hinit2 : RunsWithin A 3 ctx (u.reverse :: u :: v :: rest)
      (.consBit false (.consBit true (.var 2))) (.ok (false :: true :: v)) [] :=
    runsWithin_consBit false (runsWithin_consBit true (runsWithin_var A ctx _ 2))
  have hiter := runsWithin_iter2_oracleFree
    (runsWithin_var A ctx (u.reverse :: u :: v :: rest) 0)
    (runsWithin_var A ctx (u.reverse :: u :: v :: rest) 0) hinit2 hloop
  have htot := runsWithin_letIn hrev hiter
  simp only [List.length_reverse, List.nil_append] at htot
  exact htot.mono (by omega)

/-- Step 1 of `decSndRawTerm`: advances `rem` by 2 bits unless already found or hitting `[false, true]`. -/
private def decSndStep1Term : OracleTerm :=
  .ite (.var 1) (.var 0)
    (.ite (.eqWord (.headBit (.var 0)) (.constWord [false]))
      (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
        (.var 0)
        (.tailWord (.tailWord (.var 0))))
      (.tailWord (.tailWord (.var 0))))

/-- Step 2 of `decSndRawTerm`: records `true :: tail (tail rem)` when `[false, true]` is hit. -/
private def decSndStep2Term : OracleTerm :=
  .ite (.var 1) (.var 1)
    (.ite (.eqWord (.headBit (.var 0)) (.constWord [false]))
      (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
        (.consBit true (.tailWord (.tailWord (.var 0))))
        (.constWord []))
      (.constWord []))

/-- Oracle-free `OracleTerm` computing `decSndRaw (var 0)`. -/
def decSndRawTerm : OracleTerm :=
  .iter2 (.var 0) (.var 0) (.constWord []) decSndStep1Term decSndStep2Term

/-- Oracle-free `OracleTerm` computing `decSnd (var 0)`. -/
def decSndTerm : OracleTerm :=
  .tailWord decSndRawTerm

/-- `decSndRawTerm` and `decSndTerm` are oracle-free. -/
theorem isOracleFree_decSndTerm :
    decSndRawTerm.isOracleFree = true ∧ decSndTerm.isOracleFree = true := by decide

/-- Exact specification of `decSndRawTerm` (`O(|s|)` fuel). -/
theorem runsWithin_decSndRawTerm (A : Oracle) (ctx : Word) (s : Word) (rest : List Word) :
    RunsWithin A (40 * s.length + 5) ctx (s :: rest) decSndRawTerm (.ok (decSndRaw s)) [] := by
  have hstep : ∀ k a1 a2,
      (∃ n, (a1, a2) = Nat.iterate decSndStep n (s, []) ∧ n + (k + 1) = s.length) →
      ∃ v₁ v₂ c₁ c₂, c₁ + c₂ + 1 ≤ 40 ∧
        RunsWithin A c₁ ctx (a1 :: a2 :: s :: rest) decSndStep1Term (.ok v₁) [] ∧
        RunsWithin A c₂ ctx (a1 :: a2 :: s :: rest) decSndStep2Term (.ok v₂) [] ∧
        (∃ n', (v₁, v₂) = Nat.iterate decSndStep n' (s, []) ∧ n' + k = s.length) := by
    intro k a1 a2 ⟨n, hpair, hsum⟩
    refine ⟨(decSndStep (a1, a2)).1, (decSndStep (a1, a2)).2, 18, 20, by omega, ?_, ?_, ?_⟩
    · cases a2 with
      | cons b bs =>
        have hv1 : RunsWithin A 1 ctx (a1 :: (b :: bs) :: s :: rest) (.var 1) (.ok (b :: bs)) [] :=
          runsWithin_var A ctx _ 1
        have hv0 : RunsWithin A 1 ctx (a1 :: (b :: bs) :: s :: rest) (.var 0) (.ok a1) [] :=
          runsWithin_var A ctx _ 0
        have h := runsWithin_ite
          (e := .ite (.eqWord (.headBit (.var 0)) (.constWord [false]))
            (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
              (.var 0) (.tailWord (.tailWord (.var 0))))
            (.tailWord (.tailWord (.var 0)))) hv1 hv0
        simpa [decSndStep1Term, decSndStep] using h.mono (by omega)
      | nil =>
        have hv1 : RunsWithin A 1 ctx (a1 :: [] :: s :: rest) (.var 1) (.ok []) [] :=
          runsWithin_var A ctx _ 1
        have hv0 : RunsWithin A 1 ctx (a1 :: [] :: s :: rest) (.var 0) (.ok a1) [] :=
          runsWithin_var A ctx _ 0
        cases a1 with
        | nil =>
          have hc1 : RunsWithin A 4 ctx ([] :: [] :: s :: rest)
              (.eqWord (.headBit (.var 0)) (.constWord [false])) (.ok []) [] := by
            simpa using runsWithin_eqWord (runsWithin_headBit hv0)
              (runsWithin_constWord A ctx _ [false])
          have hbr := runsWithin_tailWord (runsWithin_tailWord hv0)
          have hin : RunsWithin A 8 ctx ([] :: [] :: s :: rest)
              (.ite (.eqWord (.headBit (.var 0)) (.constWord [false]))
                (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                  (.var 0) (.tailWord (.tailWord (.var 0))))
                (.tailWord (.tailWord (.var 0)))) (.ok []) [] := by
            simpa using runsWithin_ite
              (t := .ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                (.var 0) (.tailWord (.tailWord (.var 0)))) hc1 hbr
          simpa [decSndStep1Term, decSndStep] using
            (runsWithin_ite (t := .var 0) hv1 hin).mono (by omega)
        | cons b1 t1 =>
          cases b1 with
          | true =>
            have hc1 : RunsWithin A 4 ctx ((true :: t1) :: [] :: s :: rest)
                (.eqWord (.headBit (.var 0)) (.constWord [false])) (.ok []) [] := by
              simpa using runsWithin_eqWord (runsWithin_headBit hv0)
                (runsWithin_constWord A ctx _ [false])
            have hbr := runsWithin_tailWord (runsWithin_tailWord hv0)
            have hin : RunsWithin A 8 ctx ((true :: t1) :: [] :: s :: rest)
                (.ite (.eqWord (.headBit (.var 0)) (.constWord [false]))
                  (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                    (.var 0) (.tailWord (.tailWord (.var 0))))
                  (.tailWord (.tailWord (.var 0)))) (.ok t1.tail) [] := by
              simpa using runsWithin_ite
                (t := .ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                  (.var 0) (.tailWord (.tailWord (.var 0)))) hc1 hbr
            cases t1 <;>
              simpa [decSndStep1Term, decSndStep] using
                (runsWithin_ite (t := .var 0) hv1 hin).mono (by omega)
          | false =>
            have hc1 : RunsWithin A 4 ctx ((false :: t1) :: [] :: s :: rest)
                (.eqWord (.headBit (.var 0)) (.constWord [false])) (.ok [true]) [] := by
              simpa using runsWithin_eqWord (runsWithin_headBit hv0)
                (runsWithin_constWord A ctx _ [false])
            cases t1 with
            | nil =>
              have hc2 : RunsWithin A 5 ctx ([false] :: [] :: s :: rest)
                  (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true])) (.ok []) [] := by
                simpa using runsWithin_eqWord (runsWithin_headBit (runsWithin_tailWord hv0))
                  (runsWithin_constWord A ctx _ [true])
              have hbr := runsWithin_tailWord (runsWithin_tailWord hv0)
              have hin2 : RunsWithin A 9 ctx ([false] :: [] :: s :: rest)
                  (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                    (.var 0) (.tailWord (.tailWord (.var 0)))) (.ok []) [] := by
                simpa using runsWithin_ite (t := .var 0) hc2 hbr
              have hin1 : RunsWithin A 14 ctx ([false] :: [] :: s :: rest)
                  (.ite (.eqWord (.headBit (.var 0)) (.constWord [false]))
                    (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                      (.var 0) (.tailWord (.tailWord (.var 0))))
                    (.tailWord (.tailWord (.var 0)))) (.ok []) [] := by
                simpa using runsWithin_ite (e := .tailWord (.tailWord (.var 0))) hc1 hin2
              simpa [decSndStep1Term, decSndStep] using
                (runsWithin_ite (t := .var 0) hv1 hin1).mono (by omega)
            | cons b2 t2 =>
              cases b2 with
              | false =>
                have hc2 : RunsWithin A 5 ctx ((false :: false :: t2) :: [] :: s :: rest)
                    (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true])) (.ok []) [] := by
                  simpa using runsWithin_eqWord (runsWithin_headBit (runsWithin_tailWord hv0))
                    (runsWithin_constWord A ctx _ [true])
                have hbr := runsWithin_tailWord (runsWithin_tailWord hv0)
                have hin2 : RunsWithin A 9 ctx ((false :: false :: t2) :: [] :: s :: rest)
                    (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                      (.var 0) (.tailWord (.tailWord (.var 0)))) (.ok t2) [] := by
                  simpa using runsWithin_ite (t := .var 0) hc2 hbr
                have hin1 : RunsWithin A 14 ctx ((false :: false :: t2) :: [] :: s :: rest)
                    (.ite (.eqWord (.headBit (.var 0)) (.constWord [false]))
                      (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                        (.var 0) (.tailWord (.tailWord (.var 0))))
                      (.tailWord (.tailWord (.var 0)))) (.ok t2) [] := by
                  simpa using runsWithin_ite (e := .tailWord (.tailWord (.var 0))) hc1 hin2
                simpa [decSndStep1Term, decSndStep] using
                  (runsWithin_ite (t := .var 0) hv1 hin1).mono (by omega)
              | true =>
                have hc2 : RunsWithin A 5 ctx ((false :: true :: t2) :: [] :: s :: rest)
                    (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true])) (.ok [true]) [] := by
                  simpa using runsWithin_eqWord (runsWithin_headBit (runsWithin_tailWord hv0))
                    (runsWithin_constWord A ctx _ [true])
                have hin2 : RunsWithin A 7 ctx ((false :: true :: t2) :: [] :: s :: rest)
                    (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                      (.var 0) (.tailWord (.tailWord (.var 0)))) (.ok (false :: true :: t2)) [] := by
                  simpa using runsWithin_ite (e := .tailWord (.tailWord (.var 0))) hc2 hv0
                have hin1 : RunsWithin A 12 ctx ((false :: true :: t2) :: [] :: s :: rest)
                    (.ite (.eqWord (.headBit (.var 0)) (.constWord [false]))
                      (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                        (.var 0) (.tailWord (.tailWord (.var 0))))
                      (.tailWord (.tailWord (.var 0)))) (.ok (false :: true :: t2)) [] := by
                  simpa using runsWithin_ite (e := .tailWord (.tailWord (.var 0))) hc1 hin2
                simpa [decSndStep1Term, decSndStep] using
                  (runsWithin_ite (t := .var 0) hv1 hin1).mono (by omega)
    · cases a2 with
      | cons b bs =>
        have hv1 : RunsWithin A 1 ctx (a1 :: (b :: bs) :: s :: rest) (.var 1) (.ok (b :: bs)) [] :=
          runsWithin_var A ctx _ 1
        have h := runsWithin_ite
          (e := .ite (.eqWord (.headBit (.var 0)) (.constWord [false]))
            (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
              (.consBit true (.tailWord (.tailWord (.var 0)))) (.constWord []))
            (.constWord [])) hv1 hv1
        simpa [decSndStep2Term, decSndStep] using h.mono (by omega)
      | nil =>
        have hv1 : RunsWithin A 1 ctx (a1 :: [] :: s :: rest) (.var 1) (.ok []) [] :=
          runsWithin_var A ctx _ 1
        have hv0 : RunsWithin A 1 ctx (a1 :: [] :: s :: rest) (.var 0) (.ok a1) [] :=
          runsWithin_var A ctx _ 0
        cases a1 with
        | nil =>
          have hc1 : RunsWithin A 4 ctx ([] :: [] :: s :: rest)
              (.eqWord (.headBit (.var 0)) (.constWord [false])) (.ok []) [] := by
            simpa using runsWithin_eqWord (runsWithin_headBit hv0)
              (runsWithin_constWord A ctx _ [false])
          have hin : RunsWithin A 6 ctx ([] :: [] :: s :: rest)
              (.ite (.eqWord (.headBit (.var 0)) (.constWord [false]))
                (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                  (.consBit true (.tailWord (.tailWord (.var 0)))) (.constWord []))
                (.constWord [])) (.ok []) [] := by
            simpa using runsWithin_ite
              (t := .ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                (.consBit true (.tailWord (.tailWord (.var 0)))) (.constWord []))
              hc1 (runsWithin_constWord A ctx _ [])
          simpa [decSndStep2Term, decSndStep] using
            (runsWithin_ite (t := .var 1) hv1 hin).mono (by omega)
        | cons b1 t1 =>
          cases b1 with
          | true =>
            have hc1 : RunsWithin A 4 ctx ((true :: t1) :: [] :: s :: rest)
                (.eqWord (.headBit (.var 0)) (.constWord [false])) (.ok []) [] := by
              simpa using runsWithin_eqWord (runsWithin_headBit hv0)
                (runsWithin_constWord A ctx _ [false])
            have hin : RunsWithin A 6 ctx ((true :: t1) :: [] :: s :: rest)
                (.ite (.eqWord (.headBit (.var 0)) (.constWord [false]))
                  (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                    (.consBit true (.tailWord (.tailWord (.var 0)))) (.constWord []))
                  (.constWord [])) (.ok []) [] := by
              simpa using runsWithin_ite
                (t := .ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                  (.consBit true (.tailWord (.tailWord (.var 0)))) (.constWord []))
                hc1 (runsWithin_constWord A ctx _ [])
            cases t1 <;>
              simpa [decSndStep2Term, decSndStep] using
                (runsWithin_ite (t := .var 1) hv1 hin).mono (by omega)
          | false =>
            have hc1 : RunsWithin A 4 ctx ((false :: t1) :: [] :: s :: rest)
                (.eqWord (.headBit (.var 0)) (.constWord [false])) (.ok [true]) [] := by
              simpa using runsWithin_eqWord (runsWithin_headBit hv0)
                (runsWithin_constWord A ctx _ [false])
            cases t1 with
            | nil =>
              have hc2 : RunsWithin A 5 ctx ([false] :: [] :: s :: rest)
                  (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true])) (.ok []) [] := by
                simpa using runsWithin_eqWord (runsWithin_headBit (runsWithin_tailWord hv0))
                  (runsWithin_constWord A ctx _ [true])
              have hin2 : RunsWithin A 7 ctx ([false] :: [] :: s :: rest)
                  (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                    (.consBit true (.tailWord (.tailWord (.var 0)))) (.constWord [])) (.ok []) [] := by
                simpa using runsWithin_ite
                  (t := .consBit true (.tailWord (.tailWord (.var 0))))
                  hc2 (runsWithin_constWord A ctx _ [])
              have hin1 : RunsWithin A 12 ctx ([false] :: [] :: s :: rest)
                  (.ite (.eqWord (.headBit (.var 0)) (.constWord [false]))
                    (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                      (.consBit true (.tailWord (.tailWord (.var 0)))) (.constWord []))
                    (.constWord [])) (.ok []) [] := by
                simpa using runsWithin_ite (e := .constWord []) hc1 hin2
              simpa [decSndStep2Term, decSndStep] using
                (runsWithin_ite (t := .var 1) hv1 hin1).mono (by omega)
            | cons b2 t2 =>
              cases b2 with
              | false =>
                have hc2 : RunsWithin A 5 ctx ((false :: false :: t2) :: [] :: s :: rest)
                    (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true])) (.ok []) [] := by
                  simpa using runsWithin_eqWord (runsWithin_headBit (runsWithin_tailWord hv0))
                    (runsWithin_constWord A ctx _ [true])
                have hin2 : RunsWithin A 7 ctx ((false :: false :: t2) :: [] :: s :: rest)
                    (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                      (.consBit true (.tailWord (.tailWord (.var 0)))) (.constWord [])) (.ok []) [] := by
                  simpa using runsWithin_ite
                    (t := .consBit true (.tailWord (.tailWord (.var 0))))
                    hc2 (runsWithin_constWord A ctx _ [])
                have hin1 : RunsWithin A 12 ctx ((false :: false :: t2) :: [] :: s :: rest)
                    (.ite (.eqWord (.headBit (.var 0)) (.constWord [false]))
                      (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                        (.consBit true (.tailWord (.tailWord (.var 0)))) (.constWord []))
                      (.constWord [])) (.ok []) [] := by
                  simpa using runsWithin_ite (e := .constWord []) hc1 hin2
                simpa [decSndStep2Term, decSndStep] using
                  (runsWithin_ite (t := .var 1) hv1 hin1).mono (by omega)
              | true =>
                have hc2 : RunsWithin A 5 ctx ((false :: true :: t2) :: [] :: s :: rest)
                    (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true])) (.ok [true]) [] := by
                  simpa using runsWithin_eqWord (runsWithin_headBit (runsWithin_tailWord hv0))
                    (runsWithin_constWord A ctx _ [true])
                have hbody := runsWithin_consBit true (runsWithin_tailWord (runsWithin_tailWord hv0))
                have hin2 : RunsWithin A 10 ctx ((false :: true :: t2) :: [] :: s :: rest)
                    (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                      (.consBit true (.tailWord (.tailWord (.var 0)))) (.constWord []))
                    (.ok (true :: t2)) [] := by
                  simpa using runsWithin_ite (e := .constWord []) hc2 hbody
                have hin1 : RunsWithin A 15 ctx ((false :: true :: t2) :: [] :: s :: rest)
                    (.ite (.eqWord (.headBit (.var 0)) (.constWord [false]))
                      (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                        (.consBit true (.tailWord (.tailWord (.var 0)))) (.constWord []))
                      (.constWord [])) (.ok (true :: t2)) [] := by
                  simpa using runsWithin_ite (e := .constWord []) hc1 hin2
                simpa [decSndStep2Term, decSndStep] using
                  (runsWithin_ite (t := .var 1) hv1 hin1).mono (by omega)
    · exact ⟨n + 1, by rw [Function.iterate_succ_apply', ← hpair], by omega⟩
  have hloop := evalIter2_runsWithin (A := A) (ctx := ctx) (env := s :: rest)
    (s₁ := decSndStep1Term) (s₂ := decSndStep2Term) 40
    (fun k a1 a2 => ∃ n, (a1, a2) = Nat.iterate decSndStep n (s, []) ∧ n + k = s.length)
    (fun k a1 a2 ⟨n, hp, hs⟩ => hstep k a1 a2 ⟨n, hp, hs⟩)
    s.length s [] ⟨0, rfl, by omega⟩
  rcases hloop with ⟨fin1, fin2, r, ⟨n, hpair, hsum⟩, heq⟩
  have hn : n = s.length := by omega
  subst hn
  have hfin2 : fin2 = decSndRaw s := by
    unfold decSndRaw; rw [← hpair]
  subst hfin2
  have htot := runsWithin_iter2_oracleFree
    (runsWithin_var A ctx (s :: rest) 0)
    (runsWithin_var A ctx (s :: rest) 0)
    (runsWithin_constWord A ctx (s :: rest) []) ⟨r, heq⟩
  exact htot.mono (by omega)

/-- Exact specification of `decSndTerm` (`O(|s|)` fuel). -/
theorem runsWithin_decSndTerm (A : Oracle) (ctx : Word) (s : Word) (rest : List Word) :
    RunsWithin A (40 * s.length + 6) ctx (s :: rest) decSndTerm (.ok (decSnd s)) [] :=
  runsWithin_tailWord (runsWithin_decSndRawTerm A ctx s rest)

/-- Step 1 of `decFstTerm`: advances `rem` by 2 bits while scanning (`headBit acc2 = [false]`). -/
private def decFstStep1Term : OracleTerm :=
  .ite (.eqWord (.headBit (.var 1)) (.constWord [true]))
    (.var 0)
    (.ite (.eqWord (.headBit (.var 0)) (.constWord [false]))
      (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
        (.var 0)
        (.tailWord (.tailWord (.var 0))))
      (.tailWord (.tailWord (.var 0))))

/-- Step 2 of `decFstTerm`: updates `acc2` according to `decFstStep`. -/
private def decFstStep2Term : OracleTerm :=
  .ite (.eqWord (.headBit (.var 1)) (.constWord [true]))
    (.var 1)
    (.ite (.var 0)
      (.ite (.tailWord (.var 0))
        (.ite (.eqWord (.headBit (.var 0)) (.constWord [false]))
          (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
            (.consBit true (.tailWord (.var 1)))
            (.consBit false (.consBit false (.tailWord (.var 1)))))
          (.consBit false (.consBit true (.tailWord (.var 1)))))
        (.var 1))
      (.var 1))

/-- Oracle-free `OracleTerm` computing `decFst (var 0)`. -/
def decFstTerm : OracleTerm :=
  .call1
    (.tailWord (.iter2 (.var 0) (.var 0) (.constWord [false]) decFstStep1Term decFstStep2Term))
    revTerm

/-- `decFstTerm` is oracle-free. -/
theorem isOracleFree_decFstTerm : decFstTerm.isOracleFree = true := by decide

/-- Length bound on `acc2` during `decFstStep` iteration: `((iterate decFstStep k (s, [false])).2).tail.length ≤ k`. -/
private theorem iterate_decFstStep_len (s : Word) :
    ∀ k : Nat, ((Nat.iterate decFstStep k (s, [false])).2).tail.length ≤ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases hp : Nat.iterate decFstStep k (s, [false]) with ⟨rem, acc⟩
    rw [hp] at ih; dsimp only at ih
    cases acc with
    | nil => simp [decFstStep]
    | cons tg u =>
      simp only [List.tail_cons] at ih
      cases tg with
      | true => simp [decFstStep]; omega
      | false =>
        cases rem with
        | nil => simp [decFstStep]; omega
        | cons b1 t1 =>
          cases t1 with
          | nil => simp [decFstStep]; omega
          | cons b2 t2 =>
            cases b1 <;> cases b2 <;> (simp [decFstStep] at ih ⊢; omega)

/-- Exact specification of `decFstTerm` (`O(|s|)` fuel). -/
theorem runsWithin_decFstTerm (A : Oracle) (ctx : Word) (s : Word) (rest : List Word) :
    RunsWithin A (70 * s.length + 16) ctx (s :: rest) decFstTerm (.ok (decFst s)) [] := by
  have hacc_ne : ∀ n, ∃ tg u, (Nat.iterate decFstStep n (s, [false])).2 = tg :: u := by
    intro n
    induction n with
    | zero => exact ⟨false, [], rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases hp : Nat.iterate decFstStep n (s, [false]) with ⟨rem, acc⟩
      rw [hp] at ih; dsimp only at ih
      rcases ih with ⟨tg, u, rfl⟩
      cases tg with
      | true => exact ⟨true, u, rfl⟩
      | false =>
        cases rem with
        | nil => exact ⟨false, u, rfl⟩
        | cons b1 t1 =>
          cases t1 with
          | nil => cases b1 <;> exact ⟨false, u, rfl⟩
          | cons b2 t2 => cases b1 <;> cases b2 <;> exact ⟨_, _, rfl⟩
  have hloop := evalIter2_runsWithin (A := A) (ctx := ctx) (env := s :: rest)
    (s₁ := decFstStep1Term) (s₂ := decFstStep2Term) 50
    (fun k a1 a2 => ∃ n, (a1, a2) = Nat.iterate decFstStep n (s, [false]) ∧ n + k = s.length)
    (fun k a1 a2 ⟨n, hpair, hsum⟩ => by
      obtain ⟨tg, u, hacc⟩ := hacc_ne n
      rw [← hpair] at hacc; dsimp only at hacc; subst hacc
      refine ⟨(decFstStep (a1, tg :: u)).1, (decFstStep (a1, tg :: u)).2, 20, 28, by omega,
        ?_, ?_, ⟨n + 1, by rw [Function.iterate_succ_apply', ← hpair], by omega⟩⟩
      · have hv0 : RunsWithin A 1 ctx (a1 :: (tg :: u) :: s :: rest) (.var 0) (.ok a1) [] :=
          runsWithin_var A ctx _ 0
        have hv1 : RunsWithin A 1 ctx (a1 :: (tg :: u) :: s :: rest) (.var 1) (.ok (tg :: u)) [] :=
          runsWithin_var A ctx _ 1
        cases tg with
        | true =>
          have hc0 : RunsWithin A 4 ctx (a1 :: (true :: u) :: s :: rest)
              (.eqWord (.headBit (.var 1)) (.constWord [true])) (.ok [true]) [] := by
            simpa using runsWithin_eqWord (runsWithin_headBit hv1)
              (runsWithin_constWord A ctx _ [true])
          simpa [decFstStep1Term, decFstStep] using
            (runsWithin_ite (e := .ite (.eqWord (.headBit (.var 0)) (.constWord [false]))
              (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                (.var 0) (.tailWord (.tailWord (.var 0))))
              (.tailWord (.tailWord (.var 0)))) hc0 hv0).mono (by omega)
        | false =>
          have hc0 : RunsWithin A 4 ctx (a1 :: (false :: u) :: s :: rest)
              (.eqWord (.headBit (.var 1)) (.constWord [true])) (.ok []) [] := by
            simpa using runsWithin_eqWord (runsWithin_headBit hv1)
              (runsWithin_constWord A ctx _ [true])
          cases a1 with
          | nil =>
            have hc1 : RunsWithin A 4 ctx ([] :: (false :: u) :: s :: rest)
                (.eqWord (.headBit (.var 0)) (.constWord [false])) (.ok []) [] := by
              simpa using runsWithin_eqWord (runsWithin_headBit hv0)
                (runsWithin_constWord A ctx _ [false])
            have hin : RunsWithin A 8 ctx ([] :: (false :: u) :: s :: rest)
                (.ite (.eqWord (.headBit (.var 0)) (.constWord [false]))
                  (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                    (.var 0) (.tailWord (.tailWord (.var 0))))
                  (.tailWord (.tailWord (.var 0)))) (.ok []) [] := by
              simpa using runsWithin_ite
                (t := .ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                  (.var 0) (.tailWord (.tailWord (.var 0))))
                hc1 (runsWithin_tailWord (runsWithin_tailWord hv0))
            simpa [decFstStep1Term, decFstStep] using
              (runsWithin_ite (t := .var 0) hc0 hin).mono (by omega)
          | cons b1 t1 =>
            cases b1 with
            | true =>
              have hc1 : RunsWithin A 4 ctx ((true :: t1) :: (false :: u) :: s :: rest)
                  (.eqWord (.headBit (.var 0)) (.constWord [false])) (.ok []) [] := by
                simpa using runsWithin_eqWord (runsWithin_headBit hv0)
                  (runsWithin_constWord A ctx _ [false])
              have hin : RunsWithin A 8 ctx ((true :: t1) :: (false :: u) :: s :: rest)
                  (.ite (.eqWord (.headBit (.var 0)) (.constWord [false]))
                    (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                      (.var 0) (.tailWord (.tailWord (.var 0))))
                    (.tailWord (.tailWord (.var 0)))) (.ok t1.tail) [] := by
                simpa using runsWithin_ite
                  (t := .ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                    (.var 0) (.tailWord (.tailWord (.var 0))))
                  hc1 (runsWithin_tailWord (runsWithin_tailWord hv0))
              cases t1 <;>
                simpa [decFstStep1Term, decFstStep] using
                  (runsWithin_ite (t := .var 0) hc0 hin).mono (by omega)
            | false =>
              have hc1 : RunsWithin A 4 ctx ((false :: t1) :: (false :: u) :: s :: rest)
                  (.eqWord (.headBit (.var 0)) (.constWord [false])) (.ok [true]) [] := by
                simpa using runsWithin_eqWord (runsWithin_headBit hv0)
                  (runsWithin_constWord A ctx _ [false])
              cases t1 with
              | nil =>
                have hc2 : RunsWithin A 5 ctx ([false] :: (false :: u) :: s :: rest)
                    (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true])) (.ok []) [] := by
                  simpa using runsWithin_eqWord (runsWithin_headBit (runsWithin_tailWord hv0))
                    (runsWithin_constWord A ctx _ [true])
                have hin2 : RunsWithin A 9 ctx ([false] :: (false :: u) :: s :: rest)
                    (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                      (.var 0) (.tailWord (.tailWord (.var 0)))) (.ok []) [] := by
                  simpa using runsWithin_ite (t := .var 0) hc2
                    (runsWithin_tailWord (runsWithin_tailWord hv0))
                have hin1 : RunsWithin A 14 ctx ([false] :: (false :: u) :: s :: rest)
                    (.ite (.eqWord (.headBit (.var 0)) (.constWord [false]))
                      (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                        (.var 0) (.tailWord (.tailWord (.var 0))))
                      (.tailWord (.tailWord (.var 0)))) (.ok []) [] := by
                  simpa using runsWithin_ite (e := .tailWord (.tailWord (.var 0))) hc1 hin2
                simpa [decFstStep1Term, decFstStep] using
                  (runsWithin_ite (t := .var 0) hc0 hin1).mono (by omega)
              | cons b2 t2 =>
                cases b2 with
                | false =>
                  have hc2 : RunsWithin A 5 ctx ((false :: false :: t2) :: (false :: u) :: s :: rest)
                      (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true])) (.ok []) [] := by
                    simpa using runsWithin_eqWord (runsWithin_headBit (runsWithin_tailWord hv0))
                      (runsWithin_constWord A ctx _ [true])
                  have hin2 : RunsWithin A 9 ctx ((false :: false :: t2) :: (false :: u) :: s :: rest)
                      (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                        (.var 0) (.tailWord (.tailWord (.var 0)))) (.ok t2) [] := by
                    simpa using runsWithin_ite (t := .var 0) hc2
                      (runsWithin_tailWord (runsWithin_tailWord hv0))
                  have hin1 : RunsWithin A 14 ctx ((false :: false :: t2) :: (false :: u) :: s :: rest)
                      (.ite (.eqWord (.headBit (.var 0)) (.constWord [false]))
                        (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                          (.var 0) (.tailWord (.tailWord (.var 0))))
                        (.tailWord (.tailWord (.var 0)))) (.ok t2) [] := by
                    simpa using runsWithin_ite (e := .tailWord (.tailWord (.var 0))) hc1 hin2
                  simpa [decFstStep1Term, decFstStep] using
                    (runsWithin_ite (t := .var 0) hc0 hin1).mono (by omega)
                | true =>
                  have hc2 : RunsWithin A 5 ctx ((false :: true :: t2) :: (false :: u) :: s :: rest)
                      (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                      (.ok [true]) [] := by
                    simpa using runsWithin_eqWord (runsWithin_headBit (runsWithin_tailWord hv0))
                      (runsWithin_constWord A ctx _ [true])
                  have hin2 : RunsWithin A 7 ctx ((false :: true :: t2) :: (false :: u) :: s :: rest)
                      (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                        (.var 0) (.tailWord (.tailWord (.var 0))))
                      (.ok (false :: true :: t2)) [] := by
                    simpa using runsWithin_ite (e := .tailWord (.tailWord (.var 0))) hc2 hv0
                  have hin1 : RunsWithin A 12 ctx ((false :: true :: t2) :: (false :: u) :: s :: rest)
                      (.ite (.eqWord (.headBit (.var 0)) (.constWord [false]))
                        (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                          (.var 0) (.tailWord (.tailWord (.var 0))))
                        (.tailWord (.tailWord (.var 0))))
                      (.ok (false :: true :: t2)) [] := by
                    simpa using runsWithin_ite (e := .tailWord (.tailWord (.var 0))) hc1 hin2
                  simpa [decFstStep1Term, decFstStep] using
                    (runsWithin_ite (t := .var 0) hc0 hin1).mono (by omega)
      · have hv0 : RunsWithin A 1 ctx (a1 :: (tg :: u) :: s :: rest) (.var 0) (.ok a1) [] :=
          runsWithin_var A ctx _ 0
        have hv1 : RunsWithin A 1 ctx (a1 :: (tg :: u) :: s :: rest) (.var 1) (.ok (tg :: u)) [] :=
          runsWithin_var A ctx _ 1
        cases tg with
        | true =>
          have hc0 : RunsWithin A 4 ctx (a1 :: (true :: u) :: s :: rest)
              (.eqWord (.headBit (.var 1)) (.constWord [true])) (.ok [true]) [] := by
            simpa using runsWithin_eqWord (runsWithin_headBit hv1)
              (runsWithin_constWord A ctx _ [true])
          simpa [decFstStep2Term, decFstStep] using
            (runsWithin_ite (e := .ite (.var 0)
              (.ite (.tailWord (.var 0))
                (.ite (.eqWord (.headBit (.var 0)) (.constWord [false]))
                  (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                    (.consBit true (.tailWord (.var 1)))
                    (.consBit false (.consBit false (.tailWord (.var 1)))))
                  (.consBit false (.consBit true (.tailWord (.var 1)))))
                (.var 1))
              (.var 1)) hc0 hv1).mono (by omega)
        | false =>
          have hc0 : RunsWithin A 4 ctx (a1 :: (false :: u) :: s :: rest)
              (.eqWord (.headBit (.var 1)) (.constWord [true])) (.ok []) [] := by
            simpa using runsWithin_eqWord (runsWithin_headBit hv1)
              (runsWithin_constWord A ctx _ [true])
          cases a1 with
          | nil =>
            have hin := runsWithin_ite (t := .ite (.tailWord (.var 0))
              (.ite (.eqWord (.headBit (.var 0)) (.constWord [false]))
                (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                  (.consBit true (.tailWord (.var 1)))
                  (.consBit false (.consBit false (.tailWord (.var 1)))))
                (.consBit false (.consBit true (.tailWord (.var 1)))))
              (.var 1)) hv0 hv1
            simpa [decFstStep2Term, decFstStep] using
              (runsWithin_ite (t := .var 1) hc0 hin).mono (by omega)
          | cons b1 t1 =>
            have ht0 := runsWithin_tailWord hv0
            cases t1 with
            | nil =>
              have hin2 := runsWithin_ite (t := .ite (.eqWord (.headBit (.var 0)) (.constWord [false]))
                (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                  (.consBit true (.tailWord (.var 1)))
                  (.consBit false (.consBit false (.tailWord (.var 1)))))
                (.consBit false (.consBit true (.tailWord (.var 1))))) ht0 hv1
              have hin1 := runsWithin_ite (e := .var 1) hv0 hin2
              cases b1 <;>
                simpa [decFstStep2Term, decFstStep] using
                  (runsWithin_ite (t := .var 1) hc0 hin1).mono (by omega)
            | cons b2 t2 =>
              cases b1 with
              | true =>
                have hc1 : RunsWithin A 4 ctx ((true :: b2 :: t2) :: (false :: u) :: s :: rest)
                    (.eqWord (.headBit (.var 0)) (.constWord [false])) (.ok []) [] := by
                  simpa using runsWithin_eqWord (runsWithin_headBit hv0)
                    (runsWithin_constWord A ctx _ [false])
                have hbody := runsWithin_consBit false (runsWithin_consBit true (runsWithin_tailWord hv1))
                have hin3 : RunsWithin A 9 ctx ((true :: b2 :: t2) :: (false :: u) :: s :: rest)
                    (.ite (.eqWord (.headBit (.var 0)) (.constWord [false]))
                      (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                        (.consBit true (.tailWord (.var 1)))
                        (.consBit false (.consBit false (.tailWord (.var 1)))))
                      (.consBit false (.consBit true (.tailWord (.var 1)))))
                    (.ok (false :: true :: u)) [] := by
                  simpa using runsWithin_ite
                    (t := .ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                      (.consBit true (.tailWord (.var 1)))
                      (.consBit false (.consBit false (.tailWord (.var 1))))) hc1 hbody
                have hin2 := runsWithin_ite (e := .var 1) ht0 hin3
                have hin1 := runsWithin_ite (e := .var 1) hv0 hin2
                simpa [decFstStep2Term, decFstStep] using
                  (runsWithin_ite (t := .var 1) hc0 hin1).mono (by omega)
              | false =>
                have hc1 : RunsWithin A 4 ctx ((false :: b2 :: t2) :: (false :: u) :: s :: rest)
                    (.eqWord (.headBit (.var 0)) (.constWord [false])) (.ok [true]) [] := by
                  simpa using runsWithin_eqWord (runsWithin_headBit hv0)
                    (runsWithin_constWord A ctx _ [false])
                cases b2 with
                | false =>
                  have hc2 : RunsWithin A 5 ctx ((false :: false :: t2) :: (false :: u) :: s :: rest)
                      (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true])) (.ok []) [] := by
                    simpa using runsWithin_eqWord (runsWithin_headBit ht0)
                      (runsWithin_constWord A ctx _ [true])
                  have hbody :=
                    runsWithin_consBit false (runsWithin_consBit false (runsWithin_tailWord hv1))
                  have hin4 : RunsWithin A 10 ctx ((false :: false :: t2) :: (false :: u) :: s :: rest)
                      (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                        (.consBit true (.tailWord (.var 1)))
                        (.consBit false (.consBit false (.tailWord (.var 1)))))
                      (.ok (false :: false :: u)) [] := by
                    simpa using runsWithin_ite (t := .consBit true (.tailWord (.var 1))) hc2 hbody
                  have hin3 :=
                    runsWithin_ite (e := .consBit false (.consBit true (.tailWord (.var 1)))) hc1 hin4
                  have hin2 := runsWithin_ite (e := .var 1) ht0 hin3
                  have hin1 := runsWithin_ite (e := .var 1) hv0 hin2
                  simpa [decFstStep2Term, decFstStep] using
                    (runsWithin_ite (t := .var 1) hc0 hin1).mono (by omega)
                | true =>
                  have hc2 : RunsWithin A 5 ctx ((false :: true :: t2) :: (false :: u) :: s :: rest)
                      (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                      (.ok [true]) [] := by
                    simpa using runsWithin_eqWord (runsWithin_headBit ht0)
                      (runsWithin_constWord A ctx _ [true])
                  have hbody := runsWithin_consBit true (runsWithin_tailWord hv1)
                  have hin4 : RunsWithin A 9 ctx ((false :: true :: t2) :: (false :: u) :: s :: rest)
                      (.ite (.eqWord (.headBit (.tailWord (.var 0))) (.constWord [true]))
                        (.consBit true (.tailWord (.var 1)))
                        (.consBit false (.consBit false (.tailWord (.var 1)))))
                      (.ok (true :: u)) [] := by
                    simpa using runsWithin_ite
                      (e := .consBit false (.consBit false (.tailWord (.var 1)))) hc2 hbody
                  have hin3 :=
                    runsWithin_ite (e := .consBit false (.consBit true (.tailWord (.var 1)))) hc1 hin4
                  have hin2 := runsWithin_ite (e := .var 1) ht0 hin3
                  have hin1 := runsWithin_ite (e := .var 1) hv0 hin2
                  simpa [decFstStep2Term, decFstStep] using
                    (runsWithin_ite (t := .var 1) hc0 hin1).mono (by omega))
    s.length s [false] ⟨0, rfl, by omega⟩
  rcases hloop with ⟨fin1, fin2, r, ⟨n, hpair, hsum⟩, heq⟩
  have hn : n = s.length := by omega
  subst hn
  have hfin2 : fin2 = (Nat.iterate decFstStep s.length (s, [false])).2 := by rw [← hpair]
  subst hfin2
  have hiter := runsWithin_iter2_oracleFree
    (runsWithin_var A ctx (s :: rest) 0)
    (runsWithin_var A ctx (s :: rest) 0)
    (runsWithin_constWord A ctx (s :: rest) [false]) ⟨r, heq⟩
  have htl := runsWithin_tailWord hiter
  have hrev := runsWithin_revTerm A ctx ((Nat.iterate decFstStep s.length (s, [false])).2).tail [[]]
  have hlen := iterate_decFstStep_len s s.length
  have htot := runsWithin_call1 htl hrev
  simpa [decFstTerm, decFst] using htot.mono (by omega)

/-- Oracle-free `OracleTerm` testing whether `var 0` is a prefix of `var 1` (`pref <+: target`). -/
def isPrefixTerm : OracleTerm :=
  .iter2 (.var 0) (.var 0) (.consBit true (.var 1))
    (.tailWord (.var 0))
    (.ite (.var 1)
      (.ite (.tailWord (.var 1))
        (.ite (.eqWord (.headBit (.var 0)) (.headBit (.tailWord (.var 1))))
          (.consBit true (.tailWord (.tailWord (.var 1))))
          (.constWord []))
        (.constWord []))
      (.constWord []))

/-- `isPrefixTerm` is oracle-free. -/
theorem isOracleFree_isPrefixTerm : isPrefixTerm.isOracleFree = true := by decide

/-- Exact specification of `isPrefixTerm`: returns a non-empty word iff `pref <+: target`. -/
theorem runsWithin_isPrefixTerm (A : Oracle) (ctx : Word) (pref target : Word) (rest : List Word) :
    ∃ out : Word,
      RunsWithin A (20 * pref.length + 6) ctx (pref :: target :: rest) isPrefixTerm (.ok out) [] ∧
      (!out.isEmpty ↔ pref <+: target) := by
  let s₁ : OracleTerm := .tailWord (.var 0)
  let s₂ : OracleTerm :=
    .ite (.var 1)
      (.ite (.tailWord (.var 1))
        (.ite (.eqWord (.headBit (.var 0)) (.headBit (.tailWord (.var 1))))
          (.consBit true (.tailWord (.tailWord (.var 1))))
          (.constWord []))
        (.constWord []))
      (.constWord [])
  have hloop := evalIter2_runsWithin (A := A) (ctx := ctx) (env := pref :: target :: rest)
    (s₁ := s₁) (s₂ := s₂) 20
    (fun k a1 a2 => a1.length = k ∧
      ((a2 = [] ∧ ¬ (pref <+: target)) ∨
        (∃ t, a2 = true :: t ∧ (a1 <+: t ↔ pref <+: target))))
    (fun k a1 a2 ⟨hlen, hinv⟩ => by
      cases a1 with
      | nil => simp at hlen
      | cons b bs =>
        simp only [List.length_cons] at hlen
        have hv0 : RunsWithin A 1 ctx ((b :: bs) :: a2 :: pref :: target :: rest)
            (.var 0) (.ok (b :: bs)) [] := runsWithin_var A ctx _ 0
        have hv1 : RunsWithin A 1 ctx ((b :: bs) :: a2 :: pref :: target :: rest)
            (.var 1) (.ok a2) [] := runsWithin_var A ctx _ 1
        cases a2 with
        | nil =>
          refine ⟨bs, [], 2, 4, by omega, runsWithin_tailWord hv0, ?_, ?_⟩
          · simpa [s₂] using (runsWithin_ite (t := .ite (.tailWord (.var 1))
              (.ite (.eqWord (.headBit (.var 0)) (.headBit (.tailWord (.var 1))))
                (.consBit true (.tailWord (.tailWord (.var 1)))) (.constWord []))
              (.constWord [])) hv1 (runsWithin_constWord A ctx _ [])).mono (by omega)
          · rcases hinv with ⟨_, hnot⟩ | ⟨_, h, _⟩
            · exact ⟨by omega, Or.inl ⟨rfl, hnot⟩⟩
            · cases h
        | cons tg t =>
          rcases hinv with ⟨h, _⟩ | ⟨t', ht', hiff⟩
          · cases h
          · cases ht'
            cases t with
            | nil =>
              refine ⟨bs, [], 2, 10, by omega, runsWithin_tailWord hv0, ?_, ?_⟩
              · have hin := runsWithin_ite
                  (t := .ite (.eqWord (.headBit (.var 0)) (.headBit (.tailWord (.var 1))))
                    (.consBit true (.tailWord (.tailWord (.var 1)))) (.constWord []))
                  (runsWithin_tailWord hv1) (runsWithin_constWord A ctx _ [])
                simpa [s₂] using (runsWithin_ite (e := .constWord []) hv1 hin).mono (by omega)
              · exact ⟨by omega, Or.inl ⟨rfl, fun hp => by
                  have := hiff.mpr hp; simp at this⟩⟩
            | cons c cs =>
              by_cases hbc : b = c
              · subst hbc
                refine ⟨bs, true :: cs, 2, 16, by omega, runsWithin_tailWord hv0, ?_, ?_⟩
                · have hc : RunsWithin A 6 ctx ((b :: bs) :: (true :: b :: cs) :: pref :: target :: rest)
                      (.eqWord (.headBit (.var 0)) (.headBit (.tailWord (.var 1))))
                      (.ok [true]) [] := by
                    simpa using runsWithin_eqWord (runsWithin_headBit hv0)
                      (runsWithin_headBit (runsWithin_tailWord hv1))
                  have hbody := runsWithin_consBit true (runsWithin_tailWord (runsWithin_tailWord hv1))
                  have hin2 : RunsWithin A 11 ctx ((b :: bs) :: (true :: b :: cs) :: pref :: target :: rest)
                      (.ite (.eqWord (.headBit (.var 0)) (.headBit (.tailWord (.var 1))))
                        (.consBit true (.tailWord (.tailWord (.var 1)))) (.constWord []))
                      (.ok (true :: cs)) [] := by
                    simpa using runsWithin_ite (e := .constWord []) hc hbody
                  have hin1 := runsWithin_ite (e := .constWord []) (runsWithin_tailWord hv1) hin2
                  simpa [s₂] using (runsWithin_ite (e := .constWord []) hv1 hin1).mono (by omega)
                · exact ⟨by omega, Or.inr ⟨cs, rfl, by
                    simpa [List.cons_prefix_cons] using hiff⟩⟩
              · refine ⟨bs, [], 2, 14, by omega, runsWithin_tailWord hv0, ?_, ?_⟩
                · have hbeq : ([b] == [c]) = false := beq_false_of_ne (fun h => hbc (List.cons.inj h).1)
                  have hc : RunsWithin A 6 ctx ((b :: bs) :: (true :: c :: cs) :: pref :: target :: rest)
                      (.eqWord (.headBit (.var 0)) (.headBit (.tailWord (.var 1))))
                      (.ok []) [] := by
                    simpa [hbeq] using runsWithin_eqWord (runsWithin_headBit hv0)
                      (runsWithin_headBit (runsWithin_tailWord hv1))
                  have hin2 : RunsWithin A 8 ctx ((b :: bs) :: (true :: c :: cs) :: pref :: target :: rest)
                      (.ite (.eqWord (.headBit (.var 0)) (.headBit (.tailWord (.var 1))))
                        (.consBit true (.tailWord (.tailWord (.var 1)))) (.constWord []))
                      (.ok []) [] := by
                    simpa using runsWithin_ite
                      (t := .consBit true (.tailWord (.tailWord (.var 1))))
                      hc (runsWithin_constWord A ctx _ [])
                  have hin1 := runsWithin_ite (e := .constWord []) (runsWithin_tailWord hv1) hin2
                  simpa [s₂] using (runsWithin_ite (e := .constWord []) hv1 hin1).mono (by omega)
                · exact ⟨by omega, Or.inl ⟨rfl, fun hp => by
                    have hpre := hiff.mpr hp
                    rw [List.cons_prefix_cons] at hpre
                    exact hbc hpre.1⟩⟩)
    pref.length pref (true :: target) ⟨rfl, Or.inr ⟨target, rfl, Iff.rfl⟩⟩
  rcases hloop with ⟨fin1, fin2, r, ⟨h0, hinv⟩, heq⟩
  have hnil : fin1 = [] := List.eq_nil_of_length_eq_zero h0
  subst hnil
  have hinit2 := runsWithin_consBit true (runsWithin_var A ctx (pref :: target :: rest) 1)
  have htot := runsWithin_iter2_oracleFree
    (runsWithin_var A ctx (pref :: target :: rest) 0)
    (runsWithin_var A ctx (pref :: target :: rest) 0) hinit2 ⟨r, heq⟩
  refine ⟨fin2, htot.mono (by omega), ?_⟩
  rcases hinv with ⟨rfl, hnot⟩ | ⟨t, rfl, hiff⟩
  · simp [hnot]
  · simp [← hiff]

/-- Oracle-free `OracleTerm` checking `|var 0| ≤ |var 1|` (returns `[true]` iff `u.length ≤ b.length`). -/
def checkLenLeTerm : OracleTerm :=
  .eqWord (.iter2 (.var 1) (.var 0) (.var 0) (.tailWord (.var 0)) (.tailWord (.var 1)))
    (.constWord [])

/-- Oracle-free `OracleTerm` checking `|var 0| = |var 1|` (both `≤` directions). -/
def checkLenEqTerm : OracleTerm :=
  .ite checkLenLeTerm (.call2 (.var 1) (.var 0) checkLenLeTerm) (.constWord [])

/-- `checkLenLeTerm` and `checkLenEqTerm` are oracle-free. -/
theorem isOracleFree_checkLenTerms :
    checkLenLeTerm.isOracleFree = true ∧ checkLenEqTerm.isOracleFree = true := by decide

/-- Exact specification of `checkLenLeTerm`: returns `[true]` iff `u.length ≤ b.length`. -/
theorem runsWithin_checkLenLeTerm (A : Oracle) (ctx : Word) (u b : Word) (rest : List Word) :
    RunsWithin A (6 * b.length + 10) ctx (u :: b :: rest) checkLenLeTerm
      (.ok (if u.length ≤ b.length then [true] else [])) [] := by
  have htail_len : ∀ k (w : Word), (Nat.iterate List.tail k w).length = w.length - k := by
    intro k
    induction k with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      rw [Function.iterate_succ_apply, ih]
      cases w with
      | nil => simp
      | cons _ _ => simp
  have hloop := evalIter2_runsWithin (A := A) (ctx := ctx) (env := u :: b :: rest)
    (s₁ := .tailWord (.var 0)) (s₂ := .tailWord (.var 1)) 6
    (fun k a1 a2 => ∃ n, a1 = Nat.iterate List.tail n u ∧ a2 = Nat.iterate List.tail n u ∧
      n + k = b.length)
    (fun k a1 a2 ⟨n, h1, h2, hs⟩ =>
      ⟨a1.tail, a2.tail, 2, 2, by omega,
        runsWithin_tailWord (runsWithin_var A ctx _ 0),
        runsWithin_tailWord (runsWithin_var A ctx _ 1),
        ⟨n + 1, by rw [Function.iterate_succ_apply', ← h1],
          by rw [Function.iterate_succ_apply', ← h2], by omega⟩⟩)
    b.length u u ⟨0, rfl, rfl, by omega⟩
  rcases hloop with ⟨_, fin2, r, ⟨n, _, h2, hs⟩, heq⟩
  have hn : n = b.length := by omega
  subst hn
  have hiter := runsWithin_iter2_oracleFree
    (runsWithin_var A ctx (u :: b :: rest) 1)
    (runsWithin_var A ctx (u :: b :: rest) 0)
    (runsWithin_var A ctx (u :: b :: rest) 0) ⟨r, heq⟩
  have heqW := runsWithin_eqWord hiter (runsWithin_constWord A ctx (u :: b :: rest) [])
  have hnil_iff : (fin2 == []) = decide (u.length ≤ b.length) := by
    rw [h2]
    have hl := htail_len b.length u
    cases h : Nat.iterate List.tail b.length u with
    | nil =>
      rw [h] at hl; simp at hl
      have : u.length ≤ b.length := by omega
      simp [this]
    | cons _ _ =>
      rw [h] at hl; simp at hl
      have : ¬ (u.length ≤ b.length) := by omega
      simp [this]
  have hfin : (if (fin2 == []) = true then ([true] : Word) else []) =
      (if u.length ≤ b.length then [true] else []) := by
    rw [hnil_iff]; split_ifs <;> simp_all
  rw [hfin] at heqW
  exact heqW.mono (by omega)

/-- Exact specification of `checkLenEqTerm`: returns `[true]` iff `u.length = b.length`. -/
theorem runsWithin_checkLenEqTerm (A : Oracle) (ctx : Word) (u b : Word) (rest : List Word) :
    RunsWithin A (6 * u.length + 6 * b.length + 26) ctx (u :: b :: rest) checkLenEqTerm
      (.ok (if u.length = b.length then [true] else [])) [] := by
  have h1 := runsWithin_checkLenLeTerm A ctx u b rest
  by_cases hle1 : u.length ≤ b.length
  · simp only [hle1, ite_true] at h1
    have h2 := runsWithin_call2 (runsWithin_var A ctx (u :: b :: rest) 1)
      (runsWithin_var A ctx (u :: b :: rest) 0) (runsWithin_checkLenLeTerm A ctx b u [])
    have htot := runsWithin_ite (e := .constWord []) h1 h2
    have hcond : (if b.length ≤ u.length then ([true] : Word) else []) =
        (if u.length = b.length then [true] else []) := by
      split_ifs <;> first | rfl | omega
    rw [hcond] at htot
    simpa [checkLenEqTerm] using htot.mono (by omega)
  · simp only [hle1, ite_false] at h1
    have htot := runsWithin_ite (t := .call2 (.var 1) (.var 0) checkLenLeTerm) h1
      (runsWithin_constWord A ctx (u :: b :: rest) [])
    have hne : u.length ≠ b.length := by omega
    simpa [checkLenEqTerm, hne] using htot.mono (by omega)

/-- Oracle-free `OracleTerm` multiplying unary lengths: given `[u, v]`, returns
`List.replicate (u.length * v.length) true`. -/
def mulUnaryTerm : OracleTerm :=
  .iter2 (.var 0) (.constWord []) (.constWord [])
    (.constWord [])
    (.call2 (.var 3) (.var 1) appendTerm)

/-- `mulUnaryTerm` is oracle-free. -/
theorem isOracleFree_mulUnaryTerm : mulUnaryTerm.isOracleFree = true := by decide

/-- Exact specification of `mulUnaryTerm`: returns `List.replicate (u.length * v.length) true`
when `v = List.replicate m true`. -/
theorem runsWithin_mulUnaryTerm (A : Oracle) (ctx : Word) (u : Word) (m : Nat) (rest : List Word) :
    RunsWithin A (u.length * (24 * m + 20) + 6) ctx (u :: List.replicate m true :: rest)
      mulUnaryTerm (.ok (List.replicate (u.length * m) true)) [] := by
  have hloop := evalIter2_runsWithin (A := A) (ctx := ctx)
    (env := u :: List.replicate m true :: rest)
    (s₁ := .constWord []) (s₂ := .call2 (.var 3) (.var 1) appendTerm) (24 * m + 20)
    (fun k _ a2 => ∃ n, a2 = List.replicate (n * m) true ∧ n + k = u.length)
    (fun k a1 a2 ⟨n, ha2, hs⟩ => by
      refine ⟨[], List.replicate ((n + 1) * m) true, 1, 24 * m + 18, by omega,
        runsWithin_constWord A ctx _ [], ?_, ⟨n + 1, rfl, by omega⟩⟩
      have happ := runsWithin_appendTerm A ctx (List.replicate m true) a2 []
      have hcall := runsWithin_call2
        (runsWithin_var A ctx (a1 :: a2 :: u :: List.replicate m true :: rest) 3)
        (runsWithin_var A ctx (a1 :: a2 :: u :: List.replicate m true :: rest) 1) happ
      have hrep : List.replicate m true ++ a2 = List.replicate ((n + 1) * m) true := by
        rw [ha2, ← List.replicate_add]; congr 1; rw [Nat.succ_mul]; omega
      rw [hrep] at hcall
      simpa using hcall.mono (by simp only [List.length_replicate]; omega))
    u.length [] [] ⟨0, by simp, by omega⟩
  rcases hloop with ⟨_, fin2, r, ⟨n, ha2, hs⟩, heq⟩
  have hn : n = u.length := by omega
  subst hn; subst ha2
  have htot := runsWithin_iter2_oracleFree
    (runsWithin_var A ctx (u :: List.replicate m true :: rest) 0)
    (runsWithin_constWord A ctx _ [])
    (runsWithin_constWord A ctx _ []) ⟨r, heq⟩
  simpa [mulUnaryTerm, List.length_replicate] using htot.mono (by omega)

/-- Oracle-free `OracleTerm` turning any word `var 0` into `List.replicate (|var 0| + 1) true`. -/
def succUnaryTerm : OracleTerm :=
  .iter2 (.var 0) (.constWord []) (.constWord [true])
    (.constWord []) (.consBit true (.var 1))

/-- Exact specification of `succUnaryTerm`. -/
theorem runsWithin_succUnaryTerm (A : Oracle) (ctx : Word) (x : Word) (rest : List Word) :
    RunsWithin A (6 * x.length + 6) ctx (x :: rest) succUnaryTerm
      (.ok (List.replicate (x.length + 1) true)) [] := by
  have hloop := evalIter2_runsWithin (A := A) (ctx := ctx) (env := x :: rest)
    (s₁ := .constWord []) (s₂ := .consBit true (.var 1)) 6
    (fun k _ a2 => ∃ n, a2 = List.replicate (n + 1) true ∧ n + k = x.length)
    (fun k a1 a2 ⟨n, ha2, hs⟩ =>
      ⟨[], List.replicate (n + 2) true, 1, 2, by omega,
        runsWithin_constWord A ctx _ [],
        by
          have hv := runsWithin_consBit true (runsWithin_var A ctx (a1 :: a2 :: x :: rest) 1)
          simpa [ha2, List.replicate_succ] using hv,
        ⟨n + 1, rfl, by omega⟩⟩)
    x.length [] [true] ⟨0, rfl, by omega⟩
  rcases hloop with ⟨_, fin2, r, ⟨n, ha2, hs⟩, heq⟩
  have hn : n = x.length := by omega
  subst hn; subst ha2
  have htot := runsWithin_iter2_oracleFree
    (runsWithin_var A ctx (x :: rest) 0)
    (runsWithin_constWord A ctx _ [])
    (runsWithin_constWord A ctx _ [true]) ⟨r, heq⟩
  exact htot.mono (by omega)

/-- Oracle-free `OracleTerm` computing `List.replicate ((|var 0| + 1)^d) true` by recursion on `d`. -/
def powUnaryTerm : Nat → OracleTerm
  | 0 => .constWord [true]
  | d + 1 => .call2 succUnaryTerm (powUnaryTerm d) mulUnaryTerm

/-- Oracle-free `OracleTerm` computing `List.replicate (c * (|var 0| + 1)^d) true`. -/
def polyUnaryTerm (c d : Nat) : OracleTerm :=
  .call2 (.constWord (List.replicate c true)) (powUnaryTerm d) mulUnaryTerm

/-- `succUnaryTerm`, `powUnaryTerm`, and `polyUnaryTerm` are oracle-free. -/
theorem isOracleFree_polyUnaryTerm (c d : Nat) : (polyUnaryTerm c d).isOracleFree = true := by
  have hp : ∀ k, (powUnaryTerm k).isOracleFree = true := by
    intro k; induction k with
    | zero => decide
    | succ k ih =>
      simp only [powUnaryTerm, OracleTerm.isOracleFree, ih, isOracleFree_mulUnaryTerm]
      decide
  simp [polyUnaryTerm, OracleTerm.isOracleFree, hp d, isOracleFree_mulUnaryTerm]

/-- Polynomial fuel bound for `powUnaryTerm d`: runs in `C_d * (|x| + 1)^(d + 1)` fuel. -/
theorem runsWithin_powUnaryTerm (d : Nat) :
    ∃ C : Nat, ∀ (A : Oracle) (ctx x : Word) (rest : List Word),
      RunsWithin A (C * (x.length + 1) ^ (d + 1)) ctx (x :: rest) (powUnaryTerm d)
        (.ok (List.replicate ((x.length + 1) ^ d) true)) [] := by
  induction d with
  | zero =>
    refine ⟨2, fun A ctx x rest => ?_⟩
    exact (runsWithin_constWord A ctx (x :: rest) [true]).mono (by simp; omega)
  | succ d ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨C + 60, fun A ctx x rest => ?_⟩
    have hs := runsWithin_succUnaryTerm A ctx x rest
    have hp := hC A ctx x rest
    have hm := runsWithin_mulUnaryTerm A ctx (List.replicate (x.length + 1) true)
      ((x.length + 1) ^ d) []
    have hcall := runsWithin_call2 hs hp hm
    have hrep : List.replicate ((List.replicate (x.length + 1) true).length * (x.length + 1) ^ d) true =
        List.replicate ((x.length + 1) ^ (d + 1)) true := by
      simp [pow_succ']
    rw [hrep] at hcall
    have h1 : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow d _ (Nat.succ_pos _)
    have h2 : (x.length + 1) ^ (d + 1) ≤ (x.length + 1) ^ (d + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : (x.length + 1) ^ (d + 2) = (x.length + 1) * (x.length + 1) ^ (d + 1) := by
      rw [pow_succ']
    have h4 : (x.length + 1) ^ (d + 1) = (x.length + 1) * (x.length + 1) ^ d := by
      rw [pow_succ']
    have hbd : (6 * x.length + 6) + C * (x.length + 1) ^ (d + 1) +
        ((List.replicate (x.length + 1) true).length * (24 * (x.length + 1) ^ d + 20) + 6) + 1 ≤
        (C + 60) * (x.length + 1) ^ (d + 2) := by
      simp only [List.length_replicate]
      nlinarith
    simpa [powUnaryTerm] using hcall.mono hbd

/-- Polynomial fuel bound for `polyUnaryTerm c d`. -/
theorem runsWithin_polyUnaryTerm (c d : Nat) :
    ∃ C : Nat, ∀ (A : Oracle) (ctx x : Word) (rest : List Word),
      RunsWithin A (C * (x.length + 1) ^ (d + 1)) ctx (x :: rest) (polyUnaryTerm c d)
        (.ok (List.replicate (c * (x.length + 1) ^ d) true)) [] := by
  obtain ⟨Cp, hCp⟩ := runsWithin_powUnaryTerm d
  refine ⟨Cp + 24 * c + 25 * c + 20, fun A ctx x rest => ?_⟩
  have hc := runsWithin_constWord A ctx (x :: rest) (List.replicate c true)
  have hp := hCp A ctx x rest
  have hm := runsWithin_mulUnaryTerm A ctx (List.replicate c true) ((x.length + 1) ^ d) []
  have hcall := runsWithin_call2 hc hp hm
  simp only [List.length_replicate] at hcall
  have h1 : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow d _ (Nat.succ_pos _)
  have h2 : (x.length + 1) ^ d ≤ (x.length + 1) ^ (d + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hbd : 1 + Cp * (x.length + 1) ^ (d + 1) + (c * (24 * (x.length + 1) ^ d + 20) + 6) + 1 ≤
      (Cp + 24 * c + 25 * c + 20) * (x.length + 1) ^ (d + 1) := by nlinarith
  simpa [polyUnaryTerm] using hcall.mono hbd

/-! ### Finite Oracle Table Codec (`encodeTable`, `tableLookup`, `TableConsistent`) -/

/-- Canonical self-delimiting binary encoding of a finite query-answer table `List (Word × Bool)`. -/
def encodeTable : List (Word × Bool) → Word
  | [] => []
  | (q, b) :: rest => encPair (b :: q) (encodeTable rest)

/-- `encodeTable` distributes over list concatenation `++`! -/
theorem encodeTable_append : ∀ T₁ T₂ : List (Word × Bool),
    encodeTable (T₁ ++ T₂) = encodeTable T₁ ++ encodeTable T₂
  | [], _ => rfl
  | (q, b) :: rest, T₂ => by
    simp [encodeTable, encPair, encodeTable_append rest T₂, List.append_assoc]

/-- Exact length bound on `encodeTable T` when every key has length `≤ L`. -/
theorem encodeTable_length_le : ∀ (T : List (Word × Bool)) (L : Nat),
    (∀ p ∈ T, p.1.length ≤ L) → (encodeTable T).length ≤ T.length * (2 * L + 4)
  | [], _, _ => by simp [encodeTable]
  | (q, b) :: rest, L, h => by
    have hq : q.length ≤ L := h (q, b) (by simp)
    have hr := encodeTable_length_le rest L (fun p hp => h p (by simp [hp]))
    simp only [encodeTable, encPair_length, List.length_cons]
    have hmul : (rest.length + 1) * (2 * L + 4) = rest.length * (2 * L + 4) + (2 * L + 4) :=
      Nat.succ_mul rest.length (2 * L + 4)
    omega

/-- First-match lookup in a query-answer list `T : List (Word × Bool)`. -/
def tableLookup : List (Word × Bool) → Word → Option Bool
  | [], _ => none
  | (q', b) :: rest, q => if q' == q then some b else tableLookup rest q

/-- A table `T : List (Word × Bool)` is *consistent* iff no query string appears with conflicting
Boolean values. -/
def TableConsistent (T : List (Word × Bool)) : Prop :=
  ∀ p₁ ∈ T, ∀ p₂ ∈ T, p₁.1 = p₂.1 → p₁.2 = p₂.2

/-- A table `T` is consistent iff every entry `(q, b) ∈ T` matches `tableLookup T q = some b`. -/
theorem tableConsistent_iff_lookup (T : List (Word × Bool)) :
    TableConsistent T ↔ ∀ p ∈ T, tableLookup T p.1 = some p.2 := by
  constructor
  · intro hcons p hp
    induction T with
    | nil => cases hp
    | cons hd tl ih =>
      rcases hd with ⟨q', b'⟩
      simp only [tableLookup]
      by_cases heq : q' = p.1
      · simp only [heq, beq_self_eq_true, ite_true, Option.some.injEq]
        exact hcons (q', b') (by simp) p hp heq
      · have hbeq : (q' == p.1) = false := beq_false_of_ne heq
        simp only [hbeq, Bool.false_eq_true, ite_false]
        rcases List.mem_cons.mp hp with rfl | htl
        · exact absurd rfl heq
        · exact ih (fun p₁ h1 p₂ h2 => hcons p₁ (by simp [h1]) p₂ (by simp [h2])) htl
  · intro hlu p₁ h1 p₂ h2 heq
    have e1 := hlu p₁ h1
    have e2 := hlu p₂ h2
    rw [heq] at e1
    exact Option.some.inj (e1.symm.trans e2)

/-- Conversion of a query-answer list `T` into a `FinCond` (using `tableLookup T` on the finite
set of keys of `T`). -/
def tableToFinCond (T : List (Word × Bool)) : FinCond where
  dom := (T.map Prod.fst).toFinset
  val := fun w => (tableLookup T w).getD false

/-- When `TableConsistent T`, `MatchesOracle H (tableToFinCond T)` iff every `(q, b) ∈ T` satisfies
`H q = b`. -/
theorem matchesOracle_tableToFinCond_iff {T : List (Word × Bool)} (hcons : TableConsistent T)
    (H : Oracle) :
    MatchesOracle H (tableToFinCond T) ↔ ∀ p ∈ T, H p.1 = p.2 := by
  constructor
  · intro hM p hp
    have hmem : p.1 ∈ (tableToFinCond T).dom :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hv := hM p.1 hmem
    simp only [tableToFinCond] at hv
    rw [(tableConsistent_iff_lookup T).mp hcons p hp] at hv
    exact hv
  · intro hall w hw
    simp only [tableToFinCond, List.mem_toFinset, List.mem_map] at hw
    rcases hw with ⟨p, hp, rfl⟩
    simp only [tableToFinCond]
    rw [(tableConsistent_iff_lookup T).mp hcons p hp]
    exact hall p hp

/-- Lookup in `T₁ ++ T₂` returns `tableLookup T₁ q` if present, else `tableLookup T₂ q`. -/
theorem tableLookup_append (T₁ T₂ : List (Word × Bool)) (q : Word) :
    tableLookup (T₁ ++ T₂) q = (tableLookup T₁ q).or (tableLookup T₂ q) := by
  induction T₁ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨q', b⟩
    simp only [List.cons_append, tableLookup]
    split_ifs <;> simp [ih]

/-- Total raw decoder extracting a `List (Word × Bool)` from an arbitrary binary word `s` by
repeatedly splitting on `[false, true]` via `decFst` and `decSndRaw` (bounded by `k` steps). -/
def decodeTableAux : Nat → Word → List (Word × Bool)
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, s =>
    match decSndRaw s with
    | true :: rest =>
      match decFst s with
      | b :: q => (q, b) :: decodeTableAux k rest
      | [] => decodeTableAux k rest
    | _ => []

/-- `decodeTableAux` on the empty word is always empty. -/
@[simp] theorem decodeTableAux_nil (k : Nat) : decodeTableAux k [] = [] := by
  cases k <;> rfl

/-- Total table decoder `Word → List (Word × Bool)` on any binary word `s`. -/
def decodeTable (s : Word) : List (Word × Bool) :=
  decodeTableAux s.length s

/-- Auxiliary fuel-monotonicity lemma: `decodeTableAux k (encodeTable T) = T` whenever
`T.length ≤ k`. -/
private theorem decodeTableAux_encodeTable :
    ∀ (T : List (Word × Bool)) (k : Nat), T.length ≤ k → decodeTableAux k (encodeTable T) = T
  | [], k, _ => by cases k <;> rfl
  | (q, b) :: rest, k, hk => by
    cases k with
    | zero => simp at hk
    | succ k' =>
      have hne : encodeTable ((q, b) :: rest) ≠ [] := by
        intro h; have := congrArg List.length h; simp [encodeTable] at this
      cases h : encodeTable ((q, b) :: rest) with
      | nil => exact absurd h hne
      | cons hd tl =>
        simp only [decodeTableAux]
        rw [← h]
        simp only [encodeTable, decSndRaw_encPair, decFst_encPair]
        simp only [List.length_cons] at hk
        rw [decodeTableAux_encodeTable rest k' (by omega)]

/-- Exact roundtrip for `decodeTable`: `decodeTable (encodeTable T) = T`. -/
@[simp] theorem decodeTable_encodeTable (T : List (Word × Bool)) :
    decodeTable (encodeTable T) = T := by
  unfold decodeTable
  apply decodeTableAux_encodeTable
  induction T with
  | nil => simp [encodeTable]
  | cons p rest ih =>
    rcases p with ⟨q, b⟩
    simp only [encodeTable, encPair_length, List.length_cons]
    omega

/-- Decoded table length bound: `(decodeTableAux k s).length ≤ k`. -/
theorem decodeTableAux_length_le : ∀ (k : Nat) (s : Word), (decodeTableAux k s).length ≤ k
  | 0, _ => by simp [decodeTableAux]
  | k + 1, [] => by simp [decodeTableAux]
  | k + 1, a :: as => by
    simp only [decodeTableAux]
    cases decSndRaw (a :: as) with
    | nil => simp
    | cons tg rest =>
      cases tg with
      | false => simp
      | true =>
        cases decFst (a :: as) with
        | nil => exact le_trans (decodeTableAux_length_le k rest) (Nat.le_succ k)
        | cons b q =>
          simp only [List.length_cons]
          exact Nat.succ_le_succ (decodeTableAux_length_le k rest)

/-- One-step fuel-invariance of `decodeTableAux` when `s.length ≤ k`: `decodeTableAux k s = decodeTable s`. -/
theorem decodeTableAux_eq_of_le :
    ∀ (k : Nat) (s : Word), s.length ≤ k → decodeTableAux k s = decodeTable s := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro s hs
    cases s with
    | nil => cases k <;> rfl
    | cons a as =>
      cases k with
      | zero => simp at hs
      | succ k' =>
        unfold decodeTable
        simp only [List.length_cons, decodeTableAux]
        cases hraw : decSndRaw (a :: as) with
        | nil => rfl
        | cons tg rest =>
          cases tg with
          | false => rfl
          | true =>
            have hlt := decSndRaw_length_lt (a :: as) rest hraw
            simp only [List.length_cons] at hlt hs
            have h1 := ih k' (Nat.lt_succ_self k') rest (by omega)
            have h2 := ih as.length (by omega) rest (by omega)
            cases decFst (a :: as) <;> simp [h1, h2]

/-- `decodeTable` of a well-formed prefix `encodeTable T₁ ++ s₂` splits cleanly into
`T₁ ++ decodeTable s₂`! -/
theorem decodeTable_encodeTable_append (T₁ : List (Word × Bool)) (s₂ : Word) :
    decodeTable (encodeTable T₁ ++ s₂) = T₁ ++ decodeTable s₂ := by
  induction T₁ with
  | nil => simp [encodeTable]
  | cons p rest ih =>
    rcases p with ⟨q, b⟩
    have hne : encodeTable ((q, b) :: rest) ++ s₂ ≠ [] := by
      intro h; have := congrArg List.length h; simp [encodeTable] at this
    have heq : encodeTable ((q, b) :: rest) ++ s₂ =
        encPair (b :: q) (encodeTable rest ++ s₂) := by
      simp [encodeTable, encPair, List.append_assoc]
    unfold decodeTable
    cases hs : encodeTable ((q, b) :: rest) ++ s₂ with
    | nil => exact absurd hs hne
    | cons hd tl =>
      simp only [List.length_cons, decodeTableAux]
      rw [← hs, heq, decSndRaw_encPair, decFst_encPair]
      have hlen : (encodeTable rest ++ s₂).length ≤ tl.length := by
        have h1 := congrArg List.length (hs.symm.trans heq)
        simp only [List.length_cons, encPair_length] at h1
        omega
      dsimp only
      rw [decodeTableAux_eq_of_le tl.length (encodeTable rest ++ s₂) hlen, ih]
      rfl

/-- Strictness predicate: `tableWellFormedAux k s` holds iff `s` is the exact canonical encoding
`encodeTable T` of a table `T` of length `≤ k`. -/
def tableWellFormedAux : Nat → Word → Bool
  | 0, [] => true
  | 0, _ :: _ => false
  | _ + 1, [] => true
  | k + 1, s =>
    match decSndRaw s with
    | true :: rest =>
      match decFst s with
      | b :: q => (encPair (b :: q) rest == s) && tableWellFormedAux k rest
      | [] => false
    | _ => false

/-- Every `encodeTable T` is well-formed for any bound `k ≥ T.length`. -/
theorem tableWellFormedAux_encodeTable :
    ∀ (T : List (Word × Bool)) (k : Nat), T.length ≤ k → tableWellFormedAux k (encodeTable T) = true
  | [], k, _ => by cases k <;> rfl
  | (q, b) :: rest, k, hk => by
    cases k with
    | zero => simp at hk
    | succ k' =>
      have hne : encodeTable ((q, b) :: rest) ≠ [] := by
        intro h; have := congrArg List.length h; simp [encodeTable] at this
      cases hs : encodeTable ((q, b) :: rest) with
      | nil => exact absurd hs hne
      | cons hd tl =>
        simp only [tableWellFormedAux]
        rw [← hs]
        simp only [encodeTable, decSndRaw_encPair, decFst_encPair, beq_self_eq_true, Bool.true_and]
        simp only [List.length_cons] at hk
        exact tableWellFormedAux_encodeTable rest k' (by omega)

/-- Any word `s` passing `tableWellFormedAux k s = true` equals `encodeTable (decodeTableAux k s)`,
so `decodeTable s = decodeTableAux k s` and `(decodeTable s).length ≤ k`. -/
theorem encodeTable_decodeTableAux_of_wf :
    ∀ (k : Nat) (s : Word), tableWellFormedAux k s = true →
      encodeTable (decodeTableAux k s) = s
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp [tableWellFormedAux] at h
  | _ + 1, [], _ => rfl
  | k + 1, a :: as, h => by
    simp only [tableWellFormedAux] at h
    simp only [decodeTableAux]
    cases hraw : decSndRaw (a :: as) with
    | nil => rw [hraw] at h; cases h
    | cons tg rest =>
      rw [hraw] at h
      cases tg with
      | false => cases h
      | true =>
        cases hfst : decFst (a :: as) with
        | nil => rw [hfst] at h; cases h
        | cons b q =>
          rw [hfst, Bool.and_eq_true, beq_iff_eq] at h
          simp only [encodeTable]
          rw [encodeTable_decodeTableAux_of_wf k rest h.2, h.1]

/-- Corollary: `tableWellFormedAux k s = true` implies `encodeTable (decodeTable s) = s` and
`(decodeTable s).length ≤ k`. -/
theorem wf_implies_canonical_and_len {k : Nat} {s : Word} (hwf : tableWellFormedAux k s = true) :
    encodeTable (decodeTable s) = s ∧ (decodeTable s).length ≤ k := by
  have henc := encodeTable_decodeTableAux_of_wf k s hwf
  have hdec : decodeTable s = decodeTableAux k s := by
    conv_lhs => rw [← henc]
    exact decodeTable_encodeTable _
  exact ⟨hdec ▸ henc, hdec ▸ decodeTableAux_length_le k s⟩

/-- Length bound on `decFst s`: `(decFst s).length ≤ s.length`. -/
theorem decFst_length_le (s : Word) : (decFst s).length ≤ s.length := by
  unfold decFst
  rw [List.length_reverse]
  exact iterate_decFstStep_len s s.length

/-! ### Oracle-Free Table Lookup, Consistency, and Well-Formedness Terms -/

/-- `tableWellFormedAux` on the empty word is always `true`. -/
@[simp] theorem tableWellFormedAux_nil (k : Nat) : tableWellFormedAux k [] = true := by
  cases k <;> rfl

/-- Helper: checking whether `headBit (var 0) = [true]` takes 4 fuel. -/
private theorem runsWithin_headEqTrue (A : Oracle) (ctx w : Word) (env : List Word) :
    RunsWithin A 4 ctx (w :: env) (.eqWord (.headBit (.var 0)) (.constWord [true]))
      (.ok (if w.head? = some true then [true] else [])) [] := by
  have h0 : RunsWithin A 1 ctx (w :: env) (.var 0) (.ok w) [] := runsWithin_var A ctx (w :: env) 0
  have h := runsWithin_eqWord (runsWithin_headBit h0) (runsWithin_constWord A ctx (w :: env) [true])
  cases w with
  | nil => simpa using h
  | cons b tl => cases b <;> simpa using h

/-- Step 1 of `lookupTableRawTerm`: advances `a1` by one record until a match is found in `a2`. -/
private def lookupStep1Term : OracleTerm :=
  .ite (.var 1) (.var 0)
    (.ite (.var 0)
      (.letIn (.call1 (.var 0) decSndRawTerm)
        (.ite (.eqWord (.headBit (.var 0)) (.constWord [true]))
          (.tailWord (.var 0))
          (.constWord [])))
      (.constWord []))

/-- Step 2 of `lookupTableRawTerm`: records `[true, b]` on first key match `q' = var 2`. -/
private def lookupStep2Term : OracleTerm :=
  .ite (.var 1) (.var 1)
    (.ite (.var 0)
      (.letIn (.call1 (.var 0) decSndRawTerm)
        (.ite (.eqWord (.headBit (.var 0)) (.constWord [true]))
          (.letIn (.call1 (.var 1) decFstTerm)
            (.ite (.var 0)
              (.ite (.eqWord (.tailWord (.var 0)) (.var 4))
                (.consBit true (.headBit (.var 0)))
                (.constWord []))
              (.constWord [])))
          (.constWord [])))
      (.constWord []))

/-- Oracle-free `OracleTerm` looking up key `var 0` in encoded table `ctx`: returns `[true, b]`
when `tableLookup (decodeTable ctx) (var 0) = some b`, and `[]` on miss. -/
def lookupTableRawTerm : OracleTerm :=
  .iter2 .ctx .ctx (.constWord []) lookupStep1Term lookupStep2Term

/-- `lookupTableRawTerm` is oracle-free. -/
theorem isOracleFree_lookupTableRawTerm : lookupTableRawTerm.isOracleFree = true := by decide

/-- Helper decoding the tagged result of `lookupTableRawTerm`. -/
def encodeOptBool : Option Bool → Word
  | some b => [true, b]
  | none => []

/-- Exact specification and quadratic fuel bound for `lookupTableRawTerm`. -/
theorem runsWithin_lookupTableRawTerm (A : Oracle) (s q : Word) (rest : List Word) :
    RunsWithin A (s.length * (180 * s.length + 90) + 10) s (q :: rest) lookupTableRawTerm
      (.ok (encodeOptBool (tableLookup (decodeTable s) q))) [] := by
  have hloop := evalIter2_runsWithin (A := A) (ctx := s) (env := q :: rest)
    (s₁ := lookupStep1Term) (s₂ := lookupStep2Term) (180 * s.length + 90)
    (fun k a1 a2 => a1.length ≤ s.length ∧
      ((a2 = [] ∧ tableLookup (decodeTable s) q = tableLookup (decodeTableAux k a1) q) ∨
       (∃ b, a2 = [true, b] ∧ tableLookup (decodeTable s) q = some b)))
    (fun k a1 a2 ⟨hlen, hinv⟩ => by
      rcases hinv with ⟨rfl, hlu⟩ | ⟨b, rfl, hlu⟩
      · cases a1 with
        | nil =>
          refine ⟨[], [], 10, 10, by omega, ?_, ?_, ⟨by simp, Or.inl ⟨rfl, by simpa using hlu⟩⟩⟩
          · have hv1 := runsWithin_var A s ([] :: [] :: q :: rest) 1
            have hv0 := runsWithin_var A s ([] :: [] :: q :: rest) 0
            have hin := runsWithin_ite (t := .letIn (.call1 (.var 0) decSndRawTerm)
              (.ite (.eqWord (.headBit (.var 0)) (.constWord [true]))
                (.tailWord (.var 0)) (.constWord []))) hv0 (runsWithin_constWord A s _ [])
            simpa [lookupStep1Term] using (runsWithin_ite (t := .var 0) hv1 hin).mono (by omega)
          · have hv1 := runsWithin_var A s ([] :: [] :: q :: rest) 1
            have hv0 := runsWithin_var A s ([] :: [] :: q :: rest) 0
            have hin := runsWithin_ite (t := .letIn (.call1 (.var 0) decSndRawTerm)
              (.ite (.eqWord (.headBit (.var 0)) (.constWord [true]))
                (.letIn (.call1 (.var 1) decFstTerm)
                  (.ite (.var 0)
                    (.ite (.eqWord (.tailWord (.var 0)) (.var 4))
                      (.consBit true (.headBit (.var 0))) (.constWord []))
                    (.constWord [])))
                (.constWord []))) hv0 (runsWithin_constWord A s _ [])
            simpa [lookupStep2Term] using (runsWithin_ite (t := .var 1) hv1 hin).mono (by omega)
        | cons hd tl =>
          have hrawCall := runsWithin_call1 (runsWithin_var A s ((hd :: tl) :: [] :: q :: rest) 0)
            (runsWithin_decSndRawTerm A s (hd :: tl) [[]])
          cases hraw : decSndRaw (hd :: tl) with
          | nil =>
            rw [hraw] at hrawCall
            refine ⟨[], [], 40 * s.length + 25, 40 * s.length + 25, by omega, ?_, ?_, ?_⟩
            · have hv1 := runsWithin_var A s ((hd :: tl) :: [] :: q :: rest) 1
              have hv0 := runsWithin_var A s ((hd :: tl) :: [] :: q :: rest) 0
              have hc : RunsWithin A 4 s ([] :: (hd :: tl) :: [] :: q :: rest)
                  (.eqWord (.headBit (.var 0)) (.constWord [true])) (.ok []) [] := by
                exact runsWithin_headEqTrue A s _ _
              have hlet := runsWithin_letIn hrawCall
                (runsWithin_ite (t := .tailWord (.var 0)) hc (runsWithin_constWord A s _ []))
              have hin := runsWithin_ite (e := .constWord []) hv0 hlet
              simpa [lookupStep1Term] using (runsWithin_ite (t := .var 0) hv1 hin).mono (by omega)
            · have hv1 := runsWithin_var A s ((hd :: tl) :: [] :: q :: rest) 1
              have hv0 := runsWithin_var A s ((hd :: tl) :: [] :: q :: rest) 0
              have hc : RunsWithin A 4 s ([] :: (hd :: tl) :: [] :: q :: rest)
                  (.eqWord (.headBit (.var 0)) (.constWord [true])) (.ok []) [] := by
                exact runsWithin_headEqTrue A s _ _
              have hlet := runsWithin_letIn hrawCall
                (runsWithin_ite (t := .letIn (.call1 (.var 1) decFstTerm)
                  (.ite (.var 0)
                    (.ite (.eqWord (.tailWord (.var 0)) (.var 4))
                      (.consBit true (.headBit (.var 0))) (.constWord []))
                    (.constWord []))) hc (runsWithin_constWord A s _ []))
              have hin := runsWithin_ite (e := .constWord []) hv0 hlet
              simpa [lookupStep2Term] using (runsWithin_ite (t := .var 1) hv1 hin).mono (by omega)
            · simp only [decodeTableAux, hraw] at hlu
              exact ⟨by simp, Or.inl ⟨rfl, by simpa using hlu⟩⟩
          | cons tg rest1 =>
            rw [hraw] at hrawCall
            cases tg with
            | false =>
              refine ⟨[], [], 40 * s.length + 25, 40 * s.length + 25, by omega, ?_, ?_, ?_⟩
              · have hv1 := runsWithin_var A s ((hd :: tl) :: [] :: q :: rest) 1
                have hv0 := runsWithin_var A s ((hd :: tl) :: [] :: q :: rest) 0
                have hc : RunsWithin A 4 s ((false :: rest1) :: (hd :: tl) :: [] :: q :: rest)
                    (.eqWord (.headBit (.var 0)) (.constWord [true])) (.ok []) [] := by
                  exact runsWithin_headEqTrue A s _ _
                have hlet := runsWithin_letIn hrawCall
                  (runsWithin_ite (t := .tailWord (.var 0)) hc (runsWithin_constWord A s _ []))
                have hin := runsWithin_ite (e := .constWord []) hv0 hlet
                simpa [lookupStep1Term] using (runsWithin_ite (t := .var 0) hv1 hin).mono (by omega)
              · have hv1 := runsWithin_var A s ((hd :: tl) :: [] :: q :: rest) 1
                have hv0 := runsWithin_var A s ((hd :: tl) :: [] :: q :: rest) 0
                have hc : RunsWithin A 4 s ((false :: rest1) :: (hd :: tl) :: [] :: q :: rest)
                    (.eqWord (.headBit (.var 0)) (.constWord [true])) (.ok []) [] := by
                  exact runsWithin_headEqTrue A s _ _
                have hlet := runsWithin_letIn hrawCall
                  (runsWithin_ite (t := .letIn (.call1 (.var 1) decFstTerm)
                    (.ite (.var 0)
                      (.ite (.eqWord (.tailWord (.var 0)) (.var 4))
                        (.consBit true (.headBit (.var 0))) (.constWord []))
                      (.constWord []))) hc (runsWithin_constWord A s _ []))
                have hin := runsWithin_ite (e := .constWord []) hv0 hlet
                simpa [lookupStep2Term] using (runsWithin_ite (t := .var 1) hv1 hin).mono (by omega)
              · simp only [decodeTableAux, hraw] at hlu
                exact ⟨by simp, Or.inl ⟨rfl, by simpa using hlu⟩⟩
            | true =>
              have hlt := decSndRaw_length_lt (hd :: tl) rest1 hraw
              have hstep1 : RunsWithin A (40 * s.length + 25) s ((hd :: tl) :: [] :: q :: rest)
                  lookupStep1Term (.ok rest1) [] := by
                have hv1 := runsWithin_var A s ((hd :: tl) :: [] :: q :: rest) 1
                have hv0 := runsWithin_var A s ((hd :: tl) :: [] :: q :: rest) 0
                have hc : RunsWithin A 4 s ((true :: rest1) :: (hd :: tl) :: [] :: q :: rest)
                    (.eqWord (.headBit (.var 0)) (.constWord [true])) (.ok [true]) [] := by
                  exact runsWithin_headEqTrue A s _ _
                have htail : RunsWithin A 2 s ((true :: rest1) :: (hd :: tl) :: [] :: q :: rest)
                    (.tailWord (.var 0)) (.ok rest1) [] :=
                  runsWithin_tailWord (runsWithin_var A s _ 0)
                have hlet := runsWithin_letIn hrawCall
                  (runsWithin_ite (e := .constWord []) hc htail)
                have hin := runsWithin_ite (e := .constWord []) hv0 hlet
                simpa [lookupStep1Term] using (runsWithin_ite (t := .var 0) hv1 hin).mono (by omega)
              have hfstCall := runsWithin_call1
                (runsWithin_var A s ((true :: rest1) :: (hd :: tl) :: [] :: q :: rest) 1)
                (runsWithin_decFstTerm A s (hd :: tl) [[]])
              cases hfst : decFst (hd :: tl) with
              | nil =>
                rw [hfst] at hfstCall
                refine ⟨rest1, [], 40 * s.length + 25, 130 * s.length + 55, by omega, hstep1, ?_, ?_⟩
                · have hv1 := runsWithin_var A s ((hd :: tl) :: [] :: q :: rest) 1
                  have hv0 := runsWithin_var A s ((hd :: tl) :: [] :: q :: rest) 0
                  have hc : RunsWithin A 4 s ((true :: rest1) :: (hd :: tl) :: [] :: q :: rest)
                      (.eqWord (.headBit (.var 0)) (.constWord [true])) (.ok [true]) [] := by
                    exact runsWithin_headEqTrue A s _ _
                  have hin2 := runsWithin_letIn hfstCall
                    (runsWithin_ite (t := .ite (.eqWord (.tailWord (.var 0)) (.var 4))
                      (.consBit true (.headBit (.var 0))) (.constWord []))
                      (runsWithin_var A s _ 0) (runsWithin_constWord A s _ []))
                  have hlet := runsWithin_letIn hrawCall
                    (runsWithin_ite (e := .constWord []) hc hin2)
                  have hin := runsWithin_ite (e := .constWord []) hv0 hlet
                  simpa [lookupStep2Term] using (runsWithin_ite (t := .var 1) hv1 hin).mono (by omega)
                · simp only [decodeTableAux, hraw, hfst] at hlu
                  exact ⟨by omega, Or.inl ⟨rfl, hlu⟩⟩
              | cons b q' =>
                rw [hfst] at hfstCall
                by_cases hqq : q' = q
                · subst hqq
                  refine ⟨rest1, [true, b], 40 * s.length + 25, 130 * s.length + 55, by omega,
                    hstep1, ?_, ?_⟩
                  · have hv1 := runsWithin_var A s ((hd :: tl) :: [] :: q' :: rest) 1
                    have hv0 := runsWithin_var A s ((hd :: tl) :: [] :: q' :: rest) 0
                    have hc : RunsWithin A 4 s ((true :: rest1) :: (hd :: tl) :: [] :: q' :: rest)
                        (.eqWord (.headBit (.var 0)) (.constWord [true])) (.ok [true]) [] := by
                      exact runsWithin_headEqTrue A s _ _
                    have heqC : RunsWithin A 4 s
                        ((b :: q') :: (true :: rest1) :: (hd :: tl) :: [] :: q' :: rest)
                        (.eqWord (.tailWord (.var 0)) (.var 4)) (.ok [true]) [] := by
                      simpa using runsWithin_eqWord
                        (runsWithin_tailWord (runsWithin_var A s
                          ((b :: q') :: (true :: rest1) :: (hd :: tl) :: [] :: q' :: rest) 0))
                        (runsWithin_var A s
                          ((b :: q') :: (true :: rest1) :: (hd :: tl) :: [] :: q' :: rest) 4)
                    have hres : RunsWithin A 3 s
                        ((b :: q') :: (true :: rest1) :: (hd :: tl) :: [] :: q' :: rest)
                        (.consBit true (.headBit (.var 0))) (.ok [true, b]) [] := by
                      have hb := runsWithin_consBit true (runsWithin_headBit (runsWithin_var A s
                        ((b :: q') :: (true :: rest1) :: (hd :: tl) :: [] :: q' :: rest) 0))
                      exact hb
                    have hin3 := runsWithin_ite (e := .constWord []) heqC hres
                    have hin2 := runsWithin_letIn hfstCall
                      (runsWithin_ite (e := .constWord []) (runsWithin_var A s _ 0) hin3)
                    have hlet := runsWithin_letIn hrawCall
                      (runsWithin_ite (e := .constWord []) hc hin2)
                    have hin := runsWithin_ite (e := .constWord []) hv0 hlet
                    simpa [lookupStep2Term] using (runsWithin_ite (t := .var 1) hv1 hin).mono (by omega)
                  · simp only [decodeTableAux, hraw, hfst, tableLookup, beq_self_eq_true, ite_true] at hlu
                    exact ⟨by omega, Or.inr ⟨b, rfl, hlu⟩⟩
                · refine ⟨rest1, [], 40 * s.length + 25, 130 * s.length + 55, by omega,
                    hstep1, ?_, ?_⟩
                  · have hv1 := runsWithin_var A s ((hd :: tl) :: [] :: q :: rest) 1
                    have hv0 := runsWithin_var A s ((hd :: tl) :: [] :: q :: rest) 0
                    have hc : RunsWithin A 4 s ((true :: rest1) :: (hd :: tl) :: [] :: q :: rest)
                        (.eqWord (.headBit (.var 0)) (.constWord [true])) (.ok [true]) [] := by
                      exact runsWithin_headEqTrue A s _ _
                    have hbeq : (q' == q) = false := beq_false_of_ne hqq
                    have heqC : RunsWithin A 4 s
                        ((b :: q') :: (true :: rest1) :: (hd :: tl) :: [] :: q :: rest)
                        (.eqWord (.tailWord (.var 0)) (.var 4)) (.ok []) [] := by
                      simpa [hbeq] using runsWithin_eqWord
                        (runsWithin_tailWord (runsWithin_var A s
                          ((b :: q') :: (true :: rest1) :: (hd :: tl) :: [] :: q :: rest) 0))
                        (runsWithin_var A s
                          ((b :: q') :: (true :: rest1) :: (hd :: tl) :: [] :: q :: rest) 4)
                    have hin3 := runsWithin_ite (t := .consBit true (.headBit (.var 0)))
                      heqC (runsWithin_constWord A s _ [])
                    have hin2 := runsWithin_letIn hfstCall
                      (runsWithin_ite (e := .constWord []) (runsWithin_var A s _ 0) hin3)
                    have hlet := runsWithin_letIn hrawCall
                      (runsWithin_ite (e := .constWord []) hc hin2)
                    have hin := runsWithin_ite (e := .constWord []) hv0 hlet
                    simpa [lookupStep2Term] using (runsWithin_ite (t := .var 1) hv1 hin).mono (by omega)
                  · have hbeq : (q' == q) = false := beq_false_of_ne hqq
                    simp only [decodeTableAux, hraw, hfst, tableLookup, hbeq, Bool.false_eq_true,
                      ite_false] at hlu
                    exact ⟨by omega, Or.inl ⟨rfl, hlu⟩⟩
      · refine ⟨a1, [true, b], 5, 5, by omega, ?_, ?_, ⟨hlen, Or.inr ⟨b, rfl, hlu⟩⟩⟩
        · have hv1 := runsWithin_var A s (a1 :: [true, b] :: q :: rest) 1
          have hv0 := runsWithin_var A s (a1 :: [true, b] :: q :: rest) 0
          simpa [lookupStep1Term] using
            (runsWithin_ite (e := .ite (.var 0) (.letIn (.call1 (.var 0) decSndRawTerm)
              (.ite (.eqWord (.headBit (.var 0)) (.constWord [true]))
                (.tailWord (.var 0)) (.constWord []))) (.constWord [])) hv1 hv0).mono (by omega)
        · have hv1 := runsWithin_var A s (a1 :: [true, b] :: q :: rest) 1
          simpa [lookupStep2Term] using
            (runsWithin_ite (e := .ite (.var 0) (.letIn (.call1 (.var 0) decSndRawTerm)
              (.ite (.eqWord (.headBit (.var 0)) (.constWord [true]))
                (.letIn (.call1 (.var 1) decFstTerm)
                  (.ite (.var 0)
                    (.ite (.eqWord (.tailWord (.var 0)) (.var 4))
                      (.consBit true (.headBit (.var 0))) (.constWord []))
                    (.constWord [])))
                (.constWord []))) (.constWord [])) hv1 hv1).mono (by omega))
    s.length s [] ⟨le_rfl, Or.inl ⟨rfl, rfl⟩⟩
  rcases hloop with ⟨fin1, fin2, r, ⟨_, hinv⟩, heq⟩
  have hfin : fin2 = encodeOptBool (tableLookup (decodeTable s) q) := by
    rcases hinv with ⟨rfl, hlu⟩ | ⟨b, rfl, hlu⟩
    · simp only [decodeTableAux, tableLookup] at hlu
      rw [hlu]; rfl
    · rw [hlu]; rfl
  subst hfin
  have htot := runsWithin_iter2_oracleFree
    (runsWithin_ctx A s (q :: rest))
    (runsWithin_ctx A s (q :: rest))
    (runsWithin_constWord A s (q :: rest) []) ⟨r, heq⟩
  exact htot.mono (by omega)

/-- Auxiliary consistency checker matching `checkTableConsistentTerm`: checks that every entry
`(q, b) ∈ decodeTableAux k rem` agrees with `tableLookup (decodeTable s) q = some b`. -/
def checkConsistentAux (s : Word) : Nat → Word → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | k + 1, a1 =>
    match decSndRaw a1 with
    | true :: rest =>
      match decFst a1 with
      | b :: q => (tableLookup (decodeTable s) q == some b) && checkConsistentAux s k rest
      | [] => checkConsistentAux s k rest
    | _ => true

/-- `checkConsistentAux` on the empty word is always `true`. -/
@[simp] theorem checkConsistentAux_nil (s : Word) (k : Nat) :
    checkConsistentAux s k [] = true := by
  cases k <;> rfl

/-- Characterization of `checkConsistentAux`: returns `true` iff every entry in
`decodeTableAux k rem` matches `tableLookup (decodeTable s)`. -/
theorem checkConsistentAux_iff (s : Word) :
    ∀ (k : Nat) (rem : Word),
      checkConsistentAux s k rem = true ↔
        ∀ p ∈ decodeTableAux k rem, tableLookup (decodeTable s) p.1 = some p.2
  | 0, _ => by simp [checkConsistentAux, decodeTableAux]
  | _ + 1, [] => by simp [checkConsistentAux, decodeTableAux]
  | k + 1, a :: as => by
    simp only [checkConsistentAux, decodeTableAux]
    cases decSndRaw (a :: as) with
    | nil => simp
    | cons tg rest =>
      cases tg with
      | false => simp
      | true =>
        cases decFst (a :: as) with
        | nil => exact checkConsistentAux_iff s k rest
        | cons b q =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.mem_cons, forall_eq_or_imp]
          exact and_congr Iff.rfl (checkConsistentAux_iff s k rest)

/-- `checkConsistentAux s s.length s = true ↔ TableConsistent (decodeTable s)`. -/
theorem checkConsistentAux_top_iff (s : Word) :
    checkConsistentAux s s.length s = true ↔ TableConsistent (decodeTable s) := by
  rw [checkConsistentAux_iff, tableConsistent_iff_lookup]; rfl

/-- Step 1 of `checkTableConsistentTerm`: advances `a1` by one record. -/
private def checkConsStep1Term : OracleTerm :=
  .ite (.var 0)
    (.letIn (.call1 (.var 0) decSndRawTerm)
      (.ite (.eqWord (.headBit (.var 0)) (.constWord [true]))
        (.tailWord (.var 0))
        (.constWord [])))
    (.constWord [])

/-- Step 2 of `checkTableConsistentTerm`: verifies `lookupTableRawTerm` agrees with entry `(q, b)`. -/
private def checkConsStep2Term : OracleTerm :=
  .ite (.var 1)
    (.ite (.var 0)
      (.letIn (.call1 (.var 0) decSndRawTerm)
        (.ite (.eqWord (.headBit (.var 0)) (.constWord [true]))
          (.letIn (.call1 (.var 1) decFstTerm)
            (.ite (.var 0)
              (.eqWord (.call1 (.tailWord (.var 0)) lookupTableRawTerm)
                (.consBit true (.headBit (.var 0))))
              (.constWord [true])))
          (.constWord [true])))
      (.constWord [true]))
    (.constWord [])

/-- Oracle-free `OracleTerm` checking `TableConsistent (decodeTable ctx)`: returns `[true]` iff
`checkConsistentAux ctx ctx.length ctx = true`. -/
def checkTableConsistentTerm : OracleTerm :=
  .iter2 .ctx .ctx (.constWord [true]) checkConsStep1Term checkConsStep2Term

/-- `checkTableConsistentTerm` is oracle-free. -/
theorem isOracleFree_checkTableConsistentTerm :
    checkTableConsistentTerm.isOracleFree = true := by decide

/-- Exact specification and cubic fuel bound for `checkTableConsistentTerm`. -/
theorem runsWithin_checkTableConsistentTerm (A : Oracle) (s : Word) (env : List Word) :
    RunsWithin A (s.length * (s.length * (180 * s.length + 90) + 180 * s.length + 120) + 10)
      s env checkTableConsistentTerm
      (.ok (if checkConsistentAux s s.length s then [true] else [])) [] := by
  let stepB := s.length * (180 * s.length + 90) + 180 * s.length + 120
  have hloop := evalIter2_runsWithin (A := A) (ctx := s) (env := env)
    (s₁ := checkConsStep1Term) (s₂ := checkConsStep2Term) stepB
    (fun k a1 a2 => a1.length ≤ s.length ∧
      ((a2 = [true] ∧ checkConsistentAux s s.length s = checkConsistentAux s k a1) ∨
       (a2 = [] ∧ checkConsistentAux s s.length s = false)))
    (fun k a1 a2 ⟨hlen, hinv⟩ => by
      have hstep1_nil : ∀ acc, RunsWithin A 10 s ([] :: acc :: env) checkConsStep1Term (.ok []) [] := by
        intro acc
        have hv0 := runsWithin_var A s ([] :: acc :: env) 0
        simpa [checkConsStep1Term] using
          (runsWithin_ite (t := .letIn (.call1 (.var 0) decSndRawTerm)
            (.ite (.eqWord (.headBit (.var 0)) (.constWord [true]))
              (.tailWord (.var 0)) (.constWord []))) hv0 (runsWithin_constWord A s _ [])).mono (by omega)
      have hstep1_cons : ∀ hd tl acc, (hd :: tl).length ≤ s.length →
          ∃ next, next.length ≤ s.length ∧
            RunsWithin A (40 * s.length + 25) s ((hd :: tl) :: acc :: env)
              checkConsStep1Term (.ok next) [] ∧
            (match decSndRaw (hd :: tl) with | true :: r => next = r | _ => next = []) := by
        intro hd tl acc hl
        have hrawC := runsWithin_call1 (runsWithin_var A s ((hd :: tl) :: acc :: env) 0)
          (runsWithin_decSndRawTerm A s (hd :: tl) [[]])
        cases hraw : decSndRaw (hd :: tl) with
        | nil =>
          rw [hraw] at hrawC
          refine ⟨[], by simp, ?_, rfl⟩
          have hc : RunsWithin A 4 s ([] :: (hd :: tl) :: acc :: env)
              (.eqWord (.headBit (.var 0)) (.constWord [true])) (.ok []) [] := by
            exact runsWithin_headEqTrue A s _ _
          have hlet := runsWithin_letIn hrawC
            (runsWithin_ite (t := .tailWord (.var 0)) hc (runsWithin_constWord A s _ []))
          simpa [checkConsStep1Term] using
            (runsWithin_ite (e := .constWord []) (runsWithin_var A s _ 0) hlet).mono (by omega)
        | cons tg r1 =>
          rw [hraw] at hrawC
          cases tg with
          | false =>
            refine ⟨[], by simp, ?_, rfl⟩
            have hc : RunsWithin A 4 s ((false :: r1) :: (hd :: tl) :: acc :: env)
                (.eqWord (.headBit (.var 0)) (.constWord [true])) (.ok []) [] := by
              exact runsWithin_headEqTrue A s _ _
            have hlet := runsWithin_letIn hrawC
              (runsWithin_ite (t := .tailWord (.var 0)) hc (runsWithin_constWord A s _ []))
            simpa [checkConsStep1Term] using
              (runsWithin_ite (e := .constWord []) (runsWithin_var A s _ 0) hlet).mono (by omega)
          | true =>
            have hlt := decSndRaw_length_lt (hd :: tl) r1 hraw
            refine ⟨r1, by omega, ?_, rfl⟩
            have hc : RunsWithin A 4 s ((true :: r1) :: (hd :: tl) :: acc :: env)
                (.eqWord (.headBit (.var 0)) (.constWord [true])) (.ok [true]) [] := by
              exact runsWithin_headEqTrue A s _ _
            have hlet := runsWithin_letIn hrawC
              (runsWithin_ite (e := .constWord []) hc (runsWithin_tailWord (runsWithin_var A s _ 0)))
            simpa [checkConsStep1Term] using
              (runsWithin_ite (e := .constWord []) (runsWithin_var A s _ 0) hlet).mono (by omega)
      rcases hinv with ⟨rfl, hcc⟩ | ⟨rfl, hcc⟩
      · cases a1 with
        | nil =>
          refine ⟨[], [true], 10, 10, by omega, hstep1_nil [true], ?_,
            ⟨by simp, Or.inl ⟨rfl, by simpa [checkConsistentAux] using hcc⟩⟩⟩
          have hv1 := runsWithin_var A s ([] :: [true] :: env) 1
          have hv0 := runsWithin_var A s ([] :: [true] :: env) 0
          have hin := runsWithin_ite (t := .letIn (.call1 (.var 0) decSndRawTerm)
            (.ite (.eqWord (.headBit (.var 0)) (.constWord [true]))
              (.letIn (.call1 (.var 1) decFstTerm)
                (.ite (.var 0) (.eqWord (.call1 (.tailWord (.var 0)) lookupTableRawTerm)
                  (.consBit true (.headBit (.var 0)))) (.constWord [true])))
              (.constWord [true]))) hv0 (runsWithin_constWord A s _ [true])
          simpa [checkConsStep2Term] using (runsWithin_ite (e := .constWord []) hv1 hin).mono (by omega)
        | cons hd tl =>
          obtain ⟨next, hnext_len, h1, hnext_eq⟩ := hstep1_cons hd tl [true] hlen
          have hrawC := runsWithin_call1 (runsWithin_var A s ((hd :: tl) :: [true] :: env) 0)
            (runsWithin_decSndRawTerm A s (hd :: tl) [[]])
          cases hraw : decSndRaw (hd :: tl) with
          | nil =>
            rw [hraw] at hrawC hnext_eq; subst hnext_eq
            refine ⟨[], [true], 40 * s.length + 25, 40 * s.length + 30, by omega, h1, ?_, ?_⟩
            · have hv1 := runsWithin_var A s ((hd :: tl) :: [true] :: env) 1
              have hv0 := runsWithin_var A s ((hd :: tl) :: [true] :: env) 0
              have hc : RunsWithin A 4 s ([] :: (hd :: tl) :: [true] :: env)
                  (.eqWord (.headBit (.var 0)) (.constWord [true])) (.ok []) [] := by
                exact runsWithin_headEqTrue A s _ _
              have hlet := runsWithin_letIn hrawC
                (runsWithin_ite (t := .letIn (.call1 (.var 1) decFstTerm)
                  (.ite (.var 0) (.eqWord (.call1 (.tailWord (.var 0)) lookupTableRawTerm)
                    (.consBit true (.headBit (.var 0)))) (.constWord [true])))
                  hc (runsWithin_constWord A s _ [true]))
              have hin := runsWithin_ite (e := .constWord [true]) hv0 hlet
              simpa [checkConsStep2Term] using (runsWithin_ite (e := .constWord []) hv1 hin).mono (by omega)
            · simp only [checkConsistentAux, hraw] at hcc
              exact ⟨by simp, Or.inl ⟨rfl, by simpa [checkConsistentAux] using hcc⟩⟩
          | cons tg r1 =>
            rw [hraw] at hrawC hnext_eq
            cases tg with
            | false =>
              dsimp only at hnext_eq; subst hnext_eq
              refine ⟨[], [true], 40 * s.length + 25, 40 * s.length + 30, by omega, h1, ?_, ?_⟩
              · have hv1 := runsWithin_var A s ((hd :: tl) :: [true] :: env) 1
                have hv0 := runsWithin_var A s ((hd :: tl) :: [true] :: env) 0
                have hc : RunsWithin A 4 s ((false :: r1) :: (hd :: tl) :: [true] :: env)
                    (.eqWord (.headBit (.var 0)) (.constWord [true])) (.ok []) [] := by
                  exact runsWithin_headEqTrue A s _ _
                have hlet := runsWithin_letIn hrawC
                  (runsWithin_ite (t := .letIn (.call1 (.var 1) decFstTerm)
                    (.ite (.var 0) (.eqWord (.call1 (.tailWord (.var 0)) lookupTableRawTerm)
                      (.consBit true (.headBit (.var 0)))) (.constWord [true])))
                    hc (runsWithin_constWord A s _ [true]))
                have hin := runsWithin_ite (e := .constWord [true]) hv0 hlet
                simpa [checkConsStep2Term] using (runsWithin_ite (e := .constWord []) hv1 hin).mono (by omega)
              · simp only [checkConsistentAux, hraw] at hcc
                exact ⟨by simp, Or.inl ⟨rfl, by simpa [checkConsistentAux] using hcc⟩⟩
            | true =>
              dsimp only at hnext_eq; subst next
              have hfstC := runsWithin_call1
                (runsWithin_var A s ((true :: r1) :: (hd :: tl) :: [true] :: env) 1)
                (runsWithin_decFstTerm A s (hd :: tl) [[]])
              cases hfst : decFst (hd :: tl) with
              | nil =>
                rw [hfst] at hfstC
                refine ⟨r1, [true], 40 * s.length + 25, 130 * s.length + 55, by omega, h1, ?_, ?_⟩
                · have hv1 := runsWithin_var A s ((hd :: tl) :: [true] :: env) 1
                  have hv0 := runsWithin_var A s ((hd :: tl) :: [true] :: env) 0
                  have hc : RunsWithin A 4 s ((true :: r1) :: (hd :: tl) :: [true] :: env)
                      (.eqWord (.headBit (.var 0)) (.constWord [true])) (.ok [true]) [] := by
                    exact runsWithin_headEqTrue A s _ _
                  have hin2 := runsWithin_letIn hfstC
                    (runsWithin_ite (t := .eqWord (.call1 (.tailWord (.var 0)) lookupTableRawTerm)
                      (.consBit true (.headBit (.var 0))))
                      (runsWithin_var A s _ 0) (runsWithin_constWord A s _ [true]))
                  have hlet := runsWithin_letIn hrawC (runsWithin_ite (e := .constWord [true]) hc hin2)
                  have hin := runsWithin_ite (e := .constWord [true]) hv0 hlet
                  simpa [checkConsStep2Term] using (runsWithin_ite (e := .constWord []) hv1 hin).mono (by omega)
                · simp only [checkConsistentAux, hraw, hfst] at hcc
                  exact ⟨hnext_len, Or.inl ⟨rfl, hcc⟩⟩
              | cons b q =>
                rw [hfst] at hfstC
                have hv0bq : RunsWithin A 1 s
                    ((b :: q) :: (true :: r1) :: (hd :: tl) :: [true] :: env) (.var 0) (.ok (b :: q)) [] :=
                  runsWithin_var A s _ 0
                have hluC := runsWithin_call1 (runsWithin_tailWord hv0bq)
                  (runsWithin_lookupTableRawTerm A s q [[]])
                have heqRes := runsWithin_eqWord hluC (runsWithin_consBit true (runsWithin_headBit hv0bq))
                have hbeq_eq : (encodeOptBool (tableLookup (decodeTable s) q) == [true, b]) =
                    (tableLookup (decodeTable s) q == some b) := by
                  cases tableLookup (decodeTable s) q with
                  | none => rfl
                  | some b' => cases b <;> cases b' <;> rfl
                have h2_core : RunsWithin A (s.length * (180 * s.length + 90) + 130 * s.length + 80) s
                    ((hd :: tl) :: [true] :: env) checkConsStep2Term
                    (.ok (if tableLookup (decodeTable s) q == some b then [true] else [])) [] := by
                  have hv1 := runsWithin_var A s ((hd :: tl) :: [true] :: env) 1
                  have hv0 := runsWithin_var A s ((hd :: tl) :: [true] :: env) 0
                  have hc : RunsWithin A 4 s ((true :: r1) :: (hd :: tl) :: [true] :: env)
                      (.eqWord (.headBit (.var 0)) (.constWord [true])) (.ok [true]) [] := by
                    exact runsWithin_headEqTrue A s _ _
                  have heq' : RunsWithin A (s.length * (180 * s.length + 90) + 22) s
                      ((b :: q) :: (true :: r1) :: (hd :: tl) :: [true] :: env)
                      (.eqWord (.call1 (.tailWord (.var 0)) lookupTableRawTerm)
                        (.consBit true (.headBit (.var 0))))
                      (.ok (if tableLookup (decodeTable s) q == some b then [true] else [])) [] := by
                    have hm := heqRes.mono (c₂ := s.length * (180 * s.length + 90) + 22) (by omega)
                    simpa [hbeq_eq] using hm
                  have hin2 := runsWithin_letIn hfstC
                    (runsWithin_ite (e := .constWord [true]) (runsWithin_var A s _ 0) heq')
                  have hlet := runsWithin_letIn hrawC (runsWithin_ite (e := .constWord [true]) hc hin2)
                  have hin := runsWithin_ite (e := .constWord [true]) hv0 hlet
                  simpa [checkConsStep2Term] using (runsWithin_ite (e := .constWord []) hv1 hin).mono (by omega)
                cases hmatch : (tableLookup (decodeTable s) q == some b) with
                | true =>
                  rw [hmatch] at h2_core
                  refine ⟨r1, [true], 40 * s.length + 25,
                    s.length * (180 * s.length + 90) + 130 * s.length + 80, by omega, h1,
                    by simpa using h2_core, ?_⟩
                  simp only [checkConsistentAux, hraw, hfst, hmatch, Bool.true_and] at hcc
                  exact ⟨hnext_len, Or.inl ⟨rfl, hcc⟩⟩
                | false =>
                  rw [hmatch] at h2_core
                  refine ⟨r1, [], 40 * s.length + 25,
                    s.length * (180 * s.length + 90) + 130 * s.length + 80, by omega, h1,
                    by simpa using h2_core, ?_⟩
                  simp only [checkConsistentAux, hraw, hfst, hmatch, Bool.false_and] at hcc
                  exact ⟨hnext_len, Or.inr ⟨rfl, hcc⟩⟩
      · cases a1 with
        | nil =>
          refine ⟨[], [], 10, 10, by omega, hstep1_nil [], ?_, ⟨by simp, Or.inr ⟨rfl, hcc⟩⟩⟩
          have hv1 := runsWithin_var A s ([] :: [] :: env) 1
          simpa [checkConsStep2Term] using (runsWithin_ite
            (t := .ite (.var 0) (.letIn (.call1 (.var 0) decSndRawTerm)
              (.ite (.eqWord (.headBit (.var 0)) (.constWord [true]))
                (.letIn (.call1 (.var 1) decFstTerm)
                  (.ite (.var 0) (.eqWord (.call1 (.tailWord (.var 0)) lookupTableRawTerm)
                    (.consBit true (.headBit (.var 0)))) (.constWord [true])))
                (.constWord [true]))) (.constWord [true]))
            hv1 (runsWithin_constWord A s _ [])).mono (by omega)
        | cons hd tl =>
          obtain ⟨next, hnext_len, h1, _⟩ := hstep1_cons hd tl [] hlen
          refine ⟨next, [], 40 * s.length + 25, 10, by omega, h1, ?_, ⟨hnext_len, Or.inr ⟨rfl, hcc⟩⟩⟩
          have hv1 := runsWithin_var A s ((hd :: tl) :: [] :: env) 1
          simpa [checkConsStep2Term] using (runsWithin_ite
            (t := .ite (.var 0) (.letIn (.call1 (.var 0) decSndRawTerm)
              (.ite (.eqWord (.headBit (.var 0)) (.constWord [true]))
                (.letIn (.call1 (.var 1) decFstTerm)
                  (.ite (.var 0) (.eqWord (.call1 (.tailWord (.var 0)) lookupTableRawTerm)
                    (.consBit true (.headBit (.var 0)))) (.constWord [true])))
                (.constWord [true]))) (.constWord [true]))
            hv1 (runsWithin_constWord A s _ [])).mono (by omega))
    s.length s [true] ⟨le_rfl, Or.inl ⟨rfl, rfl⟩⟩
  rcases hloop with ⟨fin1, fin2, r, ⟨_, hinv⟩, heq⟩
  have hfin : fin2 = (if checkConsistentAux s s.length s then [true] else []) := by
    rcases hinv with ⟨rfl, hcc⟩ | ⟨rfl, hcc⟩
    · simp only [checkConsistentAux] at hcc; rw [hcc]; rfl
    · rw [hcc]; rfl
  subst hfin
  have htot := runsWithin_iter2_oracleFree
    (runsWithin_ctx A s env)
    (runsWithin_ctx A s env)
    (runsWithin_constWord A s env [true]) ⟨r, heq⟩
  exact htot.mono (by dsimp only [stepB]; omega)

/-- Step 2 of `tableWellFormedTerm`: updates `a2` (`false :: rem` while valid, `[]` on failure). -/
private def wfStep2Term : OracleTerm :=
  .ite (.var 1)
    (.letIn (.tailWord (.var 1))
      (.ite (.var 0)
        (.letIn (.call1 (.var 0) decSndRawTerm)
          (.ite (.eqWord (.headBit (.var 0)) (.constWord [true]))
            (.letIn (.call1 (.var 1) decFstTerm)
              (.ite (.var 0)
                (.ite (.eqWord (.call2 (.var 0) (.tailWord (.var 1)) encPairTerm) (.var 2))
                  (.consBit false (.tailWord (.var 1)))
                  (.constWord []))
                (.constWord [])))
            (.constWord [])))
        (.constWord [false])))
    (.constWord [])

/-- Oracle-free `OracleTerm` checking `tableWellFormedAux (var 0).length (var 1) = true`:
returns `[true]` iff `var 1` is the canonical `encodeTable T` of some table `T` with
`T.length ≤ (var 0).length`. -/
def tableWellFormedTerm : OracleTerm :=
  .eqWord
    (.iter2 (.var 0) (.constWord []) (.consBit false (.var 1)) (.constWord []) wfStep2Term)
    (.constWord [false])

/-- `tableWellFormedTerm` is oracle-free. -/
theorem isOracleFree_tableWellFormedTerm : tableWellFormedTerm.isOracleFree = true := by decide

/-- Exact specification and bilinear fuel bound for `tableWellFormedTerm`. -/
theorem runsWithin_tableWellFormedTerm (A : Oracle) (ctx bound s : Word) (rest : List Word) :
    RunsWithin A (bound.length * (180 * s.length + 100) + 15) ctx (bound :: s :: rest)
      tableWellFormedTerm (.ok (if tableWellFormedAux bound.length s then [true] else [])) [] := by
  have hloop := evalIter2_runsWithin (A := A) (ctx := ctx) (env := bound :: s :: rest)
    (s₁ := .constWord []) (s₂ := wfStep2Term) (180 * s.length + 100)
    (fun k _ a2 =>
      (∃ rem, a2 = false :: rem ∧ rem.length ≤ s.length ∧
        tableWellFormedAux bound.length s = tableWellFormedAux k rem) ∨
      (a2 = [] ∧ tableWellFormedAux bound.length s = false))
    (fun k a1 a2 hinv => by
      rcases hinv with ⟨rem, rfl, hlen, hwf⟩ | ⟨rfl, hwf⟩
      · cases rem with
        | nil =>
          refine ⟨[], [false], 1, 10, by omega, runsWithin_constWord A ctx _ [], ?_,
            Or.inl ⟨[], rfl, by simp, by simpa [tableWellFormedAux] using hwf⟩⟩
          have hv1 := runsWithin_var A ctx (a1 :: [false] :: bound :: s :: rest) 1
          have hlet := runsWithin_letIn (runsWithin_tailWord hv1)
            (runsWithin_ite (t := .letIn (.call1 (.var 0) decSndRawTerm)
              (.ite (.eqWord (.headBit (.var 0)) (.constWord [true]))
                (.letIn (.call1 (.var 1) decFstTerm)
                  (.ite (.var 0)
                    (.ite (.eqWord (.call2 (.var 0) (.tailWord (.var 1)) encPairTerm) (.var 2))
                      (.consBit false (.tailWord (.var 1))) (.constWord []))
                    (.constWord [])))
                (.constWord [])))
              (runsWithin_var A ctx _ 0) (runsWithin_constWord A ctx _ [false]))
          simpa [wfStep2Term] using (runsWithin_ite (e := .constWord []) hv1 hlet).mono (by omega)
        | cons hd tl =>
          have hv1 := runsWithin_var A ctx (a1 :: (false :: hd :: tl) :: bound :: s :: rest) 1
          have hrawC := runsWithin_call1
            (runsWithin_var A ctx ((hd :: tl) :: a1 :: (false :: hd :: tl) :: bound :: s :: rest) 0)
            (runsWithin_decSndRawTerm A ctx (hd :: tl) [[]])
          cases hraw : decSndRaw (hd :: tl) with
          | nil =>
            rw [hraw] at hrawC
            refine ⟨[], [], 1, 40 * s.length + 30, by omega, runsWithin_constWord A ctx _ [], ?_, ?_⟩
            · have hc : RunsWithin A 4 ctx
                  ([] :: (hd :: tl) :: a1 :: (false :: hd :: tl) :: bound :: s :: rest)
                  (.eqWord (.headBit (.var 0)) (.constWord [true])) (.ok []) [] := by
                exact runsWithin_headEqTrue A ctx _ _
              have hlet2 := runsWithin_letIn hrawC
                (runsWithin_ite (t := .letIn (.call1 (.var 1) decFstTerm)
                  (.ite (.var 0)
                    (.ite (.eqWord (.call2 (.var 0) (.tailWord (.var 1)) encPairTerm) (.var 2))
                      (.consBit false (.tailWord (.var 1))) (.constWord []))
                    (.constWord []))) hc (runsWithin_constWord A ctx _ []))
              have hlet1 := runsWithin_letIn (runsWithin_tailWord hv1)
                (runsWithin_ite (e := .constWord [false]) (runsWithin_var A ctx _ 0) hlet2)
              simpa [wfStep2Term] using (runsWithin_ite (e := .constWord []) hv1 hlet1).mono (by omega)
            · simp only [tableWellFormedAux, hraw] at hwf
              exact Or.inr ⟨rfl, hwf⟩
          | cons tg r1 =>
            rw [hraw] at hrawC
            cases tg with
            | false =>
              refine ⟨[], [], 1, 40 * s.length + 30, by omega, runsWithin_constWord A ctx _ [], ?_, ?_⟩
              · have hc : RunsWithin A 4 ctx
                    ((false :: r1) :: (hd :: tl) :: a1 :: (false :: hd :: tl) :: bound :: s :: rest)
                    (.eqWord (.headBit (.var 0)) (.constWord [true])) (.ok []) [] := by
                  exact runsWithin_headEqTrue A ctx _ _
                have hlet2 := runsWithin_letIn hrawC
                  (runsWithin_ite (t := .letIn (.call1 (.var 1) decFstTerm)
                    (.ite (.var 0)
                      (.ite (.eqWord (.call2 (.var 0) (.tailWord (.var 1)) encPairTerm) (.var 2))
                        (.consBit false (.tailWord (.var 1))) (.constWord []))
                      (.constWord []))) hc (runsWithin_constWord A ctx _ []))
                have hlet1 := runsWithin_letIn (runsWithin_tailWord hv1)
                  (runsWithin_ite (e := .constWord [false]) (runsWithin_var A ctx _ 0) hlet2)
                simpa [wfStep2Term] using (runsWithin_ite (e := .constWord []) hv1 hlet1).mono (by omega)
              · simp only [tableWellFormedAux, hraw] at hwf
                exact Or.inr ⟨rfl, hwf⟩
            | true =>
              have hlt := decSndRaw_length_lt (hd :: tl) r1 hraw
              have hfstC := runsWithin_call1
                (runsWithin_var A ctx
                  ((true :: r1) :: (hd :: tl) :: a1 :: (false :: hd :: tl) :: bound :: s :: rest) 1)
                (runsWithin_decFstTerm A ctx (hd :: tl) [[]])
              cases hfst : decFst (hd :: tl) with
              | nil =>
                rw [hfst] at hfstC
                refine ⟨[], [], 1, 130 * s.length + 60, by omega, runsWithin_constWord A ctx _ [],
                  ?_, ?_⟩
                · have hc : RunsWithin A 4 ctx
                      ((true :: r1) :: (hd :: tl) :: a1 :: (false :: hd :: tl) :: bound :: s :: rest)
                      (.eqWord (.headBit (.var 0)) (.constWord [true])) (.ok [true]) [] := by
                    exact runsWithin_headEqTrue A ctx _ _
                  have hlet3 := runsWithin_letIn hfstC
                    (runsWithin_ite (t := .ite (.eqWord (.call2 (.var 0) (.tailWord (.var 1)) encPairTerm) (.var 2))
                      (.consBit false (.tailWord (.var 1))) (.constWord []))
                      (runsWithin_var A ctx _ 0) (runsWithin_constWord A ctx _ []))
                  have hlet2 := runsWithin_letIn hrawC
                    (runsWithin_ite (e := .constWord []) hc hlet3)
                  have hlet1 := runsWithin_letIn (runsWithin_tailWord hv1)
                    (runsWithin_ite (e := .constWord [false]) (runsWithin_var A ctx _ 0) hlet2)
                  simpa [wfStep2Term] using (runsWithin_ite (e := .constWord []) hv1 hlet1).mono (by omega)
                · simp only [tableWellFormedAux, hraw, hfst] at hwf
                  exact Or.inr ⟨rfl, hwf⟩
              | cons b q =>
                rw [hfst] at hfstC
                have hfl : (b :: q).length ≤ (hd :: tl).length := hfst ▸ decFst_length_le (hd :: tl)
                have hbq_len : (b :: q).length = q.length + 1 := List.length_cons
                have hencC := runsWithin_call2
                  (runsWithin_var A ctx
                    ((b :: q) :: (true :: r1) :: (hd :: tl) :: a1 :: (false :: hd :: tl) :: bound :: s :: rest) 0)
                  (runsWithin_tailWord (runsWithin_var A ctx _ 1))
                  (runsWithin_encPairTerm A ctx (b :: q) r1 [])
                have heqC := runsWithin_eqWord hencC (runsWithin_var A ctx _ 2)
                by_cases hcanon : encPair (b :: q) r1 = hd :: tl
                · have hbeq : (encPair (b :: q) r1 == hd :: tl) = true := beq_iff_eq.mpr hcanon
                  refine ⟨[], false :: r1, 1, 175 * s.length + 90, by omega,
                    runsWithin_constWord A ctx _ [], ?_, ?_⟩
                  · have hc : RunsWithin A 4 ctx
                        ((true :: r1) :: (hd :: tl) :: a1 :: (false :: hd :: tl) :: bound :: s :: rest)
                        (.eqWord (.headBit (.var 0)) (.constWord [true])) (.ok [true]) [] := by
                      exact runsWithin_headEqTrue A ctx _ _
                    have heqT : RunsWithin A (26 * (b :: q).length + 25) ctx
                        ((b :: q) :: (true :: r1) :: (hd :: tl) :: a1 :: (false :: hd :: tl) :: bound :: s :: rest)
                        (.eqWord (.call2 (.var 0) (.tailWord (.var 1)) encPairTerm) (.var 2))
                        (.ok [true]) [] := by simpa [hbeq] using heqC.mono (by omega)
                    have hin4 := runsWithin_ite (e := .constWord []) heqT
                      (runsWithin_consBit false (runsWithin_tailWord (runsWithin_var A ctx _ 1)))
                    have hlet3 := runsWithin_letIn hfstC
                      (runsWithin_ite (e := .constWord []) (runsWithin_var A ctx _ 0) hin4)
                    have hlet2 := runsWithin_letIn hrawC
                      (runsWithin_ite (e := .constWord []) hc hlet3)
                    have hlet1 := runsWithin_letIn (runsWithin_tailWord hv1)
                      (runsWithin_ite (e := .constWord [false]) (runsWithin_var A ctx _ 0) hlet2)
                    simpa [wfStep2Term] using (runsWithin_ite (e := .constWord []) hv1 hlet1).mono (by omega)
                  · simp only [tableWellFormedAux, hraw, hfst, hbeq, Bool.true_and] at hwf
                    exact Or.inl ⟨r1, rfl, by omega, hwf⟩
                · have hbeq : (encPair (b :: q) r1 == hd :: tl) = false := beq_false_of_ne hcanon
                  refine ⟨[], [], 1, 175 * s.length + 90, by omega,
                    runsWithin_constWord A ctx _ [], ?_, ?_⟩
                  · have hc : RunsWithin A 4 ctx
                        ((true :: r1) :: (hd :: tl) :: a1 :: (false :: hd :: tl) :: bound :: s :: rest)
                        (.eqWord (.headBit (.var 0)) (.constWord [true])) (.ok [true]) [] := by
                      exact runsWithin_headEqTrue A ctx _ _
                    have heqF : RunsWithin A (26 * (b :: q).length + 25) ctx
                        ((b :: q) :: (true :: r1) :: (hd :: tl) :: a1 :: (false :: hd :: tl) :: bound :: s :: rest)
                        (.eqWord (.call2 (.var 0) (.tailWord (.var 1)) encPairTerm) (.var 2))
                        (.ok []) [] := by simpa [hbeq] using heqC.mono (by omega)
                    have hin4 := runsWithin_ite (t := .consBit false (.tailWord (.var 1)))
                      heqF (runsWithin_constWord A ctx _ [])
                    have hlet3 := runsWithin_letIn hfstC
                      (runsWithin_ite (e := .constWord []) (runsWithin_var A ctx _ 0) hin4)
                    have hlet2 := runsWithin_letIn hrawC
                      (runsWithin_ite (e := .constWord []) hc hlet3)
                    have hlet1 := runsWithin_letIn (runsWithin_tailWord hv1)
                      (runsWithin_ite (e := .constWord [false]) (runsWithin_var A ctx _ 0) hlet2)
                    simpa [wfStep2Term] using (runsWithin_ite (e := .constWord []) hv1 hlet1).mono (by omega)
                  · simp only [tableWellFormedAux, hraw, hfst, hbeq, Bool.false_and] at hwf
                    exact Or.inr ⟨rfl, hwf⟩
      · refine ⟨[], [], 1, 5, by omega, runsWithin_constWord A ctx _ [], ?_, Or.inr ⟨rfl, hwf⟩⟩
        have hv1 := runsWithin_var A ctx (a1 :: [] :: bound :: s :: rest) 1
        simpa [wfStep2Term] using (runsWithin_ite
          (t := .letIn (.tailWord (.var 1))
            (.ite (.var 0)
              (.letIn (.call1 (.var 0) decSndRawTerm)
                (.ite (.eqWord (.headBit (.var 0)) (.constWord [true]))
                  (.letIn (.call1 (.var 1) decFstTerm)
                    (.ite (.var 0)
                      (.ite (.eqWord (.call2 (.var 0) (.tailWord (.var 1)) encPairTerm) (.var 2))
                        (.consBit false (.tailWord (.var 1))) (.constWord []))
                      (.constWord [])))
                  (.constWord [])))
              (.constWord [false])))
          hv1 (runsWithin_constWord A ctx _ [])).mono (by omega))
    bound.length [] (false :: s) (Or.inl ⟨s, rfl, le_rfl, rfl⟩)
  rcases hloop with ⟨_, fin2, r, hinv, heq⟩
  have hiter := runsWithin_iter2_oracleFree
    (runsWithin_var A ctx (bound :: s :: rest) 0)
    (runsWithin_constWord A ctx (bound :: s :: rest) [])
    (runsWithin_consBit false (runsWithin_var A ctx (bound :: s :: rest) 1)) ⟨r, heq⟩
  have heqW := runsWithin_eqWord hiter (runsWithin_constWord A ctx (bound :: s :: rest) [false])
  have hmatch : (fin2 == [false]) = tableWellFormedAux bound.length s := by
    rcases hinv with ⟨rem, rfl, _, hwf⟩ | ⟨rfl, hwf⟩
    · rw [hwf]; cases rem <;> rfl
    · rw [hwf]; rfl
  rw [hmatch] at heqW
  exact heqW.mono (by omega)

/-! ## Section 2: Environment Reindexing and Query-Substitution Compilers -/

/-- Lift an environment reindexing map `f : Nat → Nat` across one newly pushed binder (`0 ↦ 0`). -/
def liftIdx (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => f n + 1

/-- Reindex free variable references in an `OracleTerm` along `f : Nat → Nat`. -/
def reindexEnv (f : Nat → Nat) : OracleTerm → OracleTerm
  | .var i => .var (f i)
  | .ctx => .ctx
  | .constWord w => .constWord w
  | .consBit b e => .consBit b (reindexEnv f e)
  | .headBit e => .headBit (reindexEnv f e)
  | .tailWord e => .tailWord (reindexEnv f e)
  | .eqWord e₁ e₂ => .eqWord (reindexEnv f e₁) (reindexEnv f e₂)
  | .ite c t e => .ite (reindexEnv f c) (reindexEnv f t) (reindexEnv f e)
  | .letIn v b => .letIn (reindexEnv f v) (reindexEnv (liftIdx f) b)
  | .withCtx c b => .withCtx (reindexEnv f c) (reindexEnv f b)
  | .query q => .query (reindexEnv f q)
  | .call2 a b body => .call2 (reindexEnv f a) (reindexEnv f b) body
  | .iter2 cnt i₁ i₂ s₁ s₂ =>
      .iter2 (reindexEnv f cnt) (reindexEnv f i₁) (reindexEnv f i₂)
        (reindexEnv (liftIdx (liftIdx f)) s₁) (reindexEnv (liftIdx (liftIdx f)) s₂)
  | .fail => .fail
  | .catchFail e₁ e₂ => .catchFail (reindexEnv f e₁) (reindexEnv f e₂)

/-- `reindexEnv` preserves `isOracleFree`. -/
theorem isOracleFree_reindexEnv (f : Nat → Nat) (e : OracleTerm) :
    (reindexEnv f e).isOracleFree = e.isOracleFree := by
  induction e generalizing f with
  | var _ | ctx | constWord _ | fail => rfl
  | consBit _ e ih | headBit e ih | tailWord e ih | query e ih =>
    simp [reindexEnv, OracleTerm.isOracleFree, ih]
  | eqWord e₁ e₂ ih₁ ih₂ | letIn e₁ e₂ ih₁ ih₂ | withCtx e₁ e₂ ih₁ ih₂ | catchFail e₁ e₂ ih₁ ih₂ =>
    simp [reindexEnv, OracleTerm.isOracleFree, ih₁, ih₂]
  | ite c t e ihc iht ihe => simp [reindexEnv, OracleTerm.isOracleFree, ihc, iht, ihe]
  | call2 a b body iha ihb _ => simp [reindexEnv, OracleTerm.isOracleFree, iha, ihb]
  | iter2 cnt i₁ i₂ s₁ s₂ ihc ih1 ih2 ihs1 ihs2 =>
    simp [reindexEnv, OracleTerm.isOracleFree, ihc, ih1, ih2, ihs1, ihs2]

private theorem env_agree_lift {env env' : List Word} {f : Nat → Nat}
    (h : ∀ i, env'.getD (f i) [] = env.getD i []) (v : Word) :
    ∀ i, (v :: env').getD (liftIdx f i) [] = (v :: env).getD i []
  | 0 => rfl
  | i + 1 => h i

/-- Mutual semantic invariance of `evalTerm` and `evalIter2` under `reindexEnv`. -/
theorem evalTerm_and_iter_reindexEnv (A : Oracle) :
    ∀ fuel : Nat,
      (∀ ctx env env' f e, (∀ i, env'.getD (f i) [] = env.getD i []) →
        evalTerm A fuel ctx env' (reindexEnv f e) = evalTerm A fuel ctx env e) ∧
      (∀ ctx env env' f s₁ s₂ k a1 a2, (∀ i, env'.getD (f i) [] = env.getD i []) →
        evalIter2 A fuel ctx env' (reindexEnv (liftIdx (liftIdx f)) s₁)
          (reindexEnv (liftIdx (liftIdx f)) s₂) k a1 a2 =
          evalIter2 A fuel ctx env s₁ s₂ k a1 a2) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    cases fuel with
    | zero =>
      exact ⟨fun _ _ _ _ _ _ => by simp [evalTerm],
        fun _ _ _ _ _ _ k _ _ _ => by cases k <;> simp [evalIter2]⟩
    | succ fuel =>
      have ihT := fun m (hm : m ≤ fuel) => (ih m (Nat.lt_succ_of_le hm)).1
      have ihI := fun m (hm : m ≤ fuel) => (ih m (Nat.lt_succ_of_le hm)).2
      have hT : ∀ ctx env env' f e, (∀ i, env'.getD (f i) [] = env.getD i []) →
          evalTerm A (fuel + 1) ctx env' (reindexEnv f e) = evalTerm A (fuel + 1) ctx env e := by
        intro ctx env env' f e hagree
        cases e with
        | var i => simp only [reindexEnv, evalTerm]; rw [hagree i]
        | ctx | constWord _ | fail => simp [reindexEnv, evalTerm]
        | consBit b e => simp only [reindexEnv, evalTerm, bindEval, ihT fuel le_rfl ctx env env' f e hagree]
        | headBit e => simp only [reindexEnv, evalTerm, bindEval, ihT fuel le_rfl ctx env env' f e hagree]
        | tailWord e => simp only [reindexEnv, evalTerm, bindEval, ihT fuel le_rfl ctx env env' f e hagree]
        | query q => simp only [reindexEnv, evalTerm, bindEval, ihT fuel le_rfl ctx env env' f q hagree]
        | eqWord e₁ e₂ =>
          simp only [reindexEnv, evalTerm, bindEval, ihT fuel le_rfl ctx env env' f e₁ hagree]
          rcases evalTerm A fuel ctx env e₁ with ⟨st₁, r₁, qs₁⟩
          cases st₁ with
          | ok _ => dsimp only; rw [ihT (min r₁ fuel) (Nat.min_le_right _ _) ctx env env' f e₂ hagree]
          | failed | timeout => rfl
        | ite c t e =>
          simp only [reindexEnv, evalTerm, bindEval, ihT fuel le_rfl ctx env env' f c hagree]
          rcases evalTerm A fuel ctx env c with ⟨st₁, r₁, qs₁⟩
          cases st₁ with
          | ok _ => dsimp only; split_ifs <;> rw [ihT (min r₁ fuel) (Nat.min_le_right _ _) ctx env env' f _ hagree]
          | failed | timeout => rfl
        | letIn v b =>
          simp only [reindexEnv, evalTerm, bindEval, ihT fuel le_rfl ctx env env' f v hagree]
          rcases evalTerm A fuel ctx env v with ⟨st₁, r₁, qs₁⟩
          cases st₁ with
          | ok vv =>
            dsimp only
            rw [ihT (min r₁ fuel) (Nat.min_le_right _ _) ctx (vv :: env) (vv :: env')
              (liftIdx f) b (env_agree_lift hagree vv)]
          | failed | timeout => rfl
        | withCtx c b =>
          simp only [reindexEnv, evalTerm, bindEval, ihT fuel le_rfl ctx env env' f c hagree]
          rcases evalTerm A fuel ctx env c with ⟨st₁, r₁, qs₁⟩
          cases st₁ with
          | ok vc => dsimp only; rw [ihT (min r₁ fuel) (Nat.min_le_right _ _) vc env env' f b hagree]
          | failed | timeout => rfl
        | call2 a b body =>
          simp only [reindexEnv, evalTerm, bindEval, ihT fuel le_rfl ctx env env' f a hagree]
          rcases evalTerm A fuel ctx env a with ⟨st₁, r₁, qs₁⟩
          cases st₁ with
          | ok _ => dsimp only; rw [ihT (min r₁ fuel) (Nat.min_le_right _ _) ctx env env' f b hagree]
          | failed | timeout => rfl
        | iter2 cnt i₁ i₂ s₁ s₂ =>
          simp only [reindexEnv, evalTerm, bindEval, ihT fuel le_rfl ctx env env' f cnt hagree]
          rcases evalTerm A fuel ctx env cnt with ⟨stc, rc, qsc⟩
          cases stc with
          | ok vc =>
            dsimp only
            have hmc : min rc fuel ≤ fuel := Nat.min_le_right _ _
            rw [ihT (min rc fuel) hmc ctx env env' f i₁ hagree]
            rcases evalTerm A (min rc fuel) ctx env i₁ with ⟨st1, r1, qs1⟩
            cases st1 with
            | ok v1 =>
              dsimp only
              have hm1 : min r1 (min rc fuel) ≤ fuel := le_trans (Nat.min_le_right _ _) hmc
              rw [ihT (min r1 (min rc fuel)) hm1 ctx env env' f i₂ hagree]
              rcases evalTerm A (min r1 (min rc fuel)) ctx env i₂ with ⟨st2, r2, qs2⟩
              cases st2 with
              | ok v2 =>
                dsimp only
                have hm2 : min r2 (min r1 (min rc fuel)) ≤ fuel := le_trans (Nat.min_le_right _ _) hm1
                rw [ihI (min r2 (min r1 (min rc fuel))) hm2 ctx env env' f s₁ s₂ vc.length v1 v2 hagree]
              | failed | timeout => rfl
            | failed | timeout => rfl
          | failed | timeout => rfl
        | catchFail e₁ e₂ =>
          simp only [reindexEnv, evalTerm, ihT fuel le_rfl ctx env env' f e₁ hagree]
          rcases evalTerm A fuel ctx env e₁ with ⟨st₁, r₁, qs₁⟩
          cases st₁ with
          | failed => dsimp only; rw [ihT (min r₁ fuel) (Nat.min_le_right _ _) ctx env env' f e₂ hagree]
          | ok _ | timeout => rfl
      refine ⟨hT, fun ctx env env' f s₁ s₂ k a1 a2 hagree => ?_⟩
      cases k with
      | zero => simp [evalIter2]
      | succ k' =>
        simp only [evalIter2, bindEval,
          ihT fuel le_rfl ctx (a1 :: a2 :: env) (a1 :: a2 :: env') (liftIdx (liftIdx f)) s₁
            (env_agree_lift (env_agree_lift hagree a2) a1)]
        rcases evalTerm A fuel ctx (a1 :: a2 :: env) s₁ with ⟨st₁, r₁, qs₁⟩
        cases st₁ with
        | ok v₁ =>
          dsimp only
          have hm1 : min r₁ fuel ≤ fuel := Nat.min_le_right _ _
          rw [ihT (min r₁ fuel) hm1 ctx (a1 :: a2 :: env) (a1 :: a2 :: env') (liftIdx (liftIdx f)) s₂
            (env_agree_lift (env_agree_lift hagree a2) a1)]
          rcases evalTerm A (min r₁ fuel) ctx (a1 :: a2 :: env) s₂ with ⟨st₂, r₂, qs₂⟩
          cases st₂ with
          | ok v₂ =>
            dsimp only
            have hm2 : min r₂ (min r₁ fuel) ≤ fuel := le_trans (Nat.min_le_right _ _) hm1
            rw [ihI (min r₂ (min r₁ fuel)) hm2 ctx env env' f s₁ s₂ k' v₁ v₂ hagree]
          | failed | timeout => rfl
        | failed | timeout => rfl

/-- `RunsWithin` preservation under `reindexEnv`. -/
theorem runsWithin_reindexEnv {A : Oracle} {c : Nat} {ctx : Word} {env env' : List Word}
    {f : Nat → Nat} {e : OracleTerm} {st : EvalOutcome} {qs : List Word}
    (hagree : ∀ i, env'.getD (f i) [] = env.getD i [])
    (h : RunsWithin A c ctx env e st qs) :
    RunsWithin A c ctx env' (reindexEnv f e) st qs := by
  rcases h with ⟨hne, r, heq⟩
  exact ⟨hne, r, by rw [(evalTerm_and_iter_reindexEnv A c).1 ctx env env' f e hagree]; exact heq⟩

/-! ### Failure-Propagation Helpers for `RunsWithin` -/

private theorem rw_consBit_fail {A : Oracle} {c : Nat} {ctx : Word} {env : List Word}
    {e : OracleTerm} {qs : List Word} (b : Bool) (h : RunsWithin A c ctx env e .failed qs) :
    RunsWithin A (c + 1) ctx env (.consBit b e) .failed qs := by
  rcases h with ⟨_, r, heq⟩; exact ⟨failed_ne_timeout, r, by simp [evalTerm, bindEval, heq]⟩

private theorem rw_headBit_fail {A : Oracle} {c : Nat} {ctx : Word} {env : List Word}
    {e : OracleTerm} {qs : List Word} (h : RunsWithin A c ctx env e .failed qs) :
    RunsWithin A (c + 1) ctx env (.headBit e) .failed qs := by
  rcases h with ⟨_, r, heq⟩; exact ⟨failed_ne_timeout, r, by simp [evalTerm, bindEval, heq]⟩

private theorem rw_tailWord_fail {A : Oracle} {c : Nat} {ctx : Word} {env : List Word}
    {e : OracleTerm} {qs : List Word} (h : RunsWithin A c ctx env e .failed qs) :
    RunsWithin A (c + 1) ctx env (.tailWord e) .failed qs := by
  rcases h with ⟨_, r, heq⟩; exact ⟨failed_ne_timeout, r, by simp [evalTerm, bindEval, heq]⟩

private theorem rw_eqWord_failL {A : Oracle} {c : Nat} {ctx : Word} {env : List Word}
    {e₁ e₂ : OracleTerm} {qs : List Word} (h : RunsWithin A c ctx env e₁ .failed qs) :
    RunsWithin A (c + 1) ctx env (.eqWord e₁ e₂) .failed qs := by
  rcases h with ⟨_, r, heq⟩; exact ⟨failed_ne_timeout, r, by simp [evalTerm, bindEval, heq]⟩

private theorem rw_eqWord_failR {A : Oracle} {c₁ c₂ : Nat} {ctx : Word} {env : List Word}
    {e₁ e₂ : OracleTerm} {v₁ : Word} {qs₁ qs₂ : List Word}
    (h₁ : RunsWithin A c₁ ctx env e₁ (.ok v₁) qs₁)
    (h₂ : RunsWithin A c₂ ctx env e₂ .failed qs₂) :
    RunsWithin A (c₁ + c₂ + 1) ctx env (.eqWord e₁ e₂) .failed (qs₁ ++ qs₂) := by
  obtain ⟨r₁, hr₁ge, hr₁le, heq₁⟩ := h₁.eval_ge (Nat.le_add_right c₁ c₂)
  obtain ⟨r₂, _, _, heq₂⟩ := h₂.eval_ge (by omega : c₂ ≤ r₁)
  exact ⟨failed_ne_timeout, r₂, by simp [evalTerm, bindEval, heq₁, Nat.min_eq_left hr₁le, heq₂]⟩

private theorem rw_ite_fail {A : Oracle} {c : Nat} {ctx : Word} {env : List Word}
    {cond t e : OracleTerm} {qs : List Word} (h : RunsWithin A c ctx env cond .failed qs) :
    RunsWithin A (c + 1) ctx env (.ite cond t e) .failed qs := by
  rcases h with ⟨_, r, heq⟩; exact ⟨failed_ne_timeout, r, by simp [evalTerm, bindEval, heq]⟩

private theorem rw_letIn_fail {A : Oracle} {c : Nat} {ctx : Word} {env : List Word}
    {v b : OracleTerm} {qs : List Word} (h : RunsWithin A c ctx env v .failed qs) :
    RunsWithin A (c + 1) ctx env (.letIn v b) .failed qs := by
  rcases h with ⟨_, r, heq⟩; exact ⟨failed_ne_timeout, r, by simp [evalTerm, bindEval, heq]⟩

private theorem rw_withCtx_fail {A : Oracle} {c : Nat} {ctx : Word} {env : List Word}
    {ce b : OracleTerm} {qs : List Word} (h : RunsWithin A c ctx env ce .failed qs) :
    RunsWithin A (c + 1) ctx env (.withCtx ce b) .failed qs := by
  rcases h with ⟨_, r, heq⟩; exact ⟨failed_ne_timeout, r, by simp [evalTerm, bindEval, heq]⟩

private theorem rw_call2_fail1 {A : Oracle} {c : Nat} {ctx : Word} {env : List Word}
    {a b body : OracleTerm} {qs : List Word} (h : RunsWithin A c ctx env a .failed qs) :
    RunsWithin A (c + 1) ctx env (.call2 a b body) .failed qs := by
  rcases h with ⟨_, r, heq⟩; exact ⟨failed_ne_timeout, r, by simp [evalTerm, bindEval, heq]⟩

private theorem rw_call2_fail2 {A : Oracle} {c₁ c₂ : Nat} {ctx : Word} {env : List Word}
    {a b body : OracleTerm} {va : Word} {qs₁ qs₂ : List Word}
    (h₁ : RunsWithin A c₁ ctx env a (.ok va) qs₁)
    (h₂ : RunsWithin A c₂ ctx env b .failed qs₂) :
    RunsWithin A (c₁ + c₂ + 1) ctx env (.call2 a b body) .failed (qs₁ ++ qs₂) := by
  obtain ⟨r₁, hr₁ge, hr₁le, heq₁⟩ := h₁.eval_ge (Nat.le_add_right c₁ c₂)
  obtain ⟨r₂, _, _, heq₂⟩ := h₂.eval_ge (by omega : c₂ ≤ r₁)
  exact ⟨failed_ne_timeout, r₂, by simp [evalTerm, bindEval, heq₁, Nat.min_eq_left hr₁le, heq₂]⟩

private theorem rw_iter2_failC {A : Oracle} {c : Nat} {ctx : Word} {env : List Word}
    {cnt i₁ i₂ s₁ s₂ : OracleTerm} {qs : List Word} (h : RunsWithin A c ctx env cnt .failed qs) :
    RunsWithin A (c + 1) ctx env (.iter2 cnt i₁ i₂ s₁ s₂) .failed qs := by
  rcases h with ⟨_, r, heq⟩; exact ⟨failed_ne_timeout, r, by simp [evalTerm, bindEval, heq]⟩

private theorem rw_iter2_fail1 {A : Oracle} {cc c₁ : Nat} {ctx : Word} {env : List Word}
    {cnt i₁ i₂ s₁ s₂ : OracleTerm} {wc : Word} {qsc qs₁ : List Word}
    (hc : RunsWithin A cc ctx env cnt (.ok wc) qsc)
    (h₁ : RunsWithin A c₁ ctx env i₁ .failed qs₁) :
    RunsWithin A (cc + c₁ + 1) ctx env (.iter2 cnt i₁ i₂ s₁ s₂) .failed (qsc ++ qs₁) := by
  obtain ⟨r₁, hr₁ge, hr₁le, heq₁⟩ := hc.eval_ge (Nat.le_add_right cc c₁)
  obtain ⟨r₂, _, _, heq₂⟩ := h₁.eval_ge (by omega : c₁ ≤ r₁)
  exact ⟨failed_ne_timeout, r₂, by simp [evalTerm, bindEval, heq₁, Nat.min_eq_left hr₁le, heq₂]⟩

private theorem rw_iter2_fail2 {A : Oracle} {cc c₁ c₂ : Nat} {ctx : Word} {env : List Word}
    {cnt i₁ i₂ s₁ s₂ : OracleTerm} {wc w₁ : Word} {qsc qs₁ qs₂ : List Word}
    (hc : RunsWithin A cc ctx env cnt (.ok wc) qsc)
    (h₁ : RunsWithin A c₁ ctx env i₁ (.ok w₁) qs₁)
    (h₂ : RunsWithin A c₂ ctx env i₂ .failed qs₂) :
    RunsWithin A (cc + c₁ + c₂ + 1) ctx env (.iter2 cnt i₁ i₂ s₁ s₂) .failed (qsc ++ (qs₁ ++ qs₂)) := by
  obtain ⟨r₁, hr₁ge, hr₁le, heq₁⟩ := hc.eval_ge (by omega : cc ≤ cc + c₁ + c₂)
  obtain ⟨r₂, hr₂ge, hr₂le, heq₂⟩ := h₁.eval_ge (by omega : c₁ ≤ r₁)
  obtain ⟨r₃, _, _, heq₃⟩ := h₂.eval_ge (by omega : c₂ ≤ r₂)
  exact ⟨failed_ne_timeout, r₃, by
    simp [evalTerm, bindEval, heq₁, Nat.min_eq_left hr₁le, heq₂, Nat.min_eq_left hr₂le, heq₃]⟩

private theorem rw_iter2_general {A : Oracle} {cc c₁ c₂ cloop : Nat}
    {ctx : Word} {env : List Word} {cnt i₁ i₂ s₁ s₂ : OracleTerm}
    {wc w₁ w₂ : Word} {st : EvalOutcome}
    (hc : RunsWithin A cc ctx env cnt (.ok wc) [])
    (hi₁ : RunsWithin A c₁ ctx env i₁ (.ok w₁) [])
    (hi₂ : RunsWithin A c₂ ctx env i₂ (.ok w₂) [])
    (hne : st ≠ .timeout)
    (hloop : ∃ r, evalIter2 A cloop ctx env s₁ s₂ wc.length w₁ w₂ = (st, r, [])) :
    RunsWithin A (cc + c₁ + c₂ + cloop + 1) ctx env (.iter2 cnt i₁ i₂ s₁ s₂) st [] := by
  obtain ⟨r₁, hr₁ge, hr₁le, heq₁⟩ := hc.eval_ge (by omega : cc ≤ cc + c₁ + c₂ + cloop)
  obtain ⟨r₂, hr₂ge, hr₂le, heq₂⟩ := hi₁.eval_ge (by omega : c₁ ≤ r₁)
  obtain ⟨r₃, hr₃ge, hr₃le, heq₃⟩ := hi₂.eval_ge (by omega : c₂ ≤ r₂)
  obtain ⟨rl, heql⟩ := hloop
  have hadd := (evalTerm_and_iter_fuel_add A (r₃ - cloop) cloop).2
    ctx env s₁ s₂ wc.length w₁ w₂ st rl [] hne heql
  rw [show cloop + (r₃ - cloop) = r₃ by omega] at hadd
  refine ⟨hne, rl + (r₃ - cloop), ?_⟩
  simp only [evalTerm, bindEval, heq₁, Nat.min_eq_left hr₁le, heq₂, Nat.min_eq_left hr₂le,
    heq₃, Nat.min_eq_left hr₃le, hadd, List.nil_append]

/-! ### Finite-Condition Hardcoding Compiler (`hardcodeTerm`) -/

/-- Canonical list representation of a finite oracle condition `σ : FinCond`. -/
noncomputable def finCondToTable (σ : FinCond) : List (Word × Bool) :=
  σ.dom.toList.map (fun w => (w, σ.val w))

/-- Lookup in `finCondToTable σ` returns `some (σ.val q)` iff `q ∈ σ.dom`. -/
theorem tableLookup_finCondToTable (σ : FinCond) (q : Word) :
    tableLookup (finCondToTable σ) q = if q ∈ σ.dom then some (σ.val q) else none := by
  have haux : ∀ (l : List Word),
      tableLookup (l.map (fun w => (w, σ.val w))) q =
        if q ∈ l then some (σ.val q) else none := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons, tableLookup, List.mem_cons]
      by_cases hqa : a = q
      · subst hqa; simp
      · have hbeq : (a == q) = false := beq_false_of_ne hqa
        have hne : q ≠ a := fun h => hqa h.symm
        simp [hbeq, hne, ih]
  unfold finCondToTable; rw [haux]; simp

/-- `finCondToTable σ` is always consistent. -/
theorem tableConsistent_finCondToTable (σ : FinCond) : TableConsistent (finCondToTable σ) := by
  intro p₁ h1 p₂ h2 heq
  simp only [finCondToTable, List.mem_map] at h1 h2
  rcases h1 with ⟨w₁, _, rfl⟩; rcases h2 with ⟨w₂, _, rfl⟩
  dsimp only at heq ⊢; rw [heq]

/-- Oracle-free compiler hardcoding a query-answer table stored in the second projection of `ctx`
(`ctx = encPair userCtx tableWord`), answering missing queries with `false` (`σ.toOracle`). -/
def hardcodeTerm : OracleTerm → OracleTerm
  | .var i => .var i
  | .ctx => .call1 .ctx decFstTerm
  | .constWord w => .constWord w
  | .consBit b e => .consBit b (hardcodeTerm e)
  | .headBit e => .headBit (hardcodeTerm e)
  | .tailWord e => .tailWord (hardcodeTerm e)
  | .eqWord e₁ e₂ => .eqWord (hardcodeTerm e₁) (hardcodeTerm e₂)
  | .ite c t e => .ite (hardcodeTerm c) (hardcodeTerm t) (hardcodeTerm e)
  | .letIn v b => .letIn (hardcodeTerm v) (hardcodeTerm b)
  | .withCtx c b =>
      .withCtx (.call2 (hardcodeTerm c) (.call1 .ctx decSndTerm) encPairTerm) (hardcodeTerm b)
  | .query q =>
      .letIn (hardcodeTerm q)
        (.withCtx (.call1 .ctx decSndTerm)
          (.eqWord (.call1 (.var 0) lookupTableRawTerm) (.constWord [true, true])))
  | .call2 a b body => .call2 (hardcodeTerm a) (hardcodeTerm b) (hardcodeTerm body)
  | .iter2 cnt i₁ i₂ s₁ s₂ =>
      .iter2 (hardcodeTerm cnt) (hardcodeTerm i₁) (hardcodeTerm i₂)
        (hardcodeTerm s₁) (hardcodeTerm s₂)
  | .fail => .fail
  | .catchFail e₁ e₂ => .catchFail (hardcodeTerm e₁) (hardcodeTerm e₂)

/-- `hardcodeTerm e` is always oracle-free. -/
theorem isOracleFree_hardcodeTerm (e : OracleTerm) : (hardcodeTerm e).isOracleFree = true := by
  induction e with
  | var _ | constWord _ | fail => rfl
  | ctx => simp [hardcodeTerm, OracleTerm.call1, OracleTerm.isOracleFree, isOracleFree_decFstTerm]
  | consBit _ e ih | headBit e ih | tailWord e ih => simp [hardcodeTerm, OracleTerm.isOracleFree, ih]
  | query q ih =>
    simp [hardcodeTerm, OracleTerm.call1, OracleTerm.isOracleFree, ih,
      isOracleFree_decSndTerm.2, isOracleFree_lookupTableRawTerm]
  | withCtx c b ihc ihb =>
    simp [hardcodeTerm, OracleTerm.call1, OracleTerm.isOracleFree, ihc, ihb,
      isOracleFree_decSndTerm.2, isOracleFree_encPairTerm]
  | eqWord e₁ e₂ ih₁ ih₂ | letIn e₁ e₂ ih₁ ih₂ | catchFail e₁ e₂ ih₁ ih₂ =>
    simp [hardcodeTerm, OracleTerm.isOracleFree, ih₁, ih₂]
  | ite c t e ihc iht ihe | call2 c t e ihc iht ihe =>
    simp [hardcodeTerm, OracleTerm.isOracleFree, ihc, iht, ihe]
  | iter2 cnt i₁ i₂ s₁ s₂ ihc ih1 ih2 ihs1 ihs2 =>
    simp [hardcodeTerm, OracleTerm.isOracleFree, ihc, ih1, ih2, ihs1, ihs2]

/-- Per-step fuel overhead constant for `hardcodeTerm` on word bound `W` and table length `S`. -/
def hardcodeStepK (W S : Nat) : Nat :=
  S * (180 * S + 90) + 250 * W + 150 * S + 200

private theorem hardcodeStepK_mono {W₁ W₂ S : Nat} (h : W₁ ≤ W₂) :
    hardcodeStepK W₁ S ≤ hardcodeStepK W₂ S := by unfold hardcodeStepK; omega

private theorem mul_step_add {a b c K₁ K₂ K ov : Nat}
    (h1 : c ≤ b) (h2 : b ≤ a) (hK1 : K₁ ≤ K) (hK2 : K₂ ≤ K) (hov : ov ≤ K) :
    (a - b) * K₁ + (b - c) * K₂ + ov ≤ (a + 1 - c) * K := by
  have hm1 : (a - b) * K₁ ≤ (a - b) * K := Nat.mul_le_mul_left _ hK1
  have hm2 : (b - c) * K₂ ≤ (b - c) * K := Nat.mul_le_mul_left _ hK2
  have hsum : (a - b) * K + (b - c) * K + K = (a + 1 - c) * K := by
    rw [← Nat.add_mul, show (a - b) + (b - c) = a - c by omega]
    rw [show a + 1 - c = (a - c) + 1 by omega, Nat.add_mul, Nat.one_mul]
  omega

/-- Exact mutual simulation theorem for `hardcodeTerm`: for any `σ : FinCond` and table word
`s := encodeTable (finCondToTable σ)`, `hardcodeTerm e` simulates `evalTerm σ.toOracle` identically
within polynomial fuel `(f - rem) * hardcodeStepK (B + f) s.length`. -/
theorem evalTerm_hardcodeTerm (A : Oracle) (σ : FinCond) :
    let s := encodeTable (finCondToTable σ)
    ∀ (f : Nat),
      (∀ (B : Nat) (userCtx : Word) (env : List Word) (e : OracleTerm) (st : EvalOutcome)
          (rem : Nat) (qs : List Word),
        userCtx.length ≤ B → maxEnvLen env ≤ B → maxConstLen e ≤ B →
        st ≠ .timeout →
        evalTerm σ.toOracle f userCtx env e = (st, rem, qs) →
        RunsWithin A ((f - rem) * hardcodeStepK (B + f) s.length)
          (encPair userCtx s) env (hardcodeTerm e) st []) ∧
      (∀ (B : Nat) (userCtx : Word) (env : List Word) (s₁ s₂ : OracleTerm) (k : Nat) (a1 a2 : Word)
          (st : EvalOutcome) (rem : Nat) (qs : List Word),
        userCtx.length ≤ B → maxEnvLen env ≤ B → a1.length ≤ B → a2.length ≤ B →
        maxConstLen s₁ ≤ B → maxConstLen s₂ ≤ B →
        st ≠ .timeout →
        evalIter2 σ.toOracle f userCtx env s₁ s₂ k a1 a2 = (st, rem, qs) →
        ∃ r, evalIter2 A ((f - rem) * hardcodeStepK (B + f) s.length)
          (encPair userCtx s) env (hardcodeTerm s₁) (hardcodeTerm s₂) k a1 a2 = (st, r, [])) := by
  intro s f
  induction f using Nat.strong_induction_on with
  | h fuel ih =>
    cases fuel with
    | zero =>
      refine ⟨fun _ _ _ _ _ _ _ _ _ _ hne heq => ?_,
        fun _ _ _ _ _ k _ _ _ _ _ _ _ _ _ _ _ hne heq => ?_⟩
      · simp only [evalTerm, Prod.mk.injEq] at heq; exact absurd heq.1.symm hne
      · cases k with
        | zero =>
          simp only [evalIter2, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, _⟩; exact ⟨0, by simp [evalIter2]⟩
        | succ _ => simp only [evalIter2, Prod.mk.injEq] at heq; exact absurd heq.1.symm hne
    | succ f =>
      have ihT := fun m (hm : m ≤ f) => (ih m (Nat.lt_succ_of_le hm)).1
      have ihI := fun m (hm : m ≤ f) => (ih m (Nat.lt_succ_of_le hm)).2
      have hT : ∀ (B : Nat) (userCtx : Word) (env : List Word) (e : OracleTerm) (st : EvalOutcome)
          (rem : Nat) (qs : List Word),
          userCtx.length ≤ B → maxEnvLen env ≤ B → maxConstLen e ≤ B →
          st ≠ .timeout →
          evalTerm σ.toOracle (f + 1) userCtx env e = (st, rem, qs) →
          RunsWithin A ((f + 1 - rem) * hardcodeStepK (B + (f + 1)) s.length)
            (encPair userCtx s) env (hardcodeTerm e) st [] := by
        intro B userCtx env e st rem qs hctx henv hconst hne heq
        let K := hardcodeStepK (B + (f + 1)) s.length
        have hKge : hardcodeStepK (B + f) s.length ≤ K := hardcodeStepK_mono (by omega)
        have hK1 : 1 ≤ K := by dsimp only [K, hardcodeStepK]; omega
        cases e with
        | var i =>
          simp only [evalTerm, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
          exact (runsWithin_var A (encPair userCtx s) env i).mono
            (by rw [show f + 1 - f = 1 by omega, Nat.one_mul]; exact hK1)
        | ctx =>
          simp only [evalTerm, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
          have hc := runsWithin_call1 (runsWithin_ctx A (encPair userCtx s) env)
            (runsWithin_decFstTerm A (encPair userCtx s) (encPair userCtx s) [[]])
          rw [decFst_encPair] at hc
          have hlen := encPair_length userCtx s
          exact hc.mono (by
            rw [show f + 1 - f = 1 by omega, Nat.one_mul, hlen]
            dsimp only [K, hardcodeStepK]; omega)
        | constWord w =>
          simp only [evalTerm, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
          exact (runsWithin_constWord A (encPair userCtx s) env w).mono
            (by rw [show f + 1 - f = 1 by omega, Nat.one_mul]; exact hK1)
        | fail =>
          simp only [evalTerm, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
          exact (runsWithin_fail A (encPair userCtx s) env).mono
            (by rw [show f + 1 - f = 1 by omega, Nat.one_mul]; exact hK1)
        | consBit b e =>
          simp only [evalTerm, bindEval] at heq
          rcases h1 : evalTerm σ.toOracle f userCtx env e with ⟨st₁, r₁, qs₁⟩; rw [h1] at heq
          have hr1 : r₁ ≤ f := by have := evalTerm_rem_le σ.toOracle f userCtx env e; rw [h1] at this; exact this
          cases st₁ with
          | timeout => simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm hne
          | failed =>
            simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
            exact (rw_consBit_fail b (ihT f le_rfl B userCtx env e .failed r₁ qs₁ hctx henv hconst
              failed_ne_timeout h1)).mono (by
                have := mul_step_add (a := f) (b := r₁) (c := r₁) (ov := 1) le_rfl hr1 hKge le_rfl hK1
                simpa using this)
          | ok v₁ =>
            dsimp only at heq; rw [Nat.min_eq_left hr1] at heq
            simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
            exact (runsWithin_consBit b (ihT f le_rfl B userCtx env e (.ok v₁) r₁ qs₁ hctx henv hconst
              (ok_ne_timeout _) h1)).mono (by
                have := mul_step_add (a := f) (b := r₁) (c := r₁) (ov := 1) le_rfl hr1 hKge le_rfl hK1
                simpa using this)
        | headBit e =>
          simp only [evalTerm, bindEval] at heq
          rcases h1 : evalTerm σ.toOracle f userCtx env e with ⟨st₁, r₁, qs₁⟩; rw [h1] at heq
          have hr1 : r₁ ≤ f := by have := evalTerm_rem_le σ.toOracle f userCtx env e; rw [h1] at this; exact this
          cases st₁ with
          | timeout => simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm hne
          | failed =>
            simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
            exact (rw_headBit_fail (ihT f le_rfl B userCtx env e .failed r₁ qs₁ hctx henv hconst
              failed_ne_timeout h1)).mono (by
                have := mul_step_add (a := f) (b := r₁) (c := r₁) (ov := 1) le_rfl hr1 hKge le_rfl hK1
                simpa using this)
          | ok v₁ =>
            dsimp only at heq; rw [Nat.min_eq_left hr1] at heq
            simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
            cases v₁ <;>
              exact (runsWithin_headBit (ihT f le_rfl B userCtx env e (.ok _) r₁ qs₁ hctx henv hconst
                (ok_ne_timeout _) h1)).mono (by
                  have := mul_step_add (a := f) (b := r₁) (c := r₁) (ov := 1) le_rfl hr1 hKge le_rfl hK1
                  simpa using this)
        | tailWord e =>
          simp only [evalTerm, bindEval] at heq
          rcases h1 : evalTerm σ.toOracle f userCtx env e with ⟨st₁, r₁, qs₁⟩; rw [h1] at heq
          have hr1 : r₁ ≤ f := by have := evalTerm_rem_le σ.toOracle f userCtx env e; rw [h1] at this; exact this
          cases st₁ with
          | timeout => simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm hne
          | failed =>
            simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
            exact (rw_tailWord_fail (ihT f le_rfl B userCtx env e .failed r₁ qs₁ hctx henv hconst
              failed_ne_timeout h1)).mono (by
                have := mul_step_add (a := f) (b := r₁) (c := r₁) (ov := 1) le_rfl hr1 hKge le_rfl hK1
                simpa using this)
          | ok v₁ =>
            dsimp only at heq; rw [Nat.min_eq_left hr1] at heq
            simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
            exact (runsWithin_tailWord (ihT f le_rfl B userCtx env e (.ok v₁) r₁ qs₁ hctx henv hconst
              (ok_ne_timeout _) h1)).mono (by
                have := mul_step_add (a := f) (b := r₁) (c := r₁) (ov := 1) le_rfl hr1 hKge le_rfl hK1
                simpa using this)
        | eqWord e₁ e₂ =>
          simp only [maxConstLen, Nat.max_le] at hconst; simp only [evalTerm, bindEval] at heq
          rcases h1 : evalTerm σ.toOracle f userCtx env e₁ with ⟨st₁, r₁, qs₁⟩; rw [h1] at heq
          have hr1 : r₁ ≤ f := by have := evalTerm_rem_le σ.toOracle f userCtx env e₁; rw [h1] at this; exact this
          cases st₁ with
          | timeout => simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm hne
          | failed =>
            simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
            exact (rw_eqWord_failL (ihT f le_rfl B userCtx env e₁ .failed r₁ qs₁ hctx henv hconst.1
              failed_ne_timeout h1)).mono (by
                have := mul_step_add (a := f) (b := r₁) (c := r₁) (ov := 1) le_rfl hr1 hKge le_rfl hK1
                simpa using this)
          | ok v₁ =>
            dsimp only at heq; rw [Nat.min_eq_left hr1] at heq
            rcases h2 : evalTerm σ.toOracle r₁ userCtx env e₂ with ⟨st₂, r₂, qs₂⟩; rw [h2] at heq
            have hr2 : r₂ ≤ r₁ := by have := evalTerm_rem_le σ.toOracle r₁ userCtx env e₂; rw [h2] at this; exact this
            have ih1 := ihT f le_rfl B userCtx env e₁ (.ok v₁) r₁ qs₁ hctx henv hconst.1 (ok_ne_timeout _) h1
            have hK2 : hardcodeStepK (B + r₁) s.length ≤ K := hardcodeStepK_mono (by omega)
            cases st₂ with
            | timeout => simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm hne
            | failed =>
              simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
              have ih2 := ihT r₁ hr1 B userCtx env e₂ .failed r₂ qs₂ hctx henv hconst.2 failed_ne_timeout h2
              exact (rw_eqWord_failR ih1 ih2).mono (mul_step_add hr2 hr1 hKge hK2 hK1)
            | ok v₂ =>
              dsimp only at heq; rw [Nat.min_eq_left hr2] at heq
              simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
              have ih2 := ihT r₁ hr1 B userCtx env e₂ (.ok v₂) r₂ qs₂ hctx henv hconst.2 (ok_ne_timeout _) h2
              exact (runsWithin_eqWord ih1 ih2).mono (mul_step_add hr2 hr1 hKge hK2 hK1)
        | ite c t e =>
          simp only [maxConstLen, Nat.max_le] at hconst; simp only [evalTerm, bindEval] at heq
          rcases h1 : evalTerm σ.toOracle f userCtx env c with ⟨st₁, r₁, qs₁⟩; rw [h1] at heq
          have hr1 : r₁ ≤ f := by have := evalTerm_rem_le σ.toOracle f userCtx env c; rw [h1] at this; exact this
          cases st₁ with
          | timeout => simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm hne
          | failed =>
            simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
            exact (rw_ite_fail (ihT f le_rfl B userCtx env c .failed r₁ qs₁ hctx henv hconst.1
              failed_ne_timeout h1)).mono (by
                have := mul_step_add (a := f) (b := r₁) (c := r₁) (ov := 1) le_rfl hr1 hKge le_rfl hK1
                simpa using this)
          | ok vc =>
            dsimp only at heq; rw [Nat.min_eq_left hr1] at heq
            have ih1 := ihT f le_rfl B userCtx env c (.ok vc) r₁ qs₁ hctx henv hconst.1 (ok_ne_timeout _) h1
            have hK2 : hardcodeStepK (B + r₁) s.length ≤ K := hardcodeStepK_mono (by omega)
            by_cases hemp : vc.isEmpty = true
            · simp only [hemp, ite_true] at heq
              rcases h2 : evalTerm σ.toOracle r₁ userCtx env e with ⟨st₂, r₂, qs₂⟩
              rw [h2] at heq; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
              have hr2 : r₂ ≤ r₁ := by have := evalTerm_rem_le σ.toOracle r₁ userCtx env e; rw [h2] at this; exact this
              have ih2 := ihT r₁ hr1 B userCtx env e st₂ r₂ qs₂ hctx henv hconst.2.2 hne h2
              have hstep := runsWithin_ite (t := hardcodeTerm t) (e := hardcodeTerm e) ih1
                (by simpa [hemp] using ih2)
              simpa [hardcodeTerm, K] using hstep.mono (mul_step_add hr2 hr1 hKge hK2 hK1)
            · simp only [hemp] at heq
              rcases h2 : evalTerm σ.toOracle r₁ userCtx env t with ⟨st₂, r₂, qs₂⟩
              rw [h2] at heq; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
              have hr2 : r₂ ≤ r₁ := by have := evalTerm_rem_le σ.toOracle r₁ userCtx env t; rw [h2] at this; exact this
              have ih2 := ihT r₁ hr1 B userCtx env t st₂ r₂ qs₂ hctx henv hconst.2.1 hne h2
              have hstep := runsWithin_ite (t := hardcodeTerm t) (e := hardcodeTerm e) ih1
                (by simpa [hemp] using ih2)
              simpa [hardcodeTerm, K] using hstep.mono (mul_step_add hr2 hr1 hKge hK2 hK1)
        | letIn v b =>
          simp only [maxConstLen, Nat.max_le] at hconst; simp only [evalTerm, bindEval] at heq
          rcases h1 : evalTerm σ.toOracle f userCtx env v with ⟨st₁, r₁, qs₁⟩; rw [h1] at heq
          have hr1 : r₁ ≤ f := by have := evalTerm_rem_le σ.toOracle f userCtx env v; rw [h1] at this; exact this
          cases st₁ with
          | timeout => simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm hne
          | failed =>
            simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
            exact (rw_letIn_fail (ihT f le_rfl B userCtx env v .failed r₁ qs₁ hctx henv hconst.1
              failed_ne_timeout h1)).mono (by
                have := mul_step_add (a := f) (b := r₁) (c := r₁) (ov := 1) le_rfl hr1 hKge le_rfl hK1
                simpa using this)
          | ok vv =>
            dsimp only at heq; rw [Nat.min_eq_left hr1] at heq
            rcases h2 : evalTerm σ.toOracle r₁ userCtx (vv :: env) b with ⟨st₂, r₂, qs₂⟩
            rw [h2] at heq; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
            have hr2 : r₂ ≤ r₁ := by
              have := evalTerm_rem_le σ.toOracle r₁ userCtx (vv :: env) b; rw [h2] at this; exact this
            have hvv := (evalTerm_and_iter_word_len_bound σ.toOracle f).1 userCtx env v B henv hctx hconst.1
            rw [h1] at hvv; dsimp only at hvv
            have hvv_len : vv.length ≤ B + (f - r₁) := hvv.1 vv rfl
            let B₁ := B + (f - r₁)
            have henv₁ : maxEnvLen (vv :: env) ≤ B₁ := by simp only [maxEnvLen, Nat.max_le]; exact ⟨hvv_len, by omega⟩
            have ih1 := ihT f le_rfl B userCtx env v (.ok vv) r₁ qs₁ hctx henv hconst.1 (ok_ne_timeout _) h1
            have ih2 := ihT r₁ hr1 B₁ userCtx (vv :: env) b st₂ r₂ qs₂ (by omega) henv₁ (by omega) hne h2
            have hK2 : hardcodeStepK (B₁ + r₁) s.length ≤ K := hardcodeStepK_mono (by omega)
            simpa [hardcodeTerm, K] using (runsWithin_letIn ih1 ih2).mono (mul_step_add hr2 hr1 hKge hK2 hK1)
        | withCtx c b =>
          simp only [maxConstLen, Nat.max_le] at hconst; simp only [evalTerm, bindEval] at heq
          rcases h1 : evalTerm σ.toOracle f userCtx env c with ⟨st₁, r₁, qs₁⟩; rw [h1] at heq
          have hr1 : r₁ ≤ f := by have := evalTerm_rem_le σ.toOracle f userCtx env c; rw [h1] at this; exact this
          cases st₁ with
          | timeout => simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm hne
          | failed =>
            simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
            have ih1 := ihT f le_rfl B userCtx env c .failed r₁ qs₁ hctx henv hconst.1 failed_ne_timeout h1
            exact (rw_withCtx_fail (rw_call2_fail1 ih1)).mono (by
              have := mul_step_add (a := f) (b := r₁) (c := r₁) (ov := 2) le_rfl hr1 hKge le_rfl
                (by dsimp only [K, hardcodeStepK]; omega)
              simpa [Nat.add_assoc] using this)
          | ok vc =>
            dsimp only at heq; rw [Nat.min_eq_left hr1] at heq
            rcases h2 : evalTerm σ.toOracle r₁ vc env b with ⟨st₂, r₂, qs₂⟩
            rw [h2] at heq; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
            have hr2 : r₂ ≤ r₁ := by have := evalTerm_rem_le σ.toOracle r₁ vc env b; rw [h2] at this; exact this
            have hvc := (evalTerm_and_iter_word_len_bound σ.toOracle f).1 userCtx env c B henv hctx hconst.1
            rw [h1] at hvc; dsimp only at hvc
            have hvc_len : vc.length ≤ B + (f - r₁) := hvc.1 vc rfl
            let B₁ := B + (f - r₁)
            have ih1 := ihT f le_rfl B userCtx env c (.ok vc) r₁ qs₁ hctx henv hconst.1 (ok_ne_timeout _) h1
            have hsnd := runsWithin_call1 (runsWithin_ctx A (encPair userCtx s) env)
              (runsWithin_decSndTerm A (encPair userCtx s) (encPair userCtx s) [[]])
            rw [decSnd_encPair] at hsnd
            have henc := runsWithin_call2 ih1 hsnd (runsWithin_encPairTerm A (encPair userCtx s) vc s [])
            have ih2 := ihT r₁ hr1 B₁ vc env b st₂ r₂ qs₂ hvc_len (by omega) (by omega) hne h2
            have hK2 : hardcodeStepK (B₁ + r₁) s.length ≤ K := hardcodeStepK_mono (by omega)
            have hlen := encPair_length userCtx s
            have hov : (1 + 1 + (40 * (encPair userCtx s).length + 6) + 1) + (26 * vc.length + 18) + 1 + 1 ≤ K := by
              rw [hlen]; dsimp only [K, hardcodeStepK]; omega
            have htot := runsWithin_withCtx henc ih2
            have hm := mul_step_add hr2 hr1 hKge hK2 hov
            dsimp only [K] at hm
            simpa [hardcodeTerm] using htot.mono (by omega)
        | query q =>
          simp only [maxConstLen] at hconst; simp only [evalTerm, bindEval] at heq
          rcases h1 : evalTerm σ.toOracle f userCtx env q with ⟨st₁, r₁, qs₁⟩; rw [h1] at heq
          have hr1 : r₁ ≤ f := by have := evalTerm_rem_le σ.toOracle f userCtx env q; rw [h1] at this; exact this
          cases st₁ with
          | timeout => simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm hne
          | failed =>
            simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
            exact (rw_letIn_fail (ihT f le_rfl B userCtx env q .failed r₁ qs₁ hctx henv hconst
              failed_ne_timeout h1)).mono (by
                have := mul_step_add (a := f) (b := r₁) (c := r₁) (ov := 1) le_rfl hr1 hKge le_rfl hK1
                simpa using this)
          | ok vq =>
            dsimp only at heq; rw [Nat.min_eq_left hr1] at heq
            simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
            have ih1 := ihT f le_rfl B userCtx env q (.ok vq) r₁ qs₁ hctx henv hconst (ok_ne_timeout _) h1
            have hsnd := runsWithin_call1 (runsWithin_ctx A (encPair userCtx s) (vq :: env))
              (runsWithin_decSndTerm A (encPair userCtx s) (encPair userCtx s) [[]])
            rw [decSnd_encPair] at hsnd
            have hv0 : RunsWithin A 1 s (vq :: env) (.var 0) (.ok vq) [] := runsWithin_var A s _ 0
            have hlu := runsWithin_call1 hv0 (runsWithin_lookupTableRawTerm A s vq [[]])
            have heqw := runsWithin_eqWord hlu (runsWithin_constWord A s (vq :: env) [true, true])
            have hdec : decodeTable s = finCondToTable σ := decodeTable_encodeTable _
            have hbeq_eq : (encodeOptBool (tableLookup (decodeTable s) vq) == [true, true]) = σ.toOracle vq := by
              rw [hdec, tableLookup_finCondToTable]
              unfold FinCond.toOracle
              split_ifs with hmem
              · cases σ.val vq <;> rfl
              · rfl
            rw [hbeq_eq] at heqw
            have htot := runsWithin_letIn ih1 (runsWithin_withCtx hsnd heqw)
            have hlen := encPair_length userCtx s
            have hov : (1 + 1 + (40 * (encPair userCtx s).length + 6) + 1) +
                ((1 + 1 + (s.length * (180 * s.length + 90) + 10) + 1) + 1 + 1) + 1 + 1 ≤ K := by
              rw [hlen]; dsimp only [K, hardcodeStepK]; omega
            have hm := mul_step_add (a := f) (b := r₁) (c := r₁) le_rfl hr1 hKge le_rfl hov
            dsimp only [K] at hm
            simpa [hardcodeTerm] using htot.mono (by omega)
        | call2 a b body =>
          simp only [maxConstLen, Nat.max_le] at hconst; simp only [evalTerm, bindEval] at heq
          rcases h1 : evalTerm σ.toOracle f userCtx env a with ⟨st₁, r₁, qs₁⟩; rw [h1] at heq
          have hr1 : r₁ ≤ f := by have := evalTerm_rem_le σ.toOracle f userCtx env a; rw [h1] at this; exact this
          cases st₁ with
          | timeout => simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm hne
          | failed =>
            simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
            exact (rw_call2_fail1 (ihT f le_rfl B userCtx env a .failed r₁ qs₁ hctx henv hconst.1
              failed_ne_timeout h1)).mono (by
                have := mul_step_add (a := f) (b := r₁) (c := r₁) (ov := 1) le_rfl hr1 hKge le_rfl hK1
                simpa using this)
          | ok va =>
            dsimp only at heq; rw [Nat.min_eq_left hr1] at heq
            rcases h2 : evalTerm σ.toOracle r₁ userCtx env b with ⟨st₂, r₂, qs₂⟩; rw [h2] at heq
            have hr2 : r₂ ≤ r₁ := by have := evalTerm_rem_le σ.toOracle r₁ userCtx env b; rw [h2] at this; exact this
            have ih1 := ihT f le_rfl B userCtx env a (.ok va) r₁ qs₁ hctx henv hconst.1 (ok_ne_timeout _) h1
            have hK2 : hardcodeStepK (B + r₁) s.length ≤ K := hardcodeStepK_mono (by omega)
            cases st₂ with
            | timeout => simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm hne
            | failed =>
              simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
              have ih2 := ihT r₁ hr1 B userCtx env b .failed r₂ qs₂ hctx henv hconst.2.1 failed_ne_timeout h2
              exact (rw_call2_fail2 ih1 ih2).mono (mul_step_add hr2 hr1 hKge hK2 hK1)
            | ok vb =>
              dsimp only at heq; rw [Nat.min_eq_left hr2] at heq
              rcases h3 : evalTerm σ.toOracle r₂ userCtx [va, vb] body with ⟨st₃, r₃, qs₃⟩
              rw [h3] at heq; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
              have hr3 : r₃ ≤ r₂ := by
                have := evalTerm_rem_le σ.toOracle r₂ userCtx [va, vb] body; rw [h3] at this; exact this
              have hva := (evalTerm_and_iter_word_len_bound σ.toOracle f).1 userCtx env a B henv hctx hconst.1
              rw [h1] at hva; dsimp only at hva
              have hvb := (evalTerm_and_iter_word_len_bound σ.toOracle r₁).1 userCtx env b B henv hctx hconst.2.1
              rw [h2] at hvb; dsimp only at hvb
              let B₂ := B + (f - r₂)
              have henv2 : maxEnvLen [va, vb] ≤ B₂ := by
                have h1l := hva.1 va rfl; have h2l := hvb.1 vb rfl
                simp only [maxEnvLen, Nat.max_le]; exact ⟨by omega, by omega, Nat.zero_le _⟩
              have ih2 := ihT r₁ hr1 B userCtx env b (.ok vb) r₂ qs₂ hctx henv hconst.2.1 (ok_ne_timeout _) h2
              have ih3 := ihT r₂ (le_trans hr2 hr1) B₂ userCtx [va, vb] body st₃ r₃ qs₃
                (by omega) henv2 (by omega) hne h3
              have hK3 : hardcodeStepK (B₂ + r₂) s.length ≤ K := hardcodeStepK_mono (by omega)
              have hm : (f - r₁) * hardcodeStepK (B + f) s.length +
                  (r₁ - r₂) * hardcodeStepK (B + r₁) s.length +
                  (r₂ - r₃) * hardcodeStepK (B₂ + r₂) s.length + 1 ≤ (f + 1 - r₃) * K := by
                have m1 := Nat.mul_le_mul_left (f - r₁) hKge
                have m2 := Nat.mul_le_mul_left (r₁ - r₂) hK2
                have m3 := Nat.mul_le_mul_left (r₂ - r₃) hK3
                have hsum : (f - r₁) * K + (r₁ - r₂) * K + (r₂ - r₃) * K + K = (f + 1 - r₃) * K := by
                  rw [← Nat.add_mul, ← Nat.add_mul, show (f - r₁) + (r₁ - r₂) + (r₂ - r₃) = f - r₃ by omega]
                  rw [show f + 1 - r₃ = (f - r₃) + 1 by omega, Nat.add_mul, Nat.one_mul]
                omega
              simpa [hardcodeTerm] using (runsWithin_call2 ih1 ih2 ih3).mono hm
        | iter2 cnt i₁ i₂ s₁ s₂ =>
          simp only [maxConstLen, Nat.max_le] at hconst; simp only [evalTerm, bindEval] at heq
          rcases hc : evalTerm σ.toOracle f userCtx env cnt with ⟨stc, rc, qsc⟩; rw [hc] at heq
          have hrc : rc ≤ f := by have := evalTerm_rem_le σ.toOracle f userCtx env cnt; rw [hc] at this; exact this
          cases stc with
          | timeout => simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm hne
          | failed =>
            simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
            exact (rw_iter2_failC (ihT f le_rfl B userCtx env cnt .failed rc qsc hctx henv hconst.1
              failed_ne_timeout hc)).mono (by
                have := mul_step_add (a := f) (b := rc) (c := rc) (ov := 1) le_rfl hrc hKge le_rfl hK1
                simpa using this)
          | ok wc =>
            dsimp only at heq; rw [Nat.min_eq_left hrc] at heq
            rcases h1 : evalTerm σ.toOracle rc userCtx env i₁ with ⟨st₁, r₁, qs₁⟩; rw [h1] at heq
            have hr1 : r₁ ≤ rc := by have := evalTerm_rem_le σ.toOracle rc userCtx env i₁; rw [h1] at this; exact this
            have ihc := ihT f le_rfl B userCtx env cnt (.ok wc) rc qsc hctx henv hconst.1 (ok_ne_timeout _) hc
            have hKc : hardcodeStepK (B + rc) s.length ≤ K := hardcodeStepK_mono (by omega)
            cases st₁ with
            | timeout => simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm hne
            | failed =>
              simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
              have ih1 := ihT rc hrc B userCtx env i₁ .failed r₁ qs₁ hctx henv hconst.2.1.1 failed_ne_timeout h1
              exact (rw_iter2_fail1 ihc ih1).mono (mul_step_add hr1 hrc hKge hKc hK1)
            | ok w₁ =>
              dsimp only at heq; rw [Nat.min_eq_left hr1] at heq
              rcases h2 : evalTerm σ.toOracle r₁ userCtx env i₂ with ⟨st₂, r₂, qs₂⟩; rw [h2] at heq
              have hr2 : r₂ ≤ r₁ := by have := evalTerm_rem_le σ.toOracle r₁ userCtx env i₂; rw [h2] at this; exact this
              have ih1 := ihT rc hrc B userCtx env i₁ (.ok w₁) r₁ qs₁ hctx henv hconst.2.1.1 (ok_ne_timeout _) h1
              have hK1' : hardcodeStepK (B + r₁) s.length ≤ K := hardcodeStepK_mono (by omega)
              cases st₂ with
              | timeout => simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm hne
              | failed =>
                simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
                have ih2 := ihT r₁ (le_trans hr1 hrc) B userCtx env i₂ .failed r₂ qs₂ hctx henv
                  hconst.2.1.2 failed_ne_timeout h2
                have hm : (f - rc) * hardcodeStepK (B + f) s.length +
                    (rc - r₁) * hardcodeStepK (B + rc) s.length +
                    (r₁ - r₂) * hardcodeStepK (B + r₁) s.length + 1 ≤ (f + 1 - r₂) * K := by
                  have m1 := Nat.mul_le_mul_left (f - rc) hKge
                  have m2 := Nat.mul_le_mul_left (rc - r₁) hKc
                  have m3 := Nat.mul_le_mul_left (r₁ - r₂) hK1'
                  have hsum : (f - rc) * K + (rc - r₁) * K + (r₁ - r₂) * K + K = (f + 1 - r₂) * K := by
                    rw [← Nat.add_mul, ← Nat.add_mul, show (f - rc) + (rc - r₁) + (r₁ - r₂) = f - r₂ by omega]
                    rw [show f + 1 - r₂ = (f - r₂) + 1 by omega, Nat.add_mul, Nat.one_mul]
                  omega
                exact (rw_iter2_fail2 ihc ih1 ih2).mono hm
              | ok w₂ =>
                dsimp only at heq; rw [Nat.min_eq_left hr2] at heq
                rcases h3 : evalIter2 σ.toOracle r₂ userCtx env s₁ s₂ wc.length w₁ w₂ with ⟨st₃, r₃, qs₃⟩
                rw [h3] at heq; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
                have hr3 : r₃ ≤ r₂ := by
                  have := evalIter2_rem_le σ.toOracle r₂ userCtx env s₁ s₂ wc.length w₁ w₂
                  rw [h3] at this; exact this
                have hw1 := (evalTerm_and_iter_word_len_bound σ.toOracle rc).1 userCtx env i₁ B henv hctx hconst.2.1.1
                rw [h1] at hw1; dsimp only at hw1
                have hw2 := (evalTerm_and_iter_word_len_bound σ.toOracle r₁).1 userCtx env i₂ B henv hctx hconst.2.1.2
                rw [h2] at hw2; dsimp only at hw2
                let B₂ := B + (f - r₂)
                have ih2 := ihT r₁ (le_trans hr1 hrc) B userCtx env i₂ (.ok w₂) r₂ qs₂ hctx henv
                  hconst.2.1.2 (ok_ne_timeout _) h2
                have ih3 := ihI r₂ (le_trans hr2 (le_trans hr1 hrc)) B₂ userCtx env s₁ s₂ wc.length w₁ w₂
                  st₃ r₃ qs₃ (by omega) (by omega) (by have := hw1.1 w₁ rfl; omega)
                  (by have := hw2.1 w₂ rfl; omega) (by omega) (by omega) hne h3
                have hK2' : hardcodeStepK (B₂ + r₂) s.length ≤ K := hardcodeStepK_mono (by omega)
                have hm : (f - rc) * hardcodeStepK (B + f) s.length +
                    (rc - r₁) * hardcodeStepK (B + rc) s.length +
                    (r₁ - r₂) * hardcodeStepK (B + r₁) s.length +
                    (r₂ - r₃) * hardcodeStepK (B₂ + r₂) s.length + 1 ≤ (f + 1 - r₃) * K := by
                  have m1 := Nat.mul_le_mul_left (f - rc) hKge
                  have m2 := Nat.mul_le_mul_left (rc - r₁) hKc
                  have m3 := Nat.mul_le_mul_left (r₁ - r₂) hK1'
                  have m4 := Nat.mul_le_mul_left (r₂ - r₃) hK2'
                  have hsum : (f - rc) * K + (rc - r₁) * K + (r₁ - r₂) * K + (r₂ - r₃) * K + K =
                      (f + 1 - r₃) * K := by
                    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul,
                      show (f - rc) + (rc - r₁) + (r₁ - r₂) + (r₂ - r₃) = f - r₃ by omega]
                    rw [show f + 1 - r₃ = (f - r₃) + 1 by omega, Nat.add_mul, Nat.one_mul]
                  omega
                simpa [hardcodeTerm] using (rw_iter2_general ihc ih1 ih2 hne ih3).mono hm
        | catchFail e₁ e₂ =>
          simp only [maxConstLen, Nat.max_le] at hconst; simp only [evalTerm] at heq
          rcases h1 : evalTerm σ.toOracle f userCtx env e₁ with ⟨st₁, r₁, qs₁⟩; rw [h1] at heq
          have hr1 : r₁ ≤ f := by have := evalTerm_rem_le σ.toOracle f userCtx env e₁; rw [h1] at this; exact this
          cases st₁ with
          | timeout => simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm hne
          | ok v₁ =>
            simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
            exact (runsWithin_catchFail_ok (ihT f le_rfl B userCtx env e₁ (.ok v₁) r₁ qs₁ hctx henv
              hconst.1 (ok_ne_timeout _) h1)).mono (by
                have := mul_step_add (a := f) (b := r₁) (c := r₁) (ov := 1) le_rfl hr1 hKge le_rfl hK1
                simpa using this)
          | failed =>
            dsimp only at heq; rw [Nat.min_eq_left hr1] at heq
            rcases h2 : evalTerm σ.toOracle r₁ userCtx env e₂ with ⟨st₂, r₂, qs₂⟩
            rw [h2] at heq; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
            have hr2 : r₂ ≤ r₁ := by have := evalTerm_rem_le σ.toOracle r₁ userCtx env e₂; rw [h2] at this; exact this
            have ih1 := ihT f le_rfl B userCtx env e₁ .failed r₁ qs₁ hctx henv hconst.1 failed_ne_timeout h1
            have ih2 := ihT r₁ hr1 B userCtx env e₂ st₂ r₂ qs₂ hctx henv hconst.2 hne h2
            have hK2 : hardcodeStepK (B + r₁) s.length ≤ K := hardcodeStepK_mono (by omega)
            simpa [hardcodeTerm] using (runsWithin_catchFail_failed ih1 ih2).mono
              (mul_step_add hr2 hr1 hKge hK2 hK1)
      refine ⟨hT, fun B userCtx env s₁ s₂ k a1 a2 st rem qs hctx henv ha1 ha2 hcs1 hcs2 hne heq => ?_⟩
      cases k with
      | zero =>
        simp only [evalIter2, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
        exact ⟨0, by simp [evalIter2]⟩
      | succ k' =>
        simp only [evalIter2, bindEval] at heq
        let K := hardcodeStepK (B + (f + 1)) s.length
        have hKge : hardcodeStepK (B + f) s.length ≤ K := hardcodeStepK_mono (by omega)
        have hK1 : 1 ≤ K := by dsimp only [K, hardcodeStepK]; omega
        have henv0 : maxEnvLen (a1 :: a2 :: env) ≤ B := by
          simp only [maxEnvLen, Nat.max_le]; exact ⟨ha1, ha2, henv⟩
        rcases h1 : evalTerm σ.toOracle f userCtx (a1 :: a2 :: env) s₁ with ⟨st₁, r₁, qs₁⟩
        rw [h1] at heq
        have hr1 : r₁ ≤ f := by
          have := evalTerm_rem_le σ.toOracle f userCtx (a1 :: a2 :: env) s₁; rw [h1] at this; exact this
        cases st₁ with
        | timeout => simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm hne
        | failed =>
          simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
          have ih1 := ihT f le_rfl B userCtx (a1 :: a2 :: env) s₁ .failed r₁ qs₁ hctx henv0 hcs1
            failed_ne_timeout h1
          have hpos : 1 ≤ (f + 1 - r₁) * K := by
            have : 1 ≤ f + 1 - r₁ := by omega
            calc 1 = 1 * 1 := rfl
              _ ≤ (f + 1 - r₁) * K := Nat.mul_le_mul this hK1
          have hm : (f - r₁) * hardcodeStepK (B + f) s.length ≤ (f + 1 - r₁) * K - 1 := by
            have := mul_step_add (a := f) (b := r₁) (c := r₁) (ov := 1) le_rfl hr1 hKge le_rfl hK1
            omega
          obtain ⟨ra, _, _, heqa⟩ := ih1.eval_ge hm
          refine ⟨ra, ?_⟩
          rw [show (f + 1 - r₁) * K = ((f + 1 - r₁) * K - 1) + 1 by omega]
          simp [evalIter2, bindEval, heqa]
        | ok v₁ =>
          dsimp only at heq; rw [Nat.min_eq_left hr1] at heq
          rcases h2 : evalTerm σ.toOracle r₁ userCtx (a1 :: a2 :: env) s₂ with ⟨st₂, r₂, qs₂⟩
          rw [h2] at heq
          have hr2 : r₂ ≤ r₁ := by
            have := evalTerm_rem_le σ.toOracle r₁ userCtx (a1 :: a2 :: env) s₂; rw [h2] at this; exact this
          have ih1 := ihT f le_rfl B userCtx (a1 :: a2 :: env) s₁ (.ok v₁) r₁ qs₁ hctx henv0 hcs1
            (ok_ne_timeout _) h1
          have hK2 : hardcodeStepK (B + r₁) s.length ≤ K := hardcodeStepK_mono (by omega)
          cases st₂ with
          | timeout => simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm hne
          | failed =>
            simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
            have ih2 := ihT r₁ hr1 B userCtx (a1 :: a2 :: env) s₂ .failed r₂ qs₂ hctx henv0 hcs2
              failed_ne_timeout h2
            have hm := mul_step_add hr2 hr1 hKge hK2 hK1
            have hpos : 1 ≤ (f + 1 - r₂) * K := by omega
            obtain ⟨ra, hra_ge, hra_le, heqa⟩ := ih1.eval_ge (by omega :
              (f - r₁) * hardcodeStepK (B + f) s.length ≤ (f + 1 - r₂) * K - 1)
            obtain ⟨rb, _, _, heqb⟩ := ih2.eval_ge (by omega :
              (r₁ - r₂) * hardcodeStepK (B + r₁) s.length ≤ ra)
            refine ⟨rb, ?_⟩
            rw [show (f + 1 - r₂) * K = ((f + 1 - r₂) * K - 1) + 1 by omega]
            simp [evalIter2, bindEval, heqa, Nat.min_eq_left hra_le, heqb]
          | ok v₂ =>
            dsimp only at heq; rw [Nat.min_eq_left hr2] at heq
            rcases h3 : evalIter2 σ.toOracle r₂ userCtx env s₁ s₂ k' v₁ v₂ with ⟨st₃, r₃, qs₃⟩
            rw [h3] at heq; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _⟩
            have hr3 : r₃ ≤ r₂ := by
              have := evalIter2_rem_le σ.toOracle r₂ userCtx env s₁ s₂ k' v₁ v₂
              rw [h3] at this; exact this
            have hv1 := (evalTerm_and_iter_word_len_bound σ.toOracle f).1 userCtx (a1 :: a2 :: env) s₁ B henv0 hctx hcs1
            rw [h1] at hv1; dsimp only at hv1
            have hv2 := (evalTerm_and_iter_word_len_bound σ.toOracle r₁).1
              userCtx (a1 :: a2 :: env) s₂ B henv0 hctx hcs2
            rw [h2] at hv2; dsimp only at hv2
            let B₂ := B + (f - r₂)
            have ih2 := ihT r₁ hr1 B userCtx (a1 :: a2 :: env) s₂ (.ok v₂) r₂ qs₂ hctx henv0 hcs2
              (ok_ne_timeout _) h2
            obtain ⟨rl, heql⟩ := ihI r₂ (le_trans hr2 hr1) B₂ userCtx env s₁ s₂ k' v₁ v₂ st₃ r₃ qs₃
              (by omega) (by omega) (by have := hv1.1 v₁ rfl; omega) (by have := hv2.1 v₂ rfl; omega)
              (by omega) (by omega) hne h3
            have hK3 : hardcodeStepK (B₂ + r₂) s.length ≤ K := hardcodeStepK_mono (by omega)
            have hm : (f - r₁) * hardcodeStepK (B + f) s.length +
                (r₁ - r₂) * hardcodeStepK (B + r₁) s.length +
                (r₂ - r₃) * hardcodeStepK (B₂ + r₂) s.length + 1 ≤ (f + 1 - r₃) * K := by
              have m1 := Nat.mul_le_mul_left (f - r₁) hKge
              have m2 := Nat.mul_le_mul_left (r₁ - r₂) hK2
              have m3 := Nat.mul_le_mul_left (r₂ - r₃) hK3
              have hsum : (f - r₁) * K + (r₁ - r₂) * K + (r₂ - r₃) * K + K = (f + 1 - r₃) * K := by
                rw [← Nat.add_mul, ← Nat.add_mul, show (f - r₁) + (r₁ - r₂) + (r₂ - r₃) = f - r₃ by omega]
                rw [show f + 1 - r₃ = (f - r₃) + 1 by omega, Nat.add_mul, Nat.one_mul]
              omega
            obtain ⟨ra, hra_ge, hra_le, heqa⟩ := ih1.eval_ge (by omega :
              (f - r₁) * hardcodeStepK (B + f) s.length ≤ (f + 1 - r₃) * K - 1)
            obtain ⟨rb, hrb_ge, hrb_le, heqb⟩ := ih2.eval_ge (by omega :
              (r₁ - r₂) * hardcodeStepK (B + r₁) s.length ≤ ra)
            have hadd := (evalTerm_and_iter_fuel_add A
              (rb - (r₂ - r₃) * hardcodeStepK (B₂ + r₂) s.length)
              ((r₂ - r₃) * hardcodeStepK (B₂ + r₂) s.length)).2
              (encPair userCtx s) env (hardcodeTerm s₁) (hardcodeTerm s₂) k' v₁ v₂ st₃ rl [] hne heql
            rw [show (r₂ - r₃) * hardcodeStepK (B₂ + r₂) s.length +
              (rb - (r₂ - r₃) * hardcodeStepK (B₂ + r₂) s.length) = rb by omega] at hadd
            refine ⟨rl + (rb - (r₂ - r₃) * hardcodeStepK (B₂ + r₂) s.length), ?_⟩
            rw [show (f + 1 - r₃) * K = ((f + 1 - r₃) * K - 1) + 1 by omega]
            simp only [evalIter2, bindEval, heqa, Nat.min_eq_left hra_le, heqb,
              Nat.min_eq_left hrb_le, hadd, List.nil_append]

end PNP.BI87OracleTermTableCombinators
