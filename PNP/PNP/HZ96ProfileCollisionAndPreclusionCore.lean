/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PNP.HZ96ImmunityAndStrongSelfRedCore
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

/-!
# Profile Collision Extraction and Strong-Self-Reducibility Preclusion Core

This module proves the two flagship Hemaspaandra–Zimand (1996) preclusion theorems (*"Strong
Self-Reducibility Precludes Strong Immunity"*, *Mathematical Systems Theory* **29**(5):535–548,
`doi:10.1007/bf01184814`): neither adaptive ultra-short-query strong self-reducibility nor
non-adaptive bounded truth-table (`k-tt`) logarithmic-shrinkage self-reducibility can coexist with
strong `P`-bi-immunity.

## Architecture

1. **Indexed Loop Specification, Oracle Lookup, and Syntactic Oracle Inlining (`Section 1`):**
   - Proves `evalLoop_spec_indexed` for index-tracked loop invariants and `evalHZ_shift_prepend`
     for prepending lexical bindings to the environment.
   - Defines `lookupTable α q := α.getD (dyadicIdx q) false`, compiles it to an oracle-free
     `HZProg` (`lookupOracleProg`), and defines syntactic oracle inlining `inlineOracleAt` with
     `inlineOracleAt_oracleFree` and exact polynomial-overhead simulation
     (`evalHZ_evalLoop_inlineOracleAt`, `eval_packInlineProg`).
2. **Polynomial Unary Bounds and Generic Collision-Scan Combinators (`Section 2`):**
   - Constructs `PolyFn` combinators for polynomial unary bounds (`polyFn_unaryBound`), fixed-width
     zero words (`polyFn_replicateFalse`), length comparison (`inP_lengthLe_pair`), canonical
     first-match scanning (`polyFn_firstMatch`), and single-pass colliding-pair extraction
     (`polyFn_findCollisionScan`).
3. **Theorem 1 — Adaptive Ultra-Short Strong Self-Reducibility Precludes Strong Immunity
   (`Section 3`):**
   - Computes `uMax B n` and the complete `2 ^ u`-bit profile `profileWord w x` via step-bounded
     `simProg` over `packInlineProg w.prog` (`polyFn_profileWord`).
   - Proves by `Fintype` pigeonhole (`profileWord_pigeonhole_collision`) that distinct inputs
     `x_i ≠ x_j ∈ {0, 1}^n` share identical profiles (`⇒ L x_i = L x_j`), yielding
     `HasInfinitePEquivPairs L`, a non-almost-1-to-1 `≤_m^p`-self-reduction, an explicit `PolyFn`
     collision-pair finder, and `¬ IsStronglyPBiImmune L`
     (`hz96_adaptive_strong_self_red_gives_p_equiv_pairs`,
     `hz96_adaptive_strong_self_red_not_strongly_bi_immune`).
4. **Theorem 2 — Bounded Truth-Table `k-tt` Logarithmic-Shrinkage Self-Reducibility Precludes
   Strong Immunity (`Section 4`):**
   - Proves by `Fintype` pigeonhole over `(Fin k → Fin (2 ^ (m n + 1))) × Fin (2 ^ (2 ^ k))` that
     distinct `x_i ≠ x_j ∈ {0, 1}^n` share identical `k-tt` canonical forms (`⇒ L x_i = L x_j`),
     yielding `HasInfinitePEquivPairs L`, a non-almost-1-to-1 `≤_m^p`-self-reduction, an explicit
     `PolyFn` collision-pair finder, and `¬ IsStronglyPBiImmune L`
     (`hz96_btt_log_self_red_gives_p_equiv_pairs`,
     `hz96_btt_log_self_red_not_strongly_bi_immune`).
-/

set_option autoImplicit false

namespace PNP.HZ96ProfileCollisionAndPreclusionCore

open PNP.HZ96ImmunityAndStrongSelfRedCore

/-! ## Section 1: Indexed Loops, Oracle Lookup, and Syntactic Oracle Inlining -/

/-- Indexing a list with default `d` at an in-bounds index `i < l.length` equals `l[i]`. -/
theorem list_getD_eq_getElem {α : Type} (l : List α) (i : Nat) (d : α)
    (hi : i < l.length) : l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- Packages an `EvalTo` derivation with its step bound and postcondition so the step count is
inferred from `hev` before solving `s ≤ B`. -/
theorem exists_eval_le {O : Oracle} {p : HZProg} {env : List Word} {v : Word}
    {B s : Nat} {P : Prop} (hev : EvalTo O p env v s []) (hs : s ≤ B) (hP : P) :
    ∃ st ≤ B, EvalTo O p env v st [] ∧ P := ⟨s, hs, hev, hP⟩

/-- Packages an `EvalTo` derivation with its step bound so the step count is inferred from `hev`
before solving `s ≤ B`. -/
theorem exists_eval_le' {O : Oracle} {p : HZProg} {env : List Word} {v : Word}
    {B s : Nat} (hev : EvalTo O p env v s []) (hs : s ≤ B) :
    ∃ st ≤ B, EvalTo O p env v st [] := ⟨s, hs, hev⟩

/-- Packages a Boolean-decider `EvalTo` derivation with its step bound and output bit. -/
theorem exists_decide_le {O : Oracle} {p : HZProg} {env : List Word} {v : Word}
    {B s : Nat} {b : Bool} (hev : EvalTo O p env v s []) (hs : s ≤ B) (hb : headBool v = b) :
    ∃ v' s', s' ≤ B ∧ EvalTo O p env v' s' [] ∧ headBool v' = b := ⟨v, s, hs, hev, hb⟩


/-- Shifting all free variables (`cutoff = 0`) upward by `pre.length` preserves `evalHZ` when
`pre` is prepended to `env`. -/
theorem evalHZ_shift_prepend {O : Oracle} (p : HZProg) (pre env : List Word) (fuel : Nat) :
    evalHZ O (shiftProg 0 pre.length p) (pre ++ env) fuel = evalHZ O p env fuel := by
  have h := (evalHZ_evalLoop_shift O pre (2 * fuel)).1 p [] env fuel (le_refl _)
  simpa using h

/-- Index-tracked loop specification for oracle-free `evalLoop`: if `step` advances `acc` via
`f acc b` while advancing invariant `Inv k acc` to `Inv (k + 1) (f acc b)` in at most `B` steps for
every `k < n`, then `evalLoop` computes `ws.foldl f acc₀` in at most `ws.length * B` steps. -/
theorem evalLoop_spec_indexed {O : Oracle} {step : HZProg} {env : List Word}
    (Inv : Nat → Word → Prop) (f : Word → Bool → Word) (B n : Nat)
    (hstep : ∀ k b acc, k < n → Inv k acc →
      ∃ st ≤ B, EvalTo O step ([b] :: acc :: env) (f acc b) st [] ∧ Inv (k + 1) (f acc b)) :
    ∀ (ws : List Bool) (k : Nat) (acc₀ : Word), k + ws.length ≤ n → Inv k acc₀ →
      ∃ sTot ≤ ws.length * B,
        evalLoop O step env ws acc₀ sTot = some (ws.foldl f acc₀, sTot, []) ∧
        Inv (k + ws.length) (ws.foldl f acc₀) := by
  intro ws
  induction ws with
  | nil =>
      intro k acc₀ _ hinv
      exact ⟨0, by simp, by simp [evalLoop], by simpa using hinv⟩
  | cons b bs ih =>
      intro k acc₀ hkn hinv
      have hklt : k < n := by simp at hkn; omega
      rcases hstep k b acc₀ hklt hinv with ⟨st, hstB, hstEv, hinv'⟩
      have hstPos : 1 ≤ st := (evalHZ_steps_bounds hstEv).1
      rcases ih (k + 1) (f acc₀ b) (by simp at hkn; omega) hinv' with
        ⟨sRest, hsRestB, hrestEv, hinvF⟩
      refine ⟨st + sRest, ?_, ?_, ?_⟩
      · simp only [List.length_cons, Nat.succ_mul]; omega
      · have hm1 := hstEv.eval_ge (fuel := st + sRest) (by omega)
        have hok : 1 ≤ st ∧ st ≤ st + sRest := ⟨hstPos, by omega⟩
        have hsub : st + sRest - st = sRest := by omega
        simp [evalLoop, hm1, hok, hsub, hrestEv]
      · simpa only [List.foldl_cons, List.length_cons, Nat.add_assoc, Nat.add_comm 1 bs.length]
          using hinvF

/-- Oracle defined by a finite dyadic truth table `α : Word`: answers `α.getD (dyadicIdx q) false`
on query `q`. -/
def lookupTable (α : Word) : Oracle :=
  fun q => α.getD (dyadicIdx q) false

/-- Pure loop transition for `lookupOracleProg`: maintains `pairWord curWord [foundBit]`, updating
`foundBit` when `curWord == q` and advancing `curWord` via `incDyadic`. -/
def lookupStep (q : Word) (acc : Word) (b : Bool) : Word :=
  let cur := fstWord acc
  let found := sndWord acc
  let nextFound := if cur == q then [b] else found
  pairWord (incDyadic cur) nextFound

private theorem lookupStep_fold_spec (q : Word) :
    ∀ (ws : Word) (k : Nat) (found : Bool),
      ws.foldl (lookupStep q) (pairWord (ofDyadicIdx k) [found]) =
        pairWord (ofDyadicIdx (k + ws.length))
          [if k ≤ dyadicIdx q ∧ dyadicIdx q < k + ws.length
           then ws.getD (dyadicIdx q - k) false
           else found]
  | [], k, found => by
      simp only [List.foldl_nil, List.length_nil, Nat.add_zero]
      have hnot : ¬ (k ≤ dyadicIdx q ∧ dyadicIdx q < k) := by omega
      simp [hnot]
  | b :: bs, k, found => by
      simp only [List.foldl_cons, lookupStep, fstWord_pairWord, sndWord_pairWord,
        incDyadic_ofDyadicIdx, List.length_cons]
      by_cases heq : ofDyadicIdx k = q
      · have hidx : dyadicIdx q = k := by rw [← heq, dyadicIdx_ofDyadicIdx]
        have hbeq : (ofDyadicIdx k == q) = true := beq_iff_eq.mpr heq
        simp only [hbeq, ↓reduceIte]
        rw [lookupStep_fold_spec q bs (k + 1) b]
        have hnot1 : ¬ (k + 1 ≤ dyadicIdx q ∧ dyadicIdx q < k + 1 + bs.length) := by omega
        have hcond : k ≤ dyadicIdx q ∧ dyadicIdx q < k + (bs.length + 1) := by omega
        have hsub : dyadicIdx q - k = 0 := by omega
        simp only [hnot1, hcond, ↓reduceIte, hsub, List.getD_cons_zero]
        congr 2; omega
      · have hne : dyadicIdx q ≠ k := fun h => heq (by rw [← h, ofDyadicIdx_dyadicIdx])
        have hbeq : (ofDyadicIdx k == q) = false := beq_eq_false_iff_ne.mpr heq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [lookupStep_fold_spec q bs (k + 1) found]
        congr 1
        · congr 1; omega
        · by_cases h1 : k + 1 ≤ dyadicIdx q ∧ dyadicIdx q < k + 1 + bs.length
          · have h2 : k ≤ dyadicIdx q ∧ dyadicIdx q < k + (bs.length + 1) := by omega
            have hsub : dyadicIdx q - k = (dyadicIdx q - (k + 1)) + 1 := by omega
            simp [h1, h2, hsub]
          · have h2 : ¬ (k ≤ dyadicIdx q ∧ dyadicIdx q < k + (bs.length + 1)) := by omega
            simp [h1, h2]

/-- Oracle-free `HZProg` implementing `lookupTable α q` when `q` is at environment index `0` and
`α` is at environment index `αIdx`. -/
def lookupOracleProg (αIdx : Nat) : HZProg :=
  .unary .sndW
    (.loopBits (.var αIdx) (.binary .pairW (.const []) (.const [false]))
      (.binary .pairW
        (.unary .incDyadic (.unary .fstW (.var 1)))
        (.ite (.binary .eqWord (.unary .fstW (.var 1)) (.var 2))
          (.var 0)
          (.unary .sndW (.var 1)))))

/-- `lookupOracleProg αIdx` is oracle-free. -/
theorem lookupOracleProg_oracleFree (αIdx : Nat) : OracleFree (lookupOracleProg αIdx) := by
  simp [lookupOracleProg, OracleFree]

/-- Exact evaluation and polynomial step bound for `lookupOracleProg αIdx`: returns
`[lookupTable α q]` in at most `20 * (α.length + 1) * (α.length + q.length + 2) + 20` steps. -/
theorem eval_lookupOracleProg (O : Oracle) (αIdx : Nat) (env : List Word)
    (q α : Word) (hq : env.getD 0 [] = q) (hα : env.getD αIdx [] = α) :
    ∃ s ≤ 20 * (α.length + 1) * (α.length + q.length + 2) + 20,
      EvalTo O (lookupOracleProg αIdx) env [lookupTable α q] s [] := by
  let B := 16 * α.length + q.length + 32
  have hloop := evalLoop_spec_indexed
    (O := O)
    (step := .binary .pairW
      (.unary .incDyadic (.unary .fstW (.var 1)))
      (.ite (.binary .eqWord (.unary .fstW (.var 1)) (.var 2))
        (.var 0)
        (.unary .sndW (.var 1))))
    (env := env)
    (Inv := fun k acc => ∃ found : Bool, acc = pairWord (ofDyadicIdx k) [found])
    (f := lookupStep q) (B := B) (n := α.length)
    (fun k b acc hkn hinv => by
      rcases hinv with ⟨found, rfl⟩
      let cur := ofDyadicIdx k
      have hcurl : cur.length ≤ α.length := le_trans (ofDyadicIdx_length_le k) (Nat.le_of_lt hkn)
      have haccLen : (pairWord cur [found]).length = 2 * cur.length + 2 := by simp
      let env' := [b] :: pairWord cur [found] :: env
      have hfst : EvalTo O (.unary .fstW (.var 1)) env' cur
          (1 + (pairWord cur [found]).length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost, env'] using EvalTo.unary (op := .fstW) (EvalTo.var O env' 1)
      have hinc : EvalTo O (.unary .incDyadic (.unary .fstW (.var 1))) env' (incDyadic cur)
          ((1 + (pairWord cur [found]).length + 1) + cur.length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost] using EvalTo.unary (op := .incDyadic) hfst
      have hvarQ : EvalTo O (.var 2) env' q 1 [] := by
        have hv := EvalTo.var O env' 2
        dsimp only [env'] at hv
        rw [List.getD_cons_succ, List.getD_cons_succ, hq] at hv
        exact hv
      have heq : EvalTo O (.binary .eqWord (.unary .fstW (.var 1)) (.var 2)) env' [cur == q]
          ((1 + (pairWord cur [found]).length + 1) + 1 + (cur.length + q.length) + 1) [] := by
        simpa [evalBinOp, binOpCost] using EvalTo.binary (op := .eqWord) hfst hvarQ
      have hsnd : EvalTo O (.unary .sndW (.var 1)) env' [found]
          (1 + (pairWord cur [found]).length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost, env'] using EvalTo.unary (op := .sndW) (EvalTo.var O env' 1)
      have hincLen := incDyadic_length_le cur
      have hnextLen : (ofDyadicIdx (k + 1)).length ≤ α.length + 1 := by
        rw [← incDyadic_ofDyadicIdx]; exact le_trans hincLen (by omega)
      cases hcq : cur == q with
      | true =>
          have hite := EvalTo.ite_true (f := .unary .sndW (.var 1)) heq
            (by simp [hcq]) (EvalTo.var O env' 0)
          have hpair := EvalTo.binary (op := .pairW) hinc hite
          have hstEq : lookupStep q (pairWord cur [found]) b =
              pairWord (ofDyadicIdx (k + 1)) [b] := by
            simp [lookupStep, hcq, cur]
          rw [hstEq]
          refine exists_eval_le
            (by simpa only [evalBinOp, env', List.getD_cons_zero, cur, incDyadic_ofDyadicIdx,
              List.append_nil] using hpair)
            ?_ ⟨b, rfl⟩
          dsimp only [B, binOpCost, env']
          simp only [List.length_singleton]
          dsimp only [cur] at haccLen hcurl ⊢; rw [haccLen]; omega
      | false =>
          have hite := EvalTo.ite_false (t := .var 0) heq (by simp [hcq]) hsnd
          have hpair := EvalTo.binary (op := .pairW) hinc hite
          have hstEq : lookupStep q (pairWord cur [found]) b =
              pairWord (ofDyadicIdx (k + 1)) [found] := by
            simp [lookupStep, hcq, cur]
          rw [hstEq]
          refine exists_eval_le
            (by simpa only [evalBinOp, cur, incDyadic_ofDyadicIdx, List.append_nil] using hpair)
            ?_ ⟨found, rfl⟩
          dsimp only [B, binOpCost]
          simp only [List.length_singleton]
          dsimp only [cur] at haccLen hcurl ⊢; rw [haccLen]; omega)
    α 0 (pairWord [] [false]) (by simp) ⟨false, by simp [ofDyadicIdx]⟩
  rcases hloop with ⟨sLoop, hsLoopB, hloopEv, _⟩
  have hfold := lookupStep_fold_spec q α 0 false
  have hfoldSimp : α.foldl (lookupStep q) (pairWord [] [false]) =
      pairWord (ofDyadicIdx α.length) [lookupTable α q] := by
    have h0 : pairWord [] [false] = pairWord (ofDyadicIdx 0) [false] := by simp [ofDyadicIdx]
    rw [h0, hfold]
    simp only [Nat.zero_add, Nat.zero_le, true_and, Nat.sub_zero, lookupTable]
    by_cases hlt : dyadicIdx q < α.length
    · simp [hlt]
    · have hge : α.length ≤ dyadicIdx q := by omega
      have _ := hge; simp [hlt, List.getD_eq_getElem?_getD]
  rw [hfoldSimp] at hloopEv
  have hvarα : EvalTo O (.var αIdx) env α 1 [] := by
    rw [← hα]; exact EvalTo.var O env αIdx
  have hinit : EvalTo O (.binary .pairW (.const []) (.const [false])) env
      (pairWord [] [false]) (1 + 2 + (2 * 0 + 1) + 1) [] :=
    EvalTo.binary (EvalTo.const O env []) (EvalTo.const O env [false])
  have htop := EvalTo.loopBits hvarα hinit hloopEv
  have hfin := EvalTo.unary (op := .sndW) htop
  have hpairLen : (pairWord (ofDyadicIdx α.length) [lookupTable α q]).length ≤ 2 * α.length + 2 := by
    simp only [pairWord_length, List.length_singleton]
    have := ofDyadicIdx_length_le α.length; omega
  refine ⟨_, ?_, by simpa only [lookupOracleProg, evalUnaryOp, sndWord_pairWord,
    List.append_nil] using hfin⟩
  simp only [unaryOpCost, B] at hsLoopB ⊢
  nlinarith

/-- Syntactic oracle inlining: replaces every `oracleQuery q` at environment index `αIdx` (where the
finite truth-table word `α` resides) with a `letE` calling `lookupOracleProg (αIdx + 1)`. -/
def inlineOracleAt (αIdx : Nat) : HZProg → HZProg
  | .var idx => .var idx
  | .const w => .const w
  | .unary op e => .unary op (inlineOracleAt αIdx e)
  | .binary op e₁ e₂ => .binary op (inlineOracleAt αIdx e₁) (inlineOracleAt αIdx e₂)
  | .ite c t f => .ite (inlineOracleAt αIdx c) (inlineOracleAt αIdx t) (inlineOracleAt αIdx f)
  | .letE v body => .letE (inlineOracleAt αIdx v) (inlineOracleAt (αIdx + 1) body)
  | .loopBits xs init step =>
      .loopBits (inlineOracleAt αIdx xs) (inlineOracleAt αIdx init)
        (inlineOracleAt (αIdx + 2) step)
  | .oracleQuery q => .letE (inlineOracleAt αIdx q) (lookupOracleProg (αIdx + 1))
  | .simProg c a b =>
      .simProg (inlineOracleAt αIdx c) (inlineOracleAt αIdx a) (inlineOracleAt αIdx b)

/-- `inlineOracleAt αIdx p` is always oracle-free for every program `p`. -/
theorem inlineOracleAt_oracleFree (αIdx : Nat) (p : HZProg) :
    OracleFree (inlineOracleAt αIdx p) := by
  induction p generalizing αIdx with
  | var _ => trivial
  | const _ => trivial
  | unary _ _ ih => exact ih αIdx
  | binary _ _ _ ih1 ih2 => exact ⟨ih1 αIdx, ih2 αIdx⟩
  | ite _ _ _ ihc iht ihf => exact ⟨ihc αIdx, iht αIdx, ihf αIdx⟩
  | letE _ _ ihv ihb => exact ⟨ihv αIdx, ihb (αIdx + 1)⟩
  | loopBits _ _ _ ihx ihi ihs => exact ⟨ihx αIdx, ihi αIdx, ihs (αIdx + 2)⟩
  | oracleQuery _ ihq => exact ⟨ihq αIdx, lookupOracleProg_oracleFree (αIdx + 1)⟩
  | simProg _ _ _ ihc iha ihb => exact ⟨ihc αIdx, iha αIdx, ihb αIdx⟩

/-- Multiplicative step overhead factor for `inlineOracleAt` given table `α` and query-length
ceiling `Q`. -/
def inlineOverhead (αLen Q : Nat) : Nat :=
  20 * (αLen + 1) * (αLen + Q + 2) + 25

/-- Exact simulation theorem for `inlineOracleAt`: if `evalHZ (lookupTable α) p env fuel` returns
`(v, s, qs)` with `max 1 (maxEnvLen env) + s ≤ Q` and `env.getD αIdx [] = α`, then
`inlineOracleAt αIdx p` evaluates under any dummy oracle `O'` to the identical value `v` (with `[]`
queries) in at most `s * inlineOverhead α.length Q` steps. -/
theorem evalHZ_evalLoop_inlineOracleAt (α : Word) (O' : Oracle) (Q : Nat) :
    ∀ k : Nat,
      (∀ (p : HZProg) (env : List Word) (αIdx fuel : Nat) (v : Word) (s : Nat) (qs : List Word),
        2 * fuel ≤ k → env.getD αIdx [] = α → max 1 (maxEnvLen env) + s ≤ Q →
        evalHZ (lookupTable α) p env fuel = some (v, s, qs) →
        ∃ s' ≤ s * inlineOverhead α.length Q,
          EvalTo O' (inlineOracleAt αIdx p) env v s' []) ∧
      (∀ (step : HZProg) (env : List Word) (αIdx : Nat) (ws : List Bool) (acc : Word)
          (rem : Nat) (v : Word) (s : Nat) (qs : List Word),
        2 * rem + 1 ≤ k → env.getD αIdx [] = α →
        max 1 (max (maxEnvLen env) acc.length) + s ≤ Q →
        evalLoop (lookupTable α) step env ws acc rem = some (v, s, qs) →
        ∃ s' ≤ s * inlineOverhead α.length Q,
          evalLoop O' (inlineOracleAt (αIdx + 2) step) env ws acc s' = some (v, s', [])) := by
  set K := inlineOverhead α.length Q
  have hKge : 25 ≤ K := by dsimp only [K, inlineOverhead]; omega
  intro k
  induction k with
  | zero =>
      refine ⟨fun p env αIdx fuel v s qs hk _ _ hev => ?_,
        fun _ _ _ _ _ rem _ _ _ hk _ _ _ => by omega⟩
      have hf : fuel = 0 := by omega
      subst hf; simp [evalHZ] at hev
  | succ k ih =>
      refine ⟨fun p env αIdx fuel v s qs hk hα hQ hev => ?_,
        fun step env αIdx ws acc rem v s qs hk hα hQ hev => ?_⟩
      · cases fuel with
        | zero => simp [evalHZ] at hev
        | succ fuel' =>
            have h2f : 2 * fuel' ≤ k := by omega
            cases p with
            | var idx =>
                simp only [evalHZ, Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, _⟩
                exact ⟨1, by omega, EvalTo.var O' env idx⟩
            | const w =>
                simp only [evalHZ] at hev; split_ifs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, _⟩
                exact ⟨w.length + 1, by nlinarith, EvalTo.const O' env w⟩
            | unary op e =>
                simp only [evalHZ] at hev
                cases he : evalHZ (lookupTable α) e env fuel' with
                | none => simp [he] at hev
                | some r =>
                    rcases r with ⟨v', s', qs'⟩; simp only [he] at hev; split_ifs at hev
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev
                    rcases hev with ⟨rfl, rfl, _⟩
                    rcases ih.1 e env αIdx fuel' v' s' qs' h2f hα (by omega) he with
                      ⟨si, hsi, hevi⟩
                    refine ⟨si + unaryOpCost op v' + 1, ?_, EvalTo.unary hevi⟩
                    have hmul : (s' + unaryOpCost op v' + 1) * K =
                        s' * K + unaryOpCost op v' * K + K := by ring
                    nlinarith
            | binary op e₁ e₂ =>
                simp only [evalHZ] at hev
                cases h1 : evalHZ (lookupTable α) e₁ env fuel' with
                | none => simp [h1] at hev
                | some r1 =>
                    rcases r1 with ⟨v₁, s₁, qs₁⟩; simp only [h1] at hev
                    cases h2 : evalHZ (lookupTable α) e₂ env (fuel' - s₁) with
                    | none => simp [h2] at hev
                    | some r2 =>
                        rcases r2 with ⟨v₂, s₂, qs₂⟩; simp only [h2] at hev; split_ifs at hev
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev
                        rcases hev with ⟨rfl, rfl, _⟩
                        rcases ih.1 e₁ env αIdx fuel' v₁ s₁ qs₁ h2f hα (by omega) h1 with
                          ⟨si1, hsi1, hevi1⟩
                        rcases ih.1 e₂ env αIdx (fuel' - s₁) v₂ s₂ qs₂ (by omega) hα (by omega) h2
                          with ⟨si2, hsi2, hevi2⟩
                        refine ⟨si1 + si2 + binOpCost op v₁ v₂ + 1, ?_,
                          by simpa only [inlineOracleAt, List.append_nil] using EvalTo.binary hevi1 hevi2⟩
                        have hmul : (s₁ + s₂ + binOpCost op v₁ v₂ + 1) * K =
                            s₁ * K + s₂ * K + binOpCost op v₁ v₂ * K + K := by ring
                        nlinarith
            | ite c t f =>
                simp only [evalHZ] at hev
                cases hc : evalHZ (lookupTable α) c env fuel' with
                | none => simp [hc] at hev
                | some rc =>
                    rcases rc with ⟨vc, sc, qsc⟩; simp only [hc] at hev
                    cases hb : evalHZ (lookupTable α) (if headBool vc then t else f) env
                        (fuel' - sc) with
                    | none => simp [hb] at hev
                    | some rb =>
                        rcases rb with ⟨vr, sr, qsr⟩; simp only [hb] at hev; split_ifs at hev
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev
                        rcases hev with ⟨rfl, rfl, _⟩
                        rcases ih.1 c env αIdx fuel' vc sc qsc h2f hα (by omega) hc with
                          ⟨sic, hsic, hevic⟩
                        cases hvc : headBool vc with
                        | true =>
                            simp only [hvc, ↓reduceIte] at hb
                            rcases ih.1 t env αIdx (fuel' - sc) vr sr qsr (by omega) hα
                              (by omega) hb with ⟨sit, hsit, hevit⟩
                            refine ⟨sic + sit + 1, ?_,
                              by simpa only [inlineOracleAt, List.append_nil] using EvalTo.ite_true hevic hvc hevit⟩
                            have hmul : (sc + sr + 1) * K = sc * K + sr * K + K := by ring
                            nlinarith
                        | false =>
                            simp only [hvc, Bool.false_eq_true, ↓reduceIte] at hb
                            rcases ih.1 f env αIdx (fuel' - sc) vr sr qsr (by omega) hα
                              (by omega) hb with ⟨sif, hsif, hevif⟩
                            refine ⟨sic + sif + 1, ?_,
                              by simpa only [inlineOracleAt, List.append_nil] using EvalTo.ite_false hevic hvc hevif⟩
                            have hmul : (sc + sr + 1) * K = sc * K + sr * K + K := by ring
                            nlinarith
            | letE e body =>
                simp only [evalHZ] at hev
                cases hv : evalHZ (lookupTable α) e env fuel' with
                | none => simp [hv] at hev
                | some rv =>
                    rcases rv with ⟨vv, sv, qsv⟩; simp only [hv] at hev
                    cases hb : evalHZ (lookupTable α) body (vv :: env) (fuel' - sv) with
                    | none => simp [hb] at hev
                    | some rb =>
                        rcases rb with ⟨vb, sb, qsb⟩; simp only [hb] at hev; split_ifs at hev
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev
                        rcases hev with ⟨rfl, rfl, _⟩
                        have hvvLen : vv.length ≤ max 1 (maxEnvLen env) + sv :=
                          (evalHZ_evalLoop_output_length (2 * fuel')).1 _ e env fuel' vv sv qsv
                            (le_refl _) hv
                        rcases ih.1 e env αIdx fuel' vv sv qsv h2f hα (by omega) hv with
                          ⟨siv, hsiv, heviv⟩
                        have hQbody : max 1 (maxEnvLen (vv :: env)) + sb ≤ Q := by
                          simp only [maxEnvLen]; omega
                        have hα' : (vv :: env).getD (αIdx + 1) [] = α := by simpa using hα
                        rcases ih.1 body (vv :: env) (αIdx + 1) (fuel' - sv) vb sb qsb
                          (by omega) hα' hQbody hb with ⟨sib, hsib, hevib⟩
                        refine ⟨siv + sib + 1, ?_,
                          by simpa only [inlineOracleAt, List.append_nil] using EvalTo.letE heviv hevib⟩
                        have hmul : (sv + sb + 1) * K = sv * K + sb * K + K := by ring
                        nlinarith
            | loopBits xs init step =>
                simp only [evalHZ] at hev
                cases h1 : evalHZ (lookupTable α) xs env fuel' with
                | none => simp [h1] at hev
                | some r1 =>
                    rcases r1 with ⟨ws, s₁, qs₁⟩; simp only [h1] at hev
                    cases h2 : evalHZ (lookupTable α) init env (fuel' - s₁) with
                    | none => simp [h2] at hev
                    | some r2 =>
                        rcases r2 with ⟨acc₀, s₂, qs₂⟩; simp only [h2] at hev
                        cases h3 : evalLoop (lookupTable α) step env ws acc₀ (fuel' - s₁ - s₂) with
                        | none => simp [h3] at hev
                        | some r3 =>
                            rcases r3 with ⟨accF, s₃, qs₃⟩; simp only [h3] at hev; split_ifs at hev
                            simp only [Option.some.injEq, Prod.mk.injEq] at hev
                            rcases hev with ⟨rfl, rfl, _⟩
                            have haccLen : acc₀.length ≤ max 1 (maxEnvLen env) + s₂ :=
                              (evalHZ_evalLoop_output_length (2 * (fuel' - s₁))).1 _ init env
                                (fuel' - s₁) acc₀ s₂ qs₂ (le_refl _) h2
                            rcases ih.1 xs env αIdx fuel' ws s₁ qs₁ h2f hα (by omega) h1 with
                              ⟨si1, hsi1, hevi1⟩
                            rcases ih.1 init env αIdx (fuel' - s₁) acc₀ s₂ qs₂ (by omega) hα
                              (by omega) h2 with ⟨si2, hsi2, hevi2⟩
                            have hQloop : max 1 (max (maxEnvLen env) acc₀.length) + s₃ ≤ Q := by
                              omega
                            rcases ih.2 step env αIdx ws acc₀ (fuel' - s₁ - s₂) accF s₃ qs₃
                              (by omega) hα hQloop h3 with ⟨si3, hsi3, hevi3⟩
                            refine ⟨si1 + si2 + si3 + 1, ?_,
                              by simpa only [inlineOracleAt, List.append_nil] using EvalTo.loopBits hevi1 hevi2 hevi3⟩
                            have hmul : (s₁ + s₂ + s₃ + 1) * K =
                                s₁ * K + s₂ * K + s₃ * K + K := by ring
                            nlinarith
            | oracleQuery q =>
                simp only [evalHZ] at hev
                cases hq : evalHZ (lookupTable α) q env fuel' with
                | none => simp [hq] at hev
                | some rq =>
                    rcases rq with ⟨vq, sq, qsq⟩; simp only [hq] at hev; split_ifs at hev
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev
                    rcases hev with ⟨rfl, rfl, _⟩
                    have hvqLen : vq.length ≤ max 1 (maxEnvLen env) + sq :=
                      (evalHZ_evalLoop_output_length (2 * fuel')).1 _ q env fuel' vq sq qsq
                        (le_refl _) hq
                    rcases ih.1 q env αIdx fuel' vq sq qsq h2f hα (by omega) hq with
                      ⟨siq, hsiq, heviq⟩
                    have hα' : (vq :: env).getD (αIdx + 1) [] = α := by simpa using hα
                    rcases eval_lookupOracleProg O' (αIdx + 1) (vq :: env) vq α rfl hα' with
                      ⟨slk, hslk, hevlk⟩
                    refine ⟨siq + slk + 1, ?_,
                      by simpa only [inlineOracleAt, List.append_nil] using EvalTo.letE heviq hevlk⟩
                    have hvqQ : vq.length ≤ Q := by omega
                    have hslkK : slk + 1 ≤ K := by
                      dsimp only [K, inlineOverhead]
                      have : 20 * (α.length + 1) * (α.length + vq.length + 2) ≤
                          20 * (α.length + 1) * (α.length + Q + 2) :=
                        Nat.mul_le_mul_left _ (by omega)
                      omega
                    have hmul : (sq + 1) * K = sq * K + K := by ring
                    omega
            | simProg c a b =>
                simp only [evalHZ] at hev
                cases hc : evalHZ (lookupTable α) c env fuel' with
                | none => simp [hc] at hev
                | some rc =>
                    rcases rc with ⟨vc, sc, qsc⟩; simp only [hc] at hev
                    cases ha : evalHZ (lookupTable α) a env (fuel' - sc) with
                    | none => simp [ha] at hev
                    | some ra =>
                        rcases ra with ⟨va, sa, qsa⟩; simp only [ha] at hev
                        cases hb : evalHZ (lookupTable α) b env (fuel' - sc - sa) with
                        | none => simp [hb] at hev
                        | some rb =>
                            rcases rb with ⟨vb, sb, qsb⟩; simp only [hb] at hev; split_ifs at hev
                            simp only [Option.some.injEq, Prod.mk.injEq] at hev
                            rcases hev with ⟨rfl, rfl, _⟩
                            rcases ih.1 c env αIdx fuel' vc sc qsc h2f hα (by omega) hc with
                              ⟨sic, hsic, hevic⟩
                            rcases ih.1 a env αIdx (fuel' - sc) va sa qsa (by omega) hα
                              (by omega) ha with ⟨sia, hsia, hevia⟩
                            rcases ih.1 b env αIdx (fuel' - sc - sa) vb sb qsb (by omega) hα
                              (by omega) hb with ⟨sib, hsib, hevib⟩
                            refine ⟨sic + sia + sib + (vb.length + va.length + 1) + 1, ?_,
                              by simpa only [inlineOracleAt, List.append_nil] using EvalTo.simProg hevic hevia hevib⟩
                            have hmul : (sc + sa + sb + (vb.length + va.length + 1) + 1) * K =
                                sc * K + sa * K + sb * K + (vb.length + va.length + 1) * K + K := by
                              ring
                            nlinarith
      · cases ws with
        | nil =>
            simp only [evalLoop, Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl, _⟩
            exact ⟨0, by simp, by simp [evalLoop]⟩
        | cons b bs =>
            simp only [evalLoop] at hev
            cases hst : evalHZ (lookupTable α) step ([b] :: acc :: env) rem with
            | none => simp [hst] at hev
            | some r1 =>
                rcases r1 with ⟨acc', st, qs'⟩; simp only [hst] at hev; split_ifs at hev with hok
                cases hrest : evalLoop (lookupTable α) step env bs acc' (rem - st) with
                | none => simp [hrest] at hev
                | some r2 =>
                    rcases r2 with ⟨accF, sRest, qsRest⟩; simp only [hrest] at hev; split_ifs at hev
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev
                    rcases hev with ⟨rfl, rfl, _⟩
                    have hα' : ([b] :: acc :: env).getD (αIdx + 2) [] = α := by simpa using hα
                    have hQ1 : max 1 (maxEnvLen ([b] :: acc :: env)) + st ≤ Q := by
                      simp only [maxEnvLen, List.length_singleton]; omega
                    have hacc'Len : acc'.length ≤ max 1 (maxEnvLen ([b] :: acc :: env)) + st :=
                      (evalHZ_evalLoop_output_length (2 * rem)).1 _ step ([b] :: acc :: env) rem
                        acc' st qs' (le_refl _) hst
                    have hQ2 : max 1 (max (maxEnvLen env) acc'.length) + sRest ≤ Q := by
                      simp only [maxEnvLen, List.length_singleton] at hacc'Len; omega
                    rcases ih.1 step ([b] :: acc :: env) (αIdx + 2) rem acc' st qs' (by omega)
                      hα' hQ1 hst with ⟨sti, hsti, hevsti⟩
                    rcases ih.2 step env αIdx bs acc' (rem - st) accF sRest qsRest (by omega)
                      hα hQ2 hrest with ⟨sri, hsri, hevsri⟩
                    have hstPos : 1 ≤ sti := (evalHZ_steps_bounds hevsti).1
                    refine ⟨sti + sri, ?_, ?_⟩
                    · have hmul : (st + sRest) * K = st * K + sRest * K := by ring
                      omega
                    · have hm1 := hevsti.eval_ge (fuel := sti + sri) (by omega)
                      have hok' : 1 ≤ sti ∧ sti ≤ sti + sri := ⟨hstPos, by omega⟩
                      have hsub : sti + sri - sti = sri := by omega
                      simp [evalLoop, hm1, hok', hsub, hevsri]

/-- Packed oracle-free program simulating `M` on input `x` with finite truth-table oracle `α`,
taking a single paired argument `pairWord x α`. -/
def packInlineProg (M : HZProg) : HZProg :=
  .letE (.unary .sndW (.var 0))
    (.letE (.unary .fstW (.var 1))
      (inlineOracleAt 1 (shiftProg 1 2 M)))

/-- `packInlineProg M` is always oracle-free. -/
theorem packInlineProg_oracleFree (M : HZProg) : OracleFree (packInlineProg M) :=
  ⟨trivial, trivial, inlineOracleAt_oracleFree 1 (shiftProg 1 2 M)⟩

/-- Exact simulation lemma for `packInlineProg M`: if `EvalTo (lookupTable α) M [x] v s qs`, then
`packInlineProg M` evaluates on `[pairWord x α]` in at most
`s * inlineOverhead α.length (2 * x.length + α.length + s + 2) + 4 * x.length + 2 * α.length + 12`
steps to the exact same value `v`. -/
theorem eval_packInlineProg (M : HZProg) (x α v : Word) (s : Nat) (qs : List Word)
    (hev : EvalTo (lookupTable α) M [x] v s qs) :
    ∃ s' ≤ s * inlineOverhead α.length (2 * x.length + α.length + s + 2) +
        4 * x.length + 2 * α.length + 12,
      EvalTo (fun _ => false) (packInlineProg M) [pairWord x α] v s' [] := by
  let z := pairWord x α
  have hzl : z.length = 2 * x.length + α.length + 1 := pairWord_length x α
  have hsh : evalHZ (lookupTable α) (shiftProg 1 2 M) [x, α, z] s = some (v, s, qs) := by
    have h := evalHZ_extend_env (O := lookupTable α) M x [α, z] s
    simpa using h.trans hev
  have hQ : max 1 (maxEnvLen [x, α, z]) + s ≤ 2 * x.length + α.length + s + 2 := by
    simp only [maxEnvLen, hzl]; omega
  rcases (evalHZ_evalLoop_inlineOracleAt α (fun _ => false)
      (2 * x.length + α.length + s + 2) (2 * s)).1
      (shiftProg 1 2 M) [x, α, z] 1 s v s qs (le_refl _) rfl hQ hsh with ⟨si, hsi, hevi⟩
  have hαEv : EvalTo (fun _ => false) (.unary .sndW (.var 0)) [z] α (1 + z.length + 1) [] := by
    simpa [evalUnaryOp, unaryOpCost, z] using EvalTo.unary (op := .sndW) (EvalTo.var _ [z] 0)
  have hxEv : EvalTo (fun _ => false) (.unary .fstW (.var 1)) [α, z] x (1 + z.length + 1) [] := by
    simpa [evalUnaryOp, unaryOpCost, z] using EvalTo.unary (op := .fstW) (EvalTo.var _ [α, z] 1)
  have hall := EvalTo.letE hαEv (EvalTo.letE hxEv hevi)
  refine ⟨_, ?_, by simpa only [packInlineProg, List.append_nil] using hall⟩
  omega

/-! ## Section 2: Polynomial Unary Bounds and Generic Collision-Scan Combinators -/

/-- Concatenation of two `PolyFn` outputs is `PolyFn`. -/
theorem polyFn_append {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => f x ++ g x) := by
  rcases hf with ⟨pf, Tf, hofF, hrunF⟩
  rcases hg with ⟨pg, Tg, hofG, hrunG⟩
  let B := ((Tf.add Tg).scale 3).add ((PolyBound.linear 3).add (PolyBound.const 4))
  refine ⟨.binary .appendW pf pg, B, ⟨hofF, hofG⟩, fun x => ?_⟩
  rcases hrunF x with ⟨sf, hsf, hevF⟩
  rcases hrunG x with ⟨sg, hsg, hevG⟩
  have hfl := evalHZ_output_length_single hevF
  have hgl := evalHZ_output_length_single hevG
  have ha := Tf.add_le Tg x.length
  have hsc := PolyBound.scale_eval 3 (Tf.add Tg) x.length
  have hlin : 2 * x.length + 3 ≤ (PolyBound.linear 3).eval x.length := by
    simp [PolyBound.linear, PolyBound.eval]; omega
  have hadd1 := (PolyBound.linear 3).add_le (PolyBound.const 4) x.length
  have hadd2 := ((Tf.add Tg).scale 3).add_le ((PolyBound.linear 3).add (PolyBound.const 4)) x.length
  refine ⟨sf + sg + ((f x).length + (g x).length) + 1, by dsimp [B]; omega,
    by simpa [evalBinOp, binOpCost] using EvalTo.binary (op := .appendW) hevF hevG⟩

/-- Prepending a constant bit to a `PolyFn` output is `PolyFn`. -/
theorem polyFn_consBit (b : Bool) {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => b :: f x) := by
  rcases hf with ⟨pf, Tf, hofF, hrunF⟩
  refine ⟨.unary (.consBit b) pf, Tf.add (PolyBound.const 2), hofF, fun x => ?_⟩
  rcases hrunF x with ⟨sf, hsf, hevF⟩
  have h1 := Tf.add_le (PolyBound.const 2) x.length
  have h2 := PolyBound.le_const 2 x.length
  exact ⟨sf + 0 + 1, by omega, by simpa [evalUnaryOp, unaryOpCost] using EvalTo.unary (op := .consBit b) hevF⟩

/-- Fixed-width zero word `x ↦ List.replicate x.length false` is `PolyFn`. -/
theorem polyFn_replicateFalse : PolyFn (fun x => List.replicate x.length false) := by
  refine ⟨.loopBits (.var 0) (.const []) (.unary (.consBit false) (.var 1)),
    PolyBound.linear 6, by simp [OracleFree], fun x => ?_⟩
  have hloop := evalLoop_spec_const (O := fun _ => false)
    (step := .unary (.consBit false) (.var 1)) (env := [x])
    (Inv := fun _ => True) (f := fun acc _ => false :: acc) (B := 4)
    (fun b acc _ => ⟨2, by omega,
      by simpa [evalUnaryOp, unaryOpCost] using
        EvalTo.unary (op := .consBit false) (EvalTo.var (fun _ => false) ([b] :: acc :: [x]) 1),
      trivial⟩)
    x [] trivial
  rcases hloop with ⟨sLoop, hsLoopB, hloopEv, _⟩
  have hfold : ∀ (w acc : Word), w.foldl (fun a _ => false :: a) acc =
      List.replicate w.length false ++ acc := by
    intro w; induction w with
    | nil => intro acc; simp
    | cons _ ws ih =>
        intro acc
        simp only [List.foldl_cons, List.length_cons, ih]
        rw [List.replicate_succ', List.append_assoc]; rfl
  rw [hfold x [], List.append_nil] at hloopEv
  have htop := EvalTo.loopBits (EvalTo.var _ [x] 0) (EvalTo.const _ [x] []) hloopEv
  refine exists_eval_le' (by simpa only [List.append_nil] using htop) ?_
  simp only [List.length_nil, PolyBound.linear, PolyBound.eval, Nat.pow_one]; omega

/-- Fixed-width all-`true` word `x ↦ List.replicate x.length true` is `PolyFn`. -/
theorem polyFn_replicateTrue : PolyFn (fun x => List.replicate x.length true) := by
  refine ⟨.loopBits (.var 0) (.const []) (.unary (.consBit true) (.var 1)),
    PolyBound.linear 6, by simp [OracleFree], fun x => ?_⟩
  have hloop := evalLoop_spec_const (O := fun _ => false)
    (step := .unary (.consBit true) (.var 1)) (env := [x])
    (Inv := fun _ => True) (f := fun acc _ => true :: acc) (B := 4)
    (fun b acc _ => ⟨2, by omega,
      by simpa [evalUnaryOp, unaryOpCost] using
        EvalTo.unary (op := .consBit true) (EvalTo.var (fun _ => false) ([b] :: acc :: [x]) 1),
      trivial⟩)
    x [] trivial
  rcases hloop with ⟨sLoop, hsLoopB, hloopEv, _⟩
  have hfold : ∀ (w acc : Word), w.foldl (fun a _ => true :: a) acc =
      List.replicate w.length true ++ acc := by
    intro w; induction w with
    | nil => intro acc; simp
    | cons _ ws ih =>
        intro acc
        simp only [List.foldl_cons, List.length_cons, ih]
        rw [List.replicate_succ', List.append_assoc]; rfl
  rw [hfold x [], List.append_nil] at hloopEv
  have htop := EvalTo.loopBits (EvalTo.var _ [x] 0) (EvalTo.const _ [x] []) hloopEv
  refine exists_eval_le' (by simpa only [List.append_nil] using htop) ?_
  simp only [List.length_nil, PolyBound.linear, PolyBound.eval, Nat.pow_one]; omega

/-- Unary multiplication `x ↦ List.replicate ((f x).length * (g x).length) true` is `PolyFn`
whenever `f` and `g` are `PolyFn`. -/
theorem polyFn_mulUnary {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => List.replicate ((f x).length * (g x).length) true) := by
  have hgTrue : PolyFn (fun x => List.replicate (g x).length true) := polyFn_comp polyFn_replicateTrue hg
  rcases hf with ⟨pf, Tf, hofF, hrunF⟩
  rcases hgTrue with ⟨pg, Tg, hofG, hrunG⟩
  let lf := Tf.add (PolyBound.linear 1)
  let lg := Tg.add (PolyBound.linear 1)
  let stepB := (lf.mul lg).add (lg.add (PolyBound.const 10))
  let totB := (Tf.add Tg).add ((lf.mul stepB).add (PolyBound.const 20))
  refine ⟨.letE pg (.loopBits (shiftProg 0 1 pf) (.const []) (.binary .appendW (.var 1) (.var 2))),
    totB, by simp [OracleFree, hofG, shiftProg_oracleFree 0 1 pf hofF], fun x => ?_⟩
  rcases hrunF x with ⟨sf, hsf, hevF⟩
  rcases hrunG x with ⟨sg, hsg, hevG⟩
  let u := f x
  let v := List.replicate (g x).length true
  have hul : u.length ≤ lf.eval x.length := by
    have hl := evalHZ_output_length_single hevF
    have hlin : x.length + 1 ≤ (PolyBound.linear 1).eval x.length := by
      simp [PolyBound.linear, PolyBound.eval]
    have hadd := Tf.add_le (PolyBound.linear 1) x.length
    dsimp only [u, lf]; omega
  have hvl : v.length ≤ lg.eval x.length := by
    have hl := evalHZ_output_length_single hevG
    have hlin : x.length + 1 ≤ (PolyBound.linear 1).eval x.length := by
      simp [PolyBound.linear, PolyBound.eval]
    have hadd := Tg.add_le (PolyBound.linear 1) x.length
    dsimp only [v, lg] at hl ⊢; omega
  have hloop := evalLoop_spec_indexed (O := fun _ => false)
    (step := .binary .appendW (.var 1) (.var 2)) (env := [v, x])
    (Inv := fun k acc => acc = List.replicate (k * v.length) true)
    (f := fun acc _ => acc ++ v) (B := stepB.eval x.length) (n := u.length)
    (fun k b acc hku hinv => by
      subst hinv
      have hkl : k * v.length ≤ (lf.mul lg).eval x.length := by
        have h1 : k * v.length ≤ lf.eval x.length * lg.eval x.length :=
          Nat.mul_le_mul (le_trans (Nat.le_of_lt hku) hul) hvl
        exact le_trans h1 (lf.mul_le lg x.length)
      have hevStep := EvalTo.binary (op := .appendW)
        (EvalTo.var (fun _ => false) ([b] :: List.replicate (k * v.length) true :: [v, x]) 1)
        (EvalTo.var (fun _ => false) ([b] :: List.replicate (k * v.length) true :: [v, x]) 2)
      have hrep : List.replicate (k * v.length) true ++ v =
          List.replicate ((k + 1) * v.length) true := by
        dsimp only [v]; rw [List.length_replicate, ← List.replicate_add]; congr 1; ring
      refine ⟨1 + 1 + ((List.replicate (k * v.length) true).length + v.length) + 1, ?_,
        by simpa [evalBinOp, binOpCost] using hevStep, hrep⟩
      have h1 := (lf.mul lg).add_le (lg.add (PolyBound.const 10)) x.length
      have h2 := lg.add_le (PolyBound.const 10) x.length
      have h3 := PolyBound.le_const 10 x.length
      simp only [List.length_replicate]; dsimp only [stepB]; omega)
    u 0 [] (by simp) (by simp)
  rcases hloop with ⟨sLoop, hsLoopB, hloopEv, hinvF⟩
  rw [Nat.zero_add] at hinvF
  rw [hinvF] at hloopEv
  have hevF' : EvalTo (fun _ => false) (shiftProg 0 1 pf) [v, x] u sf [] := by
    unfold EvalTo
    have h := evalHZ_shift_prepend (O := fun _ => false) pf [v] [x] sf
    simpa using h.trans hevF
  have hloopTop := EvalTo.loopBits hevF' (EvalTo.const _ [v, x] []) hloopEv
  have hall := EvalTo.letE hevG hloopTop
  have hvlen : v.length = (g x).length := List.length_replicate
  refine exists_eval_le' (by simpa only [hvlen, List.append_nil] using hall) ?_
  simp only [List.length_nil]
  have h1 := Tf.add_le Tg x.length
  have h2 := lf.mul_le stepB x.length
  have h3 := (lf.mul stepB).add_le (PolyBound.const 20) x.length
  have h4 := (Tf.add Tg).add_le ((lf.mul stepB).add (PolyBound.const 20)) x.length
  have h5 := PolyBound.le_const 20 x.length
  have hmul : u.length * stepB.eval x.length ≤ lf.eval x.length * stepB.eval x.length :=
    Nat.mul_le_mul_right _ hul
  dsimp only [totB]; omega

/-- Every polynomial unary bound `x ↦ List.replicate (p.eval x.length) true` is `PolyFn`. -/
theorem polyFn_unaryBound (p : PolyBound) :
    PolyFn (fun x => List.replicate (p.eval x.length) true) := by
  have hpow : ∀ d : Nat, PolyFn (fun x => List.replicate ((x.length + 1) ^ d) true) := by
    intro d
    induction d with
    | zero => simpa using polyFn_const [true]
    | succ d ih =>
        have hmul := polyFn_mulUnary ih (polyFn_consBit true polyFn_id)
        convert hmul using 1
        funext x; simp [Nat.pow_succ]
  have hterm := polyFn_mulUnary (polyFn_const (List.replicate p.coeff true)) (hpow p.deg)
  have hfull := polyFn_append hterm (polyFn_const (List.replicate p.coeff true))
  convert hfull using 1
  funext x
  simp only [PolyBound.eval, List.length_replicate]; rw [← List.replicate_add]

/-- Concrete `HZProg` testing `(fstWord z).length ≤ (sndWord z).length` in polynomial time. -/
def lengthLeProg : HZProg :=
  .letE (.unary .fstW (.var 0))
    (.letE (.unary .sndW (.var 1))
      (.unary .sndW
        (.loopBits (.var 1) (.binary .pairW (.var 0) (.const [true]))
          (.ite (.unary .isNil (.unary .fstW (.var 1)))
            (.binary .pairW (.const []) (.const [false]))
            (.binary .pairW (.unary .tailW (.unary .fstW (.var 1))) (.unary .sndW (.var 1)))))))

/-- `lengthLeProg` is oracle-free. -/
theorem lengthLeProg_oracleFree : OracleFree lengthLeProg := by
  simp [lengthLeProg, OracleFree]

private def lengthLeStep (acc : Word) (_b : Bool) : Word :=
  if (fstWord acc).isEmpty then pairWord [] [false]
  else pairWord (fstWord acc).tail (sndWord acc)

private theorem lengthLe_fold_spec :
    ∀ (xs ys : Word) (ok : Bool),
      xs.foldl lengthLeStep (pairWord ys [ok]) =
        if xs.length ≤ ys.length then pairWord (ys.drop xs.length) [ok]
        else pairWord [] [false]
  | [], ys, ok => by simp
  | _ :: xs, [], ok => by
      simp only [List.foldl_cons, lengthLeStep, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte,
        List.length_cons, List.length_nil]
      rw [lengthLe_fold_spec xs [] false]; cases xs <;> simp
  | _ :: xs, _ :: ys, ok => by
      simp only [List.foldl_cons, lengthLeStep, fstWord_pairWord, sndWord_pairWord,
        List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.length_cons]
      rw [lengthLe_fold_spec xs ys ok]
      by_cases h : xs.length ≤ ys.length <;> simp [h]

/-- Exact evaluation of `lengthLeProg`: `(fstWord z).length ≤ (sndWord z).length` belongs to `InP`. -/
theorem inP_lengthLe_pair : InP (fun z => decide ((fstWord z).length ≤ (sndWord z).length)) := by
  refine ⟨lengthLeProg, PolyBound.mk 40 2, lengthLeProg_oracleFree, fun z => ?_⟩
  let x := fstWord z
  let y := sndWord z
  have hxl : x.length ≤ z.length := fstWord_length_le z
  have hyl : y.length ≤ z.length := sndWord_length_le z
  have hx : EvalTo (fun _ => false) (.unary .fstW (.var 0)) [z] x (1 + z.length + 1) [] :=
    EvalTo.unary (EvalTo.var _ [z] 0)
  have hy : EvalTo (fun _ => false) (.unary .sndW (.var 1)) [x, z] y (1 + z.length + 1) [] :=
    EvalTo.unary (EvalTo.var _ [x, z] 1)
  have hinit : EvalTo (fun _ => false) (.binary .pairW (.var 0) (.const [true])) [y, x, z]
      (pairWord y [true]) (1 + 2 + (2 * y.length + 1) + 1) [] :=
    EvalTo.binary (EvalTo.var _ [y, x, z] 0) (EvalTo.const _ [y, x, z] [true])
  let B := 10 * z.length + 30
  have hloop := evalLoop_spec_const (O := fun _ => false)
    (step := .ite (.unary .isNil (.unary .fstW (.var 1)))
      (.binary .pairW (.const []) (.const [false]))
      (.binary .pairW (.unary .tailW (.unary .fstW (.var 1))) (.unary .sndW (.var 1))))
    (env := [y, x, z])
    (Inv := fun acc => ∃ rem ok, acc = pairWord rem [ok] ∧ rem.length ≤ z.length)
    (f := lengthLeStep) (B := B)
    (fun b acc hinv => by
      rcases hinv with ⟨rem, ok, rfl, hreml⟩
      have haccLen : (pairWord rem [ok]).length = 2 * rem.length + 2 := by simp
      have hfst : EvalTo (fun _ => false) (.unary .fstW (.var 1))
          ([b] :: pairWord rem [ok] :: [y, x, z]) rem (1 + (pairWord rem [ok]).length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost] using EvalTo.unary (op := .fstW)
          (EvalTo.var (fun _ => false) ([b] :: pairWord rem [ok] :: [y, x, z]) 1)
      have hisNil : EvalTo (fun _ => false) (.unary .isNil (.unary .fstW (.var 1)))
          ([b] :: pairWord rem [ok] :: [y, x, z]) [rem.isEmpty]
          ((1 + (pairWord rem [ok]).length + 1) + 0 + 1) [] :=
        EvalTo.unary (op := .isNil) hfst
      cases rem with
      | nil =>
          have ht : EvalTo (fun _ => false) (.binary .pairW (.const []) (.const [false]))
              ([b] :: pairWord [] [ok] :: [y, x, z]) (pairWord [] [false])
              (1 + 2 + (2 * 0 + 1) + 1) [] :=
            EvalTo.binary (EvalTo.const _ _ []) (EvalTo.const _ _ [false])
          have hite := EvalTo.ite_true
            (f := .binary .pairW (.unary .tailW (.unary .fstW (.var 1))) (.unary .sndW (.var 1)))
            hisNil rfl ht
          have hstEq : lengthLeStep (pairWord [] [ok]) b = pairWord [] [false] := by
            simp [lengthLeStep]
          rw [hstEq]
          refine exists_eval_le (by simpa only [evalBinOp, List.append_nil] using hite)
            ?_ ⟨[], false, rfl, Nat.zero_le _⟩
          dsimp only [B]; rw [haccLen]; simp
      | cons r rs =>
          have htail : EvalTo (fun _ => false) (.unary .tailW (.unary .fstW (.var 1)))
              ([b] :: pairWord (r :: rs) [ok] :: [y, x, z]) rs
              ((1 + (pairWord (r :: rs) [ok]).length + 1) + 0 + 1) [] := by
            simpa [evalUnaryOp, unaryOpCost] using EvalTo.unary (op := .tailW) hfst
          have hsnd : EvalTo (fun _ => false) (.unary .sndW (.var 1))
              ([b] :: pairWord (r :: rs) [ok] :: [y, x, z]) [ok]
              (1 + (pairWord (r :: rs) [ok]).length + 1) [] := by
            simpa [evalUnaryOp, unaryOpCost] using EvalTo.unary (op := .sndW)
              (EvalTo.var (fun _ => false) ([b] :: pairWord (r :: rs) [ok] :: [y, x, z]) 1)
          have hf := EvalTo.binary (op := .pairW) htail hsnd
          have hite := EvalTo.ite_false (t := .binary .pairW (.const []) (.const [false]))
            hisNil (by simp) hf
          have hstEq : lengthLeStep (pairWord (r :: rs) [ok]) b = pairWord rs [ok] := by
            simp [lengthLeStep]
          rw [hstEq]
          refine exists_eval_le (by simpa only [evalBinOp, List.append_nil] using hite)
            ?_ ⟨rs, ok, rfl, by simp at hreml; omega⟩
          dsimp only [B, binOpCost]; rw [haccLen]; simp at hreml ⊢; omega)
    x (pairWord y [true]) ⟨y, true, rfl, hyl⟩
  rcases hloop with ⟨sLoop, hsLoopB, hloopEv, _⟩
  rw [lengthLe_fold_spec x y true] at hloopEv
  have hloopTop := EvalTo.loopBits (EvalTo.var _ [y, x, z] 1) hinit hloopEv
  have hsndFin := EvalTo.unary (op := .sndW) hloopTop
  have hall := EvalTo.letE hx (EvalTo.letE hy hsndFin)
  set res := if x.length ≤ y.length then pairWord (y.drop x.length) [true] else pairWord [] [false]
  have hresLen : res.length ≤ 2 * z.length + 2 := by
    dsimp only [res]; split_ifs
    · simp only [pairWord_length, List.length_drop, List.length_singleton]; omega
    · simp only [pairWord_length, List.length_nil, List.length_singleton]; omega
  have hsndVal : sndWord res = [decide (x.length ≤ y.length)] := by
    dsimp only [res]; split_ifs with h <;> simp [h]
  refine exists_decide_le
    (by simpa only [lengthLeProg, evalUnaryOp, hsndVal, List.append_nil] using hall)
    ?_ (by simp [x, y])
  simp only [PolyBound.eval, B, unaryOpCost] at hsLoopB ⊢
  have : x.length * (10 * z.length + 30) ≤ z.length * (10 * z.length + 30) :=
    Nat.mul_le_mul_right _ hxl
  nlinarith

/-- Pure state transition for scanning `cand = natToFixedBits n 0, …, natToFixedBits n R` to find
the first `cand` matching `target = F x`. State is `pairWord cand (pairWord [found] best)`. -/
def firstMatchStep (F : Word → Word) (target : Word) (acc : Word) (_b : Bool) : Word :=
  let cand := fstWord acc
  let rest := sndWord acc
  let found := headBool (fstWord rest)
  let best := sndWord rest
  let hit := (!found) && (F cand == target)
  pairWord (incFixed cand)
    (pairWord [found || hit] (if hit then cand else best))

/-- Canonical first-match scanner: given bound function `R_fn` and invariant map `F`, scans
`natToFixedBits x.length i` for `i = 0, …, (R_fn x).length`, returning the first `x_i` with
`F x_i = F x`, or `x` if no match occurs within the window. -/
def firstMatchScan (R_fn F : Word → Word) (x : Word) : Word :=
  let init := pairWord (List.replicate x.length false) (pairWord [false] x)
  let finalAcc := (true :: R_fn x).foldl (firstMatchStep F (F x)) init
  sndWord (sndWord finalAcc)

private theorem firstMatchStep_fold_spec (F : Word → Word) (target : Word) (len : Nat) :
    ∀ (ws : Word) (k : Nat) (found : Bool) (best : Word),
      fstWord (ws.foldl (firstMatchStep F target)
        (pairWord (natToFixedBits len k) (pairWord [found] best))) =
        natToFixedBits len (k + ws.length) ∧
      (found = true → sndWord (ws.foldl (firstMatchStep F target)
        (pairWord (natToFixedBits len k) (pairWord [found] best))) = pairWord [true] best) ∧
      (found = false →
        (∃ i, k ≤ i ∧ i < k + ws.length ∧ F (natToFixedBits len i) = target) →
          ∃ i₀, k ≤ i₀ ∧ i₀ < k + ws.length ∧ F (natToFixedBits len i₀) = target ∧
            (∀ j, k ≤ j → j < i₀ → F (natToFixedBits len j) ≠ target) ∧
            sndWord (ws.foldl (firstMatchStep F target)
              (pairWord (natToFixedBits len k) (pairWord [found] best))) =
              pairWord [true] (natToFixedBits len i₀)) ∧
      (found = false →
        (∀ i, k ≤ i → i < k + ws.length → F (natToFixedBits len i) ≠ target) →
          sndWord (ws.foldl (firstMatchStep F target)
            (pairWord (natToFixedBits len k) (pairWord [found] best))) = pairWord [false] best)
  | [], k, found, best => by
      simp only [List.foldl_nil, List.length_nil, Nat.add_zero, fstWord_pairWord, sndWord_pairWord]
      refine ⟨trivial, fun h => by rw [h], fun _ hex => ?_, fun h _ => by rw [h]⟩
      rcases hex with ⟨i, h1, h2, _⟩; omega
  | _ :: ws, k, found, best => by
      simp only [List.foldl_cons, firstMatchStep, fstWord_pairWord, sndWord_pairWord,
        headBool_singleton, incFixed_natToFixedBits, List.length_cons]
      cases found with
      | true =>
          have ih := firstMatchStep_fold_spec F target len ws (k + 1) true best
          simp only [Bool.not_true, Bool.false_and, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
          refine ⟨by rw [ih.1]; congr 1; omega, fun _ => ih.2.1 rfl, (fun h _ => by cases h),
            fun h _ => by cases h⟩
      | false =>
          by_cases hhit : F (natToFixedBits len k) = target
          · have hbeq : (F (natToFixedBits len k) == target) = true := beq_iff_eq.mpr hhit
            have ih := firstMatchStep_fold_spec F target len ws (k + 1) true (natToFixedBits len k)
            simp only [Bool.not_false, Bool.true_and, hbeq, Bool.false_or, ↓reduceIte]
            refine ⟨by rw [ih.1]; congr 1; omega, (fun h => by cases h), fun _ _ => ?_, fun _ hno => ?_⟩
            · exact ⟨k, le_refl k, by omega, hhit, fun j hj1 hj2 => by omega, ih.2.1 rfl⟩
            · exact False.elim (hno k (le_refl k) (by omega) hhit)
          · have hbeq : (F (natToFixedBits len k) == target) = false := beq_eq_false_iff_ne.mpr hhit
            have ih := firstMatchStep_fold_spec F target len ws (k + 1) false best
            simp only [Bool.not_false, Bool.true_and, hbeq, Bool.false_or, Bool.false_eq_true,
              ↓reduceIte]
            refine ⟨by rw [ih.1]; congr 1; omega, (fun h => by cases h), fun _ hex => ?_,
              fun _ hno => ?_⟩
            · rcases hex with ⟨i, hi1, hi2, hiEq⟩
              have hne : i ≠ k := fun h => hhit (h ▸ hiEq)
              rcases ih.2.2.1 rfl ⟨i, by omega, by omega, hiEq⟩ with
                ⟨i₀, hi₀1, hi₀2, hi₀Eq, hi₀Min, hsnd⟩
              refine ⟨i₀, by omega, by omega, hi₀Eq, fun j hj1 hj2 => ?_, hsnd⟩
              by_cases hjk : j = k
              · exact hjk ▸ hhit
              · exact hi₀Min j (by omega) hj2
            · exact ih.2.2.2 rfl (fun i hi1 hi2 => hno i (by omega) (by omega))

/-- Exact functional specification of `firstMatchScan`: always preserves `F`, and whenever some
`i ≤ (R_fn x).length` satisfies `F (natToFixedBits x.length i) = F x`, returns `natToFixedBits x.length i₀`
for the smallest such `i₀`. -/
theorem firstMatchScan_spec (R_fn F : Word → Word) (x : Word) :
    F (firstMatchScan R_fn F x) = F x ∧
    ((∃ i ≤ (R_fn x).length, F (natToFixedBits x.length i) = F x) →
      ∃ i₀ ≤ (R_fn x).length,
        F (natToFixedBits x.length i₀) = F x ∧
        (∀ j < i₀, F (natToFixedBits x.length j) ≠ F x) ∧
        firstMatchScan R_fn F x = natToFixedBits x.length i₀) := by
  have h := firstMatchStep_fold_spec F (F x) x.length (true :: R_fn x) 0 false x
  simp only [Nat.zero_add, List.length_cons, natToFixedBits_zero] at h
  constructor
  · by_cases hex : ∃ i, 0 ≤ i ∧ i < (R_fn x).length + 1 ∧ F (natToFixedBits x.length i) = F x
    · rcases h.2.2.1 trivial hex with ⟨i₀, _, _, hi₀Eq, _, hsnd⟩
      dsimp only [firstMatchScan]; rw [hsnd]; simpa using hi₀Eq
    · have hno : ∀ i, 0 ≤ i → i < (R_fn x).length + 1 → F (natToFixedBits x.length i) ≠ F x := by
        intro i hi1 hi2 heq; exact hex ⟨i, hi1, hi2, heq⟩
      have hsnd := h.2.2.2 trivial hno
      dsimp only [firstMatchScan]; rw [hsnd]; simp
  · rintro ⟨i, hi, hiEq⟩
    rcases h.2.2.1 trivial ⟨i, Nat.zero_le _, by omega, hiEq⟩ with
      ⟨i₀, _, hi₀lt, hi₀Eq, hi₀Min, hsnd⟩
    refine ⟨i₀, by omega, hi₀Eq, fun j hj => hi₀Min j (Nat.zero_le _) hj, ?_⟩
    dsimp only [firstMatchScan]; rw [hsnd]; simp

/-- `firstMatchScan R_fn F` is `PolyFn` whenever `R_fn` and `F` are `PolyFn`. -/
theorem polyFn_firstMatch {R_fn F : Word → Word} (hR : PolyFn R_fn) (hF : PolyFn F) :
    PolyFn (firstMatchScan R_fn F) := by
  rcases hR with ⟨pR, TR, hofR, hrunR⟩
  rcases hF with ⟨pF, TF, hofF, hrunF⟩
  let pZeros : HZProg := .loopBits (.var 0) (.const []) (.unary (.consBit false) (.var 1))
  -- Environment inside loop: `[target, x]`. After binding `cand`, `rest`, `found`, `best`, `cand` is `var 3`.
  let evalFCand : HZProg := .letE (.var 3) (shiftProg 1 8 pF)
  let stepProgClean : HZProg :=
    .letE (.unary .fstW (.var 1))
      (.letE (.unary .sndW (.var 2))
        (.letE (.unary .fstW (.var 0))
          (.letE (.unary .sndW (.var 1))
            (.ite (.var 1)
              (.binary .pairW (.unary .incFixed (.var 3)) (.binary .pairW (.const [true]) (.var 0)))
              (.ite (.binary .eqWord evalFCand (.var 6))
                (.binary .pairW (.unary .incFixed (.var 3)) (.binary .pairW (.const [true]) (.var 3)))
                (.binary .pairW (.unary .incFixed (.var 3)) (.binary .pairW (.const [false]) (.var 0))))))))
  let fullProg : HZProg :=
    .letE pF
      (.unary .sndW (.unary .sndW
        (.loopBits (.unary (.consBit true) (shiftProg 0 1 pR))
          (.binary .pairW (shiftProg 0 1 pZeros) (.binary .pairW (.const [false]) (.var 1)))
          stepProgClean)))
  have hofFull : OracleFree fullProg := by
    simp [fullProg, stepProgClean, evalFCand, pZeros, OracleFree,
      hofF, shiftProg_oracleFree 0 1 pR hofR,
      shiftProg_oracleFree 0 1 pZeros (by simp [pZeros, OracleFree]),
      shiftProg_oracleFree 1 8 pF hofF]
  let lR := TR.add (PolyBound.linear 2)
  let stepB := (TF.scale 4).add ((PolyBound.linear 40).add (PolyBound.const 120))
  let totB := ((TF.add TR).add (lR.mul stepB)).add ((PolyBound.linear 40).add (PolyBound.const 120))
  refine ⟨fullProg, totB, hofFull, fun x => ?_⟩
  rcases hrunF x with ⟨sfX, hsfX, hevFX⟩
  rcases hrunR x with ⟨sR, hsR, hevR⟩
  let target := F x
  have htargetL : target.length ≤ x.length + 1 + TF.eval x.length := by
    have := evalHZ_output_length_single hevFX; dsimp only [target]; omega
  have hRL : (R_fn x).length ≤ x.length + 1 + TR.eval x.length := by
    have := evalHZ_output_length_single hevR; omega
  have hRL' : (R_fn x).length + 1 ≤ lR.eval x.length := by
    have h1 := TR.add_le (PolyBound.linear 2) x.length
    have h2 : x.length + 2 ≤ (PolyBound.linear 2).eval x.length := by
      simp [PolyBound.linear, PolyBound.eval]; omega
    dsimp only [lR]; omega
  -- Evaluate `pZeros` on `[x]` to `List.replicate x.length false`:
  have hzerosBase : ∃ sz ≤ 6 * x.length + 10,
      EvalTo (fun _ => false) pZeros [x] (List.replicate x.length false) sz [] := by
    have hl := evalLoop_spec_const (O := fun _ => false)
      (step := .unary (.consBit false) (.var 1)) (env := [x])
      (Inv := fun _ => True) (f := fun acc _ => false :: acc) (B := 4)
      (fun b acc _ => ⟨2, by omega,
        by simpa [evalUnaryOp, unaryOpCost] using
          EvalTo.unary (op := .consBit false) (EvalTo.var (fun _ => false) ([b] :: acc :: [x]) 1),
        trivial⟩)
      x [] trivial
    rcases hl with ⟨sl, hsl, hlev, _⟩
    have hfold : ∀ (w acc : Word), w.foldl (fun a _ => false :: a) acc =
        List.replicate w.length false ++ acc := by
      intro w; induction w with
      | nil => intro acc; simp
      | cons _ ws ih =>
          intro acc; simp only [List.foldl_cons, List.length_cons, ih]
          rw [List.replicate_succ', List.append_assoc]; rfl
    rw [hfold x [], List.append_nil] at hlev
    have htop := EvalTo.loopBits (EvalTo.var _ [x] 0) (EvalTo.const _ [x] []) hlev
    refine exists_eval_le' (by simpa only [pZeros, List.append_nil] using htop) ?_
    simp only [List.length_nil]; omega
  rcases hzerosBase with ⟨sz, hsz, hevZ⟩
  have hevZ' : EvalTo (fun _ => false) (shiftProg 0 1 pZeros) [target, x]
      (List.replicate x.length false) sz [] := by
    unfold EvalTo
    have h := evalHZ_shift_prepend (O := fun _ => false) pZeros [target] [x] sz
    simpa using h.trans hevZ
  have hevR' : EvalTo (fun _ => false) (shiftProg 0 1 pR) [target, x] (R_fn x) sR [] := by
    unfold EvalTo
    have h := evalHZ_shift_prepend (O := fun _ => false) pR [target] [x] sR
    simpa using h.trans hevR
  have hconsR := EvalTo.unary (op := .consBit true) hevR'
  have hinitInner := EvalTo.binary (op := .pairW) (EvalTo.const (fun _ => false) [target, x] [false])
    (EvalTo.var (fun _ => false) [target, x] 1)
  have hinit := EvalTo.binary (op := .pairW) hevZ' hinitInner
  -- Now run `evalLoop_spec_const` on `stepProgClean` with invariant `cand.length = x.length ∧ best.length = x.length`!
  have hloop := evalLoop_spec_const (O := fun _ => false)
    (step := stepProgClean) (env := [target, x])
    (Inv := fun acc => ∃ cand found best, acc = pairWord cand (pairWord [found] best) ∧
      cand.length = x.length ∧ best.length = x.length)
    (f := firstMatchStep F target) (B := stepB.eval x.length)
    (fun b acc hinv => by
      rcases hinv with ⟨cand, found, best, rfl, hcl, hbl⟩
      let rest := pairWord [found] best
      let accW := pairWord cand rest
      have hrestL : rest.length = x.length + 3 := by
        dsimp only [rest]; simp [hbl]; omega
      have haccL : accW.length = 3 * x.length + 4 := by
        dsimp only [accW]; simp [hcl, hrestL]; omega
      let env0 := [b] :: accW :: [target, x]
      have h1 : EvalTo (fun _ => false) (.unary .fstW (.var 1)) env0 cand (1 + accW.length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost, env0, accW] using EvalTo.unary (op := .fstW) (EvalTo.var _ env0 1)
      let env1 := cand :: env0
      have h2 : EvalTo (fun _ => false) (.unary .sndW (.var 2)) env1 rest (1 + accW.length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost, env1, env0, accW] using EvalTo.unary (op := .sndW) (EvalTo.var _ env1 2)
      let env2 := rest :: env1
      have h3 : EvalTo (fun _ => false) (.unary .fstW (.var 0)) env2 [found] (1 + rest.length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost, env2, rest] using EvalTo.unary (op := .fstW) (EvalTo.var _ env2 0)
      let env3 := [found] :: env2
      have h4 : EvalTo (fun _ => false) (.unary .sndW (.var 1)) env3 best (1 + rest.length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost, env3, env2, rest] using EvalTo.unary (op := .sndW) (EvalTo.var _ env3 1)
      let env4 := best :: env3
      have hinc : EvalTo (fun _ => false) (.unary .incFixed (.var 3)) env4 (incFixed cand)
          (1 + cand.length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost, env4, env3, env2, env1] using
          EvalTo.unary (op := .incFixed) (EvalTo.var _ env4 3)
      have hstepB1 := (TF.scale 4).add_le ((PolyBound.linear 40).add (PolyBound.const 120)) x.length
      have hstepB2 := (PolyBound.linear 40).add_le (PolyBound.const 120) x.length
      have hstepB3 := PolyBound.scale_eval 4 TF x.length
      have hstepB4 : 40 * x.length + 40 ≤ (PolyBound.linear 40).eval x.length := by
        simp [PolyBound.linear, PolyBound.eval]
      have hstepB5 := PolyBound.le_const 120 x.length
      cases found with
      | true =>
          have hpairR := EvalTo.binary (op := .pairW) (EvalTo.const (fun _ => false) env4 [true])
            (EvalTo.var (fun _ => false) env4 0)
          have hpairOut := EvalTo.binary (op := .pairW) hinc hpairR
          have hite := EvalTo.ite_true
            (f := .ite (.binary .eqWord evalFCand (.var 6))
              (.binary .pairW (.unary .incFixed (.var 3)) (.binary .pairW (.const [true]) (.var 3)))
              (.binary .pairW (.unary .incFixed (.var 3)) (.binary .pairW (.const [false]) (.var 0))))
            (EvalTo.var (fun _ => false) env4 1) rfl hpairOut
          have hlet := EvalTo.letE h1 (EvalTo.letE h2 (EvalTo.letE h3 (EvalTo.letE h4 hite)))
          have hstEq : firstMatchStep F target accW b =
              pairWord (incFixed cand) (pairWord [true] best) := by
            simp [firstMatchStep, accW, rest]
          rw [hstEq]
          refine exists_eval_le
            (by simpa only [stepProgClean, evalBinOp, env4, env3, env2, env1, env0,
              List.getD_cons_zero, List.getD_cons_succ, List.append_nil] using hlet)
            ?_ ⟨incFixed cand, true, best, rfl, by simp [hcl], hbl⟩
          dsimp only [stepB, binOpCost, evalBinOp, env4, env3, env2, env1, env0]
          simp only [incFixed_length, pairWord_length, List.length_singleton,
            hcl, hbl, haccL, hrestL]
          omega
      | false =>
          rcases hrunF cand with ⟨sfC, hsfC, hevFC⟩
          rw [hcl] at hsfC
          have hfcL : (F cand).length ≤ x.length + 1 + TF.eval x.length := by
            have := evalHZ_output_length_single hevFC; omega
          have hevFC' : EvalTo (fun _ => false) (shiftProg 1 8 pF) (cand :: env4) (F cand) sfC [] := by
            unfold EvalTo
            have h := evalHZ_extend_env (O := fun _ => false) pF cand env4 sfC
            simpa [env4, env3, env2, env1, env0] using h.trans hevFC
          have hevalFC := EvalTo.letE (EvalTo.var (fun _ => false) env4 3) hevFC'
          have hvarT : EvalTo (fun _ => false) (.var 6) env4 target 1 [] := by
            simpa [env4, env3, env2, env1, env0] using EvalTo.var (fun _ => false) env4 6
          have heq := EvalTo.binary (op := .eqWord) hevalFC hvarT
          cases hhit : F cand == target with
          | true =>
              have hpairR := EvalTo.binary (op := .pairW) (EvalTo.const (fun _ => false) env4 [true])
                (EvalTo.var (fun _ => false) env4 3)
              have hpairOut := EvalTo.binary (op := .pairW) hinc hpairR
              have hiteIn := EvalTo.ite_true
                (f := .binary .pairW (.unary .incFixed (.var 3))
                  (.binary .pairW (.const [false]) (.var 0)))
                heq (by simp [evalBinOp, hhit]) hpairOut
              have hiteOut := EvalTo.ite_false
                (t := .binary .pairW (.unary .incFixed (.var 3))
                  (.binary .pairW (.const [true]) (.var 0)))
                (EvalTo.var (fun _ => false) env4 1) rfl hiteIn
              have hlet := EvalTo.letE h1 (EvalTo.letE h2 (EvalTo.letE h3 (EvalTo.letE h4 hiteOut)))
              have hstEq : firstMatchStep F target accW b =
                  pairWord (incFixed cand) (pairWord [true] cand) := by
                simp [firstMatchStep, accW, rest, hhit]
              rw [hstEq]
              refine exists_eval_le
                (by simpa only [stepProgClean, evalFCand, evalBinOp, env4, env3, env2, env1, env0,
                  List.getD_cons_zero, List.getD_cons_succ, List.append_nil] using hlet)
                ?_ ⟨incFixed cand, true, cand, rfl, by simp [hcl], hcl⟩
              dsimp only [stepB, binOpCost, evalBinOp, env4, env3, env2, env1, env0]
              simp only [incFixed_length, pairWord_length, List.length_singleton,
                hcl, haccL, hrestL]
              omega
          | false =>
              have hpairR := EvalTo.binary (op := .pairW) (EvalTo.const (fun _ => false) env4 [false])
                (EvalTo.var (fun _ => false) env4 0)
              have hpairOut := EvalTo.binary (op := .pairW) hinc hpairR
              have hiteIn := EvalTo.ite_false
                (t := .binary .pairW (.unary .incFixed (.var 3))
                  (.binary .pairW (.const [true]) (.var 3)))
                heq (by simp [evalBinOp, hhit]) hpairOut
              have hiteOut := EvalTo.ite_false
                (t := .binary .pairW (.unary .incFixed (.var 3))
                  (.binary .pairW (.const [true]) (.var 0)))
                (EvalTo.var (fun _ => false) env4 1) rfl hiteIn
              have hlet := EvalTo.letE h1 (EvalTo.letE h2 (EvalTo.letE h3 (EvalTo.letE h4 hiteOut)))
              have hstEq : firstMatchStep F target accW b =
                  pairWord (incFixed cand) (pairWord [false] best) := by
                simp [firstMatchStep, accW, rest, hhit]
              rw [hstEq]
              refine exists_eval_le
                (by simpa only [stepProgClean, evalFCand, evalBinOp, env4, env3, env2, env1, env0,
                  List.getD_cons_zero, List.getD_cons_succ, List.append_nil] using hlet)
                ?_ ⟨incFixed cand, false, best, rfl, by simp [hcl], hbl⟩
              dsimp only [stepB, binOpCost, evalBinOp, env4, env3, env2, env1, env0]
              simp only [incFixed_length, pairWord_length, List.length_singleton,
                hcl, hbl, haccL, hrestL]
              omega)
    (true :: R_fn x)
    (pairWord (List.replicate x.length false) (pairWord [false] x))
    ⟨List.replicate x.length false, false, x, rfl, List.length_replicate, rfl⟩
  rcases hloop with ⟨sLoop, hsLoopB, hloopEv, hinvFin⟩
  rcases hinvFin with ⟨cF, fF, bF, hfinEq, hcFl, hbFl⟩
  have hloopTop := EvalTo.loopBits hconsR hinit hloopEv
  have hsnd1 := EvalTo.unary (op := .sndW) hloopTop
  have hsnd2 := EvalTo.unary (op := .sndW) hsnd1
  have hall := EvalTo.letE hevFX hsnd2
  have hfinLen : ((true :: R_fn x).foldl (firstMatchStep F target)
      (pairWord (List.replicate x.length false) (pairWord [false] x))).length = 3 * x.length + 4 := by
    rw [hfinEq]; simp [hcFl, hbFl]; omega
  have hfinSndLen : (sndWord ((true :: R_fn x).foldl (firstMatchStep F target)
      (pairWord (List.replicate x.length false) (pairWord [false] x)))).length = x.length + 3 := by
    rw [hfinEq]; simp [hbFl]; omega
  refine exists_eval_le'
    (by simpa only [fullProg, firstMatchScan, target, evalUnaryOp, evalBinOp,
      List.append_nil] using hall) ?_
  have hm1 : ((R_fn x).length + 1) * stepB.eval x.length ≤
      lR.eval x.length * stepB.eval x.length := Nat.mul_le_mul_right _ hRL'
  have hm2 := lR.mul_le stepB x.length
  have ha1 := TF.add_le TR x.length
  have ha2 := (TF.add TR).add_le (lR.mul stepB) x.length
  have ha3 := (PolyBound.linear 40).add_le (PolyBound.const 120) x.length
  have ha4 := ((TF.add TR).add (lR.mul stepB)).add_le
    ((PolyBound.linear 40).add (PolyBound.const 120)) x.length
  have ha5 : 40 * x.length + 40 ≤ (PolyBound.linear 40).eval x.length := by
    simp [PolyBound.linear, PolyBound.eval]
  have ha6 := PolyBound.le_const 120 x.length
  dsimp only [target] at hfinLen hfinSndLen
  simp only [List.length_cons, List.length_replicate, List.length_nil,
    List.getD_cons_zero, List.getD_cons_succ, pairWord_length,
    unaryOpCost, binOpCost] at hsLoopB ⊢
  rw [hfinLen, hfinSndLen]
  dsimp only [totB]; omega

/-- Single-pass collision-pair finder reusing `firstMatchScan`: scans `j = 0, …, (R_fn x).length`
with `cand = natToFixedBits x.length j`; whenever `firstMatchScan R_fn F cand ≠ cand`, records
`pairWord (firstMatchScan R_fn F cand) cand`. -/
def findCollisionStep (M : Word → Word) (acc : Word) (_b : Bool) : Word :=
  let cand := fstWord acc
  let rest := sndWord acc
  let found := headBool (fstWord rest)
  let best := sndWord rest
  let m := M cand
  let hit := (!found) && (!(m == cand))
  pairWord (incFixed cand)
    (pairWord [found || hit] (if hit then pairWord m cand else best))

/-- Uniform single-pass colliding-pair finder `findCollisionScan R_fn F x`: on any word `x` of
length `n`, returns `pairWord x_i x_j` with `x_i ≠ x_j`, `|x_i| = |x_j| = n`, and `F x_i = F x_j`
whenever a collision exists within `{0, …, (R_fn x).length}`. -/
def findCollisionScan (R_fn F : Word → Word) (x : Word) : Word :=
  let init := pairWord (List.replicate x.length false) (pairWord [false] [])
  let finalAcc := (true :: R_fn x).foldl (findCollisionStep (firstMatchScan R_fn F)) init
  sndWord (sndWord finalAcc)

private theorem findCollisionStep_fold_spec (M : Word → Word) (len : Nat) :
    ∀ (ws : Word) (k : Nat) (found : Bool) (best : Word),
      fstWord (ws.foldl (findCollisionStep M)
        (pairWord (natToFixedBits len k) (pairWord [found] best))) =
        natToFixedBits len (k + ws.length) ∧
      (found = true → sndWord (ws.foldl (findCollisionStep M)
        (pairWord (natToFixedBits len k) (pairWord [found] best))) = pairWord [true] best) ∧
      (found = false →
        (∃ j, k ≤ j ∧ j < k + ws.length ∧ M (natToFixedBits len j) ≠ natToFixedBits len j) →
          ∃ j₀, k ≤ j₀ ∧ j₀ < k + ws.length ∧
            M (natToFixedBits len j₀) ≠ natToFixedBits len j₀ ∧
            sndWord (ws.foldl (findCollisionStep M)
              (pairWord (natToFixedBits len k) (pairWord [found] best))) = pairWord [true]
              (pairWord (M (natToFixedBits len j₀)) (natToFixedBits len j₀)))
  | [], k, found, best => by
      simp only [List.foldl_nil, List.length_nil, Nat.add_zero, fstWord_pairWord, sndWord_pairWord]
      refine ⟨trivial, fun h => by rw [h], fun _ hex => ?_⟩
      rcases hex with ⟨j, h1, h2, _⟩; omega
  | _ :: ws, k, found, best => by
      simp only [List.foldl_cons, findCollisionStep, fstWord_pairWord, sndWord_pairWord,
        headBool_singleton, incFixed_natToFixedBits, List.length_cons]
      cases found with
      | true =>
          have ih := findCollisionStep_fold_spec M len ws (k + 1) true best
          simp only [Bool.not_true, Bool.false_and, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
          exact ⟨by rw [ih.1]; congr 1; omega, fun _ => ih.2.1 rfl, (fun h _ => by cases h)⟩
      | false =>
          by_cases hne : M (natToFixedBits len k) ≠ natToFixedBits len k
          · have hbeq : (M (natToFixedBits len k) == natToFixedBits len k) = false :=
              beq_eq_false_iff_ne.mpr hne
            have ih := findCollisionStep_fold_spec M len ws (k + 1) true
              (pairWord (M (natToFixedBits len k)) (natToFixedBits len k))
            simp only [Bool.not_false, Bool.true_and, hbeq, Bool.not_false, Bool.false_or, ↓reduceIte]
            exact ⟨by rw [ih.1]; congr 1; omega, (fun h => by cases h), fun _ _ =>
              ⟨k, le_refl k, by omega, hne, ih.2.1 rfl⟩⟩
          · have heq : M (natToFixedBits len k) = natToFixedBits len k := Classical.byContradiction hne
            have hbeq : (M (natToFixedBits len k) == natToFixedBits len k) = true := beq_iff_eq.mpr heq
            have ih := findCollisionStep_fold_spec M len ws (k + 1) false best
            simp only [Bool.not_false, Bool.true_and, hbeq, Bool.not_true, Bool.false_or,
              Bool.false_eq_true, ↓reduceIte]
            refine ⟨by rw [ih.1]; congr 1; omega, (fun h => by cases h), fun _ hex => ?_⟩
            rcases hex with ⟨j, hj1, hj2, hjne⟩
            have hjk : j ≠ k := fun h => hjne (h ▸ heq)
            rcases ih.2.2 rfl ⟨j, by omega, by omega, hjne⟩ with ⟨j₀, hj₀1, hj₀2, hj₀ne, hsnd⟩
            exact ⟨j₀, by omega, by omega, hj₀ne, hsnd⟩

/-- Exact specification of `findCollisionScan`: whenever `R_fn` depends only on word length and two
distinct `i < j ≤ (R_fn x).length < 2 ^ x.length` satisfy `F x_i = F x_j`, `findCollisionScan`
outputs `pairWord u v` with `u ≠ v`, `u.length = x.length`, `v.length = x.length`, and `F u = F v`. -/
theorem findCollisionScan_spec (R_fn F : Word → Word)
    (hRlen : ∀ u v : Word, u.length = v.length → (R_fn u).length = (R_fn v).length)
    (x : Word) (hRlt : (R_fn x).length < 2 ^ x.length)
    (hcol : ∃ i j : Nat, i < j ∧ j ≤ (R_fn x).length ∧
      F (natToFixedBits x.length i) = F (natToFixedBits x.length j)) :
    ∃ u v : Word,
      findCollisionScan R_fn F x = pairWord u v ∧
      u ≠ v ∧ u.length = x.length ∧ v.length = x.length ∧ F u = F v := by
  rcases hcol with ⟨i, j, hij, hjR, hFij⟩
  let xj := natToFixedBits x.length j
  have hxjl : xj.length = x.length := natToFixedBits_length x.length j
  have hRxj : (R_fn xj).length = (R_fn x).length := hRlen xj x hxjl
  have hmatch := (firstMatchScan_spec R_fn F xj).2
    ⟨i, by omega, by simpa [xj, hxjl] using hFij⟩
  rcases hmatch with ⟨i₀, hi₀R, hi₀Eq, hi₀Min, hscanEq⟩
  have hi₀lt : i₀ < j := by
    by_contra hge
    have hilt : i < i₀ := by omega
    exact hi₀Min i hilt (by simpa [xj, hxjl] using hFij)
  have hne : firstMatchScan R_fn F xj ≠ xj := by
    rw [hscanEq]
    intro heq
    have hidx : i₀ = j := natToFixedBits_inj (len := x.length)
      (by omega) (by omega) (by simpa [xj, hxjl] using heq)
    omega
  have hspec := findCollisionStep_fold_spec (firstMatchScan R_fn F) x.length (true :: R_fn x) 0 false []
  simp only [Nat.zero_add, List.length_cons, natToFixedBits_zero] at hspec
  rcases hspec.2.2 trivial ⟨j, Nat.zero_le _, by omega, hne⟩ with ⟨j₀, _, hj₀lt, hj₀ne, hsnd⟩
  let v := natToFixedBits x.length j₀
  let u := firstMatchScan R_fn F v
  have hvl : v.length = x.length := natToFixedBits_length x.length j₀
  have hRv : (R_fn v).length = (R_fn x).length := hRlen v x hvl
  have huSpec := (firstMatchScan_spec R_fn F v).2
    ⟨j₀, by omega, by simp [v, hvl]⟩
  rcases huSpec with ⟨i₁, _, hi₁Eq, _, huEq⟩
  refine ⟨u, v, ?_, hj₀ne, ?_, hvl, (firstMatchScan_spec R_fn F v).1⟩
  · dsimp only [findCollisionScan]; rw [hsnd]; simp [u, v]
  · dsimp only [u]; rw [huEq, natToFixedBits_length, hvl]

/-- `findCollisionScan R_fn F` is `PolyFn` whenever `R_fn` and `F` are `PolyFn`. -/
theorem polyFn_findCollisionScan {R_fn F : Word → Word} (hR : PolyFn R_fn) (hF : PolyFn F) :
    PolyFn (findCollisionScan R_fn F) := by
  have hM : PolyFn (firstMatchScan R_fn F) := polyFn_firstMatch hR hF
  rcases hR with ⟨pR, TR, hofR, hrunR⟩
  rcases hM with ⟨pM, TM, hofM, hrunM⟩
  let pZeros : HZProg := .loopBits (.var 0) (.const []) (.unary (.consBit false) (.var 1))
  let evalMCand : HZProg := .letE (.var 3) (shiftProg 1 7 pM)
  -- Env inside loop: `[x]` (so `var 0 = [b]`, `var 1 = acc`, `var 2 = x`).
  -- After 4 let bindings (`cand`, `rest`, `found`, `best`):
  -- `var 0 = best`, `var 1 = found`, `var 2 = rest`, `var 3 = cand`, `var 4 = [b]`, `var 5 = acc`, `var 6 = x`.
  let stepProg : HZProg :=
    .letE (.unary .fstW (.var 1))
      (.letE (.unary .sndW (.var 2))
        (.letE (.unary .fstW (.var 0))
          (.letE (.unary .sndW (.var 1))
            (.ite (.var 1)
              (.binary .pairW (.unary .incFixed (.var 3)) (.binary .pairW (.const [true]) (.var 0)))
              (.letE evalMCand
                (.ite (.binary .eqWord (.var 0) (.var 4))
                  (.binary .pairW (.unary .incFixed (.var 4)) (.binary .pairW (.const [false]) (.var 1)))
                  (.binary .pairW (.unary .incFixed (.var 4))
                    (.binary .pairW (.const [true]) (.binary .pairW (.var 0) (.var 4))))))))))
  let fullProg : HZProg :=
    .unary .sndW (.unary .sndW
      (.loopBits (.unary (.consBit true) pR)
        (.binary .pairW pZeros (.binary .pairW (.const [false]) (.const [])))
        stepProg))
  have hofFull : OracleFree fullProg := by
    simp [fullProg, stepProg, evalMCand, pZeros, OracleFree,
      hofR, shiftProg_oracleFree 1 7 pM hofM]
  let lR := TR.add (PolyBound.linear 2)
  let stepB := (TM.scale 16).add ((PolyBound.linear 60).add (PolyBound.const 160))
  let totB := ((TM.add TR).scale 4).add ((lR.mul stepB).add ((PolyBound.linear 60).add (PolyBound.const 160)))
  refine ⟨fullProg, totB, hofFull, fun x => ?_⟩
  rcases hrunR x with ⟨sR, hsR, hevR⟩
  have hRL : (R_fn x).length ≤ x.length + 1 + TR.eval x.length := by
    have := evalHZ_output_length_single hevR; omega
  have hRL' : (R_fn x).length + 1 ≤ lR.eval x.length := by
    have h1 := TR.add_le (PolyBound.linear 2) x.length
    have h2 : x.length + 2 ≤ (PolyBound.linear 2).eval x.length := by
      simp [PolyBound.linear, PolyBound.eval]; omega
    dsimp only [lR]; omega
  have hzerosBase : ∃ sz ≤ 6 * x.length + 10,
      EvalTo (fun _ => false) pZeros [x] (List.replicate x.length false) sz [] := by
    have hl := evalLoop_spec_const (O := fun _ => false)
      (step := .unary (.consBit false) (.var 1)) (env := [x])
      (Inv := fun _ => True) (f := fun acc _ => false :: acc) (B := 4)
      (fun b acc _ => ⟨2, by omega,
        by simpa [evalUnaryOp, unaryOpCost] using
          EvalTo.unary (op := .consBit false) (EvalTo.var (fun _ => false) ([b] :: acc :: [x]) 1),
        trivial⟩)
      x [] trivial
    rcases hl with ⟨sl, hsl, hlev, _⟩
    have hfold : ∀ (w acc : Word), w.foldl (fun a _ => false :: a) acc =
        List.replicate w.length false ++ acc := by
      intro w; induction w with
      | nil => intro acc; simp
      | cons _ ws ih =>
          intro acc; simp only [List.foldl_cons, List.length_cons, ih]
          rw [List.replicate_succ', List.append_assoc]; rfl
    rw [hfold x [], List.append_nil] at hlev
    have htop := EvalTo.loopBits (EvalTo.var _ [x] 0) (EvalTo.const _ [x] []) hlev
    refine exists_eval_le' (by simpa only [pZeros, List.append_nil] using htop) ?_
    simp only [List.length_nil]; omega
  rcases hzerosBase with ⟨sz, hsz, hevZ⟩
  have hconsR := EvalTo.unary (op := .consBit true) hevR
  have hinitInner := EvalTo.binary (op := .pairW) (EvalTo.const (fun _ => false) [x] [false])
    (EvalTo.const (fun _ => false) [x] [])
  have hinit := EvalTo.binary (op := .pairW) hevZ hinitInner
  let M := firstMatchScan R_fn F
  have hloop := evalLoop_spec_const (O := fun _ => false)
    (step := stepProg) (env := [x])
    (Inv := fun acc => ∃ cand found best, acc = pairWord cand (pairWord [found] best) ∧
      cand.length = x.length ∧ best.length ≤ 3 * x.length + 3 + 2 * TM.eval x.length)
    (f := findCollisionStep M) (B := stepB.eval x.length)
    (fun b acc hinv => by
      rcases hinv with ⟨cand, found, best, rfl, hcl, hbl⟩
      let rest := pairWord [found] best
      let accW := pairWord cand rest
      have hrestL : rest.length = best.length + 3 := by dsimp only [rest]; simp; omega
      have haccL : accW.length = 2 * x.length + best.length + 4 := by
        dsimp only [accW]; simp [hcl, hrestL]; omega
      let env0 := [b] :: accW :: [x]
      have h1 : EvalTo (fun _ => false) (.unary .fstW (.var 1)) env0 cand (1 + accW.length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost, env0, accW] using EvalTo.unary (op := .fstW) (EvalTo.var _ env0 1)
      let env1 := cand :: env0
      have h2 : EvalTo (fun _ => false) (.unary .sndW (.var 2)) env1 rest (1 + accW.length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost, env1, env0, accW] using EvalTo.unary (op := .sndW) (EvalTo.var _ env1 2)
      let env2 := rest :: env1
      have h3 : EvalTo (fun _ => false) (.unary .fstW (.var 0)) env2 [found] (1 + rest.length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost, env2, rest] using EvalTo.unary (op := .fstW) (EvalTo.var _ env2 0)
      let env3 := [found] :: env2
      have h4 : EvalTo (fun _ => false) (.unary .sndW (.var 1)) env3 best (1 + rest.length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost, env3, env2, rest] using EvalTo.unary (op := .sndW) (EvalTo.var _ env3 1)
      let env4 := best :: env3
      have hstepB1 := (TM.scale 16).add_le ((PolyBound.linear 60).add (PolyBound.const 160)) x.length
      have hstepB2 := (PolyBound.linear 60).add_le (PolyBound.const 160) x.length
      have hstepB3 := PolyBound.scale_eval 16 TM x.length
      have hstepB4 : 60 * x.length + 60 ≤ (PolyBound.linear 60).eval x.length := by
        simp [PolyBound.linear, PolyBound.eval]
      have hstepB5 := PolyBound.le_const 160 x.length
      cases found with
      | true =>
          have hinc : EvalTo (fun _ => false) (.unary .incFixed (.var 3)) env4 (incFixed cand)
              (1 + cand.length + 1) [] := by
            simpa [evalUnaryOp, unaryOpCost, env4, env3, env2, env1] using
              EvalTo.unary (op := .incFixed) (EvalTo.var _ env4 3)
          have hpairR := EvalTo.binary (op := .pairW) (EvalTo.const (fun _ => false) env4 [true])
            (EvalTo.var (fun _ => false) env4 0)
          have hpairOut := EvalTo.binary (op := .pairW) hinc hpairR
          have hite := EvalTo.ite_true
            (f := .letE evalMCand
              (.ite (.binary .eqWord (.var 0) (.var 4))
                (.binary .pairW (.unary .incFixed (.var 4)) (.binary .pairW (.const [false]) (.var 1)))
                (.binary .pairW (.unary .incFixed (.var 4))
                  (.binary .pairW (.const [true]) (.binary .pairW (.var 0) (.var 4))))))
            (EvalTo.var (fun _ => false) env4 1) rfl hpairOut
          have hlet := EvalTo.letE h1 (EvalTo.letE h2 (EvalTo.letE h3 (EvalTo.letE h4 hite)))
          have hstEq : findCollisionStep M accW b =
              pairWord (incFixed cand) (pairWord [true] best) := by
            simp [findCollisionStep, accW, rest]
          rw [hstEq]
          refine exists_eval_le
            (by simpa only [stepProg, evalBinOp, env4, env3, env2, env1, env0,
              List.getD_cons_zero, List.getD_cons_succ, List.append_nil] using hlet)
            ?_ ⟨incFixed cand, true, best, rfl, by simp [hcl], hbl⟩
          dsimp only [stepB, binOpCost, evalBinOp, env4, env3, env2, env1, env0]
          simp only [incFixed_length, pairWord_length, List.length_singleton,
            hcl, haccL, hrestL]
          omega
      | false =>
          rcases hrunM cand with ⟨sM, hsM, hevM⟩
          rw [hcl] at hsM
          have hmL : (M cand).length ≤ x.length + 1 + TM.eval x.length := by
            have := evalHZ_output_length_single hevM; rw [hcl] at this; dsimp only [M]; omega
          have hevM' : EvalTo (fun _ => false) (shiftProg 1 7 pM) (cand :: env4) (M cand) sM [] := by
            unfold EvalTo
            have h := evalHZ_extend_env (O := fun _ => false) pM cand env4 sM
            simpa [env4, env3, env2, env1, env0] using h.trans hevM
          have hevalM := EvalTo.letE (EvalTo.var (fun _ => false) env4 3) hevM'
          let env5 := M cand :: env4
          have hinc5 : EvalTo (fun _ => false) (.unary .incFixed (.var 4)) env5 (incFixed cand)
              (1 + cand.length + 1) [] := by
            simpa [evalUnaryOp, unaryOpCost, env5, env4, env3, env2, env1] using
              EvalTo.unary (op := .incFixed) (EvalTo.var _ env5 4)
          have heq5 := EvalTo.binary (op := .eqWord)
            (EvalTo.var (fun _ => false) env5 0) (EvalTo.var (fun _ => false) env5 4)
          cases hmc : M cand == cand with
          | true =>
              have hpairR := EvalTo.binary (op := .pairW) (EvalTo.const (fun _ => false) env5 [false])
                (EvalTo.var (fun _ => false) env5 1)
              have hpairOut := EvalTo.binary (op := .pairW) hinc5 hpairR
              have hiteIn := EvalTo.ite_true
                (f := .binary .pairW (.unary .incFixed (.var 4))
                  (.binary .pairW (.const [true]) (.binary .pairW (.var 0) (.var 4))))
                heq5 (by simp [env5, env4, env3, env2, env1, evalBinOp, hmc]) hpairOut
              have hletM := EvalTo.letE hevalM hiteIn
              have hiteOut := EvalTo.ite_false
                (t := .binary .pairW (.unary .incFixed (.var 3))
                  (.binary .pairW (.const [true]) (.var 0)))
                (EvalTo.var (fun _ => false) env4 1) rfl hletM
              have hlet := EvalTo.letE h1 (EvalTo.letE h2 (EvalTo.letE h3 (EvalTo.letE h4 hiteOut)))
              have hstEq : findCollisionStep M accW b =
                  pairWord (incFixed cand) (pairWord [false] best) := by
                simp [findCollisionStep, accW, rest, hmc]
              rw [hstEq]
              refine exists_eval_le
                (by simpa only [stepProg, evalMCand, evalBinOp, env5, env4, env3, env2, env1, env0,
                  List.getD_cons_zero, List.getD_cons_succ, List.append_nil] using hlet)
                ?_ ⟨incFixed cand, false, best, rfl, by simp [hcl], hbl⟩
              dsimp only [stepB, binOpCost, evalBinOp, env5, env4, env3, env2, env1, env0]
              simp only [incFixed_length, pairWord_length, List.length_singleton,
                hcl, haccL, hrestL]
              omega
          | false =>
              have hpairMC := EvalTo.binary (op := .pairW)
                (EvalTo.var (fun _ => false) env5 0) (EvalTo.var (fun _ => false) env5 4)
              have hpairR := EvalTo.binary (op := .pairW) (EvalTo.const (fun _ => false) env5 [true])
                hpairMC
              have hpairOut := EvalTo.binary (op := .pairW) hinc5 hpairR
              have hiteIn := EvalTo.ite_false
                (t := .binary .pairW (.unary .incFixed (.var 4))
                  (.binary .pairW (.const [false]) (.var 1)))
                heq5 (by simp [env5, env4, env3, env2, env1, evalBinOp, hmc]) hpairOut
              have hletM := EvalTo.letE hevalM hiteIn
              have hiteOut := EvalTo.ite_false
                (t := .binary .pairW (.unary .incFixed (.var 3))
                  (.binary .pairW (.const [true]) (.var 0)))
                (EvalTo.var (fun _ => false) env4 1) rfl hletM
              have hlet := EvalTo.letE h1 (EvalTo.letE h2 (EvalTo.letE h3 (EvalTo.letE h4 hiteOut)))
              have hstEq : findCollisionStep M accW b =
                  pairWord (incFixed cand) (pairWord [true] (pairWord (M cand) cand)) := by
                simp [findCollisionStep, accW, rest, hmc]
              rw [hstEq]
              have hpmL : (pairWord (M cand) cand).length ≤ 3 * x.length + 3 + 2 * TM.eval x.length := by
                simp only [pairWord_length, hcl]; omega
              refine exists_eval_le
                (by simpa only [stepProg, evalMCand, evalBinOp, env5, env4, env3, env2, env1, env0,
                  List.getD_cons_zero, List.getD_cons_succ, List.append_nil] using hlet)
                ?_ ⟨incFixed cand, true, pairWord (M cand) cand, rfl, by simp [hcl], hpmL⟩
              dsimp only [stepB, binOpCost, evalBinOp, env5, env4, env3, env2, env1, env0]
              simp only [incFixed_length, pairWord_length, List.length_singleton,
                hcl, haccL, hrestL]
              omega)
    (true :: R_fn x)
    (pairWord (List.replicate x.length false) (pairWord [false] []))
    ⟨List.replicate x.length false, false, [], rfl, List.length_replicate, by simp⟩
  rcases hloop with ⟨sLoop, hsLoopB, hloopEv, hinvFin⟩
  rcases hinvFin with ⟨cF, fF, bF, hfinEq, hcFl, hbFl⟩
  have hloopTop := EvalTo.loopBits hconsR hinit hloopEv
  have hsnd1 := EvalTo.unary (op := .sndW) hloopTop
  have hsnd2 := EvalTo.unary (op := .sndW) hsnd1
  have hfinLen : ((true :: R_fn x).foldl (findCollisionStep M)
      (pairWord (List.replicate x.length false) (pairWord [false] []))).length ≤
      5 * x.length + 7 + 2 * TM.eval x.length := by
    rw [hfinEq]; simp [hcFl]; omega
  have hfinSndLen : (sndWord ((true :: R_fn x).foldl (findCollisionStep M)
      (pairWord (List.replicate x.length false) (pairWord [false] [])))).length ≤
      3 * x.length + 6 + 2 * TM.eval x.length := by
    rw [hfinEq]; simp; omega
  refine exists_eval_le'
    (by simpa only [fullProg, findCollisionScan, M, evalUnaryOp, evalBinOp,
      List.append_nil] using hsnd2) ?_
  have hm1 : ((R_fn x).length + 1) * stepB.eval x.length ≤
      lR.eval x.length * stepB.eval x.length := Nat.mul_le_mul_right _ hRL'
  have hm2 := lR.mul_le stepB x.length
  have ha1 := TM.add_le TR x.length
  have ha2 := PolyBound.scale_eval 4 (TM.add TR) x.length
  have ha3 := (PolyBound.linear 60).add_le (PolyBound.const 160) x.length
  have ha4 := (lR.mul stepB).add_le ((PolyBound.linear 60).add (PolyBound.const 160)) x.length
  have ha5 := ((TM.add TR).scale 4).add_le
    ((lR.mul stepB).add ((PolyBound.linear 60).add (PolyBound.const 160))) x.length
  have ha6 : 60 * x.length + 60 ≤ (PolyBound.linear 60).eval x.length := by
    simp [PolyBound.linear, PolyBound.eval]
  have ha7 := PolyBound.le_const 160 x.length
  dsimp only [M] at hfinLen hfinSndLen
  simp only [List.length_cons, List.length_replicate, List.length_nil,
    pairWord_length, unaryOpCost, binOpCost] at hsLoopB ⊢
  dsimp only [totB]; omega

/-! ## Section 3: Adaptive Ultra-Short Strong Self-Reducibility Precludes Strong Immunity -/

/-- One increment step searching for the largest `u ≤ n` with `2 ^ (2 ^ u) ≤ cap`. -/
def uMaxStep (cap u : Nat) : Nat :=
  if 2 ^ (2 ^ (u + 1)) ≤ cap then u + 1 else u

/-- Effective polynomial-time-computable table-size bound `uMax B n`: the largest `u ≤ n` such that
`2 ^ (2 ^ u) ≤ (B.add (PolyBound.const 2)).eval n`. -/
def uMax (B : PolyBound) (n : Nat) : Nat :=
  (uMaxStep ((B.add (PolyBound.const 2)).eval n))^[n] 0

private theorem uMaxStep_iter_spec (cap : Nat) (hcap : 2 ≤ cap) :
    ∀ k : Nat,
      2 ^ (2 ^ ((uMaxStep cap)^[k] 0)) ≤ cap ∧
      (uMaxStep cap)^[k] 0 ≤ k ∧
      ∀ v : Nat, v ≤ k → 2 ^ (2 ^ v) ≤ cap → v ≤ (uMaxStep cap)^[k] 0
  | 0 => ⟨by simpa using hcap, le_refl 0, fun v hv _ => hv⟩
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      rcases uMaxStep_iter_spec cap hcap k with ⟨hle, hleK, hmax⟩
      set u := (uMaxStep cap)^[k] 0
      dsimp only [uMaxStep]
      split_ifs with hnext
      · refine ⟨hnext, by omega, fun v hv h2v => ?_⟩
        by_cases hvk : v ≤ k
        · have := hmax v hvk h2v; omega
        · have hveq : v = k + 1 := by omega
          subst hveq
          by_contra hlt
          have hpow3 : 2 ^ (2 ^ k) ≤ 2 ^ (2 ^ (k + 1)) :=
            Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
          have := hmax k (le_refl k) (le_trans hpow3 h2v)
          omega
      · refine ⟨hle, by omega, fun v hv h2v => ?_⟩
        by_contra hgt
        have hge : u + 1 ≤ v := by omega
        have hpow1 : 2 ^ (u + 1) ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) hge
        have hpow2 : 2 ^ (2 ^ (u + 1)) ≤ 2 ^ (2 ^ v) := Nat.pow_le_pow_right (by omega) hpow1
        exact hnext (le_trans hpow2 h2v)

/-- `uMax B n` satisfies `2 ^ (2 ^ uMax B n) ≤ (B.add (PolyBound.const 2)).eval n` and dominates
every `v ≤ n` satisfying `2 ^ (2 ^ v) ≤ (B.add (PolyBound.const 2)).eval n`. -/
theorem uMax_spec (B : PolyBound) (n : Nat) :
    2 ^ (2 ^ uMax B n) ≤ (B.add (PolyBound.const 2)).eval n ∧
    uMax B n ≤ n ∧
    ∀ v : Nat, v ≤ n → 2 ^ (2 ^ v) ≤ (B.add (PolyBound.const 2)).eval n → v ≤ uMax B n := by
  have hcap : 2 ≤ (B.add (PolyBound.const 2)).eval n := by
    have h1 := B.add_le (PolyBound.const 2) n
    have h2 := PolyBound.le_const 2 n
    omega
  exact uMaxStep_iter_spec _ hcap n

/-- Pure triple-word state transition computing `(uWord, pow2u, pow2pow2u)` of lengths
`(u, 2 ^ u, 2 ^ (2 ^ u))` for `uMax B x.length`. -/
def uMaxTripleStep (cap : Nat) (acc : Word) (_b : Bool) : Word :=
  let uW := fstWord acc
  let rest := sndWord acc
  let p2u := fstWord rest
  let p22u := sndWord rest
  let sq := List.replicate (p22u.length * p22u.length) true
  if sq.length ≤ cap then
    pairWord (true :: uW) (pairWord (p2u ++ p2u) sq)
  else
    acc

/-- Pure triple-word function `uMaxTriple B x` producing
`pairWord (replicate u true) (pairWord (replicate (2^u) true) (replicate (2^(2^u)) true))`
where `u = uMax B x.length`. -/
def uMaxTriple (B : PolyBound) (x : Word) : Word :=
  let cap := (B.add (PolyBound.const 2)).eval x.length
  x.foldl (uMaxTripleStep cap) (pairWord [] (pairWord [true] [true, true]))

private theorem uMaxTriple_fold_spec (cap : Nat) :
    ∀ (ws : Word) (u : Nat),
      ws.foldl (uMaxTripleStep cap)
        (pairWord (List.replicate u true)
          (pairWord (List.replicate (2 ^ u) true) (List.replicate (2 ^ (2 ^ u)) true))) =
      let u' := (uMaxStep cap)^[ws.length] u
      pairWord (List.replicate u' true)
        (pairWord (List.replicate (2 ^ u') true) (List.replicate (2 ^ (2 ^ u')) true))
  | [], u => by simp
  | _ :: ws, u => by
      simp only [List.foldl_cons, uMaxTripleStep, fstWord_pairWord, sndWord_pairWord,
        List.length_replicate, List.length_cons, Function.iterate_succ_apply]
      have hsq : 2 ^ (2 ^ u) * 2 ^ (2 ^ u) = 2 ^ (2 ^ (u + 1)) := by
        rw [← Nat.pow_add, Nat.pow_succ]; ring_nf
      rw [hsq]
      unfold uMaxStep
      split_ifs with hle
      · have h1 : true :: List.replicate u true = List.replicate (u + 1) true := rfl
        have h2 : List.replicate (2 ^ u) true ++ List.replicate (2 ^ u) true =
            List.replicate (2 ^ (u + 1)) true := by
          rw [← List.replicate_add, Nat.pow_succ]; congr 1; omega
        rw [h1, h2]
        exact uMaxTriple_fold_spec cap ws (u + 1)
      · exact uMaxTriple_fold_spec cap ws u

/-- Exact value of `uMaxTriple B x`. -/
theorem uMaxTriple_eq (B : PolyBound) (x : Word) :
    uMaxTriple B x =
      pairWord (List.replicate (uMax B x.length) true)
        (pairWord (List.replicate (2 ^ uMax B x.length) true)
          (List.replicate (2 ^ (2 ^ uMax B x.length)) true)) := by
  have h := uMaxTriple_fold_spec ((B.add (PolyBound.const 2)).eval x.length) x 0
  simpa [uMaxTriple, uMax] using h

/-- `uMaxTriple B` is `PolyFn` for every `B : PolyBound`. -/
theorem polyFn_uMaxTriple (B : PolyBound) : PolyFn (uMaxTriple B) := by
  let Bcap := B.add (PolyBound.const 2)
  rcases polyFn_unaryBound Bcap with ⟨pCap, TCap, hofCap, hrunCap⟩
  have hsqFn : PolyFn (fun w => List.replicate (w.length * w.length) true) :=
    polyFn_mulUnary polyFn_id polyFn_id
  rcases hsqFn with ⟨pSq, TSq, hofSq, hrunSq⟩
  rcases inP_lengthLe_pair with ⟨pLe, TLe, hofLe, hrunLe⟩
  let evalSq : HZProg := shiftProg 1 7 pSq
  let evalLe : HZProg := .letE (.binary .pairW (.var 0) (.var 7)) (shiftProg 1 9 pLe)
  let stepProg : HZProg :=
    .letE (.unary .fstW (.var 1))
      (.letE (.unary .sndW (.var 2))
        (.letE (.unary .fstW (.var 0))
          (.letE (.unary .sndW (.var 1))
            (.letE evalSq
              (.ite evalLe
                (.binary .pairW (.unary (.consBit true) (.var 4))
                  (.binary .pairW (.binary .appendW (.var 2) (.var 2)) (.var 0)))
                (.var 6))))))
  let fullProg : HZProg :=
    .letE pCap
      (.loopBits (.var 1)
        (.binary .pairW (.const []) (.binary .pairW (.const [true]) (.const [true, true])))
        stepProg)
  have hofFull : OracleFree fullProg := by
    simp [fullProg, stepProg, evalSq, evalLe, OracleFree,
      hofCap, shiftProg_oracleFree 1 7 pSq hofSq, shiftProg_oracleFree 1 9 pLe hofLe]
  let sqLenB := Bcap.mul Bcap
  let leArgB := (sqLenB.scale 2).add (Bcap.add (PolyBound.const 4))
  let stepB := (((TSq.comp Bcap).add (TLe.comp leArgB)).add
    ((sqLenB.scale 8).add (Bcap.scale 40))).add ((PolyBound.linear 20).add (PolyBound.const 120))
  let totB := (TCap.add ((PolyBound.linear 1).mul stepB)).add (PolyBound.const 40)
  refine ⟨fullProg, totB, hofFull, fun x => ?_⟩
  rcases hrunCap x with ⟨sCap, hsCap, hevCap⟩
  let cap := Bcap.eval x.length
  let capW := List.replicate cap true
  have hcap2 : 2 ≤ cap := by
    have h1 := B.add_le (PolyBound.const 2) x.length
    have h2 := PolyBound.le_const 2 x.length
    dsimp only [cap, Bcap]; omega
  have hloop := evalLoop_spec_indexed (O := fun _ => false)
    (step := stepProg) (env := [capW, x])
    (Inv := fun k acc =>
      let u := (uMaxStep cap)^[k] 0
      acc = pairWord (List.replicate u true)
        (pairWord (List.replicate (2 ^ u) true) (List.replicate (2 ^ (2 ^ u)) true)))
    (f := uMaxTripleStep cap) (B := stepB.eval x.length) (n := x.length)
    (fun k b acc hkx hinv => by
      dsimp only at hinv
      subst hinv
      let u := (uMaxStep cap)^[k] 0
      rcases uMaxStep_iter_spec cap hcap2 k with ⟨h22u, huK, _⟩
      have huCap : u ≤ cap := by
        have h1 : u < 2 ^ u := Nat.lt_two_pow_self
        have h2 : 2 ^ u < 2 ^ (2 ^ u) := Nat.lt_two_pow_self
        dsimp only [u] at h1 h2 ⊢; omega
      have h2uCap : 2 ^ u ≤ cap := by
        have h2 : 2 ^ u < 2 ^ (2 ^ u) := Nat.lt_two_pow_self
        dsimp only [u] at h2 ⊢; omega
      let uW := List.replicate u true
      let p2u := List.replicate (2 ^ u) true
      let p22u := List.replicate (2 ^ (2 ^ u)) true
      let rest := pairWord p2u p22u
      let accW := pairWord uW rest
      have hrestL : rest.length = 2 * 2 ^ u + 2 ^ (2 ^ u) + 1 := by
        dsimp only [rest, p2u, p22u]; simp
      have haccL : accW.length = 2 * u + 2 * 2 ^ u + 2 ^ (2 ^ u) + 2 := by
        dsimp only [accW, uW]; simp [hrestL]; omega
      let env0 := [b] :: accW :: [capW, x]
      have h1 : EvalTo (fun _ => false) (.unary .fstW (.var 1)) env0 uW (1 + accW.length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost, env0, accW] using EvalTo.unary (op := .fstW) (EvalTo.var _ env0 1)
      let env1 := uW :: env0
      have h2 : EvalTo (fun _ => false) (.unary .sndW (.var 2)) env1 rest (1 + accW.length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost, env1, env0, accW] using EvalTo.unary (op := .sndW) (EvalTo.var _ env1 2)
      let env2 := rest :: env1
      have h3 : EvalTo (fun _ => false) (.unary .fstW (.var 0)) env2 p2u (1 + rest.length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost, env2, rest] using EvalTo.unary (op := .fstW) (EvalTo.var _ env2 0)
      let env3 := p2u :: env2
      have h4 : EvalTo (fun _ => false) (.unary .sndW (.var 1)) env3 p22u (1 + rest.length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost, env3, env2, rest] using EvalTo.unary (op := .sndW) (EvalTo.var _ env3 1)
      let env4 := p22u :: env3
      rcases hrunSq p22u with ⟨sSq, hsSq, hevSq⟩
      have hsSqB : sSq ≤ (TSq.comp Bcap).eval x.length := by
        have hpL : p22u.length ≤ Bcap.eval x.length := by simp [p22u]; exact h22u
        exact le_trans hsSq (le_trans (TSq.mono hpL) (TSq.comp_le Bcap x.length))
      have hevSq' : EvalTo (fun _ => false) evalSq env4 (List.replicate (p22u.length * p22u.length) true)
          sSq [] := by
        unfold EvalTo evalSq
        have h := evalHZ_extend_env (O := fun _ => false) pSq p22u env3 sSq
        simpa [env4, env3, env2, env1, env0] using h.trans hevSq
      let sq := List.replicate (p22u.length * p22u.length) true
      have hsqLen : sq.length ≤ sqLenB.eval x.length := by
        have hmul : 2 ^ (2 ^ u) * 2 ^ (2 ^ u) ≤ cap * cap := Nat.mul_le_mul h22u h22u
        have hm2 := Bcap.mul_le Bcap x.length
        dsimp only [sq, p22u, sqLenB]; simp only [List.length_replicate]; exact le_trans hmul hm2
      let env5 := sq :: env4
      have hpairSqCap := EvalTo.binary (op := .pairW)
        (EvalTo.var (fun _ => false) env5 0) (EvalTo.var (fun _ => false) env5 7)
      have hpairLenB : (pairWord sq capW).length ≤ leArgB.eval x.length := by
        have ha := PolyBound.scale_eval 2 sqLenB x.length
        have hb := Bcap.add_le (PolyBound.const 4) x.length
        have hc := (sqLenB.scale 2).add_le (Bcap.add (PolyBound.const 4)) x.length
        have hd := PolyBound.le_const 4 x.length
        simp only [pairWord_length, capW, List.length_replicate]
        dsimp only [leArgB, cap]; omega
      rcases hrunLe (pairWord sq capW) with ⟨vLe, sLe, hsLe, hevLe, hhbLe⟩
      have hsLeB : sLe ≤ (TLe.comp leArgB).eval x.length :=
        le_trans hsLe (le_trans (TLe.mono hpairLenB) (TLe.comp_le leArgB x.length))
      have hevLe' : EvalTo (fun _ => false) (shiftProg 1 9 pLe)
          (pairWord sq capW :: env5) vLe sLe [] := by
        unfold EvalTo
        have h := evalHZ_extend_env (O := fun _ => false) pLe (pairWord sq capW) env5 sLe
        simpa [env5, env4, env3, env2, env1, env0] using h.trans hevLe
      have hevLeLet : EvalTo (fun _ => false) evalLe env5 vLe
          ((1 + 1 + binOpCost .pairW sq capW + 1) + sLe + 1) [] := by
        simpa only [evalLe, env5, env4, env3, env2, env1, env0, evalBinOp,
          List.getD_cons_zero, List.getD_cons_succ, List.append_nil] using
          EvalTo.letE hpairSqCap hevLe'
      have hhbDec : headBool vLe = decide (sq.length ≤ cap) := by
        simpa [capW] using hhbLe
      have hstepB1 := (((TSq.comp Bcap).add (TLe.comp leArgB)).add
        ((sqLenB.scale 8).add (Bcap.scale 40))).add_le
        ((PolyBound.linear 20).add (PolyBound.const 120)) x.length
      have hstepB2 := ((TSq.comp Bcap).add (TLe.comp leArgB)).add_le
        ((sqLenB.scale 8).add (Bcap.scale 40)) x.length
      have hstepB3 := (TSq.comp Bcap).add_le (TLe.comp leArgB) x.length
      have hstepB4 := (sqLenB.scale 8).add_le (Bcap.scale 40) x.length
      have hstepB5 := PolyBound.scale_eval 8 sqLenB x.length
      have hstepB6 := PolyBound.scale_eval 40 Bcap x.length
      have hstepB7 := (PolyBound.linear 20).add_le (PolyBound.const 120) x.length
      have hstepB8 := PolyBound.le_const 120 x.length
      have hsqPow : 2 ^ (2 ^ u) * 2 ^ (2 ^ u) = 2 ^ (2 ^ (u + 1)) := by
        rw [← Nat.pow_add, Nat.pow_succ]; ring_nf
      by_cases hcond : sq.length ≤ cap
      · have htrue : headBool vLe = true := by rw [hhbDec]; simp [hcond]
        have hconsU := EvalTo.unary (op := .consBit true) (EvalTo.var (fun _ => false) env5 4)
        have happP2 := EvalTo.binary (op := .appendW)
          (EvalTo.var (fun _ => false) env5 2) (EvalTo.var (fun _ => false) env5 2)
        have hpairR := EvalTo.binary (op := .pairW) happP2 (EvalTo.var (fun _ => false) env5 0)
        have hpairOut := EvalTo.binary (op := .pairW) hconsU hpairR
        have hite := EvalTo.ite_true (f := .var 6) hevLeLet htrue hpairOut
        have hlet := EvalTo.letE h1 (EvalTo.letE h2 (EvalTo.letE h3 (EvalTo.letE h4
          (EvalTo.letE hevSq' hite))))
        have hstEq : uMaxTripleStep cap accW b =
            pairWord (true :: uW) (pairWord (p2u ++ p2u) sq) := by
          unfold uMaxTripleStep
          simp only [accW, rest, fstWord_pairWord, sndWord_pairWord]
          split_ifs with h
          · rfl
          · exact False.elim (h hcond)
        rw [hstEq]
        refine exists_eval_le
          (by simpa only [stepProg, evalUnaryOp, evalBinOp, env5, env4, env3, env2, env1, env0,
            List.getD_cons_zero, List.getD_cons_succ, List.append_nil] using hlet) ?_ ?_
        · dsimp only [stepB, binOpCost, unaryOpCost, evalUnaryOp, evalBinOp,
            env5, env4, env3, env2, env1, env0]
          simp only [List.length_cons, List.length_append, pairWord_length,
            capW, uW, p2u, List.length_replicate]
          have hsqEq : sq.length ≤ sqLenB.eval x.length := hsqLen
          have hsqMul : 2 ^ (2 ^ u) * 2 ^ (2 ^ u) ≤ sqLenB.eval x.length := by
            simpa [sq, p22u] using hsqLen
          have huEq : u ≤ Bcap.eval x.length := huCap
          have h2uEq : 2 ^ u ≤ Bcap.eval x.length := h2uCap
          have h22uEq : 2 ^ (2 ^ u) ≤ Bcap.eval x.length := h22u
          rw [haccL, hrestL]; omega
        · dsimp only
          rw [Function.iterate_succ_apply']
          have hcond' : 2 ^ (2 ^ (u + 1)) ≤ cap := by
            have hsqL : sq.length = 2 ^ (2 ^ (u + 1)) := by
              simp only [sq, p22u, List.length_replicate, hsqPow]
            omega
          have huNext : uMaxStep cap u = u + 1 := by simp [uMaxStep, hcond']
          rw [huNext]
          have h1' : true :: uW = List.replicate (u + 1) true := rfl
          have h2' : p2u ++ p2u = List.replicate (2 ^ (u + 1)) true := by
            dsimp only [p2u]; rw [← List.replicate_add, Nat.pow_succ]; congr 1; omega
          have h3' : sq = List.replicate (2 ^ (2 ^ (u + 1))) true := by
            dsimp only [sq, p22u]; simp [hsqPow]
          rw [h1', h2', h3']
      · have hfalse : headBool vLe = false := by rw [hhbDec]; simp [hcond]
        have hite := EvalTo.ite_false
          (t := .binary .pairW (.unary (.consBit true) (.var 4))
            (.binary .pairW (.binary .appendW (.var 2) (.var 2)) (.var 0)))
          hevLeLet hfalse (EvalTo.var (fun _ => false) env5 6)
        have hlet := EvalTo.letE h1 (EvalTo.letE h2 (EvalTo.letE h3 (EvalTo.letE h4
          (EvalTo.letE hevSq' hite))))
        have hstEq : uMaxTripleStep cap accW b = accW := by
          unfold uMaxTripleStep
          simp only [accW, rest, fstWord_pairWord, sndWord_pairWord]
          split_ifs with h
          · exact False.elim (hcond h)
          · rfl
        rw [hstEq]
        refine exists_eval_le
          (by simpa only [stepProg, env5, env4, env3, env2, env1, env0,
            List.getD_cons_zero, List.getD_cons_succ, List.append_nil] using hlet) ?_ ?_
        · dsimp only [stepB, binOpCost, env5, env4, env3, env2, env1, env0]
          simp only [capW, List.length_replicate]
          have hsqEq : sq.length ≤ sqLenB.eval x.length := hsqLen
          have hsqMul : 2 ^ (2 ^ u) * 2 ^ (2 ^ u) ≤ sqLenB.eval x.length := by
            simpa [sq, p22u] using hsqLen
          have huEq : u ≤ Bcap.eval x.length := huCap
          have h2uEq : 2 ^ u ≤ Bcap.eval x.length := h2uCap
          have h22uEq : 2 ^ (2 ^ u) ≤ Bcap.eval x.length := h22u
          rw [haccL, hrestL]; omega
        · dsimp only
          rw [Function.iterate_succ_apply']
          have hcond' : ¬ 2 ^ (2 ^ (u + 1)) ≤ cap := by
            have hsqL : sq.length = 2 ^ (2 ^ (u + 1)) := by
              simp only [sq, p22u, List.length_replicate, hsqPow]
            omega
          have huNext : uMaxStep cap u = u := by simp [uMaxStep, hcond']
          rw [huNext])
    x 0 (pairWord [] (pairWord [true] [true, true])) (by simp) rfl
  rcases hloop with ⟨sLoop, hsLoopB, hloopEv, _⟩
  have hinitInner := EvalTo.binary (op := .pairW) (EvalTo.const (fun _ => false) [capW, x] [true])
    (EvalTo.const (fun _ => false) [capW, x] [true, true])
  have hinit := EvalTo.binary (op := .pairW) (EvalTo.const (fun _ => false) [capW, x] []) hinitInner
  have hloopTop := EvalTo.loopBits (EvalTo.var (fun _ => false) [capW, x] 1) hinit hloopEv
  have hall := EvalTo.letE hevCap hloopTop
  refine exists_eval_le'
    (by simpa only [fullProg, uMaxTriple, cap, Bcap, evalBinOp, List.append_nil] using hall) ?_
  have hlin : x.length ≤ (PolyBound.linear 1).eval x.length := by
    simp [PolyBound.linear, PolyBound.eval]; omega
  have hm1 : x.length * stepB.eval x.length ≤
      (PolyBound.linear 1).eval x.length * stepB.eval x.length :=
    Nat.mul_le_mul_right _ hlin
  have hm2 := (PolyBound.linear 1).mul_le stepB x.length
  have ha1 := TCap.add_le ((PolyBound.linear 1).mul stepB) x.length
  have ha2 := (TCap.add ((PolyBound.linear 1).mul stepB)).add_le (PolyBound.const 40) x.length
  have ha3 := PolyBound.le_const 40 x.length
  simp only [binOpCost, pairWord_length, List.length_nil, List.length_cons] at hsLoopB ⊢
  dsimp only [totB]; omega

/-- Polynomial step budget for running `packInlineProg w.prog` via `simProg` on input `x` and
truth-table `α` of length `≤ x.length`. -/
def simBudgetPoly {L : Lang} (w : AdaptiveStrongSelfRedWitness L) : PolyBound :=
  let Q := (PolyBound.linear 4).add (w.timeBound.add (PolyBound.const 4))
  let K := ((PolyBound.linear 20).mul Q).add (PolyBound.const 25)
  (w.timeBound.mul K).add ((PolyBound.linear 6).add (PolyBound.const 20))

/-- `simBudgetPoly w` dominates the `eval_packInlineProg` step count whenever `α.length ≤ x.length`
and `s ≤ w.timeBound.eval x.length`. -/
theorem simBudgetPoly_ge {L : Lang} (w : AdaptiveStrongSelfRedWitness L)
    (n u s : Nat) (hu : u ≤ n) (hs : s ≤ w.timeBound.eval n) :
    s * inlineOverhead u (2 * n + u + s + 2) + 4 * n + 2 * u + 12 ≤ (simBudgetPoly w).eval n := by
  let Q := (PolyBound.linear 4).add (w.timeBound.add (PolyBound.const 4))
  let K := ((PolyBound.linear 20).mul Q).add (PolyBound.const 25)
  have hQ1 : 4 * n + 4 ≤ (PolyBound.linear 4).eval n := by
    simp [PolyBound.linear, PolyBound.eval]
  have hQ2 := w.timeBound.add_le (PolyBound.const 4) n
  have hQ3 := PolyBound.le_const 4 n
  have hQ4 := (PolyBound.linear 4).add_le (w.timeBound.add (PolyBound.const 4)) n
  have hQle : u + (2 * n + u + s + 2) + 2 ≤ Q.eval n := by dsimp only [Q]; omega
  have hK1 : 20 * (u + 1) ≤ (PolyBound.linear 20).eval n := by
    simp [PolyBound.linear, PolyBound.eval]; omega
  have hK2 : 20 * (u + 1) * (u + (2 * n + u + s + 2) + 2) ≤
      (PolyBound.linear 20).eval n * Q.eval n := Nat.mul_le_mul hK1 hQle
  have hK3 := (PolyBound.linear 20).mul_le Q n
  have hK4 := ((PolyBound.linear 20).mul Q).add_le (PolyBound.const 25) n
  have hK5 := PolyBound.le_const 25 n
  have hKle : inlineOverhead u (2 * n + u + s + 2) ≤ K.eval n := by
    unfold inlineOverhead; dsimp only [K]; omega
  have hprod : s * inlineOverhead u (2 * n + u + s + 2) ≤ w.timeBound.eval n * K.eval n :=
    Nat.mul_le_mul hs hKle
  have hm := w.timeBound.mul_le K n
  have hl : 6 * n + 6 ≤ (PolyBound.linear 6).eval n := by
    simp [PolyBound.linear, PolyBound.eval]
  have ha1 := (PolyBound.linear 6).add_le (PolyBound.const 20) n
  have ha2 := PolyBound.le_const 20 n
  have ha3 := (w.timeBound.mul K).add_le ((PolyBound.linear 6).add (PolyBound.const 20)) n
  unfold simBudgetPoly
  dsimp only [Q, K] at hprod hm ha3 ⊢
  omega

/-- Single oracle-assignment profile bit computed by bounded simulation of `packInlineProg w.prog`
on `[pairWord x α]` with fuel `(simBudgetPoly w).eval x.length`. -/
def profileBit {L : Lang} (w : AdaptiveStrongSelfRedWitness L) (x α : Word) : Bool :=
  match evalHZ (fun _ => false) (packInlineProg w.prog) [pairWord x α]
      ((simBudgetPoly w).eval x.length) with
  | none => false
  | some (vr, _, _) => headBool vr

/-- Pure loop step building `profileWord w x`: prepends `profileBit w x α` onto `accProf` and
advances `α` via `incFixed`. -/
def profileStep {L : Lang} (w : AdaptiveStrongSelfRedWitness L) (x : Word)
    (acc : Word) (_b : Bool) : Word :=
  let α := fstWord acc
  let prof := sndWord acc
  pairWord (incFixed α) (profileBit w x α :: prof)

/-- Complete deterministic `2 ^ (uMax w.profileBound x.length)`-bit profile word of `x`. -/
def profileWord {L : Lang} (w : AdaptiveStrongSelfRedWitness L) (x : Word) : Word :=
  let u := uMax w.profileBound x.length
  let init := pairWord (List.replicate u false) []
  sndWord ((List.replicate (2 ^ u) true).foldl (profileStep w x) init)

private theorem profileStep_fold_spec {L : Lang} (w : AdaptiveStrongSelfRedWitness L) (x : Word)
    (u : Nat) :
    ∀ (m k : Nat) (prof : Word),
      (List.replicate m true).foldl (profileStep w x) (pairWord (natToFixedBits u k) prof) =
        pairWord (natToFixedBits u (k + m))
          (((List.range m).reverse.map (fun j => profileBit w x (natToFixedBits u (k + j)))) ++ prof)
  | 0, k, prof => by simp
  | m + 1, k, prof => by
      simp only [List.replicate_succ, List.foldl_cons, profileStep, fstWord_pairWord,
        sndWord_pairWord, incFixed_natToFixedBits]
      rw [profileStep_fold_spec w x u m (k + 1) (profileBit w x (natToFixedBits u k) :: prof)]
      congr 1
      · congr 1; omega
      · rw [List.range_succ_eq_map, List.reverse_cons, List.map_append, List.map_singleton,
          List.append_assoc]
        simp only [Nat.add_zero, List.singleton_append, List.map_reverse, List.map_map]
        congr 1; congr 1; congr 1
        funext j; simp [Nat.add_assoc, Nat.add_comm 1 j]

/-- Exact length of `profileWord w x`: always `2 ^ (uMax w.profileBound x.length)`. -/
theorem profileWord_length {L : Lang} (w : AdaptiveStrongSelfRedWitness L) (x : Word) :
    (profileWord w x).length = 2 ^ uMax w.profileBound x.length := by
  have h := profileStep_fold_spec w x (uMax w.profileBound x.length)
    (2 ^ uMax w.profileBound x.length) 0 []
  simp only [natToFixedBits_zero, Nat.zero_add, List.append_nil] at h
  dsimp only [profileWord]; rw [h]; simp

/-- Exact bit-level extraction from `profileWord w x`: if `profileWord w x = profileWord w y` and
`x.length = y.length`, then `profileBit w x α = profileBit w y α` for EVERY `α` of length
`uMax w.profileBound x.length`. -/
theorem profileBit_eq_of_profileWord_eq {L : Lang} (w : AdaptiveStrongSelfRedWitness L)
    {x y : Word} (hlen : x.length = y.length) (hprof : profileWord w x = profileWord w y)
    (α : Word) (hα : α.length = uMax w.profileBound x.length) :
    profileBit w x α = profileBit w y α := by
  let u := uMax w.profileBound x.length
  have hx := profileStep_fold_spec w x u (2 ^ u) 0 []
  have hy := profileStep_fold_spec w y u (2 ^ u) 0 []
  simp only [natToFixedBits_zero, Nat.zero_add, List.append_nil] at hx hy
  dsimp only [profileWord] at hprof
  rw [← hlen] at hprof
  change sndWord ((List.replicate (2 ^ u) true).foldl (profileStep w x)
      (pairWord (List.replicate u false) [])) =
    sndWord ((List.replicate (2 ^ u) true).foldl (profileStep w y)
      (pairWord (List.replicate u false) [])) at hprof
  rw [hx, hy, sndWord_pairWord, sndWord_pairWord] at hprof
  have hlt : bitsToNat α < 2 ^ u := by dsimp only [u]; rw [← hα]; exact bitsToNat_lt α
  have hidx := congrArg (fun l => l.getD (2 ^ u - 1 - bitsToNat α) false) hprof
  have hget : ∀ (f : Nat → Bool),
      ((List.range (2 ^ u)).reverse.map f).getD (2 ^ u - 1 - bitsToNat α) false =
        f (bitsToNat α) := by
    intro f
    have hk : 2 ^ u - 1 - bitsToNat α < ((List.range (2 ^ u)).reverse.map f).length := by
      simp; omega
    rw [list_getD_eq_getElem _ _ _ hk]
    simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]
    congr 1; omega
  rw [hget (fun j => profileBit w x (natToFixedBits u j)),
    hget (fun j => profileBit w y (natToFixedBits u j))] at hidx
  have hαEq : natToFixedBits u (bitsToNat α) = α := by dsimp only [u]; rw [← hα]; exact natToFixedBits_bitsToNat α
  rw [hαEq] at hidx
  exact hidx

/-- `profileWord w` is `PolyFn` for every `w : AdaptiveStrongSelfRedWitness L`. -/
theorem polyFn_profileWord {L : Lang} (w : AdaptiveStrongSelfRedWitness L) :
    PolyFn (profileWord w) := by
  let Bcap := w.profileBound.add (PolyBound.const 2)
  let Bsim := simBudgetPoly w
  rcases polyFn_uMaxTriple w.profileBound with ⟨pTri, TTri, hofTri, hrunTri⟩
  rcases polyFn_unaryBound Bsim with ⟨pBud, TBud, hofBud, hrunBud⟩
  let codeW := ofDyadicIdx (encodeProg (packInlineProg w.prog))
  let pZeros : HZProg := .loopBits (.var 0) (.const []) (.unary (.consBit false) (.var 1))
  -- Top-level bindings:
  -- `var 0 = x`
  -- let `tri = pTri x` (var 0 = tri, var 1 = x)
  -- let `uW = fst tri` (var 0 = uW, var 1 = tri, var 2 = x)
  -- let `pow2u = fst (snd tri)` (var 0 = pow2u, var 1 = uW, var 2 = tri, var 3 = x)
  -- let `budW = pBud x` (var 0 = budW, var 1 = pow2u, var 2 = uW, var 3 = tri, var 4 = x)
  -- Loop over `pow2u` (var 1) with init `pairWord (zeros uW) []`, env = `[budW, pow2u, uW, tri, x]`.
  -- Inside loop step: `var 0 = [b]`, `var 1 = acc`, `var 2 = budW`, `var 3 = pow2u`,
  -- `var 4 = uW`, `var 5 = tri`, `var 6 = x`.
  -- Let `α = fst acc` (var 0 = α, var 1 = [b], var 2 = acc, var 3 = budW, ..., var 7 = x),
  -- let `prof = snd acc` (var 0 = prof, var 1 = α, var 2 = [b], var 3 = acc, var 4 = budW, ..., var 8 = x),
  -- let `simRes = simProg (const codeW) (pairW x α) budW` (var 0 = simRes, var 1 = prof, var 2 = α, ...).
  let stepProg : HZProg :=
    .letE (.unary .fstW (.var 1))
      (.letE (.unary .sndW (.var 2))
        (.letE (.simProg (.const codeW) (.binary .pairW (.var 8) (.var 1)) (.var 4))
          (.binary .pairW (.unary .incFixed (.var 2))
            (.ite (.unary .tailW (.var 0))
              (.unary (.consBit true) (.var 1))
              (.unary (.consBit false) (.var 1))))))
  -- Init helper computing `replicate u false` from `var 2 = uW` in `[budW, pow2u, uW, tri, x]`.
  let initZeros : HZProg := .letE (.var 2) (shiftProg 1 5 pZeros)
  let fullProgClean : HZProg :=
    .letE pTri
      (.letE (.unary .fstW (.var 0))
        (.letE (.unary .fstW (.unary .sndW (.var 1)))
          (.letE (shiftProg 0 3 pBud)
            (.unary .sndW
              (.loopBits (.var 1)
                (.binary .pairW initZeros (.const []))
                stepProg)))))
  have hofFull : OracleFree fullProgClean := by
    simp [fullProgClean, initZeros, stepProg, pZeros, OracleFree,
      hofTri, shiftProg_oracleFree 0 3 pBud hofBud,
      shiftProg_oracleFree 1 5 pZeros (by simp [pZeros, OracleFree])]
  let stepB := (Bsim.scale 2).add ((Bcap.scale 12).add
    ((PolyBound.linear 20).add (PolyBound.const (codeW.length + 80))))
  let totB := (((TTri.add TBud).add (Bcap.mul stepB)).add
    (Bcap.scale 20)).add ((PolyBound.linear 40).add (PolyBound.const 120))
  refine ⟨fullProgClean, totB, hofFull, fun x => ?_⟩
  rcases hrunTri x with ⟨sTri, hsTri, hevTri⟩
  rcases hrunBud x with ⟨sBud, hsBud, hevBud⟩
  let u := uMax w.profileBound x.length
  let cap := Bcap.eval x.length
  rcases uMax_spec w.profileBound x.length with ⟨h22u, huN, _⟩
  have h2uCap : 2 ^ u ≤ cap := by
    have : 2 ^ u < 2 ^ (2 ^ u) := Nat.lt_two_pow_self
    dsimp only [u, cap, Bcap] at h22u this ⊢; omega
  have huCap : u ≤ cap := by
    have : u < 2 ^ u := Nat.lt_two_pow_self
    omega
  let tri := uMaxTriple w.profileBound x
  have htriEq : tri = pairWord (List.replicate u true)
      (pairWord (List.replicate (2 ^ u) true) (List.replicate (2 ^ (2 ^ u)) true)) :=
    uMaxTriple_eq w.profileBound x
  have htriL : tri.length ≤ 5 * cap + 4 := by
    rw [htriEq]; simp only [pairWord_length, List.length_replicate]
    dsimp only [u, cap, Bcap] at h22u h2uCap huCap ⊢; omega
  have hsndTriL : (sndWord tri).length ≤ 3 * cap + 2 := by
    rw [htriEq]; simp only [sndWord_pairWord, pairWord_length, List.length_replicate]
    dsimp only [u, cap, Bcap] at h22u h2uCap ⊢; omega
  let uW := List.replicate u true
  let pow2u := List.replicate (2 ^ u) true
  let budW := List.replicate (Bsim.eval x.length) true
  have hfstTri : EvalTo (fun _ => false) (.unary .fstW (.var 0)) [tri, x] uW (1 + tri.length + 1) [] := by
    simpa [evalUnaryOp, unaryOpCost, htriEq, uW] using EvalTo.unary (op := .fstW) (EvalTo.var _ [tri, x] 0)
  have hsndTri : EvalTo (fun _ => false) (.unary .sndW (.var 1)) [uW, tri, x] (sndWord tri)
      (1 + tri.length + 1) [] := by
    simpa [evalUnaryOp, unaryOpCost] using EvalTo.unary (op := .sndW) (EvalTo.var _ [uW, tri, x] 1)
  have hpow2uEv : EvalTo (fun _ => false) (.unary .fstW (.unary .sndW (.var 1))) [uW, tri, x] pow2u
      ((1 + tri.length + 1) + (sndWord tri).length + 1) [] := by
    simpa [evalUnaryOp, unaryOpCost, htriEq, pow2u] using EvalTo.unary (op := .fstW) hsndTri
  have hbudEv' : EvalTo (fun _ => false) (shiftProg 0 3 pBud) [pow2u, uW, tri, x] budW sBud [] := by
    unfold EvalTo
    have h := evalHZ_shift_prepend (O := fun _ => false) pBud [pow2u, uW, tri] [x] sBud
    simpa [budW] using h.trans hevBud
  let envTop := [budW, pow2u, uW, tri, x]
  -- Evaluate `initZeros` on `envTop`:
  have hzerosBase : ∃ sz ≤ 6 * u + 10,
      EvalTo (fun _ => false) pZeros [uW] (List.replicate u false) sz [] := by
    have hl := evalLoop_spec_const (O := fun _ => false)
      (step := .unary (.consBit false) (.var 1)) (env := [uW])
      (Inv := fun _ => True) (f := fun acc _ => false :: acc) (B := 4)
      (fun b acc _ => ⟨2, by omega,
        by simpa [evalUnaryOp, unaryOpCost] using
          EvalTo.unary (op := .consBit false) (EvalTo.var (fun _ => false) ([b] :: acc :: [uW]) 1),
        trivial⟩)
      uW [] trivial
    rcases hl with ⟨sl, hsl, hlev, _⟩
    have hfold : ∀ (ws acc : Word), ws.foldl (fun a _ => false :: a) acc =
        List.replicate ws.length false ++ acc := by
      intro ws; induction ws with
      | nil => intro acc; simp
      | cons _ rest ih =>
          intro acc; simp only [List.foldl_cons, List.length_cons, ih]
          rw [List.replicate_succ', List.append_assoc]; rfl
    rw [hfold uW [], List.append_nil] at hlev
    have htop := EvalTo.loopBits (EvalTo.var _ [uW] 0) (EvalTo.const _ [uW] []) hlev
    refine exists_eval_le'
      (by simpa only [pZeros, uW, List.length_replicate, List.append_nil] using htop) ?_
    simp only [uW, List.length_replicate, List.length_nil] at hsl ⊢; omega
  rcases hzerosBase with ⟨sz, hsz, hevZ⟩
  have hevZ' : EvalTo (fun _ => false) (shiftProg 1 5 pZeros) (uW :: envTop)
      (List.replicate u false) sz [] := by
    unfold EvalTo
    have h := evalHZ_extend_env (O := fun _ => false) pZeros uW envTop sz
    simpa [envTop] using h.trans hevZ
  have hinitZ : EvalTo (fun _ => false) initZeros envTop (List.replicate u false) (1 + sz + 1) [] := by
    simpa only [initZeros, envTop, List.getD_cons_zero, List.getD_cons_succ, List.append_nil] using
      EvalTo.letE (EvalTo.var (fun _ => false) envTop 2) hevZ'
  have hinitPair := EvalTo.binary (op := .pairW) hinitZ (EvalTo.const (fun _ => false) envTop [])
  -- Now run `evalLoop_spec_indexed` on `stepProg` over `pow2u` (`2 ^ u` iterations):
  have hloop := evalLoop_spec_indexed (O := fun _ => false)
    (step := stepProg) (env := envTop)
    (Inv := fun k acc => ∃ α prof, acc = pairWord α prof ∧ α.length = u ∧ prof.length = k)
    (f := profileStep w x) (B := stepB.eval x.length) (n := 2 ^ u)
    (fun k b acc hk hinv => by
      rcases hinv with ⟨α, prof, rfl, hαl, hprofl⟩
      have haccL : (pairWord α prof).length = 2 * u + k + 1 := by simp [hαl, hprofl]
      let env0 := [b] :: pairWord α prof :: envTop
      have h1 : EvalTo (fun _ => false) (.unary .fstW (.var 1)) env0 α
          (1 + (pairWord α prof).length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost, env0] using EvalTo.unary (op := .fstW) (EvalTo.var _ env0 1)
      let env1 := α :: env0
      have h2 : EvalTo (fun _ => false) (.unary .sndW (.var 2)) env1 prof
          (1 + (pairWord α prof).length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost, env1, env0] using EvalTo.unary (op := .sndW) (EvalTo.var _ env1 2)
      let env2 := prof :: env1
      have hpairXA := EvalTo.binary (op := .pairW)
        (EvalTo.var (fun _ => false) env2 8) (EvalTo.var (fun _ => false) env2 1)
      have hsim := EvalTo.simProg (EvalTo.const (fun _ => false) env2 codeW) hpairXA
        (EvalTo.var (fun _ => false) env2 4)
      have hsimValEq :
          (match evalHZ (fun _ => false) (decodeProg (dyadicIdx codeW))
              [evalBinOp .pairW (env2.getD 8 []) (env2.getD 1 [])] (env2.getD 4 []).length with
           | none => []
           | some (vr, _, _) => true :: vr) =
          (match evalHZ (fun _ => false) (packInlineProg w.prog) [pairWord x α]
              (Bsim.eval x.length) with
           | none => []
           | some (vr, _, _) => true :: vr) := by
        simp [codeW, env2, env1, env0, envTop, evalBinOp, budW]
      set simOut :=
        match evalHZ (fun _ => false) (decodeProg (dyadicIdx codeW))
            [evalBinOp .pairW (env2.getD 8 []) (env2.getD 1 [])] (env2.getD 4 []).length with
        | none => []
        | some (vr, _, _) => true :: vr
      let env3 := simOut :: env2
      have htailSim := EvalTo.unary (op := .tailW) (EvalTo.var (fun _ => false) env3 0)
      have htailHead : headBool simOut.tail = profileBit w x α := by
        have hsEq : simOut =
            match evalHZ (fun _ => false) (packInlineProg w.prog) [pairWord x α]
                (Bsim.eval x.length) with
            | none => []
            | some (vr, _, _) => true :: vr := hsimValEq
        rw [hsEq]; unfold profileBit
        cases evalHZ (fun _ => false) (packInlineProg w.prog) [pairWord x α] (Bsim.eval x.length) with
        | none => rfl
        | some r => rcases r with ⟨vr, _, _⟩; rfl
      have hincα : EvalTo (fun _ => false) (.unary .incFixed (.var 2)) env3 (incFixed α)
          (1 + α.length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost, env3, env2, env1] using
          EvalTo.unary (op := .incFixed) (EvalTo.var _ env3 2)
      have hstepB1 := (Bsim.scale 2).add_le
        ((Bcap.scale 12).add ((PolyBound.linear 20).add (PolyBound.const (codeW.length + 80)))) x.length
      have hstepB2 := (Bcap.scale 12).add_le
        ((PolyBound.linear 20).add (PolyBound.const (codeW.length + 80))) x.length
      have hstepB3 := (PolyBound.linear 20).add_le (PolyBound.const (codeW.length + 80)) x.length
      have hstepB4 := PolyBound.scale_eval 2 Bsim x.length
      have hstepB5 := PolyBound.scale_eval 12 Bcap x.length
      have hstepB6 : 20 * x.length + 20 ≤ (PolyBound.linear 20).eval x.length := by
        simp [PolyBound.linear, PolyBound.eval]
      have hstepB7 := PolyBound.le_const (codeW.length + 80) x.length
      have hsim' := hsim
      cases hpb : profileBit w x α with
      | true =>
          have hconsT := EvalTo.unary (op := .consBit true) (EvalTo.var (fun _ => false) env3 1)
          have hite := EvalTo.ite_true (f := .unary (.consBit false) (.var 1))
            htailSim (by simp [evalUnaryOp, env3, htailHead, hpb]) hconsT
          have hpairOut := EvalTo.binary (op := .pairW) hincα hite
          have hlet := EvalTo.letE h1 (EvalTo.letE h2 (EvalTo.letE hsim' hpairOut))
          have hstEq : profileStep w x (pairWord α prof) b = pairWord (incFixed α) (true :: prof) := by
            simp [profileStep, hpb]
          rw [hstEq]
          refine exists_eval_le
            (by simpa only [stepProg, evalUnaryOp, evalBinOp, env3, env2, env1, env0, envTop,
              List.getD_cons_zero, List.getD_cons_succ, List.append_nil] using hlet)
            ?_ ⟨incFixed α, true :: prof, rfl, by simp [hαl], by simp [hprofl]⟩
          dsimp only [stepB, binOpCost, unaryOpCost, evalUnaryOp, evalBinOp,
            env3, env2, env1, env0, envTop]
          simp only [pairWord_length, incFixed_length,
            List.length_cons, budW, List.length_replicate, haccL, hαl, hprofl]
          dsimp only [cap] at h2uCap huCap; omega
      | false =>
          have hconsF := EvalTo.unary (op := .consBit false) (EvalTo.var (fun _ => false) env3 1)
          have hite := EvalTo.ite_false (t := .unary (.consBit true) (.var 1))
            htailSim (by simp [evalUnaryOp, env3, htailHead, hpb]) hconsF
          have hpairOut := EvalTo.binary (op := .pairW) hincα hite
          have hlet := EvalTo.letE h1 (EvalTo.letE h2 (EvalTo.letE hsim' hpairOut))
          have hstEq : profileStep w x (pairWord α prof) b = pairWord (incFixed α) (false :: prof) := by
            simp [profileStep, hpb]
          rw [hstEq]
          refine exists_eval_le
            (by simpa only [stepProg, evalUnaryOp, evalBinOp, env3, env2, env1, env0, envTop,
              List.getD_cons_zero, List.getD_cons_succ, List.append_nil] using hlet)
            ?_ ⟨incFixed α, false :: prof, rfl, by simp [hαl], by simp [hprofl]⟩
          dsimp only [stepB, binOpCost, unaryOpCost, evalUnaryOp, evalBinOp,
            env3, env2, env1, env0, envTop]
          simp only [pairWord_length, incFixed_length,
            List.length_cons, budW, List.length_replicate, haccL, hαl, hprofl]
          dsimp only [cap] at h2uCap huCap; omega)
    pow2u 0 (pairWord (List.replicate u false) []) (by simp [pow2u])
    ⟨List.replicate u false, [], rfl, List.length_replicate, rfl⟩
  rcases hloop with ⟨sLoop, hsLoopB, hloopEv, hinvFin⟩
  rcases hinvFin with ⟨αF, profF, hfinEq, hαFl, hprofFl⟩
  have hloopTop := EvalTo.loopBits (EvalTo.var (fun _ => false) envTop 1) hinitPair hloopEv
  have hsndFin := EvalTo.unary (op := .sndW) hloopTop
  have hall := EvalTo.letE hevTri (EvalTo.letE hfstTri (EvalTo.letE hpow2uEv
    (EvalTo.letE hbudEv' hsndFin)))
  have hfinLen : (pow2u.foldl (profileStep w x) (pairWord (List.replicate u false) [])).length ≤
      3 * cap + 2 := by
    rw [hfinEq]; simp only [pairWord_length, hαFl, hprofFl, pow2u, List.length_replicate,
      Nat.zero_add]
    omega
  refine exists_eval_le'
    (by simpa only [fullProgClean, profileWord, u, pow2u, evalUnaryOp, evalBinOp,
      envTop, List.getD_cons_zero, List.getD_cons_succ, List.append_nil] using hall) ?_
  have hm1 : 2 ^ u * stepB.eval x.length ≤ Bcap.eval x.length * stepB.eval x.length :=
    Nat.mul_le_mul_right _ h2uCap
  have hm2 := Bcap.mul_le stepB x.length
  have ha1 := TTri.add_le TBud x.length
  have ha2 := (TTri.add TBud).add_le (Bcap.mul stepB) x.length
  have ha3 := ((TTri.add TBud).add (Bcap.mul stepB)).add_le (Bcap.scale 20) x.length
  have ha4 := (((TTri.add TBud).add (Bcap.mul stepB)).add (Bcap.scale 20)).add_le
    ((PolyBound.linear 40).add (PolyBound.const 120)) x.length
  have ha5 := PolyBound.scale_eval 20 Bcap x.length
  have ha6 := (PolyBound.linear 40).add_le (PolyBound.const 120) x.length
  have ha7 : 40 * x.length + 40 ≤ (PolyBound.linear 40).eval x.length := by
    simp [PolyBound.linear, PolyBound.eval]
  have ha8 := PolyBound.le_const 120 x.length
  dsimp only [u, pow2u] at hfinLen
  simp only [unaryOpCost, binOpCost, pow2u, List.length_replicate, List.length_nil] at hsLoopB ⊢
  dsimp only [totB, cap] at htriL hsndTriL hfinLen huCap h2uCap ⊢
  omega

/-- Semantic soundness of `profileWord w`: above the threshold `n₁` where `profileBound` is
strictly below `2 ^ n`, two equal-length inputs with identical profiles have identical membership
in `L`. -/
theorem profileWord_eq_implies_lang_eq {L : Lang} (w : AdaptiveStrongSelfRedWitness L)
    (n₁ : Nat) (hthr : w.threshold ≤ n₁)
    (hdom : ∀ n : Nat, n₁ ≤ n → (w.profileBound.add (PolyBound.const 2)).eval n < 2 ^ n)
    {x y : Word} (hx : n₁ ≤ x.length) (hlen : x.length = y.length)
    (hprof : profileWord w x = profileWord w y) : L x = L y := by
  let n := x.length
  let u := uMax w.profileBound n
  let qCap := 2 ^ (w.queryLen n + 1) - 1
  have h2q : 2 ^ (2 ^ qCap) ≤ (w.profileBound.add (PolyBound.const 2)).eval n := by
    have h1 := w.profile_poly n (le_trans hthr hx)
    have h2 := w.profileBound.add_le (PolyBound.const 2) n
    dsimp only [qCap]; omega
  have hqLeN : qCap ≤ n := by
    have hlt : 2 ^ (2 ^ qCap) < 2 ^ n := lt_of_le_of_lt h2q (hdom n hx)
    have h1 : 2 ^ qCap < n := (Nat.pow_lt_pow_iff_right (by omega)).mp hlt
    have h2 : qCap < 2 ^ qCap := Nat.lt_two_pow_self
    omega
  have hqLeU : qCap ≤ u := (uMax_spec w.profileBound n).2.2 qCap hqLeN h2q
  have huLeN : u ≤ n := (uMax_spec w.profileBound n).2.1
  -- Construct the real oracle truth-table `αL` of length `u`: bit `k` is `L (ofDyadicIdx k)`.
  let αL : Word := (List.range u).map (fun k => L (ofDyadicIdx k))
  have hαLen : αL.length = u := by simp [αL]
  have hαAgree : ∀ q : Word, q.length ≤ w.queryLen n → lookupTable αL q = L q := by
    intro q hql
    have hidx : dyadicIdx q < qCap := (length_le_iff_dyadicIdx_lt q (w.queryLen n)).mp hql
    have hltU : dyadicIdx q < αL.length := by rw [hαLen]; omega
    unfold lookupTable
    rw [list_getD_eq_getElem _ _ _ hltU]
    simp [αL]
  have hbitEq : ∀ z : Word, z.length = n → profileBit w z αL = L z := by
    intro z hzl
    rcases w.decides z with ⟨vz, sz, qsz, hsz, hevz, hhbz, hqsz⟩
    have hag : ∀ q ∈ qsz, L q = lookupTable αL q := fun q hq => by
      rw [hzl] at hqsz; exact (hαAgree q (hqsz (by omega) q hq)).symm
    have hevTab : EvalTo (lookupTable αL) w.prog [z] vz sz qsz :=
      evalHZ_oracle_ext hevz hag
    rcases eval_packInlineProg w.prog z αL vz sz qsz hevTab with ⟨s', hs', hevPack⟩
    have hs'Bud : s' ≤ (simBudgetPoly w).eval z.length := by
      have hge := simBudgetPoly_ge w z.length αL.length sz (by omega) hsz
      omega
    have hevAtBud := hevPack.eval_ge hs'Bud
    unfold profileBit
    rw [hevAtBud]
    exact hhbz
  have hxBit := hbitEq x rfl
  have hyBit := hbitEq y hlen.symm
  have hsame := profileBit_eq_of_profileWord_eq w hlen hprof αL hαLen
  rw [← hxBit, ← hyBit, hsame]

/-- **Adaptive Profile Pigeonhole Lemma (`Fintype`):** for every length `n ≥ n₁` (where
`(profileBound.add (const 2)).eval n < 2 ^ n`), among the `2 ^ (2 ^ u) + 1` distinct words
`natToFixedBits n 0, …, natToFixedBits n (2 ^ (2 ^ u))`, there exist `i < j ≤ 2 ^ (2 ^ u)` with
identical profiles `profileWord w (natToFixedBits n i) = profileWord w (natToFixedBits n j)`. -/
theorem profileWord_pigeonhole_collision {L : Lang} (w : AdaptiveStrongSelfRedWitness L)
    (n : Nat) (hdom : (w.profileBound.add (PolyBound.const 2)).eval n < 2 ^ n) :
    let u := uMax w.profileBound n
    ∃ i j : Nat, i < j ∧ j ≤ 2 ^ (2 ^ u) ∧ 2 ^ (2 ^ u) < 2 ^ n ∧
      profileWord w (natToFixedBits n i) = profileWord w (natToFixedBits n j) := by
  intro u
  have h22u : 2 ^ (2 ^ u) ≤ (w.profileBound.add (PolyBound.const 2)).eval n :=
    (uMax_spec w.profileBound n).1
  have hlt2n : 2 ^ (2 ^ u) < 2 ^ n := lt_of_le_of_lt h22u hdom
  let f : Fin (2 ^ (2 ^ u) + 1) → (Fin (2 ^ u) → Bool) :=
    fun i k => (profileWord w (natToFixedBits n i.val)).getD k.val false
  have hcard : Fintype.card (Fin (2 ^ u) → Bool) < Fintype.card (Fin (2 ^ (2 ^ u) + 1)) := by
    simp
  rcases Fintype.exists_ne_map_eq_of_card_lt f hcard with ⟨a, b, hne, hfeq⟩
  have hpeq : profileWord w (natToFixedBits n a.val) = profileWord w (natToFixedBits n b.val) := by
    have hla : (profileWord w (natToFixedBits n a.val)).length = 2 ^ u := by
      rw [profileWord_length, natToFixedBits_length]
    have hlb : (profileWord w (natToFixedBits n b.val)).length = 2 ^ u := by
      rw [profileWord_length, natToFixedBits_length]
    apply List.ext_getElem (by omega)
    intro idx hi1 hi2
    have hidx : idx < 2 ^ u := by omega
    have hfun := congrFun hfeq ⟨idx, hidx⟩
    dsimp only [f] at hfun
    rw [list_getD_eq_getElem _ _ _ hi1, list_getD_eq_getElem _ _ _ hi2] at hfun
    exact hfun
  have hneVal : a.val ≠ b.val := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hneVal with hlt | hgt
  · exact ⟨a.val, b.val, hlt, Nat.le_of_lt_succ b.isLt, hlt2n, hpeq⟩
  · exact ⟨b.val, a.val, hgt, Nat.le_of_lt_succ a.isLt, hlt2n, hpeq.symm⟩

/-- **Hemaspaandra–Zimand Theorem 1 (Adaptive Ultra-Short Self-Reducibility Collision Extraction):**
If `L` is adaptively strongly self-reducible (`IsAdaptiveStrongSelfRed L`), then:
1. `HasInfinitePEquivPairs L` (via an explicit `InP` profile-equality relation `R`),
2. There exists a `PolyManyOneRed L L f` that is NOT `AlmostOneToOne`, and
3. There exists a uniform `PolyFn` collision-pair finder `finder` that at every large length `n`
   outputs `pairWord u v` with `u ≠ v`, `u.length = v.length = n`, and `L u = L v`. -/
theorem hz96_adaptive_strong_self_red_gives_p_equiv_pairs {L : Lang}
    (hSR : IsAdaptiveStrongSelfRed L) :
    HasInfinitePEquivPairs L ∧
    (∃ f : Word → Word, PolyManyOneRed L L f ∧ ¬ AlmostOneToOne f) ∧
    (∃ (finder : Word → Word) (n₁ : Nat), PolyFn finder ∧
      ∀ n : Nat, n₁ ≤ n → ∃ u v : Word,
        finder (List.replicate n true) = pairWord u v ∧
        u ≠ v ∧ u.length = n ∧ v.length = n ∧ L u = L v) := by
  rcases hSR with ⟨w⟩
  rcases exp_dominates_poly (w.profileBound.add (PolyBound.const 2)) with ⟨Ndom, hNdom⟩
  let n₁ := max w.threshold Ndom
  have hthr : w.threshold ≤ n₁ := le_max_left _ _
  have hdom : ∀ n, n₁ ≤ n → (w.profileBound.add (PolyBound.const 2)).eval n < 2 ^ n :=
    fun n hn => hNdom n (le_trans (le_max_right _ _) hn)
  have hprofP : PolyFn (profileWord w) := polyFn_profileWord w
  -- (1) Explicit `InP` equivalence-pair relation `R`:
  let R : Lang := fun z =>
    (!(fstWord z == sndWord z)) &&
    (((fstWord z).length == (sndWord z).length) &&
     ((!(decide ((fstWord z).length < n₁))) &&
      (profileWord w (fstWord z) == profileWord w (sndWord z))))
  have hRP : InP R :=
    inP_and (inP_compl (inP_eq_polyFn polyFn_fst polyFn_snd))
      (inP_and inP_sameLen_pair
        (inP_and (inP_compl (inP_precomp (inP_length_lt n₁) polyFn_fst))
          (inP_eq_polyFn (polyFn_comp hprofP polyFn_fst) (polyFn_comp hprofP polyFn_snd))))
  have hEquiv : HasInfinitePEquivPairs L := by
    refine ⟨R, hRP, ?_, ?_⟩
    · intro x y hR
      simp only [R, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, Bool.not_eq_true',
        beq_eq_false_iff_ne, beq_iff_eq, decide_eq_false_iff_not] at hR
      rcases hR with ⟨hne, hlen, hge, hpeq⟩
      exact ⟨hne, profileWord_eq_implies_lang_eq w n₁ hthr hdom (by omega) hlen hpeq⟩
    · intro N
      let n := max N n₁
      rcases profileWord_pigeonhole_collision w n (hdom n (le_max_right _ _)) with
        ⟨i, j, hij, hjR, hlt2n, hpeq⟩
      let xi := natToFixedBits n i
      let xj := natToFixedBits n j
      have hne : xi ≠ xj := fun h => by
        have := natToFixedBits_inj (by omega) (by omega) h; omega
      refine ⟨xi, xj, by simp [xi, xj, n], ?_⟩
      simp only [R, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, Bool.not_eq_true',
        beq_eq_false_iff_ne, beq_iff_eq, decide_eq_false_iff_not]
      exact ⟨hne, by simp [xi, xj], by simp [xi, n], hpeq⟩
  -- (2) Canonical-representative `≤_m^p`-self-reduction and (3) uniform collision finder:
  let R_fn : Word → Word := fun x => sndWord (sndWord (uMaxTriple w.profileBound x))
  have hRfnP : PolyFn R_fn :=
    polyFn_comp polyFn_snd (polyFn_comp polyFn_snd (polyFn_uMaxTriple w.profileBound))
  have hRfnLen : ∀ x : Word, (R_fn x).length = 2 ^ (2 ^ uMax w.profileBound x.length) := by
    intro x; simp [R_fn, uMaxTriple_eq]
  let f : Word → Word := fun x =>
    if decide (x.length < n₁) then x else firstMatchScan R_fn (profileWord w) x
  have hfP : PolyFn f :=
    polyFn_ite (inP_length_lt n₁) polyFn_id (polyFn_firstMatch hRfnP hprofP)
  have hfRed : PolyManyOneRed L L f := ⟨hfP, fun x => by
    dsimp only [f]
    split_ifs with hlt
    · rfl
    · have hge : n₁ ≤ x.length := by simp only [decide_eq_true_eq] at hlt; omega
      have hspec := firstMatchScan_spec R_fn (profileWord w) x
      have hlenEq : (firstMatchScan R_fn (profileWord w) x).length = x.length := by
        by_cases hex : ∃ i ≤ (R_fn x).length,
            profileWord w (natToFixedBits x.length i) = profileWord w x
        · rcases hspec.2 hex with ⟨i₀, _, _, _, heq⟩
          rw [heq, natToFixedBits_length]
        · have hnot : ∀ i, 0 ≤ i → i < (R_fn x).length + 1 →
              profileWord w (natToFixedBits x.length i) ≠ profileWord w x := by
            intro i _ hi heq; exact hex ⟨i, by omega, heq⟩
          have hf := firstMatchStep_fold_spec (profileWord w) (profileWord w x) x.length
            (true :: R_fn x) 0 false x
          simp only [Nat.zero_add, List.length_cons, natToFixedBits_zero] at hf
          dsimp only [firstMatchScan]
          rw [hf.2.2.2 trivial hnot]; simp
      exact (profileWord_eq_implies_lang_eq w n₁ hthr hdom (by omega) hlenEq hspec.1).symm⟩
  have hfNotA11 : ¬ AlmostOneToOne f := by
    rintro ⟨N, hN⟩
    let n := max N n₁
    rcases profileWord_pigeonhole_collision w n (hdom n (le_max_right _ _)) with
      ⟨i, j, hij, hjR, hlt2n, hpeq⟩
    let xi := natToFixedBits n i
    let xj := natToFixedBits n j
    have hxiL : xi.length = n := natToFixedBits_length n i
    have hxjL : xj.length = n := natToFixedBits_length n j
    have hne : xi ≠ xj := fun h => by
      have := natToFixedBits_inj (by omega) (by omega) h; omega
    have hfi := (firstMatchScan_spec R_fn (profileWord w) xi).2
      ⟨i, by rw [hRfnLen, hxiL]; omega, by simp [xi, hxiL]⟩
    have hfj := (firstMatchScan_spec R_fn (profileWord w) xj).2
      ⟨i, by rw [hRfnLen, hxjL]; omega, by simpa [xi, xj, hxjL] using hpeq⟩
    rcases hfi with ⟨i₁, _, hi₁Eq, hi₁Min, hfiEq⟩
    rcases hfj with ⟨i₂, _, hi₂Eq, hi₂Min, hfjEq⟩
    have hi12 : i₁ = i₂ := by
      rcases Nat.lt_trichotomy i₁ i₂ with hlt | heq | hgt
      · exact False.elim (hi₂Min i₁ hlt (by simpa [xi, xj, hxiL, hxjL, hpeq] using hi₁Eq))
      · exact heq
      · exact False.elim (hi₁Min i₂ hgt (by simpa [xi, xj, hxiL, hxjL, hpeq] using hi₂Eq))
    have hfEq : f xi = f xj := by
      have hnotlt : ¬ n < n₁ := by dsimp [n]; omega
      simp only [f, hxiL, hxjL, hnotlt, decide_false, Bool.false_eq_true, ↓reduceIte,
        hfiEq, hfjEq, hi12]
    exact hne (hN xi xj (Or.inl (by rw [hxiL]; exact le_max_left _ _)) hfEq)
  let finder : Word → Word := findCollisionScan R_fn (profileWord w)
  have hfinderP : PolyFn finder := polyFn_findCollisionScan hRfnP hprofP
  refine ⟨hEquiv, ⟨f, hfRed, hfNotA11⟩, ⟨finder, n₁, hfinderP, fun n hn => ?_⟩⟩
  rcases profileWord_pigeonhole_collision w n (hdom n hn) with ⟨i, j, hij, hjR, hlt2n, hpeq⟩
  have hspec := findCollisionScan_spec R_fn (profileWord w)
    (fun u v huv => by simp [hRfnLen, huv])
    (List.replicate n true)
    (by rw [hRfnLen, List.length_replicate]; exact hlt2n)
    ⟨i, j, hij, by rw [hRfnLen, List.length_replicate]; exact hjR,
      by simpa only [List.length_replicate] using hpeq⟩
  rcases hspec with ⟨u, v, hfindEq, huv, hul, hvl, hprofUV⟩
  simp only [List.length_replicate] at hul hvl
  exact ⟨u, v, hfindEq, huv, hul, hvl,
    profileWord_eq_implies_lang_eq w n₁ hthr hdom (by omega) (by omega) hprofUV⟩

/-- **Hemaspaandra–Zimand Theorem 1 (Preclusion):** no adaptively strongly self-reducible language
can be strongly `P`-bi-immune. -/
theorem hz96_adaptive_strong_self_red_not_strongly_bi_immune {L : Lang}
    (hSR : IsAdaptiveStrongSelfRed L) : ¬ IsStronglyPBiImmune L := by
  intro hImm
  exact hImm.2.1 (hz96_adaptive_strong_self_red_gives_p_equiv_pairs hSR).1

/-! ## Section 4: Bounded Truth-Table `k-tt` Logarithmic-Shrinkage Self-Reducibility Preclusion -/

/-- Equal `k-tt` canonical forms immediately force equal membership in `L`. -/
theorem btt_form_eq_implies_lang_eq {k : Nat} {L : Lang} (w : BTTLogSelfRedWitness k L)
    {x y : Word} (hgen : w.gen x = w.gen y) : L x = L y := by
  rcases w.spec x with ⟨qsx, ttx, hgx, _, _, hLx, _⟩
  rcases w.spec y with ⟨qsy, tty, hgy, _, _, hLy, _⟩
  rw [hgx, hgy] at hgen
  rcases pairWord_inj hgen with ⟨hqsEnc, htt⟩
  have hqs : qsx = qsy := by
    have := congrArg decodeWordList hqsEnc
    simpa using this
  rw [hLx, hLy, hqs, htt]

/-- **`k-tt` Canonical-Form Pigeonhole Lemma (`Fintype`):** for every length `n ≥ w.threshold` with
`w.formBound.eval n < 2 ^ n`, among the `w.formBound.eval n + 1` distinct words
`natToFixedBits n 0, …, natToFixedBits n (w.formBound.eval n)`, there exist `i < j` with identical
`k-tt` forms `w.gen (natToFixedBits n i) = w.gen (natToFixedBits n j)`. -/
theorem btt_pigeonhole_collision {k : Nat} {L : Lang} (w : BTTLogSelfRedWitness k L)
    (n : Nat) (hthr : w.threshold ≤ n) (_hdom : w.formBound.eval n < 2 ^ n) :
    ∃ i j : Nat, i < j ∧ j ≤ w.formBound.eval n ∧
      w.gen (natToFixedBits n i) = w.gen (natToFixedBits n j) := by
  let Q := 2 ^ (w.queryLen n + 1)
  let B := w.formBound.eval n
  have hBge : Q ^ k * 2 ^ (2 ^ k) ≤ B := w.form_poly n hthr
  let decodeCode : Fin (B + 1) → (Fin k → Fin Q) × Fin (2 ^ (2 ^ k)) := fun i =>
    let x := natToFixedBits n i.val
    let qs := decodeWordList (fstWord (w.gen x))
    let tt := sndWord (w.gen x)
    (fun r =>
      let q := qs.getD r.val []
      if hq : dyadicIdx q < Q then ⟨dyadicIdx q, hq⟩
      else ⟨0, Nat.pos_of_ne_zero (by positivity)⟩,
     if ht : bitsToNat tt < 2 ^ (2 ^ k) then ⟨bitsToNat tt, ht⟩
     else ⟨0, Nat.pos_of_ne_zero (by positivity)⟩)
  have hcard : Fintype.card ((Fin k → Fin Q) × Fin (2 ^ (2 ^ k))) < Fintype.card (Fin (B + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    omega
  rcases Fintype.exists_ne_map_eq_of_card_lt decodeCode hcard with ⟨a, b, hne, hcodeEq⟩
  have hgenEq : w.gen (natToFixedBits n a.val) = w.gen (natToFixedBits n b.val) := by
    let xa := natToFixedBits n a.val
    let xb := natToFixedBits n b.val
    rcases w.spec xa with ⟨qsa, tta, hga, hqsaL, httaL, _, hqsaB⟩
    rcases w.spec xb with ⟨qsb, ttb, hgb, hqsbL, httbL, _, hqsbB⟩
    have hxaL : xa.length = n := natToFixedBits_length n a.val
    have hxbL : xb.length = n := natToFixedBits_length n b.val
    have hqsaEq : decodeWordList (fstWord (w.gen xa)) = qsa := by rw [hga]; simp
    have hqsbEq : decodeWordList (fstWord (w.gen xb)) = qsb := by rw [hgb]; simp
    have httaEq : sndWord (w.gen xa) = tta := by rw [hga]; simp
    have httbEq : sndWord (w.gen xb) = ttb := by rw [hgb]; simp
    have hqPair := Prod.mk.inj hcodeEq
    have httNat : bitsToNat tta = bitsToNat ttb := by
      have h2 := hqPair.2
      have hltA : bitsToNat tta < 2 ^ (2 ^ k) := by rw [← httaL]; exact bitsToNat_lt tta
      have hltB : bitsToNat ttb < 2 ^ (2 ^ k) := by rw [← httbL]; exact bitsToNat_lt ttb
      have httaEq' : sndWord (w.gen (natToFixedBits n a.val)) = tta := httaEq
      have httbEq' : sndWord (w.gen (natToFixedBits n b.val)) = ttb := httbEq
      simp only [httaEq', httbEq', hltA, hltB, ↓reduceDIte, Fin.mk.injEq] at h2
      exact h2
    have httEq : tta = ttb := by
      have h1 := natToFixedBits_bitsToNat tta
      have h2 := natToFixedBits_bitsToNat ttb
      rw [httaL] at h1; rw [httbL] at h2
      rw [← h1, ← h2, httNat]
    have hqsEq : qsa = qsb := by
      apply List.ext_getElem (by omega)
      intro r hrA hrB
      have hrK : r < k := by omega
      have h1 := congrFun hqPair.1 ⟨r, hrK⟩
      have hqsaEq' : decodeWordList (fstWord (w.gen (natToFixedBits n a.val))) = qsa := hqsaEq
      have hqsbEq' : decodeWordList (fstWord (w.gen (natToFixedBits n b.val))) = qsb := hqsbEq
      simp only [hqsaEq', hqsbEq'] at h1
      have hqaMem : qsa[r]'hrA ∈ qsa := List.getElem_mem hrA
      have hqbMem : qsb[r]'hrB ∈ qsb := List.getElem_mem hrB
      have hqaL : (qsa[r]'hrA).length ≤ w.queryLen n := by
        simpa [hxaL] using hqsaB (by omega) _ hqaMem
      have hqbL : (qsb[r]'hrB).length ≤ w.queryLen n := by
        simpa [hxbL] using hqsbB (by omega) _ hqbMem
      have hqaIdx : dyadicIdx (qsa[r]'hrA) < Q := by
        have := (length_le_iff_dyadicIdx_lt _ (w.queryLen n)).mp hqaL
        dsimp only [Q]; omega
      have hqbIdx : dyadicIdx (qsb[r]'hrB) < Q := by
        have := (length_le_iff_dyadicIdx_lt _ (w.queryLen n)).mp hqbL
        dsimp only [Q]; omega
      have hgetA : qsa.getD r [] = qsa[r]'hrA := list_getD_eq_getElem _ _ _ hrA
      have hgetB : qsb.getD r [] = qsb[r]'hrB := list_getD_eq_getElem _ _ _ hrB
      simp only [hgetA, hgetB, hqaIdx, hqbIdx, ↓reduceDIte, Fin.mk.injEq] at h1
      exact dyadicIdx_inj h1
    rw [hga, hgb, hqsEq, httEq]
  have hneVal : a.val ≠ b.val := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hneVal with hlt | hgt
  · exact ⟨a.val, b.val, hlt, Nat.le_of_lt_succ b.isLt, hgenEq⟩
  · exact ⟨b.val, a.val, hgt, Nat.le_of_lt_succ a.isLt, hgenEq.symm⟩

/-- **Hemaspaandra–Zimand Theorem 2 (Bounded Truth-Table `k-tt` Logarithmic-Shrinkage Collision
Extraction):** If `L` admits a `k-tt` logarithmic-shrinkage self-reduction (`IsBTTLogSelfRed k L`),
then:
1. `HasInfinitePEquivPairs L` (via the `InP` form-equality relation `R`),
2. There exists a `PolyManyOneRed L L f` that is NOT `AlmostOneToOne`, and
3. There exists a uniform `PolyFn` collision-pair finder `finder` outputting distinct colliding
   length-`n` pairs `(u, v)` with `L u = L v` at every large length `n`. -/
theorem hz96_btt_log_self_red_gives_p_equiv_pairs {k : Nat} {L : Lang}
    (hSR : IsBTTLogSelfRed k L) :
    HasInfinitePEquivPairs L ∧
    (∃ f : Word → Word, PolyManyOneRed L L f ∧ ¬ AlmostOneToOne f) ∧
    (∃ (finder : Word → Word) (n₁ : Nat), PolyFn finder ∧
      ∀ n : Nat, n₁ ≤ n → ∃ u v : Word,
        finder (List.replicate n true) = pairWord u v ∧
        u ≠ v ∧ u.length = n ∧ v.length = n ∧ L u = L v) := by
  rcases hSR with ⟨w⟩
  rcases exp_dominates_poly w.formBound with ⟨Ndom, hNdom⟩
  let n₁ := max w.threshold Ndom
  have hthr : ∀ n, n₁ ≤ n → w.threshold ≤ n := fun n hn => le_trans (le_max_left _ _) hn
  have hdom : ∀ n, n₁ ≤ n → w.formBound.eval n < 2 ^ n :=
    fun n hn => hNdom n (le_trans (le_max_right _ _) hn)
  -- (1) Explicit `InP` equivalence-pair relation `R`:
  let R : Lang := fun z =>
    (!(fstWord z == sndWord z)) && (w.gen (fstWord z) == w.gen (sndWord z))
  have hRP : InP R :=
    inP_and (inP_compl (inP_eq_polyFn polyFn_fst polyFn_snd))
      (inP_eq_polyFn (polyFn_comp w.gen_poly polyFn_fst) (polyFn_comp w.gen_poly polyFn_snd))
  have hEquiv : HasInfinitePEquivPairs L := by
    refine ⟨R, hRP, ?_, ?_⟩
    · intro x y hR
      simp only [R, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, Bool.not_eq_true',
        beq_eq_false_iff_ne, beq_iff_eq] at hR
      exact ⟨hR.1, btt_form_eq_implies_lang_eq w hR.2⟩
    · intro N
      let n := max N n₁
      rcases btt_pigeonhole_collision w n (hthr n (le_max_right _ _)) (hdom n (le_max_right _ _))
        with ⟨i, j, hij, hjR, hgenEq⟩
      have hlt2n := hdom n (le_max_right _ _)
      let xi := natToFixedBits n i
      let xj := natToFixedBits n j
      have hne : xi ≠ xj := fun h => by
        have := natToFixedBits_inj (by omega) (by omega) h; omega
      refine ⟨xi, xj, by simp [xi, xj, n], ?_⟩
      simp only [R, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, Bool.not_eq_true',
        beq_eq_false_iff_ne, beq_iff_eq]
      exact ⟨hne, hgenEq⟩
  -- (2) Canonical-representative `≤_m^p`-self-reduction and (3) uniform collision finder:
  let R_fn : Word → Word := fun x => List.replicate (w.formBound.eval x.length) true
  have hRfnP : PolyFn R_fn := polyFn_unaryBound w.formBound
  let f : Word → Word := firstMatchScan R_fn w.gen
  have hfP : PolyFn f := polyFn_firstMatch hRfnP w.gen_poly
  have hfRed : PolyManyOneRed L L f := ⟨hfP, fun x =>
    (btt_form_eq_implies_lang_eq w (firstMatchScan_spec R_fn w.gen x).1).symm⟩
  have hfNotA11 : ¬ AlmostOneToOne f := by
    rintro ⟨N, hN⟩
    let n := max N n₁
    rcases btt_pigeonhole_collision w n (hthr n (le_max_right _ _)) (hdom n (le_max_right _ _))
      with ⟨i, j, hij, hjR, hgenEq⟩
    have hlt2n := hdom n (le_max_right _ _)
    let xi := natToFixedBits n i
    let xj := natToFixedBits n j
    have hxiL : xi.length = n := natToFixedBits_length n i
    have hxjL : xj.length = n := natToFixedBits_length n j
    have hne : xi ≠ xj := fun h => by
      have := natToFixedBits_inj (by omega) (by omega) h; omega
    have hfi := (firstMatchScan_spec R_fn w.gen xi).2
      ⟨i, by simp [R_fn, hxiL]; omega, by simp [xi, hxiL]⟩
    have hfj := (firstMatchScan_spec R_fn w.gen xj).2
      ⟨i, by simp [R_fn, hxjL]; omega, by simpa [xi, xj, hxjL] using hgenEq⟩
    rcases hfi with ⟨i₁, _, hi₁Eq, hi₁Min, hfiEq⟩
    rcases hfj with ⟨i₂, _, hi₂Eq, hi₂Min, hfjEq⟩
    have hi12 : i₁ = i₂ := by
      rcases Nat.lt_trichotomy i₁ i₂ with hlt | heq | hgt
      · exact False.elim (hi₂Min i₁ hlt (by simpa [xi, xj, hxiL, hxjL, hgenEq] using hi₁Eq))
      · exact heq
      · exact False.elim (hi₁Min i₂ hgt (by simpa [xi, xj, hxiL, hxjL, hgenEq] using hi₂Eq))
    have hfEq : f xi = f xj := by dsimp only [f]; rw [hfiEq, hfjEq, hxiL, hxjL, hi12]
    exact hne (hN xi xj (Or.inl (by rw [hxiL]; exact le_max_left _ _)) hfEq)
  let finder : Word → Word := findCollisionScan R_fn w.gen
  have hfinderP : PolyFn finder := polyFn_findCollisionScan hRfnP w.gen_poly
  refine ⟨hEquiv, ⟨f, hfRed, hfNotA11⟩, ⟨finder, n₁, hfinderP, fun n hn => ?_⟩⟩
  rcases btt_pigeonhole_collision w n (hthr n hn) (hdom n hn) with ⟨i, j, hij, hjR, hgenEq⟩
  have hspec := findCollisionScan_spec R_fn w.gen
    (fun u v huv => by simp [R_fn, huv])
    (List.replicate n true)
    (by simp [R_fn]; exact hdom n hn)
    ⟨i, j, hij, by simp [R_fn]; exact hjR,
      by simpa only [List.length_replicate] using hgenEq⟩
  rcases hspec with ⟨u, v, hfindEq, huv, hul, hvl, hgenUV⟩
  simp only [List.length_replicate] at hul hvl
  exact ⟨u, v, hfindEq, huv, hul, hvl, btt_form_eq_implies_lang_eq w hgenUV⟩

/-- **Hemaspaandra–Zimand Theorem 2 (Preclusion):** no language admitting a `k-tt`
logarithmic-shrinkage self-reduction can be strongly `P`-bi-immune. -/
theorem hz96_btt_log_self_red_not_strongly_bi_immune {k : Nat} {L : Lang}
    (hSR : IsBTTLogSelfRed k L) : ¬ IsStronglyPBiImmune L := by
  intro hImm
  exact hImm.2.1 (hz96_btt_log_self_red_gives_p_equiv_pairs hSR).1

end PNP.HZ96ProfileCollisionAndPreclusionCore
