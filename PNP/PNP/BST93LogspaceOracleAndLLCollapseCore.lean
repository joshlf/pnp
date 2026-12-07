/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BST93MachineModelCore

/-!
# Logspace vs. Polynomial-Time Complexity Classes and the Ladner–Lynch Collapse (BST 1993)

This module builds on `PNP.BST93MachineModelCore` to formalize the logspace and polynomial-time
reduction lattice and Flagship Theorem 1 of Harry Buhrman, Edith Spaan, and Leen Torenvliet,
*"The Relative Power of Logspace and Polynomial Time Reductions"*, *Computational Complexity*
**3**(3):231–244 (1993), `doi:10.1007/bf01271369` (companion *STACS '91*,
`doi:10.1007/bfb0020816`):

1. **Logspace Complexity Classes and Structural Compilers (Section 3):**
   Defines `InL`, `InFL`, `RedManyOneL`, `RedBttL`, `RedTTL`, `RedTuringLLL`, `RedTuringRSTL`,
   `IsComplete`, and `singletonTrue`. Proves `inL_const`, `inFL_id`, `inL_singletonTrue`,
   `redManyOneL_to_redBttL_one`, `redBttL_to_redTTL`, and trivial-oracle elimination
   `redTuringLLL_singletonTrue_inL`.
2. **Concrete Countable Uniform Charged Programs (`BSTProg`, Section 4):**
   Defines the countable, fuel-charged oracle program calculus `BSTProg`, surjective self-encoding
   `encodeProg`/`decodeProg`, oracle-stripping `BSTProg.stripQueries`, fuel/length soundness and
   monotonicity (`evalProg_used_le`, `evalProg_out_len_le`, `evalProg_mono`), and uniform classes
   `InP`, `InFP`, `InNP`, `InEXP`, `RedManyOneP`, `RedTTP`, and `RedTuringP`.
3. **Inclusion Lattice and Flagship Collapse Theorem (Section 5):**
   Proves `InL ⊆ InP ⊆ InNP ⊆ InEXP`, `RedManyOneL → RedManyOneP → RedTTP → RedTuringP`,
   `RedTTL → RedTTP`, and **Flagship Theorem 1 (`bst93_ll_logspace_turing_subset_poly_tt`)**:
   every Ladner–Lynch adaptive logspace Turing reduction collapses into a non-adaptive
   polynomial-time truth-table reduction (`∀ A B, RedTuringLLL A B → RedTTP A B`).
-/

set_option autoImplicit false

namespace PNP.BST93

open PNP.OracleCircuit (Word unary parseUnary unary_length parseUnary_append parseUnary_sound)
open PNP.OracleComplexityClasses (pairWord unpairWord pairWord_length unpairWord_pairWord
  unpairWord_sound unpairWord_eq_some_iff pairWord_injective)
open PNP.ConstructiveKarpLipton (emptyOracle wordsOfLen wordsUpTo mem_wordsOfLen_iff
  mem_wordsUpTo_iff wordsOfLen_nodup)

/-! ## Section 3: Concrete Logspace Complexity Classes, Compilers, and Reduction Inclusions -/

/-- Deterministic logarithmic space `L`: languages decided by a query-free `LogMachine`. -/
def InL (L : Word → Bool) : Prop :=
  ∃ M : LogMachine, M.IsQueryFree ∧ ∀ x : Word, runDecider M x = some (L x)

/-- Deterministic logarithmic-space computable functions `FL`: word maps emitted by a query-free
`LogMachine` transducer. -/
def InFL (f : Word → Word) : Prop :=
  ∃ M : LogMachine, M.IsQueryFree ∧ ∀ x : Word, runTransducer M x = some (f x)

/-- Logspace many-one reducibility (`A ≤_m^L B`): `A x = B (f x)` for some `f ∈ FL`. -/
def RedManyOneL (A B : Word → Bool) : Prop :=
  ∃ f : Word → Word, InFL f ∧ ∀ x : Word, A x = B (f x)

/-- Logspace `k`-bounded truth-table reducibility (`A ≤_{k-tt}^L B`): a query-free logspace
generator emits at most `k` 2-bit-framed queries and a query-free logspace evaluator decides `A x`
from `pairWord x (qs.map B)`. -/
def RedBttL (k : Nat) (A B : Word → Bool) : Prop :=
  ∃ (M_gen M_eval : LogMachine), M_gen.IsQueryFree ∧ M_eval.IsQueryFree ∧
    ∀ x : Word, ∃ raw : Word,
      runTransducer M_gen x = some raw ∧
      (decodeWordList raw).length ≤ k ∧
      runDecider M_eval (pairWord x ((decodeWordList raw).map B)) = some (A x)

/-- Logspace non-adaptive truth-table reducibility (`A ≤_{tt}^L B`). -/
def RedTTL (A B : Word → Bool) : Prop :=
  ∃ (M_gen M_eval : LogMachine), M_gen.IsQueryFree ∧ M_eval.IsQueryFree ∧
    ∀ x : Word, ∃ raw : Word,
      runTransducer M_gen x = some raw ∧
      runDecider M_eval (pairWord x ((decodeWordList raw).map B)) = some (A x)

/-- Ladner–Lynch adaptive logspace Turing reducibility (`A ≤_T^{LL-L} B`): decided by an
`LLOracleMachine` whose write-only oracle tape is erased on every query. -/
def RedTuringLLL (A B : Word → Bool) : Prop :=
  ∃ M : LLOracleMachine, ∀ x : Word, runLL B M x = some (A x)

/-- Ruzzo–Simon–Tompa logspace Turing reducibility (`A ≤_T^{RST-L} B`): decided by an
`RSTOracleMachine` whose oracle queries have length `O(log |x|)`. -/
def RedTuringRSTL (A B : Word → Bool) : Prop :=
  ∃ M : RSTOracleMachine, ∀ x : Word, runRST B M x = some (A x)

/-- Generic `R`-completeness of language `A` for complexity class `C`. -/
def IsComplete (C : (Word → Bool) → Prop) (R : (Word → Bool) → (Word → Bool) → Prop)
    (A : Word → Bool) : Prop :=
  C A ∧ ∀ L : Word → Bool, C L → R L A

/-- Canonical singleton language `{[true]}`, used as a minimal nontrivial `InL` target. -/
def singletonTrue (w : Word) : Bool :=
  decide (w = [true])

/-- Multi-step reachability relation for `stepLog qCap O M x`. -/
inductive ReachesLog (qCap : Option Nat) (O : Word → Bool) (M : LogMachine) (x : Word) :
    LogState M x.length → LogState M x.length → Prop where
  -- Zero transitions.
  | refl (st : LogState M x.length) : ReachesLog qCap O M x st st
  -- One `stepLog` transition followed by a reachability chain.
  | step {st₁ st₂ st₃ : LogState M x.length}
      (hs : stepLog qCap O M x st₁ = .inr st₂)
      (hr : ReachesLog qCap O M x st₂ st₃) : ReachesLog qCap O M x st₁ st₃

/-- Transitivity of `ReachesLog`. -/
theorem reachesLog_trans {qCap : Option Nat} {O : Word → Bool} {M : LogMachine} {x : Word}
    {s₁ s₂ s₃ : LogState M x.length}
    (h₁ : ReachesLog qCap O M x s₁ s₂) (h₂ : ReachesLog qCap O M x s₂ s₃) :
    ReachesLog qCap O M x s₁ s₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

/-- Single-step constructor for `ReachesLog`. -/
theorem reachesLog_single {qCap : Option Nat} {O : Word → Bool} {M : LogMachine} {x : Word}
    {s₁ s₂ : LogState M x.length} (hs : stepLog qCap O M x s₁ = .inr s₂) :
    ReachesLog qCap O M x s₁ s₂ :=
  .step hs (.refl s₂)

/-- If `s₁` reaches a halting state `s₂` with answer `ans`, then `runStepsLog` halts from `s₁`
in some finite step count `T` with `(ans, s₂.2)`. -/
theorem exists_runStepsLog_of_reaches_halt {qCap : Option Nat} {O : Word → Bool}
    {M : LogMachine} {x : Word} {s₁ s₂ : LogState M x.length} {ans : Bool}
    (hr : ReachesLog qCap O M x s₁ s₂) (hh : stepLog qCap O M x s₂ = .inl ans) :
    ∃ T : Nat, runStepsLog qCap O M x T s₁ = some (ans, s₂.2) := by
  induction hr with
  | refl st => exact ⟨1, by simp [runStepsLog, hh]⟩
  | step hs _ ih =>
    obtain ⟨T, hT⟩ := ih hh
    exact ⟨T + 1, by simp [runStepsLog, hs, hT]⟩

/-- Reachability-to-`runDecider` bridge for query-free logspace machines. -/
theorem runDecider_of_reaches_halt {M : LogMachine} (hqf : M.IsQueryFree) (x : Word)
    {s : LogState M x.length} {ans : Bool}
    (hr : ReachesLog none emptyOracle M x (initCfg M x.length, []) s)
    (hh : stepLog none emptyOracle M x s = .inl ans) :
    runDecider M x = some ans ∧ runTransducer M x = some s.2 := by
  obtain ⟨T, hT⟩ := exists_runStepsLog_of_reaches_halt hr hh
  have hcomp := queryFree_halts_within_cfgCount hqf x hT
  exact ⟨by simp [runDecider, hcomp], by simp [runTransducer, hcomp]⟩

/-- Reachability-to-`runLL` bridge for Ladner–Lynch oracle machines. -/
theorem runLL_of_reaches_halt {O : Word → Bool} {M : LLOracleMachine} (x : Word)
    {s : LogState M x.length} {ans : Bool}
    (hr : ReachesLog none O M x (initCfg M x.length, []) s)
    (hh : stepLog none O M x s = .inl ans) :
    runLL O M x = some ans := by
  obtain ⟨T, hT⟩ := exists_runStepsLog_of_reaches_halt hr hh
  obtain ⟨out', hout'⟩ := log_halts_within_macro_bound none O M x hT
  simp [runLL, hout']

/-- Helper constructing a `LogMachine` from an arbitrary `Fintype` state space `S` via an explicit
equivalence `e : S ≃ Fin Q`. -/
def LogMachine.ofEquiv {S : Type} {Q R : Nat} (hQ : 0 < Q) (hR : 0 < R) (d b : Nat)
    (e : S ≃ Fin Q) (initS : S) (stepS : S → LogInstrS S R) : LogMachine where
  Q := Q
  hQ := hQ
  R := R
  hR := hR
  d := d
  b := b
  init := e initS
  step := fun q => (stepS (e.symm q)).mapState e

/-- `LogMachine.ofEquiv` evaluates `step (e s)` directly as `(stepS s).mapState e`. -/
@[simp] theorem LogMachine.ofEquiv_step {S : Type} {Q R : Nat} (hQ : 0 < Q) (hR : 0 < R)
    (d b : Nat) (e : S ≃ Fin Q) (initS : S) (stepS : S → LogInstrS S R) (s : S) :
    (LogMachine.ofEquiv hQ hR d b e initS stepS).step (e s) = (stepS s).mapState e := by
  simp [LogMachine.ofEquiv]

/-- Constant-output query-free logspace decider. -/
@[reducible] def constDecider (b : Bool) : LogMachine where
  Q := 2
  hQ := by omega
  R := 1
  hR := by omega
  d := 0
  b := 1
  init := ⟨0, by omega⟩
  step := fun q =>
    if q.val = 0 then .loadConst ⟨0, by omega⟩ (if b then 1 else 0) ⟨1, by omega⟩
    else .halt ⟨0, by omega⟩

/-- Every constant Boolean language lies in `InL`. -/
theorem inL_const (b : Bool) : InL (fun _ => b) := by
  have hqf : (constDecider b).IsQueryFree := by
    intro q r next h; dsimp only [constDecider] at h; split_ifs at h
  refine ⟨constDecider b, hqf, fun x => ?_⟩
  let q1 : Fin (constDecider b).Q := ⟨1, by show 1 < 2; omega⟩
  let r0 : Fin (constDecider b).R := ⟨0, by show 0 < 1; omega⟩
  let rf1 := setReg (regCap_pos 0 1 x.length) (initCfg (constDecider b) x.length).2 r0
    (if b then 1 else 0)
  have hs : stepLog none emptyOracle (constDecider b) x (initCfg (constDecider b) x.length, []) =
      .inr ((q1, rf1), []) := by
    simp [stepLog, classifyStep, constDecider, initCfg, appendBuf, q1, r0, rf1]
  have hh : stepLog none emptyOracle (constDecider b) x ((q1, rf1), []) = .inl b := by
    cases b <;> simp [stepLog, classifyStep, constDecider, setReg, regCap, q1, r0, rf1]
  exact (runDecider_of_reaches_halt hqf x (reachesLog_single hs) hh).1

/-- Clean 7-state identity logspace transducer copying `x` onto the write-only output tape. -/
@[reducible] def copyTransducer : LogMachine where
  Q := 7
  hQ := by omega
  R := 4
  hR := by omega
  d := 1
  b := 2
  init := ⟨0, by omega⟩
  step := fun q =>
    let rLen : Fin 4 := ⟨0, by omega⟩
    let rIdx : Fin 4 := ⟨1, by omega⟩
    let rBit : Fin 4 := ⟨2, by omega⟩
    let rOne : Fin 4 := ⟨3, by omega⟩
    match q.val with
    | 0 => .loadLen rLen ⟨1, by omega⟩
    | 1 => .loadConst rOne 1 ⟨2, by omega⟩
    | 2 => .branchLt rIdx rLen ⟨3, by omega⟩ ⟨6, by omega⟩
    | 3 => .readInput rBit rIdx ⟨4, by omega⟩
    | 4 => .emitBit rBit ⟨5, by omega⟩
    | 5 => .binOp .add rIdx rIdx rOne ⟨2, by omega⟩
    | _ => .halt rOne

private theorem regCap_one_two_gt (n : Nat) : n < regCap 1 2 n := by
  unfold regCap
  have h1 : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) := Nat.lt_pow_succ_log_self (by omega) (n + 1)
  have h2 : 2 ^ (Nat.log 2 (n + 1) + 1) ≤ 2 ^ (1 * Nat.log 2 (n + 1) + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Helper building a `RegFile` from a `Nat → Nat` valuation modulo `B`. -/
private def mkRegFile {R B : Nat} (hB : 0 < B) (val : Nat → Nat) : RegFile R B :=
  fun r => ⟨val r.val % B, Nat.mod_lt _ hB⟩

private theorem setReg_mkRegFile {R B : Nat} (hB₁ hB₂ : 0 < B) (val : Nat → Nat) (r : Fin R)
    (v : Nat) :
    setReg hB₁ (mkRegFile hB₂ val) r v =
      mkRegFile hB₂ (fun j => if j = r.val then v else val j) := by
  funext i
  by_cases hi : i = r
  · subst hi; simp [setReg, mkRegFile]
  · have hne : i.val ≠ r.val := Fin.val_ne_of_ne hi
    simp [setReg, mkRegFile, hi, hne]

/-- The identity map `id : Word → Word` belongs to `InFL`. -/
theorem inFL_id : InFL id := by
  have hqf : copyTransducer.IsQueryFree := by
    intro q r n h; unfold copyTransducer at h; fin_cases q <;> cases h
  refine ⟨copyTransducer, hqf, fun x => ?_⟩
  have hB : x.length < regCap 1 2 x.length := regCap_one_two_gt x.length
  have hB2 : 1 < regCap 1 2 x.length := by
    unfold regCap
    have := Nat.one_le_pow (1 * Nat.log 2 (x.length + 1) + 1) 2 (by omega)
    rw [pow_succ] at *; omega
  let hpos := regCap_pos 1 2 x.length
  let mkRegs (i bit : Nat) : RegFile 4 (regCap 1 2 x.length) :=
    mkRegFile hpos (fun r => match r with | 0 => x.length | 1 => i | 2 => bit | _ => 1)
  have hloop : ∀ (k : Nat) (bit : Nat), k ≤ x.length →
      ∃ bit', ReachesLog none emptyOracle copyTransducer x
        ((⟨2, by decide⟩, mkRegs (x.length - k) bit), x.take (x.length - k))
        ((⟨6, by decide⟩, mkRegs x.length bit'), x) := by
    intro k
    induction k with
    | zero =>
      intro bit _
      refine ⟨bit, ?_⟩
      simp only [Nat.sub_zero, List.take_length]
      apply reachesLog_single
      simp [stepLog, classifyStep, copyTransducer, mkRegs, mkRegFile, Nat.mod_eq_of_lt hB,
        appendBuf]
    | succ k ih =>
      intro bit hk
      set i := x.length - (k + 1)
      have hi : i < x.length := by omega
      have hiB : i < regCap 1 2 x.length := by omega
      have hsucc : i + 1 = x.length - k := by omega
      let bval := if x[i] then 1 else 0
      have hbvalB : bval < regCap 1 2 x.length := by dsimp [bval]; cases x[i] <;> simp <;> omega
      have hbitval : (match listGet? x i with | some true => 1 | _ => 0) = bval := by
        dsimp [bval, listGet?]; rw [List.getElem?_eq_getElem hi]; cases x[i] <;> rfl
      have hs1 : stepLog none emptyOracle copyTransducer x
          ((⟨2, by decide⟩, mkRegs i bit), x.take i) =
          .inr ((⟨3, by decide⟩, mkRegs i bit), x.take i) := by
        simp [stepLog, classifyStep, copyTransducer, mkRegs, mkRegFile,
          Nat.mod_eq_of_lt hB, Nat.mod_eq_of_lt hiB, hi, appendBuf]
      have hs2 : stepLog none emptyOracle copyTransducer x
          ((⟨3, by decide⟩, mkRegs i bit), x.take i) =
          .inr ((⟨4, by decide⟩, mkRegs i bval), x.take i) := by
        simp only [stepLog, classifyStep, copyTransducer, appendBuf]
        refine congrArg Sum.inr (Prod.ext (Prod.ext rfl ?_) rfl)
        funext r
        dsimp only
        have hidx : (mkRegs i bit ⟨1, by decide⟩).val = i := by
          simp [mkRegs, mkRegFile, Nat.mod_eq_of_lt hiB]
        rw [hidx]
        simp only [listGet?, List.getElem?_eq_getElem hi, setReg, mkRegs, mkRegFile]
        fin_cases r <;> by_cases hxi : x[i] = true <;> simp [bval, hxi]
      have hs3 : stepLog none emptyOracle copyTransducer x
          ((⟨4, by decide⟩, mkRegs i bval), x.take i) =
          .inr ((⟨5, by decide⟩, mkRegs i bval), x.take i ++ [x[i]]) := by
        have hdec : decide ((mkRegs i bval ⟨2, by decide⟩).val ≠ 0) = x[i] := by
          simp only [mkRegs, mkRegFile, Nat.mod_eq_of_lt hbvalB]
          dsimp [bval]
          by_cases hxi : x[i] = true <;> simp [hxi]
        simp only [stepLog, classifyStep, copyTransducer, appendBuf]
        rw [hdec]
      have hs4 : stepLog none emptyOracle copyTransducer x
          ((⟨5, by decide⟩, mkRegs i bval), x.take i ++ [x[i]]) =
          .inr ((⟨2, by decide⟩, mkRegs (i + 1) bval), x.take i ++ [x[i]]) := by
        simp only [stepLog, classifyStep, copyTransducer, appendBuf]
        refine congrArg Sum.inr (Prod.ext (Prod.ext rfl ?_) rfl)
        funext r
        have h1 : (mkRegs i bval ⟨1, by decide⟩).val = i := by
          simp [mkRegs, mkRegFile, Nat.mod_eq_of_lt hiB]
        have h3 : (mkRegs i bval ⟨3, by decide⟩).val = 1 := by
          simp [mkRegs, mkRegFile, Nat.mod_eq_of_lt hB2]
        rw [h1, h3]
        fin_cases r <;> rfl
      have htake : x.take i ++ [x[i]] = x.take (x.length - k) := by
        rw [← hsucc]; exact (List.take_succ_eq_append_getElem hi).symm
      obtain ⟨bit', hrest⟩ := ih bval (by omega)
      refine ⟨bit', .step hs1 (.step hs2 (.step hs3 (.step hs4 ?_)))⟩
      rwa [hsucc, htake]
  have hinit1 : stepLog none emptyOracle copyTransducer x
      (initCfg copyTransducer x.length, []) =
      .inr ((⟨1, by decide⟩, setReg hpos (initCfg copyTransducer x.length).2 ⟨0, by decide⟩ x.length), []) := by
    simp [stepLog, classifyStep, copyTransducer, initCfg, appendBuf]
  have hinit2 : stepLog none emptyOracle copyTransducer x
      ((⟨1, by decide⟩, setReg hpos (initCfg copyTransducer x.length).2 ⟨0, by decide⟩ x.length), []) =
      .inr ((⟨2, by decide⟩, mkRegs 0 0), []) := by
    simp only [stepLog, classifyStep, copyTransducer, appendBuf]
    refine congrArg Sum.inr (Prod.ext (Prod.ext rfl ?_) rfl)
    funext r; fin_cases r <;> simp [setReg, mkRegs, mkRegFile, initCfg]
  obtain ⟨bit', htail⟩ := hloop x.length 0 (le_refl _)
  simp only [Nat.sub_self, List.take_zero] at htail
  have hreach := ReachesLog.step hinit1 (.step hinit2 htail)
  have hh : stepLog none emptyOracle copyTransducer x ((⟨6, by decide⟩, mkRegs x.length bit'), x) =
      .inl true := by
    simp [stepLog, classifyStep, copyTransducer, mkRegs, mkRegFile, Nat.mod_eq_of_lt hB2]
  exact (runDecider_of_reaches_halt hqf x hreach hh).2

/-- Reflexivity of `RedManyOneL`. -/
theorem redManyOneL_refl (A : Word → Bool) : RedManyOneL A A :=
  ⟨id, inFL_id, fun _ => rfl⟩

/-- Concrete 6-state query-free `LogMachine` deciding `singletonTrue w = decide (w = [true])`. -/
@[reducible] def singletonTrueMachine : LogMachine where
  Q := 6
  hQ := by omega
  R := 3
  hR := by omega
  d := 1
  b := 2
  init := ⟨0, by omega⟩
  step := fun q =>
    let rLen : Fin 3 := 0
    let rOne : Fin 3 := 1
    let rZero : Fin 3 := 2
    match q.val with
    | 0 => .loadLen rLen ⟨1, by omega⟩
    | 1 => .loadConst rOne 1 ⟨2, by omega⟩
    | 2 => .branchLt rLen rOne ⟨5, by omega⟩ ⟨3, by omega⟩
    | 3 => .branchLt rOne rLen ⟨5, by omega⟩ ⟨4, by omega⟩
    | 4 => .readInput rZero rZero ⟨5, by omega⟩
    | _ => .halt rZero

/-- `singletonTrue` lies in `InL`. -/
theorem inL_singletonTrue : InL singletonTrue := by
  have hqf : singletonTrueMachine.IsQueryFree := by
    intro q r n h; unfold singletonTrueMachine at h; fin_cases q <;> cases h
  refine ⟨singletonTrueMachine, hqf, fun x => ?_⟩
  have hB : x.length < regCap 1 2 x.length := regCap_one_two_gt x.length
  have hB2 : 1 < regCap 1 2 x.length := by
    unfold regCap
    have := Nat.one_le_pow (1 * Nat.log 2 (x.length + 1) + 1) 2 (by omega)
    rw [pow_succ] at *; omega
  let hpos := regCap_pos 1 2 x.length
  let rLen : Fin 3 := 0
  let rOne : Fin 3 := 1
  let rZero : Fin 3 := 2
  let rf1 := setReg hpos (initCfg singletonTrueMachine x.length).2 rLen x.length
  let rf2 := setReg hpos rf1 rOne 1
  have hrf2_len : (rf2 0).val = x.length := by
    simp [rf2, rf1, setReg, rLen, rOne, Nat.mod_eq_of_lt hB]
  have hrf2_one : (rf2 1).val = 1 := by
    simp [rf2, setReg, rOne, Nat.mod_eq_of_lt hB2]
  have hrf2_zero : (rf2 2).val = 0 := by
    simp [rf2, rf1, setReg, initCfg, rLen, rOne]
  have hs0 : stepLog none emptyOracle singletonTrueMachine x
      (initCfg singletonTrueMachine x.length, []) = .inr ((⟨1, by decide⟩, rf1), []) := by
    simp [stepLog, classifyStep, singletonTrueMachine, initCfg, rf1, rLen, appendBuf]
  have hs1 : stepLog none emptyOracle singletonTrueMachine x
      ((⟨1, by decide⟩, rf1), []) = .inr ((⟨2, by decide⟩, rf2), []) := by
    simp [stepLog, classifyStep, singletonTrueMachine, rf2, rOne, appendBuf]
  cases x with
  | nil =>
    have hs2 : stepLog none emptyOracle singletonTrueMachine []
        ((⟨2, by decide⟩, rf2), []) = .inr ((⟨5, by decide⟩, rf2), []) := by
      simp only [stepLog, classifyStep, singletonTrueMachine, appendBuf]
      have hlt : (rf2 0).val < (rf2 1).val := by rw [hrf2_len, hrf2_one]; simp
      simp only [hlt, ↓reduceIte]
    have hh : stepLog none emptyOracle singletonTrueMachine []
        ((⟨5, by decide⟩, rf2), []) = .inl false := by
      simp only [stepLog, classifyStep, singletonTrueMachine]
      change Sum.inl (decide ((rf2 2).val ≠ 0)) = .inl false
      rw [hrf2_zero]; rfl
    exact (runDecider_of_reaches_halt hqf [] (.step hs0 (.step hs1 (.step hs2 (.refl _)))) hh).1
  | cons b bs =>
    cases bs with
    | nil =>
      have hs2 : stepLog none emptyOracle singletonTrueMachine [b]
          ((⟨2, by decide⟩, rf2), []) = .inr ((⟨3, by decide⟩, rf2), []) := by
        simp only [stepLog, classifyStep, singletonTrueMachine, appendBuf]
        have hlt : ¬ (rf2 0).val < (rf2 1).val := by rw [hrf2_len, hrf2_one]; simp
        simp only [hlt, ↓reduceIte]
      have hs3 : stepLog none emptyOracle singletonTrueMachine [b]
          ((⟨3, by decide⟩, rf2), []) = .inr ((⟨4, by decide⟩, rf2), []) := by
        simp only [stepLog, classifyStep, singletonTrueMachine, appendBuf]
        have hlt : ¬ (rf2 1).val < (rf2 0).val := by rw [hrf2_len, hrf2_one]; simp
        simp only [hlt, ↓reduceIte]
      let rf3 := setReg hpos rf2 rZero (if b then 1 else 0)
      have hs4 : stepLog none emptyOracle singletonTrueMachine [b]
          ((⟨4, by decide⟩, rf2), []) = .inr ((⟨5, by decide⟩, rf3), []) := by
        simp only [stepLog, classifyStep, singletonTrueMachine, appendBuf]
        have hbit : (match listGet? [b] (rf2 2).val with | some true => 1 | _ => 0) =
            if b then 1 else 0 := by rw [hrf2_zero]; cases b <;> rfl
        exact congrArg Sum.inr (Prod.ext (Prod.ext rfl (congrArg (setReg hpos rf2 2) hbit)) rfl)
      have hh : stepLog none emptyOracle singletonTrueMachine [b]
          ((⟨5, by decide⟩, rf3), []) = .inl (singletonTrue [b]) := by
        simp only [stepLog, classifyStep, singletonTrueMachine]
        have hv : (rf3 2).val = if b then 1 else 0 := by
          cases b <;> simp [rf3, setReg, rZero]
          exact Nat.mod_eq_of_lt hB2
        change Sum.inl (decide ((rf3 2).val ≠ 0)) = _
        rw [hv]; cases b <;> rfl
      exact (runDecider_of_reaches_halt hqf [b]
        (.step hs0 (.step hs1 (.step hs2 (.step hs3 (.step hs4 (.refl _)))))) hh).1
    | cons b2 bs2 =>
      have hs2 : stepLog none emptyOracle singletonTrueMachine (b :: b2 :: bs2)
          ((⟨2, by decide⟩, rf2), []) = .inr ((⟨3, by decide⟩, rf2), []) := by
        simp only [stepLog, classifyStep, singletonTrueMachine, appendBuf]
        have hlt : ¬ (rf2 0).val < (rf2 1).val := by rw [hrf2_len, hrf2_one]; simp
        simp only [hlt, ↓reduceIte]
      have hs3 : stepLog none emptyOracle singletonTrueMachine (b :: b2 :: bs2)
          ((⟨3, by decide⟩, rf2), []) = .inr ((⟨5, by decide⟩, rf2), []) := by
        simp only [stepLog, classifyStep, singletonTrueMachine, appendBuf]
        have hlt : (rf2 1).val < (rf2 0).val := by rw [hrf2_len, hrf2_one]; simp
        simp only [hlt, ↓reduceIte]
      have hh : stepLog none emptyOracle singletonTrueMachine (b :: b2 :: bs2)
          ((⟨5, by decide⟩, rf2), []) = .inl (singletonTrue (b :: b2 :: bs2)) := by
        simp only [stepLog, classifyStep, singletonTrueMachine]
        change Sum.inl (decide ((rf2 2).val ≠ 0)) = _
        rw [hrf2_zero]; simp [singletonTrue]
      exact (runDecider_of_reaches_halt hqf (b :: b2 :: bs2)
        (.step hs0 (.step hs1 (.step hs2 (.step hs3 (.refl _))))) hh).1

/-- Wraps any query-free `LogMachine` transducer `M` into one with the exact same registers and
space bounds `(M.d, M.b)` that emits the 2-bit-framed stream `encodeStreamWord (runTransducer M x)`. -/
def frameSingleQueryMachine (M : LogMachine) : LogMachine :=
  let Q' := 2 * M.Q + 1
  let stMain (q : Fin M.Q) : Fin Q' := ⟨q.val, by omega⟩
  let stEmit2 (q : Fin M.Q) : Fin Q' := ⟨M.Q + q.val, by omega⟩
  let stHalt : Fin Q' := ⟨2 * M.Q, by omega⟩
  { Q := Q'
    hQ := by omega
    R := M.R
    hR := M.hR
    d := M.d
    b := M.b
    init := stMain M.init
    step := fun q =>
      if h1 : q.val < M.Q then
        let qM : Fin M.Q := ⟨q.val, h1⟩
        match M.step qM with
        | .halt _ => .emitConst false stHalt
        | .loadConst r v next => .loadConst r v (stMain next)
        | .loadLen r next => .loadLen r (stMain next)
        | .readInput rD rI next => .readInput rD rI (stMain next)
        | .binOp op rD rA rB next => .binOp op rD rA rB (stMain next)
        | .branchZero r z nz => .branchZero r (stMain z) (stMain nz)
        | .branchLt rA rB l g => .branchLt rA rB (stMain l) (stMain g)
        | .emitBit _ _ => .emitConst true (stEmit2 qM)
        | .emitConst _ _ => .emitConst true (stEmit2 qM)
        | .queryOracle rD next => .queryOracle rD (stMain next)
      else if h2 : q.val < 2 * M.Q then
        let qM : Fin M.Q := ⟨q.val - M.Q, by omega⟩
        match M.step qM with
        | .emitBit r next => .emitBit r (stMain next)
        | .emitConst bit next => .emitConst bit (stMain next)
        | _ => .halt ⟨0, M.hR⟩
      else .halt ⟨0, M.hR⟩ }

private theorem frameSingleQueryMachine_isQueryFree {M : LogMachine} (hqf : M.IsQueryFree) :
    (frameSingleQueryMachine M).IsQueryFree := by
  intro q r n hs
  unfold frameSingleQueryMachine at hs
  dsimp only at hs
  split_ifs at hs with h1 h2
  · cases hm : M.step ⟨q.val, h1⟩ with
    | queryOracle rD next => exact hqf _ rD next hm
    | _ => simp [hm] at hs
  · cases hm : M.step ⟨q.val - M.Q, by omega⟩ <;> simp [hm] at hs

private theorem frameSingleQueryMachine_transducer {M : LogMachine} (hqf : M.IsQueryFree)
    (x : Word) {y : Word} (hy : runTransducer M x = some y) :
    runTransducer (frameSingleQueryMachine M) x = some (encodeStreamWord y) := by
  unfold runTransducer at hy
  cases hr : runStepsLL emptyOracle M x (cfgCount M x.length) (initCfg M x.length, []) with
  | none => simp [hr] at hy
  | some p =>
    rcases p with ⟨ans, out⟩
    simp only [hr, Option.map_some, Option.some.injEq] at hy
    subst hy
    let F := frameSingleQueryMachine M
    let liftQ (q : Fin M.Q) : Fin F.Q := ⟨q.val, by dsimp [F, frameSingleQueryMachine]; omega⟩
    let stHalt : Fin F.Q := ⟨2 * M.Q, by dsimp [F, frameSingleQueryMachine]; omega⟩
    have hsim : ∀ (k : Nat) (cfg : LogCfg M x.length) (buf : Word),
        runStepsLL emptyOracle M x k (cfg, buf) = some (ans, out) →
        ∃ rfF : RegFile F.R (regCap F.d F.b x.length),
          ReachesLog none emptyOracle F x
            ((liftQ cfg.1, cfg.2), buf.flatMap (fun b => [true, b]))
            ((stHalt, rfF), encodeStreamWord out) := by
      intro k
      induction k with
      | zero => intro _ _ hk; simp [runStepsLog] at hk
      | succ k ih =>
        intro cfg buf hk
        simp only [runStepsLog, stepLog, classifyStep] at hk
        cases hs : M.step cfg.1 with
        | halt r =>
          simp only [hs, Option.some.injEq, Prod.mk.injEq] at hk
          rcases hk with ⟨_, rfl⟩
          refine ⟨cfg.2, reachesLog_single ?_⟩
          have hlt : cfg.1.val < M.Q := cfg.1.isLt
          simp [stepLog, classifyStep, F, frameSingleQueryMachine, liftQ, stHalt, hlt, hs,
            appendBuf, encodeStreamWord]
        | queryOracle rD next => exact absurd hs (hqf cfg.1 rD next)
        | loadConst r v next =>
          simp only [hs, appendBuf] at hk
          obtain ⟨rfF, hrF⟩ := ih _ buf hk
          refine ⟨rfF, .step ?_ hrF⟩
          simp [stepLog, classifyStep, F, frameSingleQueryMachine, liftQ, cfg.1.isLt, hs, appendBuf]
        | loadLen r next =>
          simp only [hs, appendBuf] at hk
          obtain ⟨rfF, hrF⟩ := ih _ buf hk
          refine ⟨rfF, .step ?_ hrF⟩
          simp [stepLog, classifyStep, F, frameSingleQueryMachine, liftQ, cfg.1.isLt, hs, appendBuf]
        | readInput rD rI next =>
          simp only [hs, appendBuf] at hk
          obtain ⟨rfF, hrF⟩ := ih _ buf hk
          refine ⟨rfF, .step ?_ hrF⟩
          simp [stepLog, classifyStep, F, frameSingleQueryMachine, liftQ, cfg.1.isLt, hs, appendBuf]
        | binOp op rD rA rB next =>
          simp only [hs, appendBuf] at hk
          obtain ⟨rfF, hrF⟩ := ih _ buf hk
          refine ⟨rfF, .step ?_ hrF⟩
          simp [stepLog, classifyStep, F, frameSingleQueryMachine, liftQ, cfg.1.isLt, hs, appendBuf]
        | branchZero r z nz =>
          simp only [hs, appendBuf] at hk
          obtain ⟨rfF, hrF⟩ := ih _ buf hk
          refine ⟨rfF, .step ?_ hrF⟩
          by_cases hz : (cfg.2 r).val = 0 <;>
            simp [stepLog, classifyStep, F, frameSingleQueryMachine, liftQ, cfg.1.isLt, hs, hz,
              appendBuf]
        | branchLt rA rB l g =>
          simp only [hs, appendBuf] at hk
          obtain ⟨rfF, hrF⟩ := ih _ buf hk
          refine ⟨rfF, .step ?_ hrF⟩
          by_cases hlt : (cfg.2 rA).val < (cfg.2 rB).val <;>
            simp [stepLog, classifyStep, F, frameSingleQueryMachine, liftQ, cfg.1.isLt, hs, hlt,
              appendBuf]
        | emitBit r next =>
          simp only [hs, appendBuf] at hk
          obtain ⟨rfF, hrF⟩ := ih (next, cfg.2) (buf ++ [decide ((cfg.2 r).val ≠ 0)]) hk
          have hflat : (buf ++ [decide ((cfg.2 r).val ≠ 0)]).flatMap (fun b => [true, b]) =
              (buf.flatMap (fun b => [true, b]) ++ [true]) ++ [decide ((cfg.2 r).val ≠ 0)] := by
            simp [List.flatMap_append, List.append_assoc]
          rw [hflat] at hrF
          let midQ : Fin F.Q := ⟨M.Q + cfg.1.val, by dsimp [F, frameSingleQueryMachine]; omega⟩
          have hs1 : stepLog none emptyOracle F x
              ((liftQ cfg.1, cfg.2), buf.flatMap (fun b => [true, b])) =
              .inr ((midQ, cfg.2), buf.flatMap (fun b => [true, b]) ++ [true]) := by
            simp [stepLog, classifyStep, F, frameSingleQueryMachine, liftQ, midQ, cfg.1.isLt, hs,
              appendBuf]
          have hs2 : stepLog none emptyOracle F x
              ((midQ, cfg.2), buf.flatMap (fun b => [true, b]) ++ [true]) =
              .inr ((liftQ next, cfg.2),
                (buf.flatMap (fun b => [true, b]) ++ [true]) ++ [decide ((cfg.2 r).val ≠ 0)]) := by
            have hge : ¬ (M.Q + cfg.1.val < M.Q) := by omega
            have hlt2 : M.Q + cfg.1.val < 2 * M.Q := by have := cfg.1.isLt; omega
            have hsub : M.Q + cfg.1.val - M.Q = cfg.1.val := by omega
            simp [stepLog, classifyStep, F, frameSingleQueryMachine, liftQ, midQ, hge, hlt2, hsub,
              hs, appendBuf]
          exact ⟨rfF, .step hs1 (.step hs2 hrF)⟩
        | emitConst bit next =>
          simp only [hs, appendBuf] at hk
          obtain ⟨rfF, hrF⟩ := ih (next, cfg.2) (buf ++ [bit]) hk
          have hflat : (buf ++ [bit]).flatMap (fun b => [true, b]) =
              (buf.flatMap (fun b => [true, b]) ++ [true]) ++ [bit] := by
            simp [List.flatMap_append, List.append_assoc]
          rw [hflat] at hrF
          let midQ : Fin F.Q := ⟨M.Q + cfg.1.val, by dsimp [F, frameSingleQueryMachine]; omega⟩
          have hs1 : stepLog none emptyOracle F x
              ((liftQ cfg.1, cfg.2), buf.flatMap (fun b => [true, b])) =
              .inr ((midQ, cfg.2), buf.flatMap (fun b => [true, b]) ++ [true]) := by
            simp [stepLog, classifyStep, F, frameSingleQueryMachine, liftQ, midQ, cfg.1.isLt, hs,
              appendBuf]
          have hs2 : stepLog none emptyOracle F x
              ((midQ, cfg.2), buf.flatMap (fun b => [true, b]) ++ [true]) =
              .inr ((liftQ next, cfg.2), (buf.flatMap (fun b => [true, b]) ++ [true]) ++ [bit]) := by
            have hge : ¬ (M.Q + cfg.1.val < M.Q) := by omega
            have hlt2 : M.Q + cfg.1.val < 2 * M.Q := by have := cfg.1.isLt; omega
            have hsub : M.Q + cfg.1.val - M.Q = cfg.1.val := by omega
            simp [stepLog, classifyStep, F, frameSingleQueryMachine, liftQ, midQ, hge, hlt2, hsub,
              hs, appendBuf]
          exact ⟨rfF, .step hs1 (.step hs2 hrF)⟩
    obtain ⟨rfF, hrF⟩ := hsim (cfgCount M x.length) (initCfg M x.length) [] hr
    have hh : stepLog none emptyOracle F x ((stHalt, rfF), encodeStreamWord out) =
        .inl (decide ((rfF ⟨0, M.hR⟩).val ≠ 0)) := by
      unfold stepLog classifyStep
      dsimp only [F, frameSingleQueryMachine, stHalt]
      split_ifs <;> first | (have := M.hQ; omega) | rfl
    exact (runDecider_of_reaches_halt (frameSingleQueryMachine_isQueryFree hqf) x hrF hh).2

/-- Concrete query-free `LogMachine` evaluator reading the single oracle answer bit from
`pairWord x [ans]`: scans the unary prefix of `x` (`|x|` `true`s + `false`), skips `|x|` bits of
`x`, and returns the bit at index `2 * |x| + 1`. -/
@[reducible] def singleAnswerEvalMachine : LogMachine where
  Q := 9
  hQ := by omega
  R := 5
  hR := by omega
  d := 1
  b := 3
  init := ⟨0, by omega⟩
  step := fun q =>
    match q.val with
    | 0 => .loadConst ⟨2, by omega⟩ 1 ⟨1, by omega⟩
    | 1 => .loadConst ⟨3, by omega⟩ 2 ⟨2, by omega⟩
    | 2 => .readInput ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨3, by omega⟩
    | 3 => .branchZero ⟨1, by omega⟩ ⟨5, by omega⟩ ⟨4, by omega⟩
    | 4 => .binOp .add ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩
    | 5 => .binOp .mul ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨6, by omega⟩
    | 6 => .binOp .add ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨7, by omega⟩
    | 7 => .readInput ⟨4, by omega⟩ ⟨0, by omega⟩ ⟨8, by omega⟩
    | _ => .halt ⟨4, by omega⟩

private theorem singleAnswerEvalMachine_correct (x : Word) (ans : Bool) :
    runDecider singleAnswerEvalMachine (pairWord x [ans]) = some ans := by
  have hqf : singleAnswerEvalMachine.IsQueryFree := by
    intro q r n h; unfold singleAnswerEvalMachine at h; fin_cases q <;> cases h
  set w := pairWord x [ans]
  have hwlen : w.length = 2 * x.length + 2 := by simp [w, pairWord_length]
  have hB : 2 * x.length + 2 < regCap 1 3 w.length := by
    unfold regCap
    have h1 : w.length + 1 < 2 ^ (Nat.log 2 (w.length + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by omega) (w.length + 1)
    have h2 : 2 ^ (Nat.log 2 (w.length + 1) + 1) ≤ 2 ^ (1 * Nat.log 2 (w.length + 1) + 3) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hB_one : 1 < regCap 1 3 w.length := by omega
  have hB_two : 2 < regCap 1 3 w.length := by omega
  have hB_len : x.length < regCap 1 3 w.length := by omega
  have hB_2len : 2 * x.length < regCap 1 3 w.length := by omega
  have hB_2len1 : 2 * x.length + 1 < regCap 1 3 w.length := by omega
  have hpos := regCap_pos 1 3 w.length
  let mkR (idx bit ansV : Nat) : RegFile 5 (regCap 1 3 w.length) :=
    mkRegFile hpos (fun r => match r with | 0 => idx | 1 => bit | 2 => 1 | 3 => 2 | _ => ansV)
  have hw_pref : ∀ i, i < x.length → listGet? w i = some true := by
    intro i hi
    have hlt : i < w.length := by omega
    simp only [listGet?, List.getElem?_eq_getElem hlt]
    congr 1; simp only [w, pairWord, unary, List.append_assoc]
    rw [List.getElem_append_left (by simp; omega)]; simp
  have hw_delim : listGet? w x.length = some false := by
    have hlt : x.length < w.length := by omega
    simp only [listGet?, List.getElem?_eq_getElem hlt]
    congr 1; simp only [w, pairWord, unary, List.append_assoc]
    rw [List.getElem_append_right (by simp)]; simp
  have hw_ans : listGet? w (2 * x.length + 1) = some ans := by
    have hlt : 2 * x.length + 1 < w.length := by omega
    simp only [listGet?, List.getElem?_eq_getElem hlt]
    congr 1; simp only [w, pairWord, unary, List.append_assoc]
    rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega),
      List.getElem_append_right (by simp; omega)]
    have hidx0 : 2 * x.length + 1 - x.length - 1 - x.length = 0 := by omega
    simp [hidx0]
  have hscan : ∀ (k bit : Nat), k ≤ x.length →
      ReachesLog none emptyOracle singleAnswerEvalMachine w
        ((⟨2, by show 2 < 9; omega⟩, mkR (x.length - k) bit 0), [])
        ((⟨5, by show 5 < 9; omega⟩, mkR x.length 0 0), []) := by
    intro k
    induction k with
    | zero =>
      intro bit _
      simp only [Nat.sub_zero]
      have hs2 : stepLog none emptyOracle singleAnswerEvalMachine w
          ((⟨2, by show 2 < 9; omega⟩, mkR x.length bit 0), []) =
          .inr ((⟨3, by show 3 < 9; omega⟩, mkR x.length 0 0), []) := by
        simp only [stepLog, classifyStep, singleAnswerEvalMachine, appendBuf]
        have h0 : (mkR x.length bit 0 ⟨0, by omega⟩).val = x.length := by
          simp [mkR, mkRegFile, Nat.mod_eq_of_lt hB_len]
        rw [h0, hw_delim, setReg_mkRegFile]
        refine congrArg Sum.inr (Prod.ext (Prod.ext rfl ?_) rfl)
        funext r; apply Fin.ext; fin_cases r <;> rfl
      have hs3 : stepLog none emptyOracle singleAnswerEvalMachine w
          ((⟨3, by show 3 < 9; omega⟩, mkR x.length 0 0), []) =
          .inr ((⟨5, by show 5 < 9; omega⟩, mkR x.length 0 0), []) := by
        simp [stepLog, classifyStep, singleAnswerEvalMachine, mkR, mkRegFile, appendBuf]
      exact .step hs2 (.step hs3 (.refl _))
    | succ k ih =>
      intro bit hk
      set i := x.length - (k + 1)
      have hi : i < x.length := by omega
      have hBi : i < regCap 1 3 w.length := by omega
      have hs2 : stepLog none emptyOracle singleAnswerEvalMachine w
          ((⟨2, by show 2 < 9; omega⟩, mkR i bit 0), []) =
          .inr ((⟨3, by show 3 < 9; omega⟩, mkR i 1 0), []) := by
        simp only [stepLog, classifyStep, singleAnswerEvalMachine, appendBuf]
        have h0 : (mkR i bit 0 ⟨0, by omega⟩).val = i := by
          simp [mkR, mkRegFile, Nat.mod_eq_of_lt hBi]
        rw [h0, hw_pref i hi, setReg_mkRegFile]
        refine congrArg Sum.inr (Prod.ext (Prod.ext rfl ?_) rfl)
        funext r; apply Fin.ext; fin_cases r <;> rfl
      have hs3 : stepLog none emptyOracle singleAnswerEvalMachine w
          ((⟨3, by show 3 < 9; omega⟩, mkR i 1 0), []) =
          .inr ((⟨4, by show 4 < 9; omega⟩, mkR i 1 0), []) := by
        simp [stepLog, classifyStep, singleAnswerEvalMachine, mkR, mkRegFile,
          Nat.mod_eq_of_lt hB_one, appendBuf]
      have hs4 : stepLog none emptyOracle singleAnswerEvalMachine w
          ((⟨4, by show 4 < 9; omega⟩, mkR i 1 0), []) =
          .inr ((⟨2, by show 2 < 9; omega⟩, mkR (i + 1) 1 0), []) := by
        simp only [stepLog, classifyStep, singleAnswerEvalMachine, appendBuf, evalRegOp]
        have h0 : (mkR i 1 0 ⟨0, by omega⟩).val = i := by
          simp [mkR, mkRegFile, Nat.mod_eq_of_lt hBi]
        have h2 : (mkR i 1 0 ⟨2, by omega⟩).val = 1 := by
          simp [mkR, mkRegFile, Nat.mod_eq_of_lt hB_one]
        rw [h0, h2, setReg_mkRegFile]
        refine congrArg Sum.inr (Prod.ext (Prod.ext rfl ?_) rfl)
        funext r; apply Fin.ext; fin_cases r <;> rfl
      have hsucc : i + 1 = x.length - k := by omega
      exact .step hs2 (.step hs3 (.step hs4 (hsucc ▸ ih 1 (by omega))))
  have hinit0 : (initCfg singleAnswerEvalMachine w.length).2 = mkRegFile hpos (fun _ => 0) := by
    funext r; apply Fin.ext; simp [initCfg, mkRegFile]
  have hi0 : stepLog none emptyOracle singleAnswerEvalMachine w
      (initCfg singleAnswerEvalMachine w.length, []) =
      .inr ((⟨1, by show 1 < 9; omega⟩,
        mkRegFile hpos (fun j => if j = 2 then 1 else 0)), []) := by
    simp only [stepLog, classifyStep, singleAnswerEvalMachine, initCfg, appendBuf]
    rw [show (fun _ : Fin 5 => (⟨0, hpos⟩ : Fin _)) = mkRegFile hpos (fun _ => 0) from hinit0]
    rw [setReg_mkRegFile]
  have hi1 : stepLog none emptyOracle singleAnswerEvalMachine w
      ((⟨1, by show 1 < 9; omega⟩, mkRegFile hpos (fun j => if j = 2 then 1 else 0)), []) =
      .inr ((⟨2, by show 2 < 9; omega⟩, mkR 0 0 0), []) := by
    simp only [stepLog, classifyStep, singleAnswerEvalMachine, appendBuf, setReg_mkRegFile]
    refine congrArg Sum.inr (Prod.ext (Prod.ext rfl ?_) rfl)
    funext r; apply Fin.ext; fin_cases r <;> rfl
  have hs5 : stepLog none emptyOracle singleAnswerEvalMachine w
      ((⟨5, by show 5 < 9; omega⟩, mkR x.length 0 0), []) =
      .inr ((⟨6, by show 6 < 9; omega⟩, mkR (2 * x.length) 0 0), []) := by
    simp only [stepLog, classifyStep, singleAnswerEvalMachine, appendBuf, evalRegOp]
    have h0 : (mkR x.length 0 0 ⟨0, by omega⟩).val = x.length := by
      simp [mkR, mkRegFile, Nat.mod_eq_of_lt hB_len]
    have h3 : (mkR x.length 0 0 ⟨3, by omega⟩).val = 2 := by
      simp [mkR, mkRegFile, Nat.mod_eq_of_lt hB_two]
    rw [h0, h3, setReg_mkRegFile]
    refine congrArg Sum.inr (Prod.ext (Prod.ext rfl ?_) rfl)
    funext r; apply Fin.ext; fin_cases r <;> simp [mkR, mkRegFile, Nat.mul_comm]
  have hs6 : stepLog none emptyOracle singleAnswerEvalMachine w
      ((⟨6, by show 6 < 9; omega⟩, mkR (2 * x.length) 0 0), []) =
      .inr ((⟨7, by show 7 < 9; omega⟩, mkR (2 * x.length + 1) 0 0), []) := by
    simp only [stepLog, classifyStep, singleAnswerEvalMachine, appendBuf, evalRegOp]
    have h0 : (mkR (2 * x.length) 0 0 ⟨0, by omega⟩).val = 2 * x.length := by
      simp [mkR, mkRegFile, Nat.mod_eq_of_lt hB_2len]
    have h2 : (mkR (2 * x.length) 0 0 ⟨2, by omega⟩).val = 1 := by
      simp [mkR, mkRegFile, Nat.mod_eq_of_lt hB_one]
    rw [h0, h2, setReg_mkRegFile]
    refine congrArg Sum.inr (Prod.ext (Prod.ext rfl ?_) rfl)
    funext r; apply Fin.ext; fin_cases r <;> rfl
  have hs7 : stepLog none emptyOracle singleAnswerEvalMachine w
      ((⟨7, by show 7 < 9; omega⟩, mkR (2 * x.length + 1) 0 0), []) =
      .inr ((⟨8, by show 8 < 9; omega⟩, mkR (2 * x.length + 1) 0 (if ans then 1 else 0)), []) := by
    simp only [stepLog, classifyStep, singleAnswerEvalMachine, appendBuf]
    have h0 : (mkR (2 * x.length + 1) 0 0 ⟨0, by omega⟩).val = 2 * x.length + 1 := by
      simp [mkR, mkRegFile, Nat.mod_eq_of_lt hB_2len1]
    rw [h0, hw_ans, setReg_mkRegFile]
    refine congrArg Sum.inr (Prod.ext (Prod.ext rfl ?_) rfl)
    funext r; apply Fin.ext; fin_cases r <;> cases ans <;> rfl
  have hh : stepLog none emptyOracle singleAnswerEvalMachine w
      ((⟨8, by show 8 < 9; omega⟩, mkR (2 * x.length + 1) 0 (if ans then 1 else 0)), []) = .inl ans := by
    cases ans <;> simp [stepLog, classifyStep, singleAnswerEvalMachine, mkR, mkRegFile,
      Nat.mod_eq_of_lt hB_one]
  have hscan0 := hscan x.length 0 (le_refl _)
  simp only [Nat.sub_self] at hscan0
  have hreach := reachesLog_trans (.step hi0 (.step hi1 hscan0))
    (.step hs5 (.step hs6 (.step hs7 (.refl _))))
  exact (runDecider_of_reaches_halt hqf w hreach hh).1

/-- Monotonicity of `RedBttL` in the query count bound `k`. -/
theorem redBttL_mono {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) {A B : Word → Bool}
    (h : RedBttL k₁ A B) : RedBttL k₂ A B := by
  obtain ⟨M_gen, M_eval, h1, h2, hall⟩ := h
  refine ⟨M_gen, M_eval, h1, h2, fun x => ?_⟩
  obtain ⟨raw, hraw, hlen, heval⟩ := hall x
  exact ⟨raw, hraw, le_trans hlen hk, heval⟩

/-- Every bounded logspace truth-table reduction is a logspace truth-table reduction
(`≤_{k-tt}^L ⊆ ≤_{tt}^L`). -/
theorem redBttL_to_redTTL {k : Nat} {A B : Word → Bool} (h : RedBttL k A B) : RedTTL A B := by
  obtain ⟨M_gen, M_eval, h1, h2, hall⟩ := h
  refine ⟨M_gen, M_eval, h1, h2, fun x => ?_⟩
  obtain ⟨raw, hraw, _, heval⟩ := hall x
  exact ⟨raw, hraw, heval⟩

/-- Every `RedManyOneL` reduction lifts to a `1`-query logspace truth-table reduction
(`≤_m^L ⊆ ≤_{1-tt}^L`). -/
theorem redManyOneL_to_redBttL_one {A B : Word → Bool} (h : RedManyOneL A B) :
    RedBttL 1 A B := by
  obtain ⟨f, ⟨M, hqf, hf⟩, hAB⟩ := h
  have hqf_eval : singleAnswerEvalMachine.IsQueryFree := by
    intro q r n heq; unfold singleAnswerEvalMachine at heq; fin_cases q <;> cases heq
  refine ⟨frameSingleQueryMachine M, singleAnswerEvalMachine,
    frameSingleQueryMachine_isQueryFree hqf, hqf_eval, fun x => ?_⟩
  have hdec : decodeWordList (encodeStreamWord (f x)) = [f x] := by
    simpa [encodeWordList] using decodeWordList_encodeWordList [f x]
  refine ⟨encodeStreamWord (f x), frameSingleQueryMachine_transducer hqf x (hf x),
    by simp [hdec], ?_⟩
  rw [hAB x, hdec]
  simpa using singleAnswerEvalMachine_correct x (B (f x))

/-- Three-state DFA tracker classifying the write-only oracle buffer for `singletonTrue`:
`0` = empty `[]`, `1` = `[true]`, `2` = any other word. -/
private def singletonBufTrack (buf : Word) : Fin 3 :=
  match buf with
  | [] => ⟨0, by decide⟩
  | [true] => ⟨1, by decide⟩
  | _ => ⟨2, by decide⟩

private def singletonBufStep (st : Fin 3) (b : Bool) : Fin 3 :=
  if st.val = 0 && b then ⟨1, by decide⟩ else ⟨2, by decide⟩

private theorem singletonBufTrack_append (buf : Word) (b : Bool) :
    singletonBufTrack (buf ++ [b]) = singletonBufStep (singletonBufTrack buf) b := by
  cases buf with
  | nil => cases b <;> rfl
  | cons a as =>
    cases a <;> cases as <;> cases b <;> rfl

/-- Explicit equivalence `Fin 3 × Fin Q ≃ Fin (3 * Q)` without extra Mathlib imports. -/
private def triFinEquiv {Q : Nat} (hQ : 0 < Q) : Fin 3 × Fin Q ≃ Fin (3 * Q) where
  toFun p := ⟨p.1.val * Q + p.2.val, by
    have h1 : p.1.val < 3 := p.1.isLt
    have h2 : p.2.val < Q := p.2.isLt
    nlinarith⟩
  invFun c := (⟨c.val / Q, (Nat.div_lt_iff_lt_mul hQ).mpr (by simpa [Nat.mul_comm] using c.isLt)⟩,
    ⟨c.val % Q, Nat.mod_lt c.val hQ⟩)
  left_inv p := by
    apply Prod.ext <;> apply Fin.ext
    · change (p.1.val * Q + p.2.val) / Q = p.1.val
      rw [Nat.mul_comm p.1.val Q, Nat.mul_add_div hQ, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · change (p.1.val * Q + p.2.val) % Q = p.2.val
      rw [Nat.mul_comm p.1.val Q, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv c := by
    apply Fin.ext
    simpa [Nat.mul_comm] using Nat.div_add_mod c.val Q

/-- Compiles any `LLOracleMachine` querying `singletonTrue` into a query-free `LogMachine` with
the exact same registers `(R, d, b)` and `3 * M.Q` finite control states. -/
def elimSingletonTrueMachine (M : LLOracleMachine) : LogMachine :=
  LogMachine.ofEquiv (Nat.mul_pos (by decide) M.hQ) M.hR M.d M.b (triFinEquiv M.hQ)
    (⟨0, by decide⟩, M.init) fun ⟨t, q⟩ =>
      match M.step q with
      | .halt r => .halt r
      | .loadConst r v next => .loadConst r v (t, next)
      | .loadLen r next => .loadLen r (t, next)
      | .readInput rD rI next => .readInput rD rI (t, next)
      | .binOp op rD rA rB next => .binOp op rD rA rB (t, next)
      | .branchZero r z nz => .branchZero r (t, z) (t, nz)
      | .branchLt rA rB l g => .branchLt rA rB (t, l) (t, g)
      | .emitConst bit next =>
        .branchZero ⟨0, M.hR⟩ (singletonBufStep t bit, next) (singletonBufStep t bit, next)
      | .emitBit r next =>
        if t.val = 0 then .branchZero r (⟨2, by decide⟩, next) (⟨1, by decide⟩, next)
        else .branchZero r (⟨2, by decide⟩, next) (⟨2, by decide⟩, next)
      | .queryOracle rD next =>
        .loadConst rD (if t.val = 1 then 1 else 0) (⟨0, by decide⟩, next)

private theorem elimSingletonTrueMachine_step (M : LLOracleMachine) (t : Fin 3) (q : Fin M.Q) :
    (elimSingletonTrueMachine M).step (triFinEquiv M.hQ (t, q)) =
      (match M.step q with
      | .halt r => (LogInstrS.halt r : LogInstrS (Fin 3 × Fin M.Q) M.R)
      | .loadConst r v next => .loadConst r v (t, next)
      | .loadLen r next => .loadLen r (t, next)
      | .readInput rD rI next => .readInput rD rI (t, next)
      | .binOp op rD rA rB next => .binOp op rD rA rB (t, next)
      | .branchZero r z nz => .branchZero r (t, z) (t, nz)
      | .branchLt rA rB l g => .branchLt rA rB (t, l) (t, g)
      | .emitConst bit next =>
        .branchZero ⟨0, M.hR⟩ (singletonBufStep t bit, next) (singletonBufStep t bit, next)
      | .emitBit r next =>
        if t.val = 0 then .branchZero r (⟨2, by decide⟩, next) (⟨1, by decide⟩, next)
        else .branchZero r (⟨2, by decide⟩, next) (⟨2, by decide⟩, next)
      | .queryOracle rD next =>
        .loadConst rD (if t.val = 1 then 1 else 0) (⟨0, by decide⟩, next)).mapState
        (triFinEquiv M.hQ) := by
  unfold elimSingletonTrueMachine
  exact LogMachine.ofEquiv_step _ _ _ _ _ _ _ (t, q)

private theorem elimSingletonTrueMachine_isQueryFree (M : LLOracleMachine) :
    (elimSingletonTrueMachine M).IsQueryFree := by
  intro q r n hs
  have hq : q = triFinEquiv M.hQ ((triFinEquiv M.hQ).symm q) :=
    ((triFinEquiv M.hQ).apply_symm_apply q).symm
  rcases hsym : (triFinEquiv M.hQ).symm q with ⟨t, qM⟩
  rw [hsym] at hq
  rw [hq, elimSingletonTrueMachine_step] at hs
  cases hm : M.step qM <;> simp only [hm, LogInstrS.mapState] at hs
  · cases hs
  · cases hs
  · cases hs
  · cases hs
  · cases hs
  · cases hs
  · cases hs
  · split_ifs at hs
  · cases hs
  · cases hs

/-- **Trivial-Oracle Elimination:** any language Ladner–Lynch logspace Turing-reducible to
`singletonTrue` lies in `InL`. -/
theorem redTuringLLL_singletonTrue_inL {A : Word → Bool} (h : RedTuringLLL A singletonTrue) :
    InL A := by
  obtain ⟨M, hM⟩ := h
  let E := elimSingletonTrueMachine M
  have hqf : E.IsQueryFree := elimSingletonTrueMachine_isQueryFree M
  refine ⟨E, hqf, fun x => ?_⟩
  have hx := hM x
  unfold runLL at hx
  cases hr : runStepsLL singletonTrue M x (cfgCount M x.length * cfgCount M x.length)
      (initCfg M x.length, []) with
  | none => simp [hr] at hx
  | some p =>
    rcases p with ⟨ans, out⟩
    simp only [hr, Option.map_some, Option.some.injEq] at hx
    have hsim : ∀ (k : Nat) (cfg : LogCfg M x.length) (buf : Word),
        runStepsLL singletonTrue M x k (cfg, buf) = some (ans, out) →
        ∃ s : LogState E x.length,
          ReachesLog none emptyOracle E x
            ((triFinEquiv M.hQ (singletonBufTrack buf, cfg.1), cfg.2), []) s ∧
          stepLog none emptyOracle E x s = .inl ans := by
      intro k
      induction k with
      | zero => intro _ _ hk; simp [runStepsLog] at hk
      | succ k ih =>
        intro cfg buf hk
        simp only [runStepsLog, stepLog, classifyStep] at hk
        cases hs : M.step cfg.1 with
        | halt r =>
          simp only [hs, Option.some.injEq, Prod.mk.injEq] at hk
          refine ⟨_, .refl _, ?_⟩
          simp [stepLog, classifyStep, E, elimSingletonTrueMachine_step, hs, LogInstrS.mapState,
            hk.1]
        | loadConst r v next =>
          simp only [hs, appendBuf] at hk
          obtain ⟨s, hr', hh'⟩ := ih _ buf hk
          refine ⟨s, .step ?_ hr', hh'⟩
          simp only [stepLog, classifyStep, E, elimSingletonTrueMachine_step, hs,
            LogInstrS.mapState, appendBuf]; rfl
        | loadLen r next =>
          simp only [hs, appendBuf] at hk
          obtain ⟨s, hr', hh'⟩ := ih _ buf hk
          refine ⟨s, .step ?_ hr', hh'⟩
          simp only [stepLog, classifyStep, E, elimSingletonTrueMachine_step, hs,
            LogInstrS.mapState, appendBuf]; rfl
        | readInput rD rI next =>
          simp only [hs, appendBuf] at hk
          obtain ⟨s, hr', hh'⟩ := ih _ buf hk
          refine ⟨s, .step ?_ hr', hh'⟩
          simp only [stepLog, classifyStep, E, elimSingletonTrueMachine_step, hs,
            LogInstrS.mapState, appendBuf]; rfl
        | binOp op rD rA rB next =>
          simp only [hs, appendBuf] at hk
          obtain ⟨s, hr', hh'⟩ := ih _ buf hk
          refine ⟨s, .step ?_ hr', hh'⟩
          simp only [stepLog, classifyStep, E, elimSingletonTrueMachine_step, hs,
            LogInstrS.mapState, appendBuf]; rfl
        | branchZero r z nz =>
          simp only [hs, appendBuf] at hk
          obtain ⟨s, hr', hh'⟩ := ih _ buf hk
          refine ⟨s, .step ?_ hr', hh'⟩
          by_cases hz : (cfg.2 r).val = 0 <;>
            simp [stepLog, classifyStep, E, elimSingletonTrueMachine_step, hs, LogInstrS.mapState,
              hz, appendBuf]
        | branchLt rA rB l g =>
          simp only [hs, appendBuf] at hk
          obtain ⟨s, hr', hh'⟩ := ih _ buf hk
          refine ⟨s, .step ?_ hr', hh'⟩
          by_cases hlt : (cfg.2 rA).val < (cfg.2 rB).val <;>
            simp [stepLog, classifyStep, E, elimSingletonTrueMachine_step, hs, LogInstrS.mapState,
              hlt, appendBuf]
        | emitConst bit next =>
          simp only [hs, appendBuf] at hk
          obtain ⟨s, hr', hh'⟩ := ih (next, cfg.2) (buf ++ [bit]) hk
          rw [singletonBufTrack_append] at hr'
          refine ⟨s, .step ?_ hr', hh'⟩
          simp only [stepLog, classifyStep, E, elimSingletonTrueMachine_step, hs,
            LogInstrS.mapState, appendBuf]
          by_cases hz : (cfg.2 ⟨0, M.hR⟩).val = 0 <;> simp [hz]
        | emitBit r next =>
          simp only [hs, appendBuf] at hk
          obtain ⟨s, hr', hh'⟩ := ih (next, cfg.2) (buf ++ [decide ((cfg.2 r).val ≠ 0)]) hk
          rw [singletonBufTrack_append] at hr'
          refine ⟨s, .step ?_ hr', hh'⟩
          unfold stepLog classifyStep
          simp only [E, elimSingletonTrueMachine_step, hs, appendBuf]
          by_cases ht0 : (singletonBufTrack buf).val = 0
          · by_cases hz : (cfg.2 r).val = 0 <;>
              simp [ht0, hz, singletonBufStep, LogInstrS.mapState]
          · simp only [ht0, ↓reduceIte, singletonBufStep, LogInstrS.mapState]
            by_cases hz : (cfg.2 r).val = 0 <;> simp [hz]
        | queryOracle rD next =>
          simp only [hs] at hk
          have hst : singletonTrue buf = decide ((singletonBufTrack buf).val = 1) := by
            cases buf with
            | nil => rfl
            | cons a as => cases a <;> cases as <;> rfl
          have hval : (if (singletonBufTrack buf).val = 1 then 1 else 0) =
              if singletonTrue buf then 1 else 0 := by rw [hst]; split_ifs <;> simp_all
          obtain ⟨s, hr', hh'⟩ := ih _ [] hk
          have hst_step : stepLog none emptyOracle E x
              (((triFinEquiv M.hQ (singletonBufTrack buf, cfg.1)), cfg.2), []) =
              .inr (((triFinEquiv M.hQ (⟨0, by decide⟩, next)),
                setReg (regCap_pos M.d M.b x.length) cfg.2 rD
                  (if singletonTrue buf then 1 else 0)), []) := by
            simp only [stepLog, classifyStep, E, elimSingletonTrueMachine_step, hs,
              LogInstrS.mapState, appendBuf, hval]
          have hr'' : ReachesLog none emptyOracle E x
              (((triFinEquiv M.hQ (⟨0, by decide⟩, next)),
                setReg (regCap_pos M.d M.b x.length) cfg.2 rD
                  (if singletonTrue buf then 1 else 0)), []) s := by
            cases hsb : singletonTrue buf
            · simp only [hsb, Bool.false_eq_true, ↓reduceIte, singletonBufTrack] at hr' ⊢
              exact hr'
            · simp only [hsb, ↓reduceIte, singletonBufTrack] at hr' ⊢
              exact hr'
          exact ⟨s, .step hst_step hr'', hh'⟩
    obtain ⟨s, hrs, hhs⟩ := hsim _ (initCfg M x.length) [] hr
    rw [← hx]
    exact (runDecider_of_reaches_halt hqf x hrs hhs).1

/-! ## Section 4: Concrete Countable Uniform Charged Programs (`BSTProg`) and Polynomial/Exponential Classes -/

/-- Unary pure word primitives for `BSTProg`. -/
inductive UnPrim : Type where
  -- Identity word map `x ↦ x`.
  | id
  -- First projection of `unpairWord x` (`[]` if malformed).
  | unpairFst
  -- Second projection of `unpairWord x` (`[]` if malformed).
  | unpairSnd
  -- Pairing validity test `boolToWord (unpairWord x).isSome`.
  | isPair
  -- Boolean negation `boolToWord (!wordToBool x)`.
  | notBool
  -- Canonical binary length `natBits x.length`.
  | lenBits
  -- Unary all-`true` word `List.replicate (bitsToNat x) true`.
  | onesOfNat
  -- All-`true` predicate `boolToWord (x.all (· = true))`.
  | isAllTrue
  -- First Cantor unpairing projection `natBits (Nat.unpair (bitsToNat x)).1`.
  | natUnpairFst
  -- Second Cantor unpairing projection `natBits (Nat.unpair (bitsToNat x)).2`.
  | natUnpairSnd
  -- Word-to-`Nat` encoding `natBits (wordToNat x)`.
  | wordToNatBits
  -- `Nat`-to-word decoding `natToWord (bitsToNat x)`.
  | natBitsToWord
  deriving DecidableEq

/-- Exact semantics of `UnPrim`. -/
def evalUnPrim : UnPrim → Word → Word
  | .id, x => x
  | .unpairFst, x => (unpairWord x).map Prod.fst |>.getD []
  | .unpairSnd, x => (unpairWord x).map Prod.snd |>.getD []
  | .isPair, x => boolToWord (unpairWord x).isSome
  | .notBool, x => boolToWord (!wordToBool x)
  | .lenBits, x => natBits x.length
  | .onesOfNat, x => List.replicate (bitsToNat x) true
  | .isAllTrue, x => boolToWord (x.all (· = true))
  | .natUnpairFst, x => natBits (Nat.unpair (bitsToNat x)).1
  | .natUnpairSnd, x => natBits (Nat.unpair (bitsToNat x)).2
  | .wordToNatBits, x => natBits (wordToNat x)
  | .natBitsToWord, x => natToWord (bitsToNat x)

/-- Encodes `UnPrim` as a natural number. -/
def encodeUnPrim : UnPrim → Nat
  | .id => 0 | .unpairFst => 1 | .unpairSnd => 2 | .isPair => 3
  | .notBool => 4 | .lenBits => 5 | .onesOfNat => 6 | .isAllTrue => 7
  | .natUnpairFst => 8 | .natUnpairSnd => 9 | .wordToNatBits => 10 | .natBitsToWord => 11

/-- Decodes a natural number into `UnPrim`. -/
def decodeUnPrim : Nat → UnPrim
  | 0 => .id | 1 => .unpairFst | 2 => .unpairSnd | 3 => .isPair
  | 4 => .notBool | 5 => .lenBits | 6 => .onesOfNat | 7 => .isAllTrue
  | 8 => .natUnpairFst | 9 => .natUnpairSnd | 10 => .wordToNatBits | _ => .natBitsToWord

/-- Round-trip identity `decodeUnPrim (encodeUnPrim op) = op`. -/
@[simp] theorem decodeUnPrim_encodeUnPrim (op : UnPrim) : decodeUnPrim (encodeUnPrim op) = op := by
  cases op <;> rfl

/-- Binary pure word primitives for `BSTProg`. -/
inductive BinPrim : Type where
  -- Prefix-free pairing `pairWord a b`.
  | pair
  -- Word concatenation `a ++ b`.
  | append
  -- Exact word equality test `boolToWord (decide (a = b))`.
  | eqWord
  -- Arithmetic/bitwise operation `natBits (evalRegOp op (bitsToNat a) (bitsToNat b))`.
  | natOp (op : RegOp)
  -- Strict integer comparison `boolToWord (decide (bitsToNat a < bitsToNat b))`.
  | natLt
  -- Bit lookup `boolToWord ((listGet? a (bitsToNat b)).getD false)`.
  | getBit
  -- Prefix test `boolToWord (decide (a <+: b))`.
  | isPrefix
  -- Cantor pairing `natBits (Nat.pair (bitsToNat a) (bitsToNat b))`.
  | natPair
  -- Fixed-width binary encoding `toFixedBits (bitsToNat a) (bitsToNat b)`.
  | toFixedBits
  -- 2-bit-framed stream encoding of a single word `encodeStreamWord a`.
  | frameWord
  deriving DecidableEq

/-- Exact semantics of `BinPrim`. -/
def evalBinPrim : BinPrim → Word → Word → Word
  | .pair, a, b => pairWord a b
  | .append, a, b => a ++ b
  | .eqWord, a, b => boolToWord (decide (a = b))
  | .natOp op, a, b => natBits (evalRegOp op (bitsToNat a) (bitsToNat b))
  | .natLt, a, b => boolToWord (decide (bitsToNat a < bitsToNat b))
  | .getBit, a, b => boolToWord ((listGet? a (bitsToNat b)).getD false)
  | .isPrefix, a, b => boolToWord (decide (a <+: b))
  | .natPair, a, b => natBits (Nat.pair (bitsToNat a) (bitsToNat b))
  | .toFixedBits, a, b => toFixedBits (bitsToNat a) (bitsToNat b)
  | .frameWord, a, _ => encodeStreamWord a

/-- Encodes `BinPrim` as a natural number. -/
def encodeBinPrim : BinPrim → Nat
  | .pair => Nat.pair 0 0 | .append => Nat.pair 1 0 | .eqWord => Nat.pair 2 0
  | .natOp op => Nat.pair 3 (encodeRegOp op) | .natLt => Nat.pair 4 0
  | .getBit => Nat.pair 5 0 | .isPrefix => Nat.pair 6 0 | .natPair => Nat.pair 7 0
  | .toFixedBits => Nat.pair 8 0 | .frameWord => Nat.pair 9 0

/-- Decodes a natural number into `BinPrim`. -/
def decodeBinPrim (n : Nat) : BinPrim :=
  match (Nat.unpair n).1 with
  | 0 => .pair | 1 => .append | 2 => .eqWord | 3 => .natOp (decodeRegOp (Nat.unpair n).2)
  | 4 => .natLt | 5 => .getBit | 6 => .isPrefix | 7 => .natPair
  | 8 => .toFixedBits | _ => .frameWord

/-- Round-trip identity `decodeBinPrim (encodeBinPrim op) = op`. -/
@[simp] theorem decodeBinPrim_encodeBinPrim (op : BinPrim) :
    decodeBinPrim (encodeBinPrim op) = op := by
  cases op <;> simp [encodeBinPrim, decodeBinPrim]

/-- Concrete countable calculus of uniform, explicitly fuel-charged oracle word programs.
Non-oracle classes (`InP`, `InFP`, `InNP`, `InEXP`, `RedManyOneP`, `RedTTP`) evaluate programs
against `emptyOracle`; only `RedTuringP` supplies a live oracle `B`. -/
inductive BSTProg : Type where
  -- Emit constant word `w`.
  | const (w : Word)
  -- Oracle query `x ↦ boolToWord (O x)`.
  | query
  -- Apply unary primitive `op` to `x`.
  | unOp (op : UnPrim)
  -- Apply binary primitive `op` to `(P₁ x, P₂ x)`.
  | binOp (op : BinPrim) (P₁ P₂ : BSTProg)
  -- Sequential composition `x ↦ P₂ (P₁ x)`.
  | comp (P₂ P₁ : BSTProg)
  -- Conditional branch on `wordToBool (Pt x)`.
  | cond (Pt P₁ P₂ : BSTProg)
  -- Bounded loop over `i = 0 .. bitsToNat (Pc x) - 1` updating accumulator via `Ps`.
  | foldRange (Pc Pi Ps : BSTProg)
  -- Maps `fun q => wordToBool (P (pairWord ctx q))` across `decodeWordList raw`.
  | mapWordList (P : BSTProg)
  -- Simulates a query-free `LogMachine` as decider (`false`) or transducer (`true`).
  | runLog (M : LogMachine) (isTransducer : Bool)
  -- Emits the 2-bit-framed query list `encodeWordList (llQueries M x)` of an `LLOracleMachine`.
  | runLLQueries (M : LLOracleMachine)
  -- Evaluates `llEvalTT M x ans` on `pairWord x ans`.
  | runLLEvalTT (M : LLOracleMachine)
  -- Simulates `rstEvalMacro` on `M` answering oracle queries via `Po`.
  | runRSTWith (M : RSTOracleMachine) (Po : BSTProg)
  -- Universal pure bounded evaluator on `pairWord code (pairWord budgetBits inp)`.
  | evalUnivPure

/-- Countable self-encoding `encodeProg : BSTProg → Nat` (shifted by `+ 1`). -/
def encodeProg : BSTProg → Nat
  | .const w => Nat.pair 0 (wordToNat w) + 1
  | .query => Nat.pair 1 0 + 1
  | .unOp op => Nat.pair 2 (encodeUnPrim op) + 1
  | .binOp op P₁ P₂ =>
    Nat.pair 3 (Nat.pair (encodeBinPrim op) (Nat.pair (encodeProg P₁) (encodeProg P₂))) + 1
  | .comp P₂ P₁ => Nat.pair 4 (Nat.pair (encodeProg P₂) (encodeProg P₁)) + 1
  | .cond Pt P₁ P₂ =>
    Nat.pair 5 (Nat.pair (encodeProg Pt) (Nat.pair (encodeProg P₁) (encodeProg P₂))) + 1
  | .foldRange Pc Pi Ps =>
    Nat.pair 6 (Nat.pair (encodeProg Pc) (Nat.pair (encodeProg Pi) (encodeProg Ps))) + 1
  | .mapWordList P => Nat.pair 7 (encodeProg P) + 1
  | .runLog M isT => Nat.pair 8 (Nat.pair (encodeLogMachine M) (if isT then 1 else 0)) + 1
  | .runLLQueries M => Nat.pair 9 (encodeLogMachine M) + 1
  | .runLLEvalTT M => Nat.pair 10 (encodeLogMachine M) + 1
  | .runRSTWith M Po => Nat.pair 11 (Nat.pair (encodeRST M) (encodeProg Po)) + 1
  | .evalUnivPure => Nat.pair 12 0 + 1

/-- Surjective decoder from `Nat` back to `BSTProg`. -/
def decodeProg : Nat → BSTProg
  | 0 => .unOp .id
  | n + 1 =>
    match (Nat.unpair n).1 with
    | 0 => .const (natToWord (Nat.unpair n).2)
    | 1 => .query
    | 2 => .unOp (decodeUnPrim (Nat.unpair n).2)
    | 3 => .binOp (decodeBinPrim (Nat.unpair (Nat.unpair n).2).1)
        (decodeProg (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1)
        (decodeProg (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2)
    | 4 => .comp (decodeProg (Nat.unpair (Nat.unpair n).2).1)
        (decodeProg (Nat.unpair (Nat.unpair n).2).2)
    | 5 => .cond (decodeProg (Nat.unpair (Nat.unpair n).2).1)
        (decodeProg (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1)
        (decodeProg (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2)
    | 6 => .foldRange (decodeProg (Nat.unpair (Nat.unpair n).2).1)
        (decodeProg (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1)
        (decodeProg (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2)
    | 7 => .mapWordList (decodeProg (Nat.unpair n).2)
    | 8 => .runLog (decodeLogMachine (Nat.unpair (Nat.unpair n).2).1)
        (decide ((Nat.unpair (Nat.unpair n).2).2 ≠ 0))
    | 9 => .runLLQueries (decodeLogMachine (Nat.unpair n).2)
    | 10 => .runLLEvalTT (decodeLogMachine (Nat.unpair n).2)
    | 11 => .runRSTWith (decodeRST (Nat.unpair (Nat.unpair n).2).1)
        (decodeProg (Nat.unpair (Nat.unpair n).2).2)
    | _ => .evalUnivPure
termination_by n => n
decreasing_by
  all_goals
    have hb : (Nat.unpair n).2 < n + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le n)
    have h1 : (Nat.unpair (Nat.unpair n).2).1 < n + 1 :=
      lt_of_le_of_lt (Nat.unpair_left_le _) hb
    have h2 : (Nat.unpair (Nat.unpair n).2).2 < n + 1 :=
      lt_of_le_of_lt (Nat.unpair_right_le _) hb
    have h21 : (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1 < n + 1 :=
      lt_of_le_of_lt (Nat.unpair_left_le _) h2
    have h22 : (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2 < n + 1 :=
      lt_of_le_of_lt (Nat.unpair_right_le _) h2
    assumption

/-- Exact self-encoding round-trip: `decodeProg (encodeProg P) = P`. -/
@[simp] theorem decodeProg_encodeProg (P : BSTProg) : decodeProg (encodeProg P) = P := by
  induction P with
  | runLog M isT =>
    cases isT <;>
      (simp only [encodeProg]; rw [decodeProg]; simp [decodeLogMachine_encodeLogMachine])
  | _ => simp only [encodeProg]; rw [decodeProg]; simp_all [decodeLogMachine_encodeLogMachine]

/-- Replaces every `.query` node with `.const []` so the program is oracle-independent with
identical semantics to `evalProg emptyOracle`. -/
def BSTProg.stripQueries : BSTProg → BSTProg
  | .query => .const []
  | .const w => .const w
  | .unOp op => .unOp op
  | .binOp op P₁ P₂ => .binOp op P₁.stripQueries P₂.stripQueries
  | .comp P₂ P₁ => .comp P₂.stripQueries P₁.stripQueries
  | .cond Pt P₁ P₂ => .cond Pt.stripQueries P₁.stripQueries P₂.stripQueries
  | .foldRange Pc Pi Ps => .foldRange Pc.stripQueries Pi.stripQueries Ps.stripQueries
  | .mapWordList P => .mapWordList P.stripQueries
  | .runLog M isT => .runLog M isT
  | .runLLQueries M => .runLLQueries M
  | .runLLEvalTT M => .runLLEvalTT M
  | .runRSTWith M Po => .runRSTWith M Po.stripQueries
  | .evalUnivPure => .evalUnivPure

/-- Auxiliary fuel-charged bounded loop helper for `BSTProg.foldRange`. -/
def evalFoldAux (x : Word) (Pstep : BSTProg) (fuelMax : Nat)
    (go : (f : Nat) → f ≤ fuelMax → BSTProg → Word → Option (Word × Nat)) :
    Nat → Nat → Word → (rem : Nat) → rem ≤ fuelMax → Option (Word × Nat)
  | 0, _, acc, _, _ => some (acc, 0)
  | k + 1, idx, acc, rem, hrem =>
    match go rem hrem Pstep (pairWord (pairWord x (natBits idx)) acc) with
    | none => none
    | some (acc', u1) =>
      let stepCost := u1 + acc'.length + 1
      if hle : stepCost ≤ rem then
        match evalFoldAux x Pstep fuelMax go k (idx + 1) acc' (rem - stepCost) (by omega) with
        | none => none
        | some (res, uRest) => some (res, stepCost + uRest)
      else none

/-- Auxiliary fuel-charged list-mapping helper for `BSTProg.mapWordList`. -/
def evalMapAux (ctx : Word) (P : BSTProg) (fuelMax : Nat)
    (go : (f : Nat) → f ≤ fuelMax → BSTProg → Word → Option (Word × Nat)) :
    List Word → (rem : Nat) → rem ≤ fuelMax → Option (Word × Nat)
  | [], _, _ => some ([], 0)
  | q :: qs, rem, hrem =>
    match go rem hrem P (pairWord ctx q) with
    | none => none
    | some (ansW, u1) =>
      let stepCost := u1 + 1
      if hle : stepCost ≤ rem then
        match evalMapAux ctx P fuelMax go qs (rem - stepCost) (by omega) with
        | none => none
        | some (rest, uRest) => some (wordToBool ansW :: rest, stepCost + uRest)
      else none

/-- Auxiliary fuel-charged RST oracle-simulation loop helper for `BSTProg.runRSTWith`. -/
def evalRSTLoopAux (M : RSTOracleMachine) (x : Word) (Po : BSTProg) (fuelMax : Nat)
    (go : (f : Nat) → f ≤ fuelMax → BSTProg → Word → Option (Word × Nat)) :
    Nat → Fin (cfgCount M.base x.length) → (rem : Nat) → rem ≤ fuelMax → Option (Word × Nat)
  | 0, _, _, _ => some (boolToWord false, 0)
  | k + 1, c, rem, hrem =>
    match traceFromRST M x c with
    | .halt ans => some (boolToWord ans, 0)
    | .loop => some (boolToWord false, 0)
    | .query q cY cN =>
      match go rem hrem Po q with
      | none => none
      | some (ansW, u1) =>
        let stepCost := u1 + 1
        if hle : stepCost ≤ rem then
          match evalRSTLoopAux M x Po fuelMax go k (if wordToBool ansW then cY else cN)
              (rem - stepCost) (by omega) with
          | none => none
          | some (res, uRest) => some (res, stepCost + uRest)
        else none

/-- Uniform, deterministic, strictly fuel-charged operational semantics of `BSTProg`.
Returns `some (out, used)` with `used ≤ fuel` and `out.length ≤ x.length + used`. -/
def evalProg (O : Word → Bool) (P : BSTProg) (fuel : Nat) (x : Word) : Option (Word × Nat) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match P with
    | .const w => if w.length + 1 ≤ f + 1 then some (w, w.length + 1) else none
    | .query => some (boolToWord (O x), 1)
    | .unOp op =>
      let out := evalUnPrim op x
      if out.length + 1 ≤ f + 1 then some (out, out.length + 1) else none
    | .binOp op P₁ P₂ =>
      match evalProg O P₁ f x with
      | none => none
      | some (y₁, u₁) =>
        if h1 : u₁ ≤ f then
          match evalProg O P₂ (f - u₁) x with
          | none => none
          | some (y₂, u₂) =>
            let out := evalBinPrim op y₁ y₂
            let cost := u₁ + u₂ + out.length + 1
            if cost ≤ f + 1 then some (out, cost) else none
        else none
    | .comp P₂ P₁ =>
      match evalProg O P₁ f x with
      | none => none
      | some (y₁, u₁) =>
        if h1 : u₁ ≤ f then
          match evalProg O P₂ (f - u₁) y₁ with
          | none => none
          | some (y₂, u₂) => some (y₂, u₁ + u₂ + 1)
        else none
    | .cond Pt P₁ P₂ =>
      match evalProg O Pt f x with
      | none => none
      | some (yt, ut) =>
        if h1 : ut ≤ f then
          match evalProg O (if wordToBool yt then P₁ else P₂) (f - ut) x with
          | none => none
          | some (y, u) => some (y, ut + u + 1)
        else none
    | .foldRange Pc Pi Ps =>
      match evalProg O Pc f x with
      | none => none
      | some (yc, uc) =>
        if h1 : uc ≤ f then
          match evalProg O Pi (f - uc) x with
          | none => none
          | some (y0, u0) =>
            if h2 : uc + u0 ≤ f then
              match evalFoldAux x Ps f (fun f' _ Q inp => evalProg O Q f' inp)
                  (bitsToNat yc) 0 y0 (f - (uc + u0)) (by omega) with
              | none => none
              | some (res, uL) => some (res, uc + u0 + uL + 1)
            else none
        else none
    | .mapWordList Pm =>
      match unpairWord x with
      | none => some ([], 1)
      | some (ctx, raw) =>
        match evalMapAux ctx Pm f (fun f' _ Q inp => evalProg O Q f' inp)
            (decodeWordList raw) f (le_refl f) with
        | none => none
        | some (res, uL) => some (res, uL + 1)
    | .runLog M isT =>
      let cost := cfgCount M x.length + 1
      if cost ≤ f + 1 then
        if isT then (runTransducer M x).map (·, cost)
        else (runDecider M x).map (fun b => (boolToWord b, cost))
      else none
    | .runLLQueries M =>
      let N := cfgCount M x.length
      let cost := (N + 1) * (2 * N + 2)
      if cost ≤ f + 1 then some (encodeWordList (llQueries M x), cost) else none
    | .runLLEvalTT M =>
      match unpairWord x with
      | none => some ([], 1)
      | some (inp, ans) =>
        let N := cfgCount M inp.length
        let cost := (N + 1) * (N + 1)
        if cost ≤ f + 1 then some (boolToWord (llEvalTT M inp ans), cost) else none
    | .runRSTWith M Po =>
      let N := cfgCount M.base x.length
      let baseCost := N + 1
      if hbase : baseCost ≤ f + 1 then
        match evalRSTLoopAux M x Po f (fun f' _ Q inp => evalProg O Q f' inp)
            N (encodeCfg M.base x.length (initCfg M.base x.length))
            (f + 1 - baseCost) (by omega) with
        | none => none
        | some (res, uL) => some (res, baseCost + uL)
      else none
    | .evalUnivPure =>
      match unpairWord x with
      | none => some ([], 1)
      | some (codeW, rest) =>
        match unpairWord rest with
        | none => some ([], 1)
        | some (budW, inp) =>
          let bud := bitsToNat budW
          if hbud : bud ≤ f then
            match evalProg emptyOracle (decodeProg (bitsToNat codeW)) bud inp with
            | none => some ([], bud + 1)
            | some (res, _) => some (res, bud + 1)
          else none
termination_by fuel
decreasing_by all_goals omega

/-- Unfolding lemma for `evalProg` at `0` fuel. -/
@[simp] theorem evalProg_zero (O : Word → Bool) (P : BSTProg) (x : Word) :
    evalProg O P 0 x = none := by
  unfold evalProg; rfl

/-- Unfolding lemma for `evalProg` at successor fuel `f + 1`. -/
theorem evalProg_succ (O : Word → Bool) (P : BSTProg) (f : Nat) (x : Word) :
    evalProg O P (f + 1) x =
      match P with
      | .const w => if w.length + 1 ≤ f + 1 then some (w, w.length + 1) else none
      | .query => some (boolToWord (O x), 1)
      | .unOp op =>
        let out := evalUnPrim op x
        if out.length + 1 ≤ f + 1 then some (out, out.length + 1) else none
      | .binOp op P₁ P₂ =>
        match evalProg O P₁ f x with
        | none => none
        | some (y₁, u₁) =>
          if u₁ ≤ f then
            match evalProg O P₂ (f - u₁) x with
            | none => none
            | some (y₂, u₂) =>
              let out := evalBinPrim op y₁ y₂
              let cost := u₁ + u₂ + out.length + 1
              if cost ≤ f + 1 then some (out, cost) else none
          else none
      | .comp P₂ P₁ =>
        match evalProg O P₁ f x with
        | none => none
        | some (y₁, u₁) =>
          if u₁ ≤ f then
            match evalProg O P₂ (f - u₁) y₁ with
            | none => none
            | some (y₂, u₂) => some (y₂, u₁ + u₂ + 1)
          else none
      | .cond Pt P₁ P₂ =>
        match evalProg O Pt f x with
        | none => none
        | some (yt, ut) =>
          if ut ≤ f then
            match evalProg O (if wordToBool yt then P₁ else P₂) (f - ut) x with
            | none => none
            | some (y, u) => some (y, ut + u + 1)
          else none
      | .foldRange Pc Pi Ps =>
        match evalProg O Pc f x with
        | none => none
        | some (yc, uc) =>
          if uc ≤ f then
            match evalProg O Pi (f - uc) x with
            | none => none
            | some (y0, u0) =>
              if uc + u0 ≤ f then
                match evalFoldAux x Ps f (fun f' _ Q inp => evalProg O Q f' inp)
                    (bitsToNat yc) 0 y0 (f - (uc + u0)) (by omega) with
                | none => none
                | some (res, uL) => some (res, uc + u0 + uL + 1)
              else none
          else none
      | .mapWordList Pm =>
        match unpairWord x with
        | none => some ([], 1)
        | some (ctx, raw) =>
          match evalMapAux ctx Pm f (fun f' _ Q inp => evalProg O Q f' inp)
              (decodeWordList raw) f (le_refl f) with
          | none => none
          | some (res, uL) => some (res, uL + 1)
      | .runLog M isT =>
        let cost := cfgCount M x.length + 1
        if cost ≤ f + 1 then
          if isT then (runTransducer M x).map (·, cost)
          else (runDecider M x).map (fun b => (boolToWord b, cost))
        else none
      | .runLLQueries M =>
        let N := cfgCount M x.length
        let cost := (N + 1) * (2 * N + 2)
        if cost ≤ f + 1 then some (encodeWordList (llQueries M x), cost) else none
      | .runLLEvalTT M =>
        match unpairWord x with
        | none => some ([], 1)
        | some (inp, ans) =>
          let N := cfgCount M inp.length
          let cost := (N + 1) * (N + 1)
          if cost ≤ f + 1 then some (boolToWord (llEvalTT M inp ans), cost) else none
      | .runRSTWith M Po =>
        let N := cfgCount M.base x.length
        let baseCost := N + 1
        if baseCost ≤ f + 1 then
          match evalRSTLoopAux M x Po f (fun f' _ Q inp => evalProg O Q f' inp)
              N (encodeCfg M.base x.length (initCfg M.base x.length))
              (f + 1 - baseCost) (by omega) with
          | none => none
          | some (res, uL) => some (res, baseCost + uL)
        else none
      | .evalUnivPure =>
        match unpairWord x with
        | none => some ([], 1)
        | some (codeW, rest) =>
          match unpairWord rest with
          | none => some ([], 1)
          | some (budW, inp) =>
            let bud := bitsToNat budW
            if bud ≤ f then
              match evalProg emptyOracle (decodeProg (bitsToNat codeW)) bud inp with
              | none => some ([], bud + 1)
              | some (res, _) => some (res, bud + 1)
            else none := by
  conv_lhs => unfold evalProg
  rfl

private theorem evalFoldAux_props (x : Word) (Pstep : BSTProg) (fuelMax : Nat)
    (go : (f : Nat) → f ≤ fuelMax → BSTProg → Word → Option (Word × Nat)) :
    ∀ (k idx : Nat) (acc : Word) (rem : Nat) (hrem : rem ≤ fuelMax) (res : Word) (u : Nat),
      evalFoldAux x Pstep fuelMax go k idx acc rem hrem = some (res, u) →
      u ≤ rem ∧ res.length ≤ acc.length + u := by
  intro k; induction k with
  | zero =>
    intro _ acc _ _ res u h
    simp only [evalFoldAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨Nat.zero_le _, by omega⟩
  | succ k ih =>
    intro idx acc rem hrem res u h
    simp only [evalFoldAux] at h
    cases hg : go rem hrem Pstep (pairWord (pairWord x (natBits idx)) acc) with
    | none => simp [hg] at h
    | some p =>
      rcases p with ⟨acc', u1⟩; simp only [hg] at h
      split_ifs at h with hle
      · cases hr : evalFoldAux x Pstep fuelMax go k (idx + 1) acc'
            (rem - (u1 + acc'.length + 1)) (by omega) with
        | none => simp [hr] at h
        | some p2 =>
          rcases p2 with ⟨r2, u2⟩; simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have ⟨hu2, hl2⟩ := ih (idx + 1) acc' _ (by omega) r2 u2 hr
          exact ⟨by omega, by omega⟩

private theorem evalMapAux_props (ctx : Word) (P : BSTProg) (fuelMax : Nat)
    (go : (f : Nat) → f ≤ fuelMax → BSTProg → Word → Option (Word × Nat)) :
    ∀ (qs : List Word) (rem : Nat) (hrem : rem ≤ fuelMax) (res : Word) (u : Nat),
      evalMapAux ctx P fuelMax go qs rem hrem = some (res, u) →
      u ≤ rem ∧ res.length = qs.length := by
  intro qs; induction qs with
  | nil =>
    intro _ _ res u h; simp only [evalMapAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨Nat.zero_le _, rfl⟩
  | cons q qs ih =>
    intro rem hrem res u h; simp only [evalMapAux] at h
    cases hg : go rem hrem P (pairWord ctx q) with
    | none => simp [hg] at h
    | some p =>
      rcases p with ⟨ansW, u1⟩; simp only [hg] at h
      split_ifs at h with hle
      · cases hr : evalMapAux ctx P fuelMax go qs (rem - (u1 + 1)) (by omega) with
        | none => simp [hr] at h
        | some p2 =>
          rcases p2 with ⟨r2, u2⟩; simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have ⟨hu2, hl2⟩ := ih _ (by omega) r2 u2 hr; exact ⟨by omega, by simp [hl2]⟩

private theorem evalRSTLoopAux_props (M : RSTOracleMachine) (x : Word) (Po : BSTProg)
    (fuelMax : Nat)
    (go : (f : Nat) → f ≤ fuelMax → BSTProg → Word → Option (Word × Nat)) :
    ∀ (k : Nat) (c : Fin (cfgCount M.base x.length)) (rem : Nat) (hrem : rem ≤ fuelMax)
      (res : Word) (u : Nat),
      evalRSTLoopAux M x Po fuelMax go k c rem hrem = some (res, u) →
      u ≤ rem ∧ res.length ≤ 1 := by
  intro k; induction k with
  | zero =>
    intro _ _ _ res u h; simp only [evalRSTLoopAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨Nat.zero_le _, boolToWord_length_le false⟩
  | succ k ih =>
    intro c rem hrem res u h; simp only [evalRSTLoopAux] at h
    cases ht : traceFromRST M x c with
    | halt b =>
      simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨Nat.zero_le _, boolToWord_length_le b⟩
    | loop =>
      simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨Nat.zero_le _, boolToWord_length_le false⟩
    | query q cY cN =>
      simp only [ht] at h
      cases hg : go rem hrem Po q with
      | none => simp [hg] at h
      | some p =>
        rcases p with ⟨ansW, u1⟩; simp only [hg] at h
        by_cases hle : u1 + 1 ≤ rem
        · simp only [hle, ↓reduceDIte] at h
          cases hr : evalRSTLoopAux M x Po fuelMax go k (if wordToBool ansW then cY else cN)
              (rem - (u1 + 1)) (by omega) with
          | none => simp [hr] at h
          | some p2 =>
            rcases p2 with ⟨r2, u2⟩; simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have ⟨hu2, hl2⟩ := ih _ _ (by omega) r2 u2 hr; exact ⟨by omega, hl2⟩
        · simp [hle] at h

/-- **Soundness of Fuel Charging and Output Length:** every halting `evalProg` call satisfies
`used ≤ fuel` and `out.length ≤ x.length + used`. -/
theorem evalProg_bounds (fuel : Nat) :
    ∀ {O : Word → Bool} {P : BSTProg} {x y : Word} {u : Nat},
      evalProg O P fuel x = some (y, u) → u ≤ fuel ∧ y.length ≤ x.length + u := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro O P x y u h
    cases fuel with
    | zero => simp at h
    | succ f =>
      cases P <;> simp only [evalProg_succ] at h
      case const w =>
        split_ifs at h with hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; omega
      case query =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; exact ⟨by omega, by have := boolToWord_length_le (O x); omega⟩
      case unOp op =>
        split_ifs at h with hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; omega
      case binOp op P₁ P₂ =>
        cases h1 : evalProg O P₁ f x with
        | none => simp [h1] at h
        | some p1 =>
          simp only [h1] at h; split_ifs at h with hle
          · cases h2 : evalProg O P₂ (f - p1.2) x with
            | none => simp [h2] at h
            | some p2 =>
              simp only [h2] at h; split_ifs at h with hc
              simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; omega
      case comp P₂ P₁ =>
        cases h1 : evalProg O P₁ f x with
        | none => simp [h1] at h
        | some p1 =>
          simp only [h1] at h; split_ifs at h with hle
          · cases h2 : evalProg O P₂ (f - p1.2) p1.1 with
            | none => simp [h2] at h
            | some p2 =>
              simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have ⟨_, hl1⟩ := ih f (by omega) h1
              have ⟨hu2, hl2⟩ := ih (f - p1.2) (by omega) h2; omega
      case cond Pt P₁ P₂ =>
        cases h1 : evalProg O Pt f x with
        | none => simp [h1] at h
        | some p1 =>
          simp only [h1] at h
          by_cases hle : p1.2 ≤ f
          · simp only [hle, ↓reduceIte] at h
            cases h2 : evalProg O (if wordToBool p1.1 then P₁ else P₂) (f - p1.2) x with
            | none => simp [h2] at h
            | some p2 =>
              simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have ⟨hu2, hl2⟩ := ih (f - p1.2) (by omega) h2; omega
          · simp [hle] at h
      case foldRange Pc Pi Ps =>
        cases h1 : evalProg O Pc f x with
        | none => simp [h1] at h
        | some p1 =>
          simp only [h1] at h; split_ifs at h with hle1
          · cases h2 : evalProg O Pi (f - p1.2) x with
            | none => simp [h2] at h
            | some p2 =>
              simp only [h2] at h; split_ifs at h with hle2
              · cases h3 : evalFoldAux x Ps f (fun f' _ Q inp => evalProg O Q f' inp)
                    (bitsToNat p1.1) 0 p2.1 (f - (p1.2 + p2.2)) (by omega) with
                | none => simp [h3] at h
                | some p3 =>
                  simp only [h3, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have ⟨_, hl0⟩ := ih (f - p1.2) (by omega) h2
                  have ⟨huL, hlL⟩ := evalFoldAux_props x Ps f _ _ _ _ _ _ _ _ h3; omega
      case mapWordList Pm =>
        cases hu : unpairWord x with
        | none => simp only [hu, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; simp
        | some p =>
          simp only [hu] at h
          cases hm : evalMapAux p.1 Pm f (fun f' _ Q inp => evalProg O Q f' inp)
              (decodeWordList p.2) f (le_refl f) with
          | none => simp [hm] at h
          | some p2 =>
            simp only [hm, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
            have ⟨huL, hlL⟩ := evalMapAux_props p.1 Pm f _ _ _ _ _ _ hm
            have hx := unpairWord_sound hu
            have hraw : p.2.length ≤ x.length := by rw [hx, pairWord_length]; omega
            have hdec := decodeWordList_length_le p.2; omega
      case runLog M isT =>
        split_ifs at h with hc ht
        · cases hr : runTransducer M x with
          | none => simp [hr] at h
          | some out =>
            simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩; have := runTransducer_len_le M x hr; omega
        · cases hr : runDecider M x with
          | none => simp [hr] at h
          | some b =>
            simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩; have := boolToWord_length_le b; omega
      case runLLQueries M =>
        split_ifs at h with hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        have hlen := encodeWordList_length_le (cfgCount M x.length) (llQueries M x)
          (fun q hq => mem_llQueries_len_le M x hq)
        rw [llQueries_length] at hlen; exact ⟨hc, by nlinarith⟩
      case runLLEvalTT M =>
        cases hu : unpairWord x with
        | none => simp only [hu, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; simp
        | some p =>
          simp only [hu] at h; split_ifs at h with hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
          have := boolToWord_length_le (llEvalTT M p.1 p.2)
          have : 1 ≤ (cfgCount M p.1.length + 1) * (cfgCount M p.1.length + 1) := by nlinarith
          omega
      case runRSTWith M Po =>
        by_cases hbase : cfgCount M.base x.length + 1 ≤ f + 1
        · simp only [hbase, ↓reduceIte] at h
          cases hr : evalRSTLoopAux M x Po f (fun f' _ Q inp => evalProg O Q f' inp)
              (cfgCount M.base x.length) (encodeCfg M.base x.length (initCfg M.base x.length))
              (f - cfgCount M.base x.length) (by omega) with
          | none => simp [Nat.add_sub_add_right, hr] at h
          | some p2 =>
            simp only [Nat.add_sub_add_right, hr, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have ⟨huL, hlL⟩ := evalRSTLoopAux_props M x Po f _ _ _ _ _ _ _ hr; omega
        · simp [hbase] at h
      case evalUnivPure =>
        cases hu1 : unpairWord x with
        | none => simp only [hu1, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; simp
        | some p1 =>
          simp only [hu1] at h
          cases hu2 : unpairWord p1.2 with
          | none => simp only [hu2, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; simp
          | some p2 =>
            simp only [hu2] at h; split_ifs at h with hbud
            cases he : evalProg emptyOracle (decodeProg (bitsToNat p1.1)) (bitsToNat p2.1) p2.2 with
            | none =>
              simp only [he, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
              exact ⟨by omega, by simp⟩
            | some p3 =>
              simp only [he, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
              have ⟨hu3, hl3⟩ := ih (bitsToNat p2.1) (by omega) he
              have hx1 := unpairWord_sound hu1
              have hx2 := unpairWord_sound hu2
              have hinp : p2.2.length ≤ x.length := by
                rw [hx1, hx2, pairWord_length, pairWord_length]; omega
              omega

/-- Charged steps never exceed available fuel. -/
theorem evalProg_used_le {O : Word → Bool} {P : BSTProg} {fuel : Nat} {x y : Word} {u : Nat}
    (h : evalProg O P fuel x = some (y, u)) : u ≤ fuel := (evalProg_bounds fuel h).1

/-- Output length never exceeds `x.length + used`. -/
theorem evalProg_out_len_le {O : Word → Bool} {P : BSTProg} {fuel : Nat} {x y : Word} {u : Nat}
    (h : evalProg O P fuel x = some (y, u)) : y.length ≤ x.length + u := (evalProg_bounds fuel h).2

private theorem evalFoldAux_mono (x : Word) (Ps : BSTProg) {f1 f2 : Nat}
    (g1 : (f : Nat) → f ≤ f1 → BSTProg → Word → Option (Word × Nat))
    (g2 : (f : Nat) → f ≤ f2 → BSTProg → Word → Option (Word × Nat))
    (hg : ∀ a ha b hb Q inp r u, a ≤ b → g1 a ha Q inp = some (r, u) → g2 b hb Q inp = some (r, u)) :
    ∀ (k idx : Nat) (acc : Word) {r1 r2 : Nat} (hr1 : r1 ≤ f1) (hr2 : r2 ≤ f2) {res u},
      r1 ≤ r2 → evalFoldAux x Ps f1 g1 k idx acc r1 hr1 = some (res, u) →
      evalFoldAux x Ps f2 g2 k idx acc r2 hr2 = some (res, u) := by
  intro k; induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ h; exact h
  | succ k ih =>
    intro idx acc r1 r2 hr1 hr2 res u hle h; simp only [evalFoldAux] at h ⊢
    cases h1 : g1 r1 hr1 Ps (pairWord (pairWord x (natBits idx)) acc) with
    | none => simp [h1] at h
    | some p =>
      simp only [h1] at h; rw [hg r1 hr1 r2 hr2 _ _ _ _ hle h1]
      split_ifs at h with hc
      · simp only [show p.2 + p.1.length + 1 ≤ r2 by omega, ↓reduceDIte]
        cases hr : evalFoldAux x Ps f1 g1 k (idx + 1) p.1 (r1 - (p.2 + p.1.length + 1)) (by omega) with
        | none => simp [hr] at h
        | some p2 => rw [ih _ _ (by omega) (by omega) (by omega) hr]; simpa [hr] using h

private theorem evalMapAux_mono (ctx : Word) (P : BSTProg) {f1 f2 : Nat}
    (g1 : (f : Nat) → f ≤ f1 → BSTProg → Word → Option (Word × Nat))
    (g2 : (f : Nat) → f ≤ f2 → BSTProg → Word → Option (Word × Nat))
    (hg : ∀ a ha b hb Q inp r u, a ≤ b → g1 a ha Q inp = some (r, u) → g2 b hb Q inp = some (r, u)) :
    ∀ (qs : List Word) {r1 r2 : Nat} (hr1 : r1 ≤ f1) (hr2 : r2 ≤ f2) {res u},
      r1 ≤ r2 → evalMapAux ctx P f1 g1 qs r1 hr1 = some (res, u) →
      evalMapAux ctx P f2 g2 qs r2 hr2 = some (res, u) := by
  intro qs; induction qs with
  | nil => intro _ _ _ _ _ _ _ h; exact h
  | cons q qs ih =>
    intro r1 r2 hr1 hr2 res u hle h; simp only [evalMapAux] at h ⊢
    cases h1 : g1 r1 hr1 P (pairWord ctx q) with
    | none => simp [h1] at h
    | some p =>
      simp only [h1] at h; rw [hg r1 hr1 r2 hr2 _ _ _ _ hle h1]
      split_ifs at h with hc
      · simp only [show p.2 + 1 ≤ r2 by omega, ↓reduceDIte]
        cases hr : evalMapAux ctx P f1 g1 qs (r1 - (p.2 + 1)) (by omega) with
        | none => simp [hr] at h
        | some p2 => rw [ih (by omega) (by omega) (by omega) hr]; simpa [hr] using h

private theorem evalRSTLoopAux_mono (M : RSTOracleMachine) (x : Word) (Po : BSTProg) {f1 f2 : Nat}
    (g1 : (f : Nat) → f ≤ f1 → BSTProg → Word → Option (Word × Nat))
    (g2 : (f : Nat) → f ≤ f2 → BSTProg → Word → Option (Word × Nat))
    (hg : ∀ a ha b hb Q inp r u, a ≤ b → g1 a ha Q inp = some (r, u) → g2 b hb Q inp = some (r, u)) :
    ∀ (k : Nat) (c : Fin (cfgCount M.base x.length)) {r1 r2 : Nat}
      (hr1 : r1 ≤ f1) (hr2 : r2 ≤ f2) {res u},
      r1 ≤ r2 → evalRSTLoopAux M x Po f1 g1 k c r1 hr1 = some (res, u) →
      evalRSTLoopAux M x Po f2 g2 k c r2 hr2 = some (res, u) := by
  intro k; induction k with
  | zero => intro _ _ _ _ _ _ _ _ h; exact h
  | succ k ih =>
    intro c r1 r2 hr1 hr2 res u hle h; simp only [evalRSTLoopAux] at h ⊢
    cases ht : traceFromRST M x c with
    | halt b => simpa [ht] using h
    | loop => simpa [ht] using h
    | query q cY cN =>
      simp only [ht] at h ⊢
      cases h1 : g1 r1 hr1 Po q with
      | none => simp [h1] at h
      | some p =>
        simp only [h1] at h; rw [hg r1 hr1 r2 hr2 _ _ _ _ hle h1]
        by_cases hc : p.2 + 1 ≤ r1
        · simp only [hc, ↓reduceDIte] at h
          simp only [show p.2 + 1 ≤ r2 by omega, ↓reduceDIte]
          cases hr : evalRSTLoopAux M x Po f1 g1 k (if wordToBool p.1 then cY else cN)
              (r1 - (p.2 + 1)) (by omega) with
          | none => simp [hr] at h
          | some p2 => rw [ih _ (by omega) (by omega) (by omega) hr]; simpa [hr] using h
        · simp [hc] at h

/-- **Fuel Monotonicity of `evalProg`:** increasing available fuel preserves the exact output word
and charged step count of any halting computation. -/
theorem evalProg_mono :
    ∀ {f1 f2 : Nat} {O : Word → Bool} {P : BSTProg} {x y : Word} {u : Nat},
      evalProg O P f1 x = some (y, u) → f1 ≤ f2 → evalProg O P f2 x = some (y, u) := by
  intro f1; induction f1 using Nat.strongRecOn with
  | ind f1 ih =>
    intro f2 O P x y u h hle
    cases f1 with
    | zero => simp at h
    | succ a =>
      cases f2 with
      | zero => omega
      | succ b =>
        have hab : a ≤ b := by omega
        cases P <;> simp only [evalProg_succ] at h ⊢
        case const w =>
          split_ifs at h with hc
          simp only [show w.length + 1 ≤ b + 1 by omega, ↓reduceIte]; exact h
        case query => exact h
        case unOp op =>
          split_ifs at h with hc
          simp only [show (evalUnPrim op x).length + 1 ≤ b + 1 by omega, ↓reduceIte]; exact h
        case binOp op P₁ P₂ =>
          cases h1 : evalProg O P₁ a x with
          | none => simp [h1] at h
          | some p1 =>
            simp only [h1] at h; rw [ih a (by omega) h1 hab]; split_ifs at h with h1l
            simp only [show p1.2 ≤ b by omega, ↓reduceIte]
            cases h2 : evalProg O P₂ (a - p1.2) x with
            | none => simp [h2] at h
            | some p2 =>
              simp only [h2] at h; rw [ih (a - p1.2) (by omega) h2 (by omega)]
              split_ifs at h with hc
              simp only [show p1.2 + p2.2 + (evalBinPrim op p1.1 p2.1).length + 1 ≤ b + 1 by omega,
                ↓reduceIte]
              exact h
        case comp P₂ P₁ =>
          cases h1 : evalProg O P₁ a x with
          | none => simp [h1] at h
          | some p1 =>
            simp only [h1] at h; rw [ih a (by omega) h1 hab]; split_ifs at h with h1l
            simp only [show p1.2 ≤ b by omega, ↓reduceIte]
            cases h2 : evalProg O P₂ (a - p1.2) p1.1 with
            | none => simp [h2] at h
            | some p2 => rw [ih (a - p1.2) (by omega) h2 (by omega)]; simpa [h2] using h
        case cond Pt P₁ P₂ =>
          cases h1 : evalProg O Pt a x with
          | none => simp [h1] at h
          | some p1 =>
            simp only [h1] at h; rw [ih a (by omega) h1 hab]
            by_cases h1l : p1.2 ≤ a
            · simp only [h1l, ↓reduceIte] at h
              simp only [show p1.2 ≤ b by omega, ↓reduceIte]
              cases h2 : evalProg O (if wordToBool p1.1 then P₁ else P₂) (a - p1.2) x with
              | none => simp [h2] at h
              | some p2 => rw [ih (a - p1.2) (by omega) h2 (by omega)]; simpa [h2] using h
            · simp [h1l] at h
        case foldRange Pc Pi Ps =>
          cases h1 : evalProg O Pc a x with
          | none => simp [h1] at h
          | some p1 =>
            simp only [h1] at h; rw [ih a (by omega) h1 hab]; split_ifs at h with h1l
            simp only [show p1.2 ≤ b by omega, ↓reduceIte]
            cases h2 : evalProg O Pi (a - p1.2) x with
            | none => simp [h2] at h
            | some p2 =>
              simp only [h2] at h; rw [ih (a - p1.2) (by omega) h2 (by omega)]
              split_ifs at h with h2l
              simp only [show p1.2 + p2.2 ≤ b by omega, ↓reduceIte]
              cases h3 : evalFoldAux x Ps a (fun f' _ Q inp => evalProg O Q f' inp)
                  (bitsToNat p1.1) 0 p2.1 (a - (p1.2 + p2.2)) (by omega) with
              | none => simp [h3] at h
              | some p3 =>
                rw [evalFoldAux_mono x Ps (f1 := a) (f2 := b)
                  (fun f' _ Q inp => evalProg O Q f' inp) (fun f' _ Q inp => evalProg O Q f' inp)
                  (fun c hc d _ Q inp r u hcd he => ih c (by omega) he hcd)
                  _ _ _ (by omega) (by omega) (by omega) h3]
                simpa [h3] using h
        case mapWordList Pm =>
          cases hu : unpairWord x with
          | none => simpa [hu] using h
          | some p =>
            simp only [hu] at h ⊢
            cases hm : evalMapAux p.1 Pm a (fun f' _ Q inp => evalProg O Q f' inp)
                (decodeWordList p.2) a (le_refl a) with
            | none => simp [hm] at h
            | some p2 =>
              rw [evalMapAux_mono p.1 Pm (f1 := a) (f2 := b)
                (fun f' _ Q inp => evalProg O Q f' inp) (fun f' _ Q inp => evalProg O Q f' inp)
                (fun c hc d _ Q inp r u hcd he => ih c (by omega) he hcd)
                _ (le_refl a) (le_refl b) hab hm]
              simpa [hm] using h
        case runLog M isT =>
          by_cases hc : cfgCount M x.length + 1 ≤ a + 1
          · simp only [hc, ↓reduceIte] at h
            simp only [show cfgCount M x.length + 1 ≤ b + 1 by omega, ↓reduceIte]; exact h
          · simp [hc] at h
        case runLLQueries M =>
          split_ifs at h with hc
          simp only [show (cfgCount M x.length + 1) * (2 * cfgCount M x.length + 2) ≤ b + 1 by omega,
            ↓reduceIte]
          exact h
        case runLLEvalTT M =>
          cases hu : unpairWord x with
          | none => simpa [hu] using h
          | some p =>
            simp only [hu] at h ⊢; split_ifs at h with hc
            simp only [show (cfgCount M p.1.length + 1) * (cfgCount M p.1.length + 1) ≤ b + 1 by omega,
              ↓reduceIte]
            exact h
        case runRSTWith M Po =>
          by_cases hbase : cfgCount M.base x.length + 1 ≤ a + 1
          · simp only [hbase, ↓reduceIte] at h
            simp only [show cfgCount M.base x.length + 1 ≤ b + 1 by omega, ↓reduceIte]
            cases hr : evalRSTLoopAux M x Po a (fun f' _ Q inp => evalProg O Q f' inp)
                (cfgCount M.base x.length) (encodeCfg M.base x.length (initCfg M.base x.length))
                (a - cfgCount M.base x.length) (by omega) with
            | none => simp [hr] at h
            | some p2 =>
              rw [evalRSTLoopAux_mono M x Po (f1 := a) (f2 := b)
                (fun f' _ Q inp => evalProg O Q f' inp) (fun f' _ Q inp => evalProg O Q f' inp)
                (fun c hc d _ Q inp r u hcd he => ih c (by omega) he hcd)
                _ _ (by omega) (by omega) (by omega) hr]
              simpa [hr] using h
          · simp [hbase] at h
        case evalUnivPure =>
          cases hu1 : unpairWord x with
          | none => simpa [hu1] using h
          | some p1 =>
            simp only [hu1] at h ⊢
            cases hu2 : unpairWord p1.2 with
            | none => simpa [hu2] using h
            | some p2 =>
              simp only [hu2] at h ⊢; split_ifs at h with hbud
              simp only [show bitsToNat p2.1 ≤ b by omega, ↓reduceIte]; exact h

private theorem evalFoldAux_congr {x : Word} {Ps1 Ps2 : BSTProg} {fMax : Nat}
    (g1 g2 : (f : Nat) → f ≤ fMax → BSTProg → Word → Option (Word × Nat))
    (hg : ∀ f hf inp, g1 f hf Ps1 inp = g2 f hf Ps2 inp) :
    ∀ k idx acc rem hrem,
      evalFoldAux x Ps1 fMax g1 k idx acc rem hrem =
        evalFoldAux x Ps2 fMax g2 k idx acc rem hrem := by
  intro k; induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro idx acc rem hrem; simp only [evalFoldAux, hg]
    cases g2 rem hrem Ps2 (pairWord (pairWord x (natBits idx)) acc) with
    | none => rfl
    | some p => dsimp only; by_cases hc : p.2 + p.1.length + 1 ≤ rem <;> simp [hc, ih]

private theorem evalMapAux_congr {ctx : Word} {P1 P2 : BSTProg} {fMax : Nat}
    (g1 g2 : (f : Nat) → f ≤ fMax → BSTProg → Word → Option (Word × Nat))
    (hg : ∀ f hf inp, g1 f hf P1 inp = g2 f hf P2 inp) :
    ∀ qs rem hrem,
      evalMapAux ctx P1 fMax g1 qs rem hrem = evalMapAux ctx P2 fMax g2 qs rem hrem := by
  intro qs; induction qs with
  | nil => intros; rfl
  | cons q qs ih =>
    intro rem hrem; simp only [evalMapAux, hg]
    cases g2 rem hrem P2 (pairWord ctx q) with
    | none => rfl
    | some p => dsimp only; by_cases hc : p.2 + 1 ≤ rem <;> simp [hc, ih]

private theorem evalRSTLoopAux_congr {M : RSTOracleMachine} {x : Word} {P1 P2 : BSTProg}
    {fMax : Nat}
    (g1 g2 : (f : Nat) → f ≤ fMax → BSTProg → Word → Option (Word × Nat))
    (hg : ∀ f hf inp, g1 f hf P1 inp = g2 f hf P2 inp) :
    ∀ k c rem hrem,
      evalRSTLoopAux M x P1 fMax g1 k c rem hrem =
        evalRSTLoopAux M x P2 fMax g2 k c rem hrem := by
  intro k; induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro c rem hrem; simp only [evalRSTLoopAux]
    cases traceFromRST M x c with
    | halt _ => rfl
    | loop => rfl
    | query q cY cN =>
      dsimp only; rw [hg]
      cases g2 rem hrem P2 q with
      | none => rfl
      | some p => dsimp only; by_cases hc : p.2 + 1 ≤ rem <;> simp [hc, ih]

/-- Evaluating `P.stripQueries` under ANY oracle `O` yields the exact same result and fuel cost as
evaluating `P` under `emptyOracle`. -/
theorem evalProg_stripQueries (fuel : Nat) :
    ∀ (O : Word → Bool) (P : BSTProg) (x : Word),
      evalProg O P.stripQueries fuel x = evalProg emptyOracle P fuel x := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro O P x
    cases fuel with
    | zero => simp
    | succ f =>
      cases P with
      | const w => simp [BSTProg.stripQueries, evalProg_succ]
      | query => simp [BSTProg.stripQueries, evalProg_succ, emptyOracle, boolToWord]
      | unOp op => simp [BSTProg.stripQueries, evalProg_succ]
      | binOp op P₁ P₂ =>
        simp only [BSTProg.stripQueries, evalProg_succ]
        rw [ih f (by omega)]
        cases evalProg emptyOracle P₁ f x with
        | none => rfl
        | some p1 =>
          dsimp only; by_cases h1 : p1.2 ≤ f
          · simp only [h1, ↓reduceIte]; rw [ih (f - p1.2) (by omega)]
          · simp [h1]
      | comp P₂ P₁ =>
        simp only [BSTProg.stripQueries, evalProg_succ]
        rw [ih f (by omega)]
        cases evalProg emptyOracle P₁ f x with
        | none => rfl
        | some p1 =>
          dsimp only; by_cases h1 : p1.2 ≤ f
          · simp only [h1, ↓reduceIte]; rw [ih (f - p1.2) (by omega)]
          · simp [h1]
      | cond Pt P₁ P₂ =>
        simp only [BSTProg.stripQueries, evalProg_succ]
        rw [ih f (by omega)]
        cases evalProg emptyOracle Pt f x with
        | none => rfl
        | some p1 =>
          dsimp only; by_cases h1 : p1.2 ≤ f
          · simp only [h1, ↓reduceIte]
            cases wordToBool p1.1 <;> simp [ih (f - p1.2) (by omega)]
          · simp [h1]
      | foldRange Pc Pi Ps =>
        simp only [BSTProg.stripQueries, evalProg_succ]
        rw [ih f (by omega)]
        cases evalProg emptyOracle Pc f x with
        | none => rfl
        | some p1 =>
          dsimp only; by_cases h1 : p1.2 ≤ f
          · simp only [h1, ↓reduceIte]
            rw [ih (f - p1.2) (by omega)]
            cases evalProg emptyOracle Pi (f - p1.2) x with
            | none => rfl
            | some p2 =>
              dsimp only; by_cases h2 : p1.2 + p2.2 ≤ f
              · simp only [h2, ↓reduceIte]
                rw [evalFoldAux_congr (fMax := f)
                  (fun f' _ Q inp => evalProg O Q f' inp)
                  (fun f' _ Q inp => evalProg emptyOracle Q f' inp)
                  (fun f' hf' inp => ih f' (by omega) O Ps inp)]
              · simp [h2]
          · simp [h1]
      | mapWordList Pm =>
        simp only [BSTProg.stripQueries, evalProg_succ]
        cases unpairWord x with
        | none => rfl
        | some p =>
          dsimp only
          rw [evalMapAux_congr (fMax := f)
            (fun f' _ Q inp => evalProg O Q f' inp)
            (fun f' _ Q inp => evalProg emptyOracle Q f' inp)
            (fun f' hf' inp => ih f' (by omega) O Pm inp)]
      | runLog M isT => simp [BSTProg.stripQueries, evalProg_succ]
      | runLLQueries M => simp [BSTProg.stripQueries, evalProg_succ]
      | runLLEvalTT M => simp [BSTProg.stripQueries, evalProg_succ]
      | runRSTWith M Po =>
        simp only [BSTProg.stripQueries, evalProg_succ]
        by_cases hbase : cfgCount M.base x.length + 1 ≤ f + 1
        · simp only [hbase, ↓reduceIte]
          rw [evalRSTLoopAux_congr (fMax := f)
            (fun f' _ Q inp => evalProg O Q f' inp)
            (fun f' _ Q inp => evalProg emptyOracle Q f' inp)
            (fun f' hf' inp => ih f' (by omega) O Po inp)]
        · simp [hbase]
      | evalUnivPure => simp [BSTProg.stripQueries, evalProg_succ]

/-- Uniform deterministic polynomial time `P`. -/
def InP (L : Word → Bool) : Prop :=
  ∃ (P : BSTProg) (c d : Nat), ∀ x : Word, ∃ u : Nat,
    evalProg emptyOracle P (polyBound c d x.length) x = some (boolToWord (L x), u)

/-- Uniform deterministic polynomial-time computable functions `FP`. -/
def InFP (f : Word → Word) : Prop :=
  ∃ (P : BSTProg) (c d : Nat), ∀ x : Word, ∃ u : Nat,
    evalProg emptyOracle P (polyBound c d x.length) x = some (f x, u)

/-- Uniform nondeterministic polynomial time `NP`. -/
def InNP (L : Word → Bool) : Prop :=
  ∃ (V : BSTProg) (c d cw dw : Nat),
    (∀ x w : Word, ∃ b u,
      evalProg emptyOracle V (polyBound c d (pairWord x w).length) (pairWord x w) =
        some (boolToWord b, u)) ∧
    (∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ polyBound cw dw x.length ∧ ∃ u,
        evalProg emptyOracle V (polyBound c d (pairWord x w).length) (pairWord x w) =
          some ([true], u))

/-- Uniform deterministic exponential time `EXP`. -/
def InEXP (L : Word → Bool) : Prop :=
  ∃ (P : BSTProg) (c d : Nat), ∀ x : Word, ∃ u : Nat,
    evalProg emptyOracle P (2 ^ polyBound c d x.length) x = some (boolToWord (L x), u)

/-- Polynomial-time many-one reducibility (`A ≤_m^p B`). -/
def RedManyOneP (A B : Word → Bool) : Prop :=
  ∃ f : Word → Word, InFP f ∧ ∀ x : Word, A x = B (f x)

/-- Polynomial-time non-adaptive truth-table reducibility (`A ≤_{tt}^p B`). -/
def RedTTP (A B : Word → Bool) : Prop :=
  ∃ (P_gen P_eval : BSTProg) (cg dg ce de : Nat),
    ∀ x : Word, ∃ raw u₁ u₂,
      evalProg emptyOracle P_gen (polyBound cg dg x.length) x = some (raw, u₁) ∧
      evalProg emptyOracle P_eval
        (polyBound ce de (pairWord x ((decodeWordList raw).map B)).length)
        (pairWord x ((decodeWordList raw).map B)) = some (boolToWord (A x), u₂)

/-- Polynomial-time adaptive Turing reducibility (`A ≤_T^p B`). -/
def RedTuringP (A B : Word → Bool) : Prop :=
  ∃ (P : BSTProg) (c d : Nat), ∀ x : Word, ∃ u : Nat,
    evalProg B P (polyBound c d x.length) x = some (boolToWord (A x), u)

/-! ## Section 5: Inclusion Lattice and Flagship Ladner–Lynch Collapse Theorem -/

/-- Every `InL` language lies in `InP` (`L ⊆ P`). -/
theorem inL_to_inP {L : Word → Bool} (h : InL L) : InP L := by
  obtain ⟨M, _, hM⟩ := h
  obtain ⟨c, d, hpoly⟩ := cfgCount_poly M
  refine ⟨.runLog M false, c + 1, d, fun x => ⟨cfgCount M x.length + 1, ?_⟩⟩
  have hle : cfgCount M x.length + 1 ≤ polyBound (c + 1) d x.length := by
    have hp := hpoly x.length; unfold polyBound at hp ⊢
    have := Nat.one_le_pow d (x.length + 1) (Nat.succ_pos _); nlinarith
  cases hf : polyBound (c + 1) d x.length with
  | zero => omega
  | succ f =>
    rw [evalProg_succ]; simp only [show cfgCount M x.length + 1 ≤ f + 1 by omega, ↓reduceIte,
      Bool.false_eq_true, hM x, Option.map_some]

/-- Every `InFL` function lies in `InFP` (`FL ⊆ FP`). -/
theorem inFL_to_inFP {f : Word → Word} (h : InFL f) : InFP f := by
  obtain ⟨M, _, hM⟩ := h
  obtain ⟨c, d, hpoly⟩ := cfgCount_poly M
  refine ⟨.runLog M true, c + 1, d, fun x => ⟨cfgCount M x.length + 1, ?_⟩⟩
  have hle : cfgCount M x.length + 1 ≤ polyBound (c + 1) d x.length := by
    have hp := hpoly x.length; unfold polyBound at hp ⊢
    have := Nat.one_le_pow d (x.length + 1) (Nat.succ_pos _); nlinarith
  cases hf : polyBound (c + 1) d x.length with
  | zero => omega
  | succ f' =>
    rw [evalProg_succ]; simp only [show cfgCount M x.length + 1 ≤ f' + 1 by omega, ↓reduceIte,
      hM x, Option.map_some]

/-- Every `InP` language lies in `InNP` (`P ⊆ NP`). -/
theorem inP_to_inNP {L : Word → Bool} (h : InP L) : InNP L := by
  obtain ⟨P, c, d, hP⟩ := h
  have hstep : ∀ x w : Word, ∃ u,
      evalProg emptyOracle (.comp P (.unOp .unpairFst))
        (polyBound (c + 4) (max d 1) (pairWord x w).length) (pairWord x w) =
        some (boolToWord (L x), u) := by
    intro x w
    obtain ⟨u, hu⟩ := hP x
    have hlen : x.length ≤ (pairWord x w).length := by rw [pairWord_length]; omega
    have hpb : polyBound c d x.length + x.length + 3 ≤
        polyBound (c + 4) (max d 1) (pairWord x w).length := by
      have hm := le_trans (polyBound_mono (c := c) (d := d) hlen)
        (polyBound_mono_params (le_refl c) (le_max_left d 1))
      have hlin : (pairWord x w).length + 1 ≤ ((pairWord x w).length + 1) ^ max d 1 :=
        Nat.le_self_pow (by omega) _
      unfold polyBound at hm ⊢; nlinarith
    have hu' := evalProg_mono hu
      (show polyBound c d x.length ≤ polyBound (c + 4) (max d 1) (pairWord x w).length - 1 - (x.length + 1) by omega)
    refine ⟨(x.length + 1) + u + 1, ?_⟩
    cases hf : polyBound (c + 4) (max d 1) (pairWord x w).length with
    | zero => omega
    | succ f =>
      cases f with
      | zero => omega
      | succ f' =>
        simp only [evalProg_succ, evalUnPrim, unpairWord_pairWord, Option.map_some, Option.getD_some,
          show x.length + 1 ≤ f' + 1 by omega, ↓reduceIte]
        have hsub : f' + 1 - (x.length + 1) =
            polyBound (c + 4) (max d 1) (pairWord x w).length - 1 - (x.length + 1) := by omega
        rw [hsub, hu']
  refine ⟨.comp P (.unOp .unpairFst), c + 4, max d 1, 0, 0,
    fun x w => let ⟨u, hu⟩ := hstep x w; ⟨L x, u, hu⟩, fun x => ⟨fun hLx => ?_, fun ⟨w, _, u', hu'⟩ => ?_⟩⟩
  · obtain ⟨u, hu⟩ := hstep x []
    exact ⟨[], by simp [polyBound], u, by simpa [hLx, boolToWord] using hu⟩
  · obtain ⟨u, hu⟩ := hstep x w
    rw [hu] at hu'; simp only [Option.some.injEq, Prod.mk.injEq] at hu'
    cases hL : L x with
    | true => rfl
    | false => rw [hL] at hu'; simp [boolToWord] at hu'

/-- Every `InP` language lies in `InEXP` (`P ⊆ EXP`). -/
theorem inP_to_inEXP {L : Word → Bool} (h : InP L) : InEXP L := by
  obtain ⟨P, c, d, hP⟩ := h
  exact ⟨P, c, d, fun x => let ⟨u, hu⟩ := hP x; ⟨u, evalProg_mono hu (Nat.le_of_lt Nat.lt_two_pow_self)⟩⟩

/-- Every `InL` language lies in `InEXP` (`L ⊆ EXP`). -/
theorem inL_to_inEXP {L : Word → Bool} (h : InL L) : InEXP L := inP_to_inEXP (inL_to_inP h)

/-- Every logspace many-one reduction is a polynomial-time many-one reduction (`≤_m^L ⊆ ≤_m^p`). -/
theorem redManyOneL_to_redManyOneP {A B : Word → Bool} (h : RedManyOneL A B) : RedManyOneP A B :=
  let ⟨f, hf, hAB⟩ := h; ⟨f, inFL_to_inFP hf, hAB⟩

/-- Every logspace truth-table reduction is a polynomial-time truth-table reduction
(`≤_{tt}^L ⊆ ≤_{tt}^p`). -/
theorem redTTL_to_redTTP {A B : Word → Bool} (h : RedTTL A B) : RedTTP A B := by
  obtain ⟨M_gen, M_eval, _, _, hall⟩ := h
  obtain ⟨cg, dg, hpg⟩ := cfgCount_poly M_gen
  obtain ⟨ce, de, hpe⟩ := cfgCount_poly M_eval
  refine ⟨.runLog M_gen true, .runLog M_eval false, cg + 1, dg, ce + 1, de, fun x => ?_⟩
  obtain ⟨raw, hraw, heval⟩ := hall x
  have h1 : cfgCount M_gen x.length + 1 ≤ polyBound (cg + 1) dg x.length := by
    have hp := hpg x.length; unfold polyBound at hp ⊢
    have := Nat.one_le_pow dg (x.length + 1) (Nat.succ_pos _); nlinarith
  set w := pairWord x ((decodeWordList raw).map B)
  have h2 : cfgCount M_eval w.length + 1 ≤ polyBound (ce + 1) de w.length := by
    have hp := hpe w.length; unfold polyBound at hp ⊢
    have := Nat.one_le_pow de (w.length + 1) (Nat.succ_pos _); nlinarith
  refine ⟨raw, cfgCount M_gen x.length + 1, cfgCount M_eval w.length + 1, ?_, ?_⟩
  · cases hf : polyBound (cg + 1) dg x.length with
    | zero => omega
    | succ f =>
      simp only [evalProg_succ, show cfgCount M_gen x.length + 1 ≤ f + 1 by omega, ↓reduceIte,
        hraw, Option.map_some]
  · cases hf : polyBound (ce + 1) de w.length with
    | zero => omega
    | succ f =>
      have hw_eq : pairWord x ((decodeWordList raw).map B) = w := rfl
      rw [hw_eq]
      simp only [evalProg_succ, show cfgCount M_eval w.length + 1 ≤ f + 1 by omega, ↓reduceIte,
        Bool.false_eq_true, heval, Option.map_some]

/-- Every polynomial-time many-one reduction is a polynomial-time truth-table reduction
(`≤_m^p ⊆ ≤_{tt}^p`). -/
theorem redManyOneP_to_redTTP {A B : Word → Bool} (h : RedManyOneP A B) : RedTTP A B := by
  obtain ⟨f, ⟨Pf, cf, df, hPf⟩, hAB⟩ := h
  refine ⟨.binOp .frameWord Pf (.const []), .binOp .getBit (.unOp .unpairSnd) (.const []),
    3 * cf + 6, max df 1, 8, 1, fun x => ?_⟩
  obtain ⟨uf, huf⟩ := hPf x
  have huf_le := evalProg_used_le huf
  have hflen := evalProg_out_len_le huf
  have hgenB : polyBound cf df x.length + (2 * (f x).length + 1) + 4 ≤
      polyBound (3 * cf + 6) (max df 1) x.length := by
    have h1 := polyBound_mono_params (n := x.length) (le_refl cf) (le_max_left df 1)
    have hlin : x.length + 1 ≤ (x.length + 1) ^ max df 1 := Nat.le_self_pow (by omega) _
    have hpow : 1 ≤ (x.length + 1) ^ max df 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    unfold polyBound at h1 huf_le ⊢; nlinarith
  have hdec : decodeWordList (encodeStreamWord (f x)) = [f x] := by
    simpa [encodeWordList] using decodeWordList_encodeWordList [f x]
  refine ⟨encodeStreamWord (f x), uf + 1 + (encodeStreamWord (f x)).length + 1,
    (1 + 1) + 1 + (boolToWord (A x)).length + 1, ?_, ?_⟩
  · cases hg : polyBound (3 * cf + 6) (max df 1) x.length with
    | zero => omega
    | succ fg =>
      simp only [evalProg_succ]
      have huf' := evalProg_mono huf (show polyBound cf df x.length ≤ fg by omega)
      rw [huf']
      simp only [show uf ≤ fg by omega, ↓reduceIte]
      have hfg : 1 ≤ fg - uf := by omega
      cases hrem : fg - uf with
      | zero => omega
      | succ r =>
        simp only [evalProg_succ, List.length_nil, Nat.zero_add, show 1 ≤ r + 1 by omega, ↓reduceIte,
          evalBinPrim]
        have hcost : uf + 1 + (encodeStreamWord (f x)).length + 1 ≤ fg + 1 := by
          rw [encodeStreamWord_length]; omega
        simp only [hcost, ↓reduceIte]
  · set w := pairWord x ((decodeWordList (encodeStreamWord (f x))).map B)
    have hw : w = pairWord x [B (f x)] := by simp [w, hdec]
    have hpb : 8 ≤ polyBound 8 1 w.length := by unfold polyBound; omega
    cases he : polyBound 8 1 w.length with
    | zero => omega
    | succ fe =>
      cases fe with
      | zero => omega
      | succ fe' =>
        simp only [evalProg_succ, evalUnPrim, hw, unpairWord_pairWord, Option.map_some,
          Option.getD_some, List.length_cons, List.length_nil, Nat.zero_add,
          show 2 ≤ fe' + 1 by omega, ↓reduceIte]
        cases hrem : fe' + 1 - 2 with
        | zero => omega
        | succ r =>
          simp only [evalProg_succ, List.length_nil, Nat.zero_add, show 1 ≤ r + 1 by omega,
            ↓reduceIte, evalBinPrim, bitsToNat, listGet?, List.getElem?_cons_zero, Option.getD_some,
            ← hAB x]
          have hbl := boolToWord_length_le (A x)
          simp only [show 1 + 1 + 1 + (boolToWord (A x)).length + 1 ≤ fe' + 2 by omega, ↓reduceIte]

/-- Every polynomial-time truth-table reduction is a polynomial-time Turing reduction
(`≤_{tt}^p ⊆ ≤_T^p`). -/
theorem redTTP_to_redTuringP {A B : Word → Bool} (h : RedTTP A B) : RedTuringP A B := by
  obtain ⟨Pg, Pe, cg, dg, ce, de, hall⟩ := h
  let P_map : BSTProg := .mapWordList (.comp .query (.unOp .unpairSnd))
  let P_comb : BSTProg := .comp Pe.stripQueries
    (.binOp .pair (.unOp .id) (.comp P_map (.binOp .pair (.unOp .id) Pg.stripQueries)))
  have hbound : ∃ C D : Nat, ∀ n : Nat,
      let Tg := polyBound cg dg n
      let Traw := n + Tg
      let Tmap := 4 * (Traw * (2 * n + 1 + Traw + 4)) + 16
      let Te := polyBound ce de (2 * n + 1 + Traw)
      Tg + Tmap + Te + 12 * n + 4 * Traw + 40 ≤ polyBound C D n := by
    let c1 := cg + 2; let d1 := max dg 1
    have h1 : ∀ n, n + polyBound cg dg n ≤ polyBound c1 d1 n := by
      intro n
      have ha := polyBound_mono_params (n := n) (le_refl cg) (le_max_left dg 1)
      have hlin : n + 1 ≤ (n + 1) ^ d1 := Nat.le_self_pow (by omega) _
      have hpow : 1 ≤ (n + 1) ^ d1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      dsimp only [c1, d1] at ha hlin hpow ⊢; unfold polyBound at ha ⊢; nlinarith
    let c2 := 3 + c1; let d2 := max d1 1
    have h2 : ∀ n, 2 * n + 1 + (n + polyBound cg dg n) ≤ polyBound c2 d2 n := by
      intro n; have ha := h1 n
      have hb := polyBound_mono_params (n := n) (le_refl c1) (le_max_left d1 1)
      have hlin : n + 1 ≤ (n + 1) ^ d2 := Nat.le_self_pow (by omega) _
      have hpow : 1 ≤ (n + 1) ^ d2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      dsimp only [c2, d2] at hb hlin hpow ⊢; unfold polyBound at ha hb ⊢; nlinarith
    let c3 := ce * (2 * c2 + 2) ^ de + ce; let d3 := de * d2
    let cm := 4 * (4 * (c1 + 1) * (c2 + 5) + 4)
    let dm := d1 + d2
    refine ⟨c3 + cm + 8 * c1 + 100, max d3 (max dm 1), fun n => ?_⟩
    have hte : polyBound ce de (2 * n + 1 + (n + polyBound cg dg n)) ≤ polyBound c3 d3 n :=
      le_trans (polyBound_mono (h2 n)) (polyBound_comp_le ce de c2 d2 n)
    have hmul : (n + polyBound cg dg n) * (2 * n + 1 + (n + polyBound cg dg n) + 4) ≤
        polyBound (4 * (c1 + 1) * (c2 + 5)) dm n := by
      have ha := h1 n
      have hb : 2 * n + 1 + (n + polyBound cg dg n) + 4 ≤ polyBound (c2 + 4) d2 n := by
        have := h2 n; have hpow : 1 ≤ (n + 1) ^ d2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        unfold polyBound at this ⊢; nlinarith
      exact le_trans (Nat.mul_le_mul ha hb) (polyBound_mul_le c1 d1 (c2 + 4) d2 n)
    have ht3 := polyBound_mono_params (n := n) (le_refl c3) (le_max_left d3 (max dm 1))
    have htm := polyBound_mono_params (n := n) (le_refl (4 * (c1 + 1) * (c2 + 5)))
      (le_trans (le_max_left dm 1) (le_max_right d3 (max dm 1)))
    have ht1 := polyBound_mono_params (n := n) (le_refl c1)
      (le_trans (Nat.le_add_right d1 d2) (le_trans (le_max_left dm 1) (le_max_right d3 (max dm 1))))
    have hlin : n + 1 ≤ (n + 1) ^ max d3 (max dm 1) := Nat.le_self_pow (by omega) _
    have hpow : 1 ≤ (n + 1) ^ max d3 (max dm 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h1n := h1 n
    have hte2 : polyBound ce de (2 * n + 1 + (n + polyBound cg dg n)) ≤
        polyBound c3 (max d3 (max dm 1)) n := le_trans hte ht3
    have htm2 : (n + polyBound cg dg n) * (2 * n + 1 + (n + polyBound cg dg n) + 4) ≤
        polyBound (4 * (c1 + 1) * (c2 + 5)) (max d3 (max dm 1)) n := le_trans hmul htm
    have ht12 : n + polyBound cg dg n ≤ polyBound c1 (max d3 (max dm 1)) n := le_trans h1n ht1
    dsimp only
    unfold polyBound at hte2 htm2 ht12 ⊢
    have hsum : (c3 + cm + 8 * c1 + 100) * (n + 1) ^ max d3 (max dm 1) +
        (c3 + cm + 8 * c1 + 100) =
        (c3 * (n + 1) ^ max d3 (max dm 1) + c3) +
        (cm * (n + 1) ^ max d3 (max dm 1) + cm) +
        8 * (c1 * (n + 1) ^ max d3 (max dm 1) + c1) +
        (100 * (n + 1) ^ max d3 (max dm 1) + 100) := by ring
    have hcm4 : 4 * ((4 * (c1 + 1) * (c2 + 5)) * (n + 1) ^ max d3 (max dm 1) +
        (4 * (c1 + 1) * (c2 + 5))) ≤ cm * (n + 1) ^ max d3 (max dm 1) + cm := by
      dsimp only [cm]; nlinarith
    nlinarith
  obtain ⟨C, D, hCD⟩ := hbound
  have hmap_eval : ∀ (ctx : Word) (qs : List Word) (M : Nat),
      (∀ q ∈ qs, q.length ≤ M) →
      ∀ (fMax rem : Nat) (hrem : rem ≤ fMax),
        qs.length * (M + 4) ≤ rem →
        ∃ uL, uL ≤ qs.length * (M + 4) ∧
          evalMapAux ctx (.comp .query (.unOp .unpairSnd)) fMax
            (fun f' _ Q inp => evalProg B Q f' inp) qs rem hrem = some (qs.map B, uL) := by
    intro ctx qs M hM
    induction qs with
    | nil => intro _ _ _ _; exact ⟨0, Nat.zero_le _, rfl⟩
    | cons q qs ih =>
      intro fMax rem hrem hge
      have hqM : q.length ≤ M := hM q (List.mem_cons_self ..)
      have hrem_big : q.length + 4 ≤ rem := by simp at hge; nlinarith
      have hstep : evalProg B (.comp .query (.unOp .unpairSnd)) rem (pairWord ctx q) =
          some (boolToWord (B q), q.length + 3) := by
        cases hrm : rem with
        | zero => omega
        | succ r =>
          cases r with
          | zero => omega
          | succ r' =>
            simp only [evalProg_succ, evalUnPrim, unpairWord_pairWord, Option.map_some,
              Option.getD_some, show q.length + 1 ≤ r' + 1 by omega, ↓reduceIte]
            cases hsub : r' + 1 - (q.length + 1) with
            | zero => omega
            | succ r'' => simp only [evalProg_succ]
      simp only [evalMapAux, hstep, show q.length + 3 + 1 ≤ rem by omega, ↓reduceDIte]
      have hrem2 : qs.length * (M + 4) ≤ rem - (q.length + 3 + 1) := by
        simp only [List.length_cons] at hge
        have hadd : (qs.length + 1) * (M + 4) = qs.length * (M + 4) + (M + 4) := by ring
        omega
      obtain ⟨uRest, huRest, heq⟩ := ih (fun u hu => hM u (List.mem_cons_of_mem _ hu))
        fMax (rem - (q.length + 3 + 1)) (by omega) hrem2
      rw [heq]; refine ⟨(q.length + 3 + 1) + uRest, ?_, ?_⟩
      · simp only [List.length_cons]; nlinarith
      · simp [wordToBool_boolToWord]
  refine ⟨P_comb, C, D, fun x => ?_⟩
  obtain ⟨raw, u1, u2, h1, h2⟩ := hall x
  have hu1 := evalProg_used_le h1
  have hraw := evalProg_out_len_le h1
  have hdec := decodeWordList_length_le raw
  have hCDx := hCD x.length
  dsimp only at hCDx
  set F := polyBound C D x.length
  have hpair_len : (pairWord x raw).length = 2 * x.length + 1 + raw.length := by
    rw [pairWord_length]; omega
  have hans_len : (pairWord x ((decodeWordList raw).map B)).length ≤
      2 * x.length + 1 + (x.length + polyBound cg dg x.length) := by
    rw [pairWord_length, List.length_map]; omega
  have hte_le := polyBound_mono (c := ce) (d := de) hans_len
  cases hF : F with
  | zero => omega
  | succ f =>
    cases f with
    | zero => omega
    | succ f1 =>
      have h_id1 : evalProg B (.unOp .id) (f1 + 1) x = some (x, x.length + 1) := by
        simp only [evalProg_succ, evalUnPrim, show x.length + 1 ≤ f1 + 1 by omega, ↓reduceIte]
      have h_inner : ∃ uIn, uIn ≤ x.length + 1 + u1 + (pairWord x raw).length + 1 ∧
          evalProg B (.binOp .pair (.unOp .id) Pg.stripQueries) (f1 - (x.length + 1) - 1) x =
            some (pairWord x raw, uIn) := by
        cases hf2 : f1 - (x.length + 1) - 1 with
        | zero => omega
        | succ f2 =>
          cases f2 with
          | zero => omega
          | succ f3 =>
            simp only [evalProg_succ, evalUnPrim, show x.length + 1 ≤ f3 + 1 by omega,
              ↓reduceIte]
            have h1' : evalProg B Pg.stripQueries (f3 + 1 - (x.length + 1)) x = some (raw, u1) := by
              rw [evalProg_stripQueries]; exact evalProg_mono h1 (by omega)
            rw [h1']
            have hcost : x.length + 1 + u1 + (pairWord x raw).length + 1 ≤ f3 + 2 := by omega
            simp only [evalBinPrim, hcost, ↓reduceIte]
            exact ⟨_, le_refl _, rfl⟩
      obtain ⟨uIn, huIn, hIn⟩ := h_inner
      have h_comp1 : ∃ uC1, uC1 ≤ uIn + (decodeWordList raw).length * (raw.length + 4) + 2 ∧
          evalProg B (.comp P_map (.binOp .pair (.unOp .id) Pg.stripQueries)) (f1 - (x.length + 1)) x =
            some ((decodeWordList raw).map B, uC1) := by
        cases hfa : f1 - (x.length + 1) with
        | zero => omega
        | succ fa =>
          simp only [evalProg_succ]
          have hIn' : evalProg B (.binOp .pair (.unOp .id) Pg.stripQueries) fa x =
              some (pairWord x raw, uIn) := by
            have : fa = f1 - (x.length + 1) - 1 := by omega
            rwa [← this] at hIn
          rw [hIn']; simp only [show uIn ≤ fa by omega, ↓reduceIte]
          cases hfb : fa - uIn with
          | zero => omega
          | succ fb =>
            simp only [evalProg_succ, P_map, unpairWord_pairWord]
            have hge : (decodeWordList raw).length * (raw.length + 4) ≤ fb := by
              have hmul : (decodeWordList raw).length * (raw.length + 4) ≤
                  (x.length + polyBound cg dg x.length) *
                    (2 * x.length + 1 + (x.length + polyBound cg dg x.length) + 4) :=
                Nat.mul_le_mul (by omega) (by omega)
              omega
            obtain ⟨uL, huL, hMap⟩ := hmap_eval x (decodeWordList raw) raw.length
              (fun q hq => mem_decodeWordList_length_le hq) fb fb (le_refl fb) hge
            rw [hMap]; exact ⟨uIn + (uL + 1) + 1, by omega, rfl⟩
      obtain ⟨uC1, huC1, hC1⟩ := h_comp1
      have h_id0 : evalProg B (.unOp .id) f1 x = some (x, x.length + 1) := by
        cases f1 with
        | zero => omega
        | succ f1' =>
          simp only [evalProg_succ, evalUnPrim, show x.length + 1 ≤ f1' + 1 by omega, ↓reduceIte]
      have h_pair2 : evalProg B
          (.binOp .pair (.unOp .id) (.comp P_map (.binOp .pair (.unOp .id) Pg.stripQueries)))
          (f1 + 1) x =
          some (pairWord x ((decodeWordList raw).map B),
            x.length + 1 + uC1 + (pairWord x ((decodeWordList raw).map B)).length + 1) := by
        rw [evalProg_succ]; dsimp only
        rw [h_id0]; simp only [show x.length + 1 ≤ f1 by omega, ↓reduceIte]
        rw [hC1]; dsimp only [evalBinPrim]
        have hcost : x.length + 1 + uC1 + (pairWord x ((decodeWordList raw).map B)).length + 1 ≤
            f1 + 1 := by
          have hmul : (decodeWordList raw).length * (raw.length + 4) ≤
              (x.length + polyBound cg dg x.length) *
                (2 * x.length + 1 + (x.length + polyBound cg dg x.length) + 4) :=
            Nat.mul_le_mul (by omega) (by omega)
          omega
        simp only [hcost, ↓reduceIte]
      rw [evalProg_succ]; dsimp only [P_comb]
      rw [h_pair2]; dsimp only
      set uP2 := x.length + 1 + uC1 + (pairWord x ((decodeWordList raw).map B)).length + 1
      have huP2 : uP2 ≤ f1 + 1 := by
        have hmul : (decodeWordList raw).length * (raw.length + 4) ≤
            (x.length + polyBound cg dg x.length) *
              (2 * x.length + 1 + (x.length + polyBound cg dg x.length) + 4) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      simp only [huP2, ↓reduceIte]
      have h2' : evalProg B Pe.stripQueries (f1 + 1 - uP2)
          (pairWord x ((decodeWordList raw).map B)) = some (boolToWord (A x), u2) := by
        rw [evalProg_stripQueries]
        have hmul : (decodeWordList raw).length * (raw.length + 4) ≤
            (x.length + polyBound cg dg x.length) *
              (2 * x.length + 1 + (x.length + polyBound cg dg x.length) + 4) :=
          Nat.mul_le_mul (by omega) (by omega)
        exact evalProg_mono h2 (by omega)
      rw [h2']
      exact ⟨uP2 + u2 + 1, rfl⟩

/-- **Flagship Theorem 1 (BST 1993 — Configuration-Graph De-Adaptivization):**
Every Ladner–Lynch adaptive logspace Turing reduction collapses into a non-adaptive polynomial-time
truth-table reduction (`∀ A B, A ≤_T^{LL-L} B → A ≤_{tt}^p B`). -/
theorem bst93_ll_logspace_turing_subset_poly_tt {A B : Word → Bool} (h : RedTuringLLL A B) :
    RedTTP A B := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨c, d, hpoly⟩ := cfgCount_poly M
  have hq : ∃ cg dg : Nat, ∀ n : Nat,
      (cfgCount M n + 1) * (2 * cfgCount M n + 2) ≤ polyBound cg dg n := by
    refine ⟨4 * (2 * c + 2) * (4 * c + 4) + 16, d + d, fun n => ?_⟩
    have hp := hpoly n
    have h1 : cfgCount M n + 1 ≤ polyBound (c + 1) d n := by
      unfold polyBound at hp ⊢; have := Nat.one_le_pow d (n + 1) (Nat.succ_pos _); nlinarith
    have h2 : 2 * cfgCount M n + 2 ≤ polyBound (2 * c + 2) d n := by
      unfold polyBound at hp ⊢; have := Nat.one_le_pow d (n + 1) (Nat.succ_pos _); nlinarith
    exact le_trans (le_trans (Nat.mul_le_mul h1 h2) (polyBound_mul_le (c + 1) d (2 * c + 2) d n))
      (polyBound_mono_params (by nlinarith) (le_refl _))
  have he : ∃ ce de : Nat, ∀ n : Nat,
      (cfgCount M n + 1) * (cfgCount M n + 1) ≤ polyBound ce de n := by
    refine ⟨4 * (c + 2) * (c + 2) + 8, d + d, fun n => ?_⟩
    have hp := hpoly n
    have h1 : cfgCount M n + 1 ≤ polyBound (c + 1) d n := by
      unfold polyBound at hp ⊢; have := Nat.one_le_pow d (n + 1) (Nat.succ_pos _); nlinarith
    exact le_trans (le_trans (Nat.mul_le_mul h1 h1) (polyBound_mul_le (c + 1) d (c + 1) d n))
      (polyBound_mono_params (by nlinarith) (le_refl _))
  obtain ⟨cg, dg, hcg⟩ := hq
  obtain ⟨ce, de, hce⟩ := he
  refine ⟨.runLLQueries M, .runLLEvalTT M, cg, dg, ce, de, fun x => ?_⟩
  refine ⟨encodeWordList (llQueries M x),
    (cfgCount M x.length + 1) * (2 * cfgCount M x.length + 2),
    (cfgCount M x.length + 1) * (cfgCount M x.length + 1), ?_, ?_⟩
  · have hle := hcg x.length
    cases hf : polyBound cg dg x.length with
    | zero =>
      have : 0 < (cfgCount M x.length + 1) * (2 * cfgCount M x.length + 2) := by nlinarith
      omega
    | succ f =>
      simp only [evalProg_succ,
        show (cfgCount M x.length + 1) * (2 * cfgCount M x.length + 2) ≤ f + 1 by omega,
        ↓reduceIte]
  · have hlen : x.length ≤ (pairWord x ((decodeWordList (encodeWordList (llQueries M x))).map B)).length := by
      rw [pairWord_length]; omega
    have hle := le_trans (hce x.length) (polyBound_mono hlen)
    have hll : llEvalTT M x ((llQueries M x).map B) = A x := by
      have hx := hM x; unfold runLL at hx
      cases hr : runStepsLL B M x (cfgCount M x.length * cfgCount M x.length)
          (initCfg M x.length, []) with
      | none => simp [hr] at hx
      | some p =>
        simp only [hr, Option.map_some, Option.some.injEq] at hx
        rw [← hx]; exact llEvalTT_eq_of_runStepsLL B M x hr
    cases hf : polyBound ce de
        (pairWord x ((decodeWordList (encodeWordList (llQueries M x))).map B)).length with
    | zero =>
      have : 0 < (cfgCount M x.length + 1) * (cfgCount M x.length + 1) := by nlinarith
      omega
    | succ f =>
      simp only [evalProg_succ, unpairWord_pairWord, decodeWordList_encodeWordList,
        show (cfgCount M x.length + 1) * (cfgCount M x.length + 1) ≤ f + 1 by omega,
        ↓reduceIte, hll]

end PNP.BST93
