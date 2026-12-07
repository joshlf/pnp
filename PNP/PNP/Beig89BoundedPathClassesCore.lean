/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Beigel (1989) Core: Clocked Bounded-Path Oracle Classes & Witness-Path Adversary

This module establishes the concrete computational and combinatorial foundation for Richard Beigel's
paper *"On the relativized power of additional accepting paths"* (*Proceedings of the Fourth Annual
Structure in Complexity Theory Conference (SCT '89)*, pp. 216–224, 1989,
`doi:10.1109/sct.1989.41827`):

1. **Concrete Clocked Nondeterministic Oracle Machine Model (`OracleStmt`, `NondetOracleProg`):**
   An explicit finite-syntax register-word imperative language with bit operations, equality/constant
   checks, polynomial-index witness splitting (`splitPoly`), length-bounded loops, metered
   subroutine calls (`runSubWord`), and oracle queries (`query`). Every step deducts physically
   realistic length-bounded fuel, yielding unconditional query-count bounds (`queries.length ≤ fuel`),
   exact oracle-agreement locality (`evalStmt_oracle_congr`), and query-length bounds
   (`evalStmt_length_bound`).
2. **Relativized Bounded-Path Classes (`InPRel`, `InUPkRel`, `InUPRel`, `InFewPRel`, `InNPRel`):**
   Exact accepting-path counts `accPaths M A x` over all `2^(wBound |x|)` bitstring witnesses, with
   zero vacuous wrappers.
3. **Exact Structural Hierarchy & Closure Lattice (`beig89_bounded_path_lattice`):**
   Unconditionally for every oracle `A : Word → Bool`:
   - `P^A ⊆ UP^A = UP_1^A ⊆ UP_2^A ⊆ ... ⊆ UP_k^A ⊆ UP_{k+1}^A ⊆ FewP^A ⊆ NP^A`,
   - `P^A` is closed under complement,
   - `UP_{k_1}^A` and `UP_{k_2}^A` close into `UP_{k_1 + k_2}^A` under union and
     `UP_{k_1 · k_2}^A` under intersection,
   - `UP_k^A` and `FewP^A` are closed under union, intersection, and polynomial-time deterministic
     oracle many-one reductions (`≤_m^{p, A}`).
4. **Greedy Independent-Set & Witness-Path Bottleneck Lemma (`beig89_greedy_independent_set`,
   `beig89_k_path_covering_obstruction`):**
   Every directed graph on `V` with out-degree `≤ t` has an independent set of size `m` whenever
   `(m - 1) * (2 * t + 1) < |V|`. Applied to single-string oracle extensions `O ∪ {q}` over a
   candidate set `C` disjoint from `O`, any `t`-query machine rejecting `O` and accepting every
   singleton `O ∪ {q}` (`q ∈ C`) is forced to exhibit `≥ m` distinct accepting paths simultaneously
   on an `m`-element subset `S ⊆ C`.
-/

set_option autoImplicit false

namespace PNP.Beig89

open scoped BigOperators

/-! ## Section 1: Binary Words, Bitstring Enumeration, and Polynomial Bounds -/

/-- Binary words over `{false, true}`, definitionally equal to `List Bool`. -/
abbrev Word := List Bool

/-- Concrete polynomial bound `n ↦ c * n ^ d + c0` over `Nat`. -/
structure PolyBound where
  -- Leading multiplicative coefficient.
  c : Nat
  -- Polynomial degree.
  d : Nat
  -- Additive constant term.
  c0 : Nat
  deriving DecidableEq, Repr

/-- Evaluates a concrete polynomial bound `p` at `n`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat :=
  p.c * n ^ p.d + p.c0

/-- Monotonicity of polynomial evaluation. -/
theorem PolyBound.eval_mono (p : PolyBound) {n m : Nat} (h : n ≤ m) :
    p.eval n ≤ p.eval m := by
  unfold PolyBound.eval
  exact Nat.add_le_add_right (Nat.mul_le_mul_left p.c (Nat.pow_le_pow_left h p.d)) p.c0

/-- Constant polynomial `n ↦ k`. -/
def PolyBound.const (k : Nat) : PolyBound := ⟨0, 0, k⟩

/-- Evaluating `PolyBound.const k` returns `k`. -/
@[simp] theorem PolyBound.eval_const (k n : Nat) : (PolyBound.const k).eval n = k := by
  simp [PolyBound.const, PolyBound.eval]

/-- Identity polynomial `n ↦ n`. -/
def PolyBound.idPoly : PolyBound := ⟨1, 1, 0⟩

/-- Evaluating `PolyBound.idPoly` at `n` returns `n`. -/
@[simp] theorem PolyBound.eval_idPoly (n : Nat) : PolyBound.idPoly.eval n = n := by
  simp [PolyBound.idPoly, PolyBound.eval]

/-- Upper-bound polynomial for the pointwise sum `p.eval n + q.eval n`. -/
def PolyBound.addBound (p q : PolyBound) : PolyBound :=
  ⟨p.c + q.c, max p.d q.d, p.c + p.c0 + q.c + q.c0⟩

/-- Pointwise bound: `p.eval n + q.eval n ≤ (p.addBound q).eval n`. -/
theorem PolyBound.le_addBound (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.addBound q).eval n := by
  simp only [PolyBound.eval, PolyBound.addBound]
  cases n with
  | zero =>
    have h1 : 0 ^ p.d ≤ 1 := by cases p.d <;> simp
    have h2 : 0 ^ q.d ≤ 1 := by cases q.d <;> simp
    have hm1 : p.c * 0 ^ p.d ≤ p.c := by simpa using Nat.mul_le_mul_left p.c h1
    have hm2 : q.c * 0 ^ q.d ≤ q.c := by simpa using Nat.mul_le_mul_left q.c h2
    omega
  | succ k =>
    have hpos : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have h1 : (k + 1) ^ p.d ≤ (k + 1) ^ max p.d q.d :=
      Nat.pow_le_pow_right hpos (le_max_left _ _)
    have h2 : (k + 1) ^ q.d ≤ (k + 1) ^ max p.d q.d :=
      Nat.pow_le_pow_right hpos (le_max_right _ _)
    have hm1 : p.c * (k + 1) ^ p.d ≤ p.c * (k + 1) ^ max p.d q.d :=
      Nat.mul_le_mul_left p.c h1
    have hm2 : q.c * (k + 1) ^ q.d ≤ q.c * (k + 1) ^ max p.d q.d :=
      Nat.mul_le_mul_left q.c h2
    rw [Nat.add_mul]
    omega

/-- Upper-bound polynomial for the pointwise product `p.eval n * q.eval n`. -/
def PolyBound.mulBound (p q : PolyBound) : PolyBound :=
  ⟨(p.c + p.c0) * (q.c + q.c0), p.d + q.d, (p.c + p.c0) * (q.c + q.c0)⟩

/-- Pointwise bound: `p.eval n * q.eval n ≤ (p.mulBound q).eval n`. -/
theorem PolyBound.le_mulBound (p q : PolyBound) (n : Nat) :
    p.eval n * q.eval n ≤ (p.mulBound q).eval n := by
  unfold PolyBound.eval PolyBound.mulBound
  cases n with
  | zero =>
    have h1 : 0 ^ p.d ≤ 1 := by cases p.d <;> simp
    have h2 : 0 ^ q.d ≤ 1 := by cases q.d <;> simp
    have hp : p.c * 0 ^ p.d + p.c0 ≤ p.c + p.c0 := by
      have := Nat.mul_le_mul_left p.c h1; omega
    have hq : q.c * 0 ^ q.d + q.c0 ≤ q.c + q.c0 := by
      have := Nat.mul_le_mul_left q.c h2; omega
    exact le_trans (Nat.mul_le_mul hp hq) (Nat.le_add_left _ _)
  | succ k =>
    have h1 : 1 ≤ (k + 1) ^ p.d := Nat.one_le_pow _ _ (Nat.succ_pos k)
    have h2 : 1 ≤ (k + 1) ^ q.d := Nat.one_le_pow _ _ (Nat.succ_pos k)
    have hp : p.c * (k + 1) ^ p.d + p.c0 ≤ (p.c + p.c0) * (k + 1) ^ p.d := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left p.c0 h1) _
    have hq : q.c * (k + 1) ^ q.d + q.c0 ≤ (q.c + q.c0) * (k + 1) ^ q.d := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left q.c0 h2) _
    have hmul := Nat.mul_le_mul hp hq
    have hrew : ((p.c + p.c0) * (k + 1) ^ p.d) * ((q.c + q.c0) * (k + 1) ^ q.d) =
        ((p.c + p.c0) * (q.c + q.c0)) * (k + 1) ^ (p.d + q.d) := by
      rw [Nat.pow_add]; ring
    rw [hrew] at hmul
    exact le_trans hmul (Nat.le_add_right _ _)

/-- Upper-bound polynomial for the composition `p.eval (q.eval n)`. -/
def PolyBound.compBound (p q : PolyBound) : PolyBound :=
  ⟨p.c * (q.c + q.c0) ^ p.d, q.d * p.d, p.eval (q.c + q.c0)⟩

/-- Pointwise bound: `p.eval (q.eval n) ≤ (p.compBound q).eval n`. -/
theorem PolyBound.le_compBound (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.compBound q).eval n := by
  cases n with
  | zero =>
    have hq0 : q.eval 0 ≤ q.c + q.c0 := by
      unfold PolyBound.eval
      have h0 : 0 ^ q.d ≤ 1 := by cases q.d <;> simp
      have := Nat.mul_le_mul_left q.c h0
      omega
    have hmono := p.eval_mono hq0
    exact le_trans hmono (Nat.le_add_left _ _)
  | succ k =>
    have h1 : 1 ≤ (k + 1) ^ q.d := Nat.one_le_pow _ _ (Nat.succ_pos k)
    have hq : q.eval (k + 1) ≤ (q.c + q.c0) * (k + 1) ^ q.d := by
      unfold PolyBound.eval
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left q.c0 h1) _
    have hpow : (q.eval (k + 1)) ^ p.d ≤ (q.c + q.c0) ^ p.d * (k + 1) ^ (q.d * p.d) := by
      calc (q.eval (k + 1)) ^ p.d
          ≤ ((q.c + q.c0) * (k + 1) ^ q.d) ^ p.d := Nat.pow_le_pow_left hq p.d
        _ = (q.c + q.c0) ^ p.d * ((k + 1) ^ q.d) ^ p.d := Nat.mul_pow _ _ _
        _ = (q.c + q.c0) ^ p.d * (k + 1) ^ (q.d * p.d) := by rw [Nat.pow_mul]
    have hmul : p.c * (q.eval (k + 1)) ^ p.d ≤
        p.c * (q.c + q.c0) ^ p.d * (k + 1) ^ (q.d * p.d) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left p.c hpow
    have hc0 : p.c0 ≤ p.eval (q.c + q.c0) := Nat.le_add_left _ _
    unfold PolyBound.eval PolyBound.compBound
    exact Nat.add_le_add hmul hc0

/-- Complete enumeration of all `2 ^ m` binary words of exact length `m`. -/
def wordsOfLen : Nat → List Word
  | 0 => [[]]
  | m + 1 =>
      (wordsOfLen m).map (fun w => false :: w) ++
      (wordsOfLen m).map (fun w => true :: w)

/-- Membership characterization for `wordsOfLen m`: precisely the words of length `m`. -/
theorem mem_wordsOfLen {m : Nat} {w : Word} : w ∈ wordsOfLen m ↔ w.length = m := by
  induction m generalizing w with
  | zero =>
    simp [wordsOfLen]
  | succ m ih =>
    cases w with
    | nil =>
      simp [wordsOfLen]
    | cons b ws =>
      cases b <;> simp [wordsOfLen, ih]

/-- Every list `wordsOfLen m` has no duplicate entries. -/
theorem nodup_wordsOfLen (m : Nat) : (wordsOfLen m).Nodup := by
  induction m with
  | zero => simp [wordsOfLen]
  | succ m ih =>
    rw [wordsOfLen, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => List.cons.inj h |>.2),
            ih.map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
    intro a ha b hb
    simp only [List.mem_map] at ha hb
    rcases ha with ⟨_, _, rfl⟩
    rcases hb with ⟨_, _, rfl⟩
    simp

/-- `wordsOfLen m` contains exactly `2 ^ m` words. -/
theorem length_wordsOfLen (m : Nat) : (wordsOfLen m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [wordsOfLen, ih, Nat.pow_succ, Nat.mul_two]

/-- Finite set of all `2 ^ m` binary words of length `m`. -/
def wordsOfLenFinset (m : Nat) : Finset Word :=
  (wordsOfLen m).toFinset

/-- Membership characterization for `wordsOfLenFinset m`. -/
theorem mem_wordsOfLenFinset {m : Nat} {w : Word} :
    w ∈ wordsOfLenFinset m ↔ w.length = m := by
  simp [wordsOfLenFinset, mem_wordsOfLen]

/-- Cardinality of `wordsOfLenFinset m` is `2 ^ m`. -/
theorem card_wordsOfLenFinset (m : Nat) : (wordsOfLenFinset m).card = 2 ^ m := by
  rw [wordsOfLenFinset, List.toFinset_card_of_nodup (nodup_wordsOfLen m), length_wordsOfLen]

/-! ## Section 2: Concrete Clocked Oracle Machine Model (`OracleStmt`, `NondetOracleProg`) -/

/-- Register bank mapping register indices `Nat` to binary words. -/
abbrev RegEnv := Nat → Word

/-- Initial register bank with input word `x` in register `0`, witness `w` in register `1`,
and empty words in all other registers. -/
def initEnv (x w : Word) : RegEnv
  | 0 => x
  | 1 => w
  | _ => []

/-- Reading register `0` from `initEnv x w` yields input `x`. -/
@[simp] theorem initEnv_zero (x w : Word) : initEnv x w 0 = x := rfl

/-- Reading register `1` from `initEnv x w` yields witness `w`. -/
@[simp] theorem initEnv_one (x w : Word) : initEnv x w 1 = w := rfl

/-- Reading any register `≥ 2` from `initEnv x w` yields `[]`. -/
@[simp] theorem initEnv_add_two (x w : Word) (n : Nat) : initEnv x w (n + 2) = [] := rfl

/-- Pointwise register update `env[r := val]`. -/
def setReg (env : RegEnv) (r : Nat) (val : Word) : RegEnv :=
  fun i => if i = r then val else env i

/-- Reading the updated register returns `val`. -/
@[simp] theorem setReg_self (env : RegEnv) (r : Nat) (val : Word) :
    setReg env r val r = val := by
  simp [setReg]

/-- Reading a distinct register is unaffected by `setReg`. -/
@[simp] theorem setReg_other {env : RegEnv} {r i : Nat} (h : i ≠ r) (val : Word) :
    setReg env r val i = env i := by
  simp [setReg, h]

/-- Concrete finite-syntax clocked oracle program AST operating on `RegEnv`.
Every primitive charges length-proportional fuel, and `query` records the exact queried word. -/
inductive OracleStmt : Type where
  -- No-op step (cost `1`).
  | skip
  -- Store constant word `val` into register `dst` (cost `|val| + 1`).
  | setConst (dst : Nat) (val : Word)
  -- Copy register `src` into `dst` (cost `|env src| + 1`).
  | copy (dst src : Nat)
  -- Prepend bit `b` onto register `dst` (cost `1`).
  | pushBit (dst : Nat) (b : Bool)
  -- Split head bit of `src`: sets `dstBit` to `[true]` if head is `true` else `[]`,
  -- and `dstTail` to the tail (cost `1`).
  | popHead (dstBit dstTail src : Nat)
  -- Concatenate `src1` and `src2` into `dst` (cost `|env src1| + |env src2| + 1`).
  | append (dst src1 src2 : Nat)
  -- Word equality test: sets `dst` to `[true]` iff `env src1 = env src2`
  -- (cost `|env src1| + |env src2| + 1`).
  | eqWord (dst src1 src2 : Nat)
  -- Emptiness test: sets `dst` to `[true]` iff `env src = []` (cost `1`).
  | isNil (dst src : Nat)
  -- Uniform-bit test: sets `dst` to `[true]` iff every bit of `env src` equals `b`
  -- (cost `|env src| + 1`).
  | allBit (dst src : Nat) (b : Bool)
  -- Split `env src` at polynomial index `k = p.eval |env lenReg|` into `take k` (`dstTake`)
  -- and `drop k` (`dstDrop`) (cost `|env src| + 1`).
  | splitPoly (dstTake dstDrop src lenReg : Nat) (p : PolyBound)
  -- Query the oracle on `q = env addr`, storing `[true]` if `A q = true` else `[]` in `dst`,
  -- and appending `q` to the query log (cost `1`).
  | query (dst addr : Nat)
  -- Sequential composition `s1; s2`.
  | seq (s1 s2 : OracleStmt)
  -- Conditional branch on `(env cond) ≠ []`.
  | ite (cond : Nat) (tBranch fBranch : OracleStmt)
  -- Length-bounded loop repeating `body` `|env boundReg|` times.
  | loopLen (boundReg : Nat) (body : OracleStmt)
  -- Clocked isolated subroutine call: executes `body` on `initEnv (env inReg) (env witReg)`
  -- with exact clock `subFuel = tBound.eval |env inReg|`, writing `env' 0` (or `[]` on timeout)
  -- into `dst` (cost `subFuel + 1`).
  | runSubWord (dst inReg witReg : Nat) (tBound : PolyBound) (body : OracleStmt)
  deriving DecidableEq, Repr

/-- Result of executing an `OracleStmt` with step budget `fuel`. -/
structure EvalRes where
  -- Whether execution completed within the step budget without timing out.
  done : Bool
  -- Remaining unused step budget.
  remFuel : Nat
  -- Resulting register bank.
  env : RegEnv
  -- Ordered list of oracle queries issued during execution.
  queries : List Word

/-- Helper executing a single metered primitive step of cost `cost`. -/
def runPrim (fuel cost : Nat) (env : RegEnv) (env' : RegEnv) (qs : List Word) : EvalRes :=
  if cost ≤ fuel then
    ⟨true, fuel - cost, env', qs⟩
  else
    ⟨false, 0, env, []⟩

/-- Iterates a step function `n` times while `done = true`, threading fuel, registers, and
queries. -/
def evalLoop (step : Nat → RegEnv → EvalRes) : Nat → Nat → RegEnv → EvalRes
  | 0, fuel, env => ⟨true, fuel, env, []⟩
  | n + 1, fuel, env =>
      let r1 := step fuel env
      if r1.done then
        let r2 := evalLoop step n r1.remFuel r1.env
        ⟨r2.done, r2.remFuel, r2.env, r1.queries ++ r2.queries⟩
      else
        ⟨false, 0, r1.env, r1.queries⟩

/-- Clocked operational semantics of `OracleStmt` relative to oracle `A : Word → Bool`. -/
def evalStmt (A : Word → Bool) (fuel : Nat) (s : OracleStmt) (env : RegEnv) : EvalRes :=
  match s with
  | .skip => runPrim fuel 1 env env []
  | .setConst dst val =>
      runPrim fuel (val.length + 1) env (setReg env dst val) []
  | .copy dst src =>
      let v := env src
      runPrim fuel (v.length + 1) env (setReg env dst v) []
  | .pushBit dst b =>
      runPrim fuel 1 env (setReg env dst (b :: env dst)) []
  | .popHead dstBit dstTail src =>
      let (bitVal, tailVal) :=
        match env src with
        | [] => ([], [])
        | b :: bs => (if b then [true] else [], bs)
      runPrim fuel 1 env (setReg (setReg env dstBit bitVal) dstTail tailVal) []
  | .append dst s1 s2 =>
      let v1 := env s1
      let v2 := env s2
      runPrim fuel (v1.length + v2.length + 1) env (setReg env dst (v1 ++ v2)) []
  | .eqWord dst s1 s2 =>
      let v1 := env s1
      let v2 := env s2
      let res := if v1 == v2 then [true] else []
      runPrim fuel (v1.length + v2.length + 1) env (setReg env dst res) []
  | .isNil dst src =>
      let res := if (env src).isEmpty then [true] else []
      runPrim fuel 1 env (setReg env dst res) []
  | .allBit dst src b =>
      let v := env src
      let res := if v.all (· == b) then [true] else []
      runPrim fuel (v.length + 1) env (setReg env dst res) []
  | .splitPoly dstTake dstDrop src lenReg p =>
      let v := env src
      let k := p.eval (env lenReg).length
      runPrim fuel (v.length + 1) env
        (setReg (setReg env dstTake (v.take k)) dstDrop (v.drop k)) []
  | .query dst addr =>
      let q := env addr
      let res := if A q then [true] else []
      runPrim fuel 1 env (setReg env dst res) [q]
  | .seq s1 s2 =>
      let r1 := evalStmt A fuel s1 env
      if r1.done then
        let r2 := evalStmt A r1.remFuel s2 r1.env
        ⟨r2.done, r2.remFuel, r2.env, r1.queries ++ r2.queries⟩
      else
        ⟨false, 0, r1.env, r1.queries⟩
  | .ite cond tBranch fBranch =>
      if !(env cond).isEmpty then
        evalStmt A fuel tBranch env
      else
        evalStmt A fuel fBranch env
  | .loopLen boundReg body =>
      evalLoop (fun f e => evalStmt A f body e) (env boundReg).length fuel env
  | .runSubWord dst inReg witReg tBound body =>
      let xSub := env inReg
      let wSub := env witReg
      let subFuel := tBound.eval xSub.length
      if subFuel + 1 ≤ fuel then
        let rSub := evalStmt A subFuel body (initEnv xSub wSub)
        let outVal := if rSub.done then rSub.env 0 else []
        ⟨true, fuel - (subFuel + 1), setReg env dst outVal, rSub.queries⟩
      else
        ⟨false, 0, env, []⟩

/-- Fuel accounting invariant: `queries.length + remFuel ≤ fuel` for every execution. -/
theorem evalStmt_queries_add_remFuel_le (A : Word → Bool) (s : OracleStmt) :
    ∀ (fuel : Nat) (env : RegEnv),
      (evalStmt A fuel s env).queries.length + (evalStmt A fuel s env).remFuel ≤ fuel := by
  induction s with
  | skip => intro f e; simp only [evalStmt, runPrim]; split_ifs <;> simp
  | setConst _ _ => intro f e; simp only [evalStmt, runPrim]; split_ifs <;> simp
  | copy _ _ => intro f e; simp only [evalStmt, runPrim]; split_ifs <;> simp
  | pushBit _ _ => intro f e; simp only [evalStmt, runPrim]; split_ifs <;> simp
  | popHead _ _ _ => intro f e; simp only [evalStmt, runPrim]; split_ifs <;> simp
  | append _ _ _ => intro f e; simp only [evalStmt, runPrim]; split_ifs <;> simp
  | eqWord _ _ _ => intro f e; simp only [evalStmt, runPrim]; split_ifs <;> simp
  | isNil _ _ => intro f e; simp only [evalStmt, runPrim]; split_ifs <;> simp
  | allBit _ _ _ => intro f e; simp only [evalStmt, runPrim]; split_ifs <;> simp
  | splitPoly _ _ _ _ _ => intro f e; simp only [evalStmt, runPrim]; split_ifs <;> simp
  | query _ _ => intro f e; simp only [evalStmt, runPrim]; split_ifs <;> simp <;> omega
  | seq s1 s2 ih1 ih2 =>
    intro f e
    simp only [evalStmt]
    have h1 := ih1 f e
    split_ifs with hd
    · have h2 := ih2 (evalStmt A f s1 e).remFuel (evalStmt A f s1 e).env
      simp only [List.length_append]
      omega
    · simp only
      omega
  | ite cond t f iht ihf =>
    intro fuel e
    simp only [evalStmt]
    split_ifs
    · exact iht fuel e
    · exact ihf fuel e
  | loopLen boundReg body ih =>
    intro fuel e
    simp only [evalStmt]
    suffices ∀ n f env,
        (evalLoop (fun f' e' => evalStmt A f' body e') n f env).queries.length +
        (evalLoop (fun f' e' => evalStmt A f' body e') n f env).remFuel ≤ f by
      exact this _ _ _
    intro n
    induction n with
    | zero => intro f env; simp [evalLoop]
    | succ n ihn =>
      intro f env
      simp only [evalLoop]
      have h1 := ih f env
      split_ifs with hd
      · have h2 := ihn (evalStmt A f body env).remFuel (evalStmt A f body env).env
        simp only [List.length_append]
        omega
      · simp only
        omega
  | runSubWord dst inReg witReg tBound body ih =>
    intro f e
    simp only [evalStmt]
    by_cases hle : tBound.eval (e inReg).length + 1 ≤ f
    · simp only [hle, ↓reduceIte]
      have hsub := ih (tBound.eval (e inReg).length) (initEnv (e inReg) (e witReg))
      omega
    · simp only [hle, ↓reduceIte]; simp

/-- Unconditional query-count bound: any execution with clock `fuel` makes at most `fuel`
oracle queries. -/
theorem evalStmt_queries_length_le (A : Word → Bool) (fuel : Nat) (s : OracleStmt) (env : RegEnv) :
    (evalStmt A fuel s env).queries.length ≤ fuel := by
  have h := evalStmt_queries_add_remFuel_le A s fuel env
  omega

/-- Remaining fuel never exceeds initial fuel. -/
theorem evalStmt_remFuel_le (A : Word → Bool) (fuel : Nat) (s : OracleStmt) (env : RegEnv) :
    (evalStmt A fuel s env).remFuel ≤ fuel := by
  have h := evalStmt_queries_add_remFuel_le A s fuel env
  omega

/-- Exact oracle-locality theorem: if `B` agrees with `A` on every word queried during
`evalStmt A fuel s env`, then `evalStmt B fuel s env` produces the identical result. -/
theorem evalStmt_oracle_congr {A B : Word → Bool} (s : OracleStmt) :
    ∀ (fuel : Nat) (env : RegEnv),
      (∀ q ∈ (evalStmt A fuel s env).queries, B q = A q) →
      evalStmt B fuel s env = evalStmt A fuel s env := by
  induction s with
  | skip => intro _ _ _; rfl
  | setConst _ _ => intro _ _ _; rfl
  | copy _ _ => intro _ _ _; rfl
  | pushBit _ _ => intro _ _ _; rfl
  | popHead _ _ _ => intro _ _ _; rfl
  | append _ _ _ => intro _ _ _; rfl
  | eqWord _ _ _ => intro _ _ _; rfl
  | isNil _ _ => intro _ _ _; rfl
  | allBit _ _ _ => intro _ _ _; rfl
  | splitPoly _ _ _ _ _ => intro _ _ _; rfl
  | query dst addr =>
    intro fuel env hq
    simp only [evalStmt, runPrim] at hq ⊢
    by_cases hle : 1 ≤ fuel
    · simp only [hle, ↓reduceIte] at hq ⊢
      have heq : B (env addr) = A (env addr) := hq (env addr) (by simp)
      simp [heq]
    · simp only [hle, ↓reduceIte]
  | seq s1 s2 ih1 ih2 =>
    intro fuel env hq
    simp only [evalStmt] at hq ⊢
    by_cases hd : (evalStmt A fuel s1 env).done = true
    · have hq1 : ∀ q ∈ (evalStmt A fuel s1 env).queries, B q = A q := by
        intro q hmem
        apply hq
        simp [hd, hmem]
      have heq1 := ih1 fuel env hq1
      have hq2 : ∀ q ∈ (evalStmt A (evalStmt A fuel s1 env).remFuel s2
          (evalStmt A fuel s1 env).env).queries, B q = A q := by
        intro q hmem
        apply hq
        simp [hd, hmem]
      have heq2 := ih2 _ _ hq2
      rw [heq1, hd]
      simp [heq2]
    · have hdf : (evalStmt A fuel s1 env).done = false := Bool.eq_false_iff.mpr hd
      have hq1 : ∀ q ∈ (evalStmt A fuel s1 env).queries, B q = A q := by
        intro q hmem
        apply hq
        simp [hdf, hmem]
      have heq1 := ih1 fuel env hq1
      rw [heq1, hdf]
      simp
  | ite cond t f iht ihf =>
    intro fuel env hq
    simp only [evalStmt] at hq ⊢
    split_ifs at hq ⊢
    · exact iht fuel env hq
    · exact ihf fuel env hq
  | loopLen boundReg body ih =>
    intro fuel env hq
    simp only [evalStmt] at hq ⊢
    suffices ∀ n f e,
        (∀ q ∈ (evalLoop (fun f' e' => evalStmt A f' body e') n f e).queries, B q = A q) →
        evalLoop (fun f' e' => evalStmt B f' body e') n f e =
        evalLoop (fun f' e' => evalStmt A f' body e') n f e by
      exact this _ _ _ hq
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ihn =>
      intro f e hql
      simp only [evalLoop] at hql ⊢
      by_cases hd : (evalStmt A f body e).done = true
      · have hq1 : ∀ q ∈ (evalStmt A f body e).queries, B q = A q := by
          intro q hm; apply hql; simp [hd, hm]
        have heq1 := ih f e hq1
        have hq2 : ∀ q ∈ (evalLoop (fun f' e' => evalStmt A f' body e') n
            (evalStmt A f body e).remFuel (evalStmt A f body e).env).queries, B q = A q := by
          intro q hm; apply hql; simp [hd, hm]
        have heq2 := ihn _ _ hq2
        rw [heq1, hd]
        simp [heq2]
      · have hdf : (evalStmt A f body e).done = false := Bool.eq_false_iff.mpr hd
        have hq1 : ∀ q ∈ (evalStmt A f body e).queries, B q = A q := by
          intro q hm; apply hql; simp [hdf, hm]
        have heq1 := ih f e hq1
        rw [heq1, hdf]
        simp
  | runSubWord dst inReg witReg tBound body ih =>
    intro fuel env hq
    simp only [evalStmt] at hq ⊢
    by_cases hle : tBound.eval (env inReg).length + 1 ≤ fuel
    · simp only [hle, ↓reduceIte] at hq ⊢
      have hsub := ih (tBound.eval (env inReg).length) (initEnv (env inReg) (env witReg)) hq
      rw [hsub]
    · simp only [hle, ↓reduceIte]

/-- Physical length-growth bound: if all input registers have length `≤ L`, then every register
value and every oracle query produced during `evalStmt A fuel s env` has length
`≤ L + (fuel - remFuel)` (and in particular `≤ L + fuel`). -/
theorem evalStmt_length_bound (A : Word → Bool) (s : OracleStmt) :
    ∀ (fuel L : Nat) (env : RegEnv),
      (∀ r, (env r).length ≤ L) →
      (∀ r, ((evalStmt A fuel s env).env r).length ≤ L + (fuel - (evalStmt A fuel s env).remFuel)) ∧
      (∀ q ∈ (evalStmt A fuel s env).queries,
        q.length ≤ L + (fuel - (evalStmt A fuel s env).remFuel)) := by
  induction s with
  | skip =>
    intro f L e hL
    simp only [evalStmt, runPrim]
    split_ifs <;> refine ⟨fun r => ?_, fun q hq => by simp at hq⟩
    · exact le_trans (hL r) (Nat.le_add_right _ _)
    · exact le_trans (hL r) (Nat.le_add_right _ _)
  | setConst dst val =>
    intro f L e hL
    simp only [evalStmt, runPrim]
    split_ifs with hle
    · refine ⟨fun r => ?_, fun q hq => by simp at hq⟩
      simp only [setReg]
      split_ifs
      · omega
      · exact le_trans (hL r) (Nat.le_add_right _ _)
    · exact ⟨fun r => le_trans (hL r) (Nat.le_add_right _ _), fun q hq => by simp at hq⟩
  | copy dst src =>
    intro f L e hL
    simp only [evalStmt, runPrim]
    split_ifs with hle
    · refine ⟨fun r => ?_, fun q hq => by simp at hq⟩
      simp only [setReg]
      split_ifs
      · exact le_trans (hL src) (Nat.le_add_right _ _)
      · exact le_trans (hL r) (Nat.le_add_right _ _)
    · exact ⟨fun r => le_trans (hL r) (Nat.le_add_right _ _), fun q hq => by simp at hq⟩
  | pushBit dst b =>
    intro f L e hL
    simp only [evalStmt, runPrim]
    split_ifs with hle
    · refine ⟨fun r => ?_, fun q hq => by simp at hq⟩
      simp only [setReg]
      split_ifs
      · have := hL dst; simp; omega
      · exact le_trans (hL r) (Nat.le_add_right _ _)
    · exact ⟨fun r => le_trans (hL r) (Nat.le_add_right _ _), fun q hq => by simp at hq⟩
  | popHead dstBit dstTail src =>
    intro f L e hL
    simp only [evalStmt, runPrim]
    by_cases hle : 1 ≤ f
    · simp only [hle, ↓reduceIte]
      refine ⟨fun r => ?_, fun q hq => by simp at hq⟩
      cases hs : e src with
      | nil =>
        simp only [setReg]
        by_cases h1 : r = dstTail
        · subst h1; simp
        · by_cases h2 : r = dstBit
          · subst h2; simp [h1]
          · simp only [h1, h2, ↓reduceIte]; exact le_trans (hL r) (Nat.le_add_right _ _)
      | cons b bs =>
        have hbs : bs.length ≤ L := by
          have := hL src; rw [hs] at this; simp at this; omega
        simp only [setReg]
        by_cases h1 : r = dstTail
        · subst h1; simp only [↓reduceIte]; omega
        · by_cases h2 : r = dstBit
          · subst h2; simp only [h1, ↓reduceIte]; cases b; · simp
            · simp; omega
          · simp only [h1, h2, ↓reduceIte]; exact le_trans (hL r) (Nat.le_add_right _ _)
    · simp only [hle, ↓reduceIte]
      exact ⟨fun r => le_trans (hL r) (Nat.le_add_right _ _), fun q hq => by simp at hq⟩
  | append dst s1 s2 =>
    intro f L e hL
    simp only [evalStmt, runPrim]
    split_ifs with hle
    · refine ⟨fun r => ?_, fun q hq => by simp at hq⟩
      simp only [setReg]
      split_ifs
      · simp only [List.length_append]; omega
      · exact le_trans (hL r) (Nat.le_add_right _ _)
    · exact ⟨fun r => le_trans (hL r) (Nat.le_add_right _ _), fun q hq => by simp at hq⟩
  | eqWord dst s1 s2 =>
    intro f L e hL
    simp only [evalStmt, runPrim]
    by_cases hle : (e s1).length + (e s2).length + 1 ≤ f
    · simp only [hle, ↓reduceIte]
      refine ⟨fun r => ?_, fun q hq => by simp at hq⟩
      simp only [setReg]
      by_cases hr : r = dst
      · subst hr; simp only [↓reduceIte]; split_ifs; · simp; omega
        · simp
      · simp only [hr, ↓reduceIte]; exact le_trans (hL r) (Nat.le_add_right _ _)
    · simp only [hle, ↓reduceIte]
      exact ⟨fun r => le_trans (hL r) (Nat.le_add_right _ _), fun q hq => by simp at hq⟩
  | isNil dst src =>
    intro f L e hL
    simp only [evalStmt, runPrim]
    by_cases hle : 1 ≤ f
    · simp only [hle, ↓reduceIte]
      refine ⟨fun r => ?_, fun q hq => by simp at hq⟩
      simp only [setReg]
      by_cases hr : r = dst
      · subst hr; simp only [↓reduceIte]; split_ifs; · simp; omega
        · simp
      · simp only [hr, ↓reduceIte]; exact le_trans (hL r) (Nat.le_add_right _ _)
    · simp only [hle, ↓reduceIte]
      exact ⟨fun r => le_trans (hL r) (Nat.le_add_right _ _), fun q hq => by simp at hq⟩
  | allBit dst src b =>
    intro f L e hL
    simp only [evalStmt, runPrim]
    by_cases hle : (e src).length + 1 ≤ f
    · simp only [hle, ↓reduceIte]
      refine ⟨fun r => ?_, fun q hq => by simp at hq⟩
      simp only [setReg]
      by_cases hr : r = dst
      · subst hr; simp only [↓reduceIte]; split_ifs; · simp; omega
        · simp
      · simp only [hr, ↓reduceIte]; exact le_trans (hL r) (Nat.le_add_right _ _)
    · simp only [hle, ↓reduceIte]
      exact ⟨fun r => le_trans (hL r) (Nat.le_add_right _ _), fun q hq => by simp at hq⟩
  | splitPoly dstTake dstDrop src lenReg p =>
    intro f L e hL
    simp only [evalStmt, runPrim]
    by_cases hle : (e src).length + 1 ≤ f
    · simp only [hle, ↓reduceIte]
      refine ⟨fun r => ?_, fun q hq => by simp at hq⟩
      simp only [setReg]
      split_ifs
      · have := hL src; simp; omega
      · have := hL src; simp; omega
      · exact le_trans (hL r) (Nat.le_add_right _ _)
    · simp only [hle, ↓reduceIte]
      exact ⟨fun r => le_trans (hL r) (Nat.le_add_right _ _), fun q hq => by simp at hq⟩
  | query dst addr =>
    intro f L e hL
    simp only [evalStmt, runPrim]
    by_cases hle : 1 ≤ f
    · simp only [hle, ↓reduceIte]
      refine ⟨fun r => ?_, fun q hq => ?_⟩
      · simp only [setReg]
        by_cases hr : r = dst
        · subst hr; simp only [↓reduceIte]; split_ifs; · simp; omega
          · simp
        · simp only [hr, ↓reduceIte]; exact le_trans (hL r) (Nat.le_add_right _ _)
      · simp only [List.mem_singleton] at hq
        subst hq
        exact le_trans (hL addr) (Nat.le_add_right _ _)
    · simp only [hle, ↓reduceIte]
      exact ⟨fun r => le_trans (hL r) (Nat.le_add_right _ _), fun q hq => by simp at hq⟩
  | seq s1 s2 ih1 ih2 =>
    intro f L e hL
    simp only [evalStmt]
    have hr1 := evalStmt_remFuel_le A f s1 e
    obtain ⟨he1, hq1⟩ := ih1 f L e hL
    split_ifs with hd
    · have hr2 := evalStmt_remFuel_le A (evalStmt A f s1 e).remFuel s2 (evalStmt A f s1 e).env
      obtain ⟨he2, hq2⟩ := ih2 (evalStmt A f s1 e).remFuel
        (L + (f - (evalStmt A f s1 e).remFuel)) (evalStmt A f s1 e).env he1
      refine ⟨fun r => ?_, fun q hq => ?_⟩
      · have := he2 r; dsimp only; omega
      · dsimp only at hq ⊢
        simp only [List.mem_append] at hq
        rcases hq with h1 | h2
        · have := hq1 q h1; omega
        · have := hq2 q h2; omega
    · refine ⟨fun r => ?_, fun q hq => ?_⟩
      · have := he1 r; dsimp only; omega
      · have := hq1 q hq; dsimp only; omega
  | ite cond t f iht ihf =>
    intro fuel L e hL
    simp only [evalStmt]
    split_ifs
    · exact iht fuel L e hL
    · exact ihf fuel L e hL
  | loopLen boundReg body ih =>
    intro fuel L e hL
    simp only [evalStmt]
    suffices ∀ n f L' env, (∀ r, (env r).length ≤ L') →
        (∀ r, ((evalLoop (fun f' e' => evalStmt A f' body e') n f env).env r).length ≤
          L' + (f - (evalLoop (fun f' e' => evalStmt A f' body e') n f env).remFuel)) ∧
        (∀ q ∈ (evalLoop (fun f' e' => evalStmt A f' body e') n f env).queries,
          q.length ≤
          L' + (f - (evalLoop (fun f' e' => evalStmt A f' body e') n f env).remFuel)) by
      exact this _ _ _ _ hL
    intro n
    induction n with
    | zero =>
      intro f L' env hL'
      simp [evalLoop]
      exact hL'
    | succ n ihn =>
      intro f L' env hL'
      simp only [evalLoop]
      have hr1 := evalStmt_remFuel_le A f body env
      obtain ⟨he1, hq1⟩ := ih f L' env hL'
      split_ifs with hd
      · have hr2 : (evalLoop (fun f' e' => evalStmt A f' body e') n
            (evalStmt A f body env).remFuel (evalStmt A f body env).env).remFuel ≤
            (evalStmt A f body env).remFuel := by
          have hloop : ∀ k f' e',
              (evalLoop (fun f'' e'' => evalStmt A f'' body e'') k f' e').remFuel ≤ f' := by
            intro k
            induction k with
            | zero => intro f' e'; simp [evalLoop]
            | succ m ihm =>
              intro f' e'
              simp only [evalLoop]
              split_ifs
              · exact le_trans (ihm _ _) (evalStmt_remFuel_le A f' body e')
              · exact Nat.zero_le _
          exact hloop n _ _
        obtain ⟨he2, hq2⟩ := ihn (evalStmt A f body env).remFuel
          (L' + (f - (evalStmt A f body env).remFuel)) (evalStmt A f body env).env he1
        refine ⟨fun r => ?_, fun q hq => ?_⟩
        · have := he2 r; dsimp only; omega
        · dsimp only at hq ⊢
          simp only [List.mem_append] at hq
          rcases hq with h1 | h2
          · have := hq1 q h1; omega
          · have := hq2 q h2; omega
      · refine ⟨fun r => ?_, fun q hq => ?_⟩
        · have := he1 r; dsimp only; omega
        · have := hq1 q hq; dsimp only; omega
  | runSubWord dst inReg witReg tBound body ih =>
    intro f L e hL
    simp only [evalStmt]
    by_cases hle : tBound.eval (e inReg).length + 1 ≤ f
    · simp only [hle, ↓reduceIte]
      have hinit : ∀ r, (initEnv (e inReg) (e witReg) r).length ≤ L := by
        intro r
        cases r with
        | zero => exact hL inReg
        | succ r' =>
          cases r' with
          | zero => exact hL witReg
          | succ _ => simp [initEnv]
      obtain ⟨hesub, hqsub⟩ := ih (tBound.eval (e inReg).length) L (initEnv (e inReg) (e witReg)) hinit
      have hrsub := evalStmt_remFuel_le A (tBound.eval (e inReg).length) body
        (initEnv (e inReg) (e witReg))
      refine ⟨fun r => ?_, fun q hq => ?_⟩
      · simp only [setReg]
        by_cases hr : r = dst
        · subst hr
          simp only [↓reduceIte]
          split_ifs
          · have := hesub 0; omega
          · simp
        · simp only [hr, ↓reduceIte]
          exact le_trans (hL r) (Nat.le_add_right _ _)
      · have := hqsub q hq; omega
    · simp only [hle, ↓reduceIte]
      exact ⟨fun r => le_trans (hL r) (Nat.le_add_right _ _), fun q hq => by simp at hq⟩

/-- Concrete clocked nondeterministic polynomial-time oracle machine: a statement `body`,
a polynomial step clock `tBound`, and a polynomial witness-length bound `wBound`. -/
structure NondetOracleProg where
  -- Program executed on `(input = reg 0, witness = reg 1)`.
  body : OracleStmt
  -- Step clock `|x| ↦ tBound.eval |x|`.
  tBound : PolyBound
  -- Nondeterministic witness length `|x| ↦ wBound.eval |x|`.
  wBound : PolyBound
  deriving DecidableEq, Repr

/-- Runs `M` on input `x` and witness `w` with oracle `A` for `M.tBound.eval x.length` steps. -/
def NondetOracleProg.run (M : NondetOracleProg) (A : Word → Bool) (x w : Word) : EvalRes :=
  evalStmt A (M.tBound.eval x.length) M.body (initEnv x w)

/-- Boolean acceptance of a single computation path `(x, w)` of `M` with oracle `A`. -/
def NondetOracleProg.acceptsPath (M : NondetOracleProg) (A : Word → Bool) (x w : Word) : Bool :=
  let r := M.run A x w
  r.done && !(r.env 0).isEmpty

/-- Ordered list of oracle queries issued along computation path `(x, w)`. -/
def NondetOracleProg.queriesOn (M : NondetOracleProg) (A : Word → Bool) (x w : Word) :
    List Word :=
  (M.run A x w).queries

/-- Query horizon upper-bounding the length of every string queried by `M` on any witness
of length `M.wBound.eval n` for an input of length `n`. -/
def NondetOracleProg.queryHorizon (M : NondetOracleProg) (n : Nat) : Nat :=
  max n (M.wBound.eval n) + M.tBound.eval n

/-- Every query issued by `M` on input `x` and witness `w` (`|w| = M.wBound.eval |x|`) has
length at most `M.queryHorizon |x|`. -/
theorem NondetOracleProg.query_length_le_horizon (M : NondetOracleProg) (A : Word → Bool)
    {x w : Word} (hw : w.length = M.wBound.eval x.length)
    {q : Word} (hq : q ∈ M.queriesOn A x w) :
    q.length ≤ M.queryHorizon x.length := by
  have hinit : ∀ r, (initEnv x w r).length ≤ max x.length (M.wBound.eval x.length) := by
    intro r
    cases r with
    | zero => exact le_max_left _ _
    | succ r' =>
      cases r' with
      | zero => rw [initEnv, hw]; exact le_max_right _ _
      | succ _ => simp [initEnv]
  have hb := (evalStmt_length_bound A M.body (M.tBound.eval x.length)
    (max x.length (M.wBound.eval x.length)) (initEnv x w) hinit).2 q hq
  unfold NondetOracleProg.queryHorizon
  omega

/-- Every path `(x, w)` of `M` makes at most `M.tBound.eval |x|` oracle queries. -/
theorem NondetOracleProg.queriesOn_length_le (M : NondetOracleProg) (A : Word → Bool)
    (x w : Word) : (M.queriesOn A x w).length ≤ M.tBound.eval x.length :=
  evalStmt_queries_length_le A (M.tBound.eval x.length) M.body (initEnv x w)

/-- Oracle-locality for a single path of `M`. -/
theorem NondetOracleProg.run_oracle_congr (M : NondetOracleProg) {A B : Word → Bool}
    (x w : Word) (h : ∀ q ∈ M.queriesOn A x w, B q = A q) :
    M.run B x w = M.run A x w :=
  evalStmt_oracle_congr M.body (M.tBound.eval x.length) (initEnv x w) h

/-- Exact number of accepting computation paths of `M` on input `x` with oracle `A`. -/
def accPaths (M : NondetOracleProg) (A : Word → Bool) (x : Word) : Nat :=
  ((wordsOfLen (M.wBound.eval x.length)).filter (fun w => M.acceptsPath A x w)).length

/-- Characterization of `0 < accPaths M A x`: existence of a length-`M.wBound.eval |x|`
accepting witness. -/
theorem accPaths_pos_iff (M : NondetOracleProg) (A : Word → Bool) (x : Word) :
    0 < accPaths M A x ↔
      ∃ w : Word, w.length = M.wBound.eval x.length ∧ M.acceptsPath A x w = true := by
  unfold accPaths
  rw [List.length_pos_iff_exists_mem]
  simp [List.mem_filter, mem_wordsOfLen]

/-- If `B` agrees with `A` on all strings of length `≤ M.queryHorizon |x|`, then `M` has the
exact same accepting-path count on `x` under `B` and `A`. -/
theorem accPaths_congr_horizon (M : NondetOracleProg) {A B : Word → Bool} (x : Word)
    (h : ∀ q : Word, q.length ≤ M.queryHorizon x.length → B q = A q) :
    accPaths M B x = accPaths M A x := by
  unfold accPaths
  congr 1
  apply List.filter_congr
  intro w hw
  have hlen : w.length = M.wBound.eval x.length := mem_wordsOfLen.mp hw
  have hrun : M.run B x w = M.run A x w :=
    M.run_oracle_congr x w fun q hq => h q (M.query_length_le_horizon A hlen hq)
  simp [NondetOracleProg.acceptsPath, hrun]

/-- Nondeterministic acceptance criterion: `M` decides `L` relative to `A` iff `L x = true`
holds precisely when `M` has at least one accepting path on `x`. -/
def NondetOracleProg.decides (M : NondetOracleProg) (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∀ x : Word, L x = true ↔ 0 < accPaths M A x

/-! ## Section 3: Relativized Complexity Classes (`P^A`, `UP_k^A`, `UP^A`, `FewP^A`, `NP^A`) -/

/-- Relativized deterministic polynomial time `P^A`: zero-witness clocked oracle machines
(so every input has at most `1` path). -/
def InPRel (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ M : NondetOracleProg, M.wBound = PolyBound.const 0 ∧ M.decides A L

/-- Relativized `UP_k^A`: nondeterministic polynomial-time oracle machines with at most `k`
accepting paths on every input `x`. -/
def InUPkRel (k : Nat) (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ M : NondetOracleProg, M.decides A L ∧ ∀ x : Word, accPaths M A x ≤ k

/-- Relativized unambiguous polynomial time `UP^A = UP_1^A`. -/
abbrev InUPRel (A : Word → Bool) (L : Word → Bool) : Prop :=
  InUPkRel 1 A L

/-- Relativized `FewP^A`: nondeterministic polynomial-time oracle machines whose accepting-path
count is bounded by a fixed polynomial `p(|x|)` on every input `x`. -/
def InFewPRel (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ (M : NondetOracleProg) (p : PolyBound),
    M.decides A L ∧ ∀ x : Word, accPaths M A x ≤ p.eval x.length

/-- Relativized `NP^A`: arbitrary clocked nondeterministic polynomial-time oracle machines. -/
def InNPRel (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ M : NondetOracleProg, M.decides A L

/-- Deterministic polynomial-time oracle many-one reduction `L₁ ≤_m^{p, A} L₂`. -/
def PolyOracleRed (A : Word → Bool) (L₁ L₂ : Word → Bool) : Prop :=
  ∃ (body : OracleStmt) (tBound : PolyBound),
    ∀ x : Word,
      L₁ x = L₂ (let r := evalStmt A (tBound.eval x.length) body (initEnv x [])
                 if r.done then r.env 0 else [])

/-! ## Section 4: Structural Hierarchy & Exact Closure Properties -/

/-- For a zero-witness machine (`M.wBound = const 0`), `accPaths M A x ≤ 1`. -/
theorem accPaths_le_one_of_zero_witness {M : NondetOracleProg}
    (hw : M.wBound = PolyBound.const 0) (A : Word → Bool) (x : Word) :
    accPaths M A x ≤ 1 := by
  unfold accPaths
  rw [hw, PolyBound.eval_const]
  calc ((wordsOfLen 0).filter _).length ≤ (wordsOfLen 0).length := List.length_filter_le _ _
    _ = 1 := by rfl

/-- `P^A ⊆ UP^A = UP_1^A` unconditionally for every oracle `A`. -/
theorem inPRel_subset_inUPRel {A L : Word → Bool} (h : InPRel A L) :
    InUPRel A L := by
  rcases h with ⟨M, hw, hdec⟩
  exact ⟨M, hdec, accPaths_le_one_of_zero_witness hw A⟩

/-- Monotonicity of the `UP_k^A` hierarchy: `k₁ ≤ k₂ → UP_{k₁}^A ⊆ UP_{k₂}^A`. -/
theorem inUPkRel_mono {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) {A L : Word → Bool}
    (h : InUPkRel k₁ A L) : InUPkRel k₂ A L := by
  rcases h with ⟨M, hdec, hle⟩
  exact ⟨M, hdec, fun x => le_trans (hle x) hk⟩

/-- `UP_k^A ⊆ FewP^A` unconditionally for every `k` and oracle `A`. -/
theorem inUPkRel_subset_inFewPRel {k : Nat} {A L : Word → Bool}
    (h : InUPkRel k A L) : InFewPRel A L := by
  rcases h with ⟨M, hdec, hle⟩
  exact ⟨M, PolyBound.const k, hdec, fun x => by simpa using hle x⟩

/-- `FewP^A ⊆ NP^A` unconditionally for every oracle `A`. -/
theorem inFewPRel_subset_inNPRel {A L : Word → Bool} (h : InFewPRel A L) :
    InNPRel A L := by
  rcases h with ⟨M, _, hdec, _⟩
  exact ⟨M, hdec⟩

/-- `P^A` is closed under complementation for every oracle `A`. -/
theorem inPRel_compl {A L : Word → Bool} (h : InPRel A L) :
    InPRel A (fun x => !L x) := by
  rcases h with ⟨M, hw, hdec⟩
  let bodyCompl : OracleStmt :=
    .seq (.runSubWord 2 0 1 M.tBound M.body)
      (.ite 2 (.setConst 0 []) (.setConst 0 [true]))
  let tCompl : PolyBound := M.tBound.addBound (PolyBound.const 4)
  let M' : NondetOracleProg := ⟨bodyCompl, tCompl, PolyBound.const 0⟩
  refine ⟨M', rfl, fun x => ?_⟩
  have ht : M.tBound.eval x.length + 3 ≤ tCompl.eval x.length := by
    have hadd := M.tBound.le_addBound (PolyBound.const 4) x.length
    simp only [PolyBound.eval_const] at hadd
    dsimp only [tCompl]
    omega
  have haccM : M.acceptsPath A x [] = true ↔ L x = true := by
    have hd := hdec x
    rw [accPaths_pos_iff] at hd
    rw [hd]
    constructor
    · intro h1; exact ⟨[], by simp [hw], h1⟩
    · rintro ⟨w, hwl, hwa⟩
      have hnil : w = [] := List.eq_nil_of_length_eq_zero (by simpa [hw] using hwl)
      subst hnil; exact hwa
  have hrun' : M'.acceptsPath A x [] = !M.acceptsPath A x [] := by
    unfold NondetOracleProg.acceptsPath NondetOracleProg.run
    simp only [M', bodyCompl, evalStmt]
    have hsub : M.tBound.eval x.length + 1 ≤ tCompl.eval x.length := by omega
    simp only [hsub, ↓reduceIte, initEnv]
    have hrem : 2 ≤ tCompl.eval x.length - (M.tBound.eval x.length + 1) := by omega
    by_cases hdone : (evalStmt A (M.tBound.eval x.length) M.body (initEnv x [])).done = true
    · by_cases hemp : ((evalStmt A (M.tBound.eval x.length) M.body (initEnv x [])).env 0).isEmpty
      · simp [hdone, hemp, runPrim, setReg, hrem]
      · simp only [hdone, hemp, Bool.not_false, ↓reduceIte, setReg_self, runPrim]
        have h1 : 1 ≤ tCompl.eval x.length - (M.tBound.eval x.length + 1) := by omega
        simp [h1, setReg]
    · have hdf : (evalStmt A (M.tBound.eval x.length) M.body (initEnv x [])).done = false :=
        Bool.eq_false_iff.mpr hdone
      simp only [hdf, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, Bool.not_true,
        setReg_self, runPrim]
      simp [hrem, setReg]
  rw [accPaths_pos_iff]
  constructor
  · intro hnot
    refine ⟨[], rfl, ?_⟩
    rw [hrun']
    cases hma : M.acceptsPath A x []
    · rfl
    · exfalso
      have hL := haccM.mp hma
      simp [hL] at hnot
  · rintro ⟨w, hwl, hwa⟩
    have hnil : w = [] := List.eq_nil_of_length_eq_zero (by simpa [M'] using hwl)
    subst hnil
    rw [hrun'] at hwa
    cases hL : L x
    · simp [hL]
    · exfalso
      have hma := haccM.mpr hL
      simp [hma] at hwa

/-! ### Exact Bijective Counting Helpers for Witness Padding & Splitting -/

/-- Predicate checking that a word of length `m` consists of a prefix of length `k` satisfying `P`
followed by `m - k` `false` bits. -/
private def padPred (k : Nat) (P : Word → Bool) (w : Word) : Bool :=
  (w.drop k).all (· == false) && P (w.take k)

/-- Extending a word `u` of length `k ≤ m` with `m - k` trailing `false` bits yields a bijection
between `{u ∈ wordsOfLen k | P u}` and `{w ∈ wordsOfLen m | padPred k P w}`. -/
private theorem count_padded_words {k m : Nat} (hkm : k ≤ m) (P : Word → Bool) :
    ((wordsOfLen m).filter (padPred k P)).length =
      ((wordsOfLen k).filter P).length := by
  let S₁ : Finset Word := ((wordsOfLen k).filter P).toFinset
  let S₂ : Finset Word := ((wordsOfLen m).filter (padPred k P)).toFinset
  have hnd1 : ((wordsOfLen k).filter P).Nodup := (nodup_wordsOfLen k).filter P
  have hnd2 : ((wordsOfLen m).filter (padPred k P)).Nodup := (nodup_wordsOfLen m).filter _
  rw [← List.toFinset_card_of_nodup hnd2, ← List.toFinset_card_of_nodup hnd1]
  change S₂.card = S₁.card
  symm
  refine Finset.card_bij (fun u _ => u ++ List.replicate (m - k) false) ?_ ?_ ?_
  · intro u hu
    simp only [S₁, List.mem_toFinset, List.mem_filter, mem_wordsOfLen] at hu
    simp only [S₂, List.mem_toFinset, List.mem_filter, mem_wordsOfLen, padPred]
    refine ⟨by simp [hu.1]; omega, ?_⟩
    have htk : (u ++ List.replicate (m - k) false).take k = u := by
      rw [List.take_append_of_le_length (by omega), hu.1.symm, List.take_length]
    have hdr : (u ++ List.replicate (m - k) false).drop k = List.replicate (m - k) false := by
      rw [← hu.1, List.drop_left]
    simp [htk, hdr, hu.2]
  · intro u₁ hu₁ u₂ hu₂ heq
    simp only [S₁, List.mem_toFinset, List.mem_filter, mem_wordsOfLen] at hu₁ hu₂
    exact (List.append_inj heq (by rw [hu₁.1, hu₂.1])).1
  · intro w hw
    simp only [S₂, List.mem_toFinset, List.mem_filter, mem_wordsOfLen, padPred,
      Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hw
    refine ⟨w.take k, ?_, ?_⟩
    · simp only [S₁, List.mem_toFinset, List.mem_filter, mem_wordsOfLen]
      exact ⟨by simp [hw.1, hkm], hw.2.2⟩
    · have hdr : w.drop k = List.replicate (m - k) false := by
        apply List.eq_replicate_iff.mpr
        exact ⟨by simp [hw.1], fun b hb => hw.2.1 b hb⟩
      rw [← hdr, List.take_append_drop]

/-- Exact witness-splitting count for product predicates on `wordsOfLen m` (`k₁ + k₂ ≤ m`). -/
private theorem count_split_pair_words {k₁ k₂ m : Nat} (hk : k₁ + k₂ ≤ m)
    (P₁ P₂ : Word → Bool) :
    ((wordsOfLen m).filter (fun w =>
      ((w.drop k₁).drop k₂).all (· == false) && P₁ (w.take k₁) && P₂ ((w.drop k₁).take k₂))).length =
      ((wordsOfLen k₁).filter P₁).length * ((wordsOfLen k₂).filter P₂).length := by
  let S₁ : Finset Word := ((wordsOfLen k₁).filter P₁).toFinset
  let S₂ : Finset Word := ((wordsOfLen k₂).filter P₂).toFinset
  let Ppair : Word → Bool := fun w =>
    ((w.drop k₁).drop k₂).all (· == false) && P₁ (w.take k₁) && P₂ ((w.drop k₁).take k₂)
  let S : Finset Word := ((wordsOfLen m).filter Ppair).toFinset
  have hnd1 : ((wordsOfLen k₁).filter P₁).Nodup := (nodup_wordsOfLen k₁).filter P₁
  have hnd2 : ((wordsOfLen k₂).filter P₂).Nodup := (nodup_wordsOfLen k₂).filter P₂
  have hndS : ((wordsOfLen m).filter Ppair).Nodup := (nodup_wordsOfLen m).filter Ppair
  rw [← List.toFinset_card_of_nodup hndS, ← List.toFinset_card_of_nodup hnd1,
      ← List.toFinset_card_of_nodup hnd2, ← Finset.card_product]
  change S.card = (S₁ ×ˢ S₂).card
  symm
  refine Finset.card_bij (fun p _ => p.1 ++ p.2 ++ List.replicate (m - (k₁ + k₂)) false) ?_ ?_ ?_
  · rintro ⟨u₁, u₂⟩ hp
    simp only [Finset.mem_product, S₁, S₂, List.mem_toFinset, List.mem_filter,
      mem_wordsOfLen] at hp
    simp only [S, Ppair, List.mem_toFinset, List.mem_filter, mem_wordsOfLen, Bool.and_eq_true]
    have hlen : (u₁ ++ u₂ ++ List.replicate (m - (k₁ + k₂)) false).length = m := by
      simp [hp.1.1, hp.2.1]; omega
    have htk1 : (u₁ ++ u₂ ++ List.replicate (m - (k₁ + k₂)) false).take k₁ = u₁ := by
      rw [List.append_assoc, ← hp.1.1, List.take_left]
    have hdr1 : (u₁ ++ u₂ ++ List.replicate (m - (k₁ + k₂)) false).drop k₁ =
        u₂ ++ List.replicate (m - (k₁ + k₂)) false := by
      rw [List.append_assoc, ← hp.1.1, List.drop_left]
    have htk2 : (u₂ ++ List.replicate (m - (k₁ + k₂)) false).take k₂ = u₂ := by
      rw [← hp.2.1, List.take_left]
    have hdr2 : (u₂ ++ List.replicate (m - (k₁ + k₂)) false).drop k₂ =
        List.replicate (m - (k₁ + k₂)) false := by
      rw [← hp.2.1, List.drop_left]
    refine ⟨hlen, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · rw [hdr1, hdr2]; simp
    · rw [htk1]; exact hp.1.2
    · rw [hdr1, htk2]; exact hp.2.2
  · rintro ⟨u₁, u₂⟩ hp ⟨v₁, v₂⟩ hq heq
    simp only [Finset.mem_product, S₁, S₂, List.mem_toFinset, List.mem_filter,
      mem_wordsOfLen] at hp hq
    rw [List.append_assoc, List.append_assoc] at heq
    obtain ⟨h1, hrest⟩ := List.append_inj heq (by rw [hp.1.1, hq.1.1])
    obtain ⟨h2, _⟩ := List.append_inj hrest (by rw [hp.2.1, hq.2.1])
    exact Prod.ext h1 h2
  · intro w hw
    simp only [S, Ppair, List.mem_toFinset, List.mem_filter, mem_wordsOfLen, Bool.and_eq_true,
      List.all_eq_true, beq_iff_eq] at hw
    let u₁ := w.take k₁
    let u₂ := (w.drop k₁).take k₂
    refine ⟨(u₁, u₂), ?_, ?_⟩
    · simp only [Finset.mem_product, S₁, S₂, List.mem_toFinset, List.mem_filter, mem_wordsOfLen]
      refine ⟨⟨by simp [u₁, hw.1]; omega, hw.2.1.2⟩,
              ⟨by simp [u₂, hw.1]; omega, hw.2.2⟩⟩
    · have htail : (w.drop k₁).drop k₂ = List.replicate (m - (k₁ + k₂)) false := by
        apply List.eq_replicate_iff.mpr
        refine ⟨by simp [hw.1], fun b hb => hw.2.1.1 b hb⟩
      calc u₁ ++ u₂ ++ List.replicate (m - (k₁ + k₂)) false
          = u₁ ++ (u₂ ++ (w.drop k₁).drop k₂) := by rw [htail, List.append_assoc]
        _ = u₁ ++ w.drop k₁ := by rw [List.take_append_drop]
        _ = w := List.take_append_drop k₁ w

/-- Step lemma for `OracleStmt.ite`. -/
private theorem evalStmt_ite (A : Word → Bool) (f : Nat) (cond : Nat) (t b : OracleStmt)
    (e : RegEnv) :
    evalStmt A f (.ite cond t b) e =
      if !(e cond).isEmpty then evalStmt A f t e else evalStmt A f b e := rfl

/-- Step lemma for `OracleStmt.seq` when the first statement completes. -/
private theorem evalStmt_seq_done (A : Word → Bool) (f : Nat) (s1 s2 : OracleStmt) (e : RegEnv)
    {rem1 : Nat} {e1 : RegEnv} {qs1 : List Word}
    (h1 : evalStmt A f s1 e = ⟨true, rem1, e1, qs1⟩) :
    evalStmt A f (.seq s1 s2) e =
      let r2 := evalStmt A rem1 s2 e1
      ⟨r2.done, r2.remFuel, r2.env, qs1 ++ r2.queries⟩ := by
  simp [evalStmt, h1]

/-- Step lemma for `OracleStmt.popHead` on a nonempty register `b :: bs`. -/
private theorem evalStmt_popHead_cons (A : Word → Bool) {f : Nat} (hf : 1 ≤ f)
    (dstBit dstTail src : Nat) (e : RegEnv) {b : Bool} {bs : Word} (hs : e src = b :: bs) :
    evalStmt A f (.popHead dstBit dstTail src) e =
      ⟨true, f - 1, setReg (setReg e dstBit (if b then [true] else [])) dstTail bs, []⟩ := by
  simp [evalStmt, runPrim, hf, hs]

/-- Step lemma for `OracleStmt.splitPoly` when fuel suffices. -/
private theorem evalStmt_splitPoly_ok (A : Word → Bool) {f : Nat}
    (dstTake dstDrop src lenReg : Nat) (p : PolyBound) (e : RegEnv)
    (hf : (e src).length + 1 ≤ f) :
    evalStmt A f (.splitPoly dstTake dstDrop src lenReg p) e =
      ⟨true, f - ((e src).length + 1),
       setReg (setReg e dstTake ((e src).take (p.eval (e lenReg).length)))
              dstDrop ((e src).drop (p.eval (e lenReg).length)), []⟩ := by
  simp [evalStmt, runPrim, hf]

/-- Step lemma for `OracleStmt.allBit` when fuel suffices. -/
private theorem evalStmt_allBit_ok (A : Word → Bool) {f : Nat}
    (dst src : Nat) (b : Bool) (e : RegEnv) (hf : (e src).length + 1 ≤ f) :
    evalStmt A f (.allBit dst src b) e =
      ⟨true, f - ((e src).length + 1),
       setReg e dst (if (e src).all (· == b) then [true] else []), []⟩ := by
  simp [evalStmt, runPrim, hf]

/-- Step lemma for `OracleStmt.setConst` when fuel suffices. -/
private theorem evalStmt_setConst_ok (A : Word → Bool) {f : Nat}
    (dst : Nat) (val : Word) (e : RegEnv) (hf : val.length + 1 ≤ f) :
    evalStmt A f (.setConst dst val) e =
      ⟨true, f - (val.length + 1), setReg e dst val, []⟩ := by
  simp [evalStmt, runPrim, hf]

/-- Step lemma for `OracleStmt.runSubWord` when fuel suffices. -/
private theorem evalStmt_runSubWord_ok (A : Word → Bool) {f : Nat}
    (dst inReg witReg : Nat) (tBound : PolyBound) (body : OracleStmt) (e : RegEnv)
    (hf : tBound.eval (e inReg).length + 1 ≤ f) :
    evalStmt A f (.runSubWord dst inReg witReg tBound body) e =
      let rSub := evalStmt A (tBound.eval (e inReg).length) body (initEnv (e inReg) (e witReg))
      ⟨true, f - (tBound.eval (e inReg).length + 1),
       setReg e dst (if rSub.done then rSub.env 0 else []), rSub.queries⟩ := by
  simp [evalStmt, hf]

/-- Concrete union machine `unionProg M₁ M₂` whose accepting-path count on every `(A, x)` is
identically `accPaths M₁ A x + accPaths M₂ A x`. -/
def unionProg (M₁ M₂ : NondetOracleProg) : NondetOracleProg :=
  let wMax := M₁.wBound.addBound M₂.wBound
  let wTot := wMax.addBound (PolyBound.const 1)
  let tTot := (M₁.tBound.addBound M₂.tBound).addBound
    ((wTot.addBound wTot).addBound (PolyBound.const 12))
  let branch (M : NondetOracleProg) : OracleStmt :=
    .seq (.splitPoly 4 5 3 0 M.wBound)
      (.seq (.allBit 6 5 false)
        (.ite 6 (.runSubWord 0 0 4 M.tBound M.body) (.setConst 0 [])))
  let body : OracleStmt :=
    .seq (.popHead 2 3 1) (.ite 2 (branch M₂) (branch M₁))
  ⟨body, tTot, wTot⟩

/-- Exact path-count addition for `unionProg M₁ M₂`:
`accPaths (unionProg M₁ M₂) A x = accPaths M₁ A x + accPaths M₂ A x`. -/
theorem accPaths_unionProg (M₁ M₂ : NondetOracleProg) (A : Word → Bool) (x : Word) :
    accPaths (unionProg M₁ M₂) A x = accPaths M₁ A x + accPaths M₂ A x := by
  let wMax := M₁.wBound.addBound M₂.wBound
  let wTot := wMax.addBound (PolyBound.const 1)
  let m := wTot.eval x.length
  let fuelTot := (unionProg M₁ M₂).tBound.eval x.length
  have hm_ge : 1 ≤ m := by
    have h := wMax.le_addBound (PolyBound.const 1) x.length
    simp only [PolyBound.eval_const] at h
    dsimp only [m, wTot]
    omega
  have hm1 : M₁.wBound.eval x.length ≤ m - 1 := by
    have h1 := M₁.wBound.le_addBound M₂.wBound x.length
    have h2 := wMax.le_addBound (PolyBound.const 1) x.length
    simp only [PolyBound.eval_const] at h2
    dsimp only [m, wTot, wMax] at h2 ⊢
    omega
  have hm2 : M₂.wBound.eval x.length ≤ m - 1 := by
    have h1 := M₁.wBound.le_addBound M₂.wBound x.length
    have h2 := wMax.le_addBound (PolyBound.const 1) x.length
    simp only [PolyBound.eval_const] at h2
    dsimp only [m, wTot, wMax] at h2 ⊢
    omega
  have ht_ge : M₁.tBound.eval x.length + M₂.tBound.eval x.length + 2 * m + 12 ≤ fuelTot := by
    have h1 := M₁.tBound.le_addBound M₂.tBound x.length
    have h2 := wTot.le_addBound wTot x.length
    have h3 := (wTot.addBound wTot).le_addBound (PolyBound.const 12) x.length
    have h4 := (M₁.tBound.addBound M₂.tBound).le_addBound
      ((wTot.addBound wTot).addBound (PolyBound.const 12)) x.length
    simp only [PolyBound.eval_const] at h3
    change _ ≤ ((M₁.tBound.addBound M₂.tBound).addBound
      ((wTot.addBound wTot).addBound (PolyBound.const 12))).eval x.length
    omega
  have hbranch : ∀ (M : NondetOracleProg) (f : Nat) (e : RegEnv),
      e 0 = x →
      (e 3).length = m - 1 →
      M.tBound.eval x.length + 2 * m + 5 ≤ f →
      (let r := evalStmt A f
          (.seq (.splitPoly 4 5 3 0 M.wBound)
            (.seq (.allBit 6 5 false)
              (.ite 6 (.runSubWord 0 0 4 M.tBound M.body) (.setConst 0 [])))) e
       r.done && !(r.env 0).isEmpty) =
      padPred (M.wBound.eval x.length) (fun u => M.acceptsPath A x u) (e 3) := by
    intro M f e he0 he3 hf
    have hstep1 := evalStmt_splitPoly_ok A (f := f) 4 5 3 0 M.wBound e (by omega)
    rw [evalStmt_seq_done A f _ _ e hstep1]
    set e1 := setReg (setReg e 4 ((e 3).take (M.wBound.eval (e 0).length)))
                     5 ((e 3).drop (M.wBound.eval (e 0).length))
    set f1 := f - ((e 3).length + 1)
    have he1_0 : e1 0 = x := by simp [e1, he0]
    have he1_4 : e1 4 = (e 3).take (M.wBound.eval x.length) := by simp [e1, he0]
    have he1_5 : e1 5 = (e 3).drop (M.wBound.eval x.length) := by simp [e1, he0]
    have h5len : (e1 5).length ≤ m - 1 := by rw [he1_5, List.length_drop, he3]; omega
    have hstep2 := evalStmt_allBit_ok A (f := f1) 6 5 false e1 (by omega)
    rw [evalStmt_seq_done A f1 _ _ e1 hstep2]
    set e2 := setReg e1 6 (if (e1 5).all (· == false) then [true] else [])
    set f2 := f1 - ((e1 5).length + 1)
    have he2_0 : e2 0 = x := by simp [e2, he1_0]
    have he2_4 : e2 4 = (e 3).take (M.wBound.eval x.length) := by simp [e2, he1_4]
    have he2_6 : e2 6 = if ((e 3).drop (M.wBound.eval x.length)).all (· == false)
        then [true] else [] := by simp [e2, he1_5]
    rw [evalStmt_ite, he2_6]
    cases hall : ((e 3).drop (M.wBound.eval x.length)).all (· == false)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, Bool.not_true]
      have hstep3 := evalStmt_setConst_ok A (f := f2) 0 [] e2 (by simp; omega)
      rw [hstep3]
      unfold padPred
      rw [hall]
      simp
    · simp only [↓reduceIte, List.isEmpty_cons, Bool.not_false]
      have hstep3 := evalStmt_runSubWord_ok A (f := f2) 0 0 4 M.tBound M.body e2
        (by rw [he2_0]; omega)
      rw [hstep3]
      unfold padPred NondetOracleProg.acceptsPath NondetOracleProg.run
      rw [hall]
      simp only [he2_0, he2_4, setReg_self, Bool.true_and]
      set rsub := evalStmt A (M.tBound.eval x.length) M.body
          (initEnv x ((e 3).take (M.wBound.eval x.length)))
      cases rsub.done <;> simp
  have hfalse : ∀ w' : Word, w'.length = m - 1 →
      (unionProg M₁ M₂).acceptsPath A x (false :: w') =
        padPred (M₁.wBound.eval x.length) (fun u => M₁.acceptsPath A x u) w' := by
    intro w' hw'
    unfold NondetOracleProg.acceptsPath NondetOracleProg.run
    change (let r := evalStmt A fuelTot (unionProg M₁ M₂).body (initEnv x (false :: w'))
      r.done && !(r.env 0).isEmpty) = _
    dsimp only [unionProg]
    have hpop := evalStmt_popHead_cons A (f := fuelTot) (by omega) 2 3 1
      (initEnv x (false :: w')) (b := false) (bs := w') rfl
    rw [evalStmt_seq_done A fuelTot _ _ _ hpop, evalStmt_ite]
    simp only [Bool.false_eq_true, ↓reduceIte, setReg_other (show (2 : Nat) ≠ 3 by omega),
      setReg_self, List.isEmpty_nil, Bool.not_true]
    exact hbranch M₁ (fuelTot - 1) _ (by simp) (by simp [hw']) (by omega)
  have htrue : ∀ w' : Word, w'.length = m - 1 →
      (unionProg M₁ M₂).acceptsPath A x (true :: w') =
        padPred (M₂.wBound.eval x.length) (fun u => M₂.acceptsPath A x u) w' := by
    intro w' hw'
    unfold NondetOracleProg.acceptsPath NondetOracleProg.run
    change (let r := evalStmt A fuelTot (unionProg M₁ M₂).body (initEnv x (true :: w'))
      r.done && !(r.env 0).isEmpty) = _
    dsimp only [unionProg]
    have hpop := evalStmt_popHead_cons A (f := fuelTot) (by omega) 2 3 1
      (initEnv x (true :: w')) (b := true) (bs := w') rfl
    rw [evalStmt_seq_done A fuelTot _ _ _ hpop, evalStmt_ite]
    simp only [↓reduceIte, setReg_other (show (2 : Nat) ≠ 3 by omega),
      setReg_self, List.isEmpty_cons, Bool.not_false]
    exact hbranch M₂ (fuelTot - 1) _ (by simp) (by simp [hw']) (by omega)
  have hm_eq : m = (m - 1) + 1 := by omega
  unfold accPaths
  change ((wordsOfLen m).filter (fun w => (unionProg M₁ M₂).acceptsPath A x w)).length = _
  rw [hm_eq, wordsOfLen, List.filter_append, List.length_append,
      List.filter_map, List.filter_map, List.length_map, List.length_map]
  have hf1 : ((wordsOfLen (m - 1)).filter
      ((fun w => (unionProg M₁ M₂).acceptsPath A x w) ∘ fun w => false :: w)) =
      (wordsOfLen (m - 1)).filter
        (padPred (M₁.wBound.eval x.length) (fun u => M₁.acceptsPath A x u)) := by
    apply List.filter_congr
    intro w' hw'
    exact hfalse w' (mem_wordsOfLen.mp hw')
  have hf2 : ((wordsOfLen (m - 1)).filter
      ((fun w => (unionProg M₁ M₂).acceptsPath A x w) ∘ fun w => true :: w)) =
      (wordsOfLen (m - 1)).filter
        (padPred (M₂.wBound.eval x.length) (fun u => M₂.acceptsPath A x u)) := by
    apply List.filter_congr
    intro w' hw'
    exact htrue w' (mem_wordsOfLen.mp hw')
  rw [hf1, hf2, count_padded_words hm1, count_padded_words hm2]

/-- `UP_{k₁}^A` and `UP_{k₂}^A` close under union into `UP_{k₁ + k₂}^A`. -/
theorem inUPkRel_union {k₁ k₂ : Nat} {A L₁ L₂ : Word → Bool}
    (h₁ : InUPkRel k₁ A L₁) (h₂ : InUPkRel k₂ A L₂) :
    InUPkRel (k₁ + k₂) A (fun x => L₁ x || L₂ x) := by
  rcases h₁ with ⟨M₁, hd₁, hb₁⟩
  rcases h₂ with ⟨M₂, hd₂, hb₂⟩
  refine ⟨unionProg M₁ M₂, fun x => ?_, fun x => ?_⟩
  · rw [accPaths_unionProg, Bool.or_eq_true, hd₁ x, hd₂ x]
    omega
  · rw [accPaths_unionProg]
    exact Nat.add_le_add (hb₁ x) (hb₂ x)

/-- Concrete intersection machine `interProg M₁ M₂` whose accepting-path count on every `(A, x)`
is identically `accPaths M₁ A x * accPaths M₂ A x`. -/
def interProg (M₁ M₂ : NondetOracleProg) : NondetOracleProg :=
  let wTot := M₁.wBound.addBound M₂.wBound
  let tTot := (M₁.tBound.addBound M₂.tBound).addBound
    (((wTot.addBound wTot).addBound wTot).addBound (PolyBound.const 12))
  let body : OracleStmt :=
    .seq (.splitPoly 2 3 1 0 M₁.wBound)
      (.seq (.splitPoly 4 5 3 0 M₂.wBound)
        (.seq (.allBit 6 5 false)
          (.ite 6
            (.seq (.runSubWord 7 0 2 M₁.tBound M₁.body)
              (.ite 7 (.runSubWord 0 0 4 M₂.tBound M₂.body) (.setConst 0 [])))
            (.setConst 0 []))))
  ⟨body, tTot, wTot⟩

/-- Exact path-count multiplication for `interProg M₁ M₂`:
`accPaths (interProg M₁ M₂) A x = accPaths M₁ A x * accPaths M₂ A x`. -/
theorem accPaths_interProg (M₁ M₂ : NondetOracleProg) (A : Word → Bool) (x : Word) :
    accPaths (interProg M₁ M₂) A x = accPaths M₁ A x * accPaths M₂ A x := by
  let wTot := M₁.wBound.addBound M₂.wBound
  let m := wTot.eval x.length
  have hsum : M₁.wBound.eval x.length + M₂.wBound.eval x.length ≤ m :=
    M₁.wBound.le_addBound M₂.wBound x.length
  have ht_ge : M₁.tBound.eval x.length + M₂.tBound.eval x.length + 3 * m + 12 ≤
      (interProg M₁ M₂).tBound.eval x.length := by
    have h1 := M₁.tBound.le_addBound M₂.tBound x.length
    have h2 := wTot.le_addBound wTot x.length
    have h3 := (wTot.addBound wTot).le_addBound wTot x.length
    have h4 := ((wTot.addBound wTot).addBound wTot).le_addBound (PolyBound.const 12) x.length
    have h5 := (M₁.tBound.addBound M₂.tBound).le_addBound
      (((wTot.addBound wTot).addBound wTot).addBound (PolyBound.const 12)) x.length
    simp only [PolyBound.eval_const] at h4
    change _ ≤ ((M₁.tBound.addBound M₂.tBound).addBound
      (((wTot.addBound wTot).addBound wTot).addBound (PolyBound.const 12))).eval x.length
    omega
  have hpath : ∀ w : Word, w.length = m →
      (interProg M₁ M₂).acceptsPath A x w =
        (((w.drop (M₁.wBound.eval x.length)).drop (M₂.wBound.eval x.length)).all (· == false) &&
          M₁.acceptsPath A x (w.take (M₁.wBound.eval x.length)) &&
          M₂.acceptsPath A x ((w.drop (M₁.wBound.eval x.length)).take (M₂.wBound.eval x.length))) := by
    intro w hw
    let fuelTot := (interProg M₁ M₂).tBound.eval x.length
    unfold NondetOracleProg.acceptsPath NondetOracleProg.run
    change (let r := evalStmt A fuelTot (interProg M₁ M₂).body (initEnv x w)
      r.done && !(r.env 0).isEmpty) = _
    dsimp only [interProg]
    have hstep1 := evalStmt_splitPoly_ok A (f := fuelTot) 2 3 1 0 M₁.wBound (initEnv x w)
      (by simp; omega)
    rw [evalStmt_seq_done A fuelTot _ _ _ hstep1]
    simp only [initEnv_zero, initEnv_one]
    set e1 := setReg (setReg (initEnv x w) 2 (w.take (M₁.wBound.eval x.length)))
                     3 (w.drop (M₁.wBound.eval x.length))
    set f1 := fuelTot - (w.length + 1)
    have he1_0 : e1 0 = x := by simp [e1]
    have he1_2 : e1 2 = w.take (M₁.wBound.eval x.length) := by simp [e1]
    have he1_3 : e1 3 = w.drop (M₁.wBound.eval x.length) := by simp [e1]
    have h3len : (e1 3).length ≤ m := by rw [he1_3, List.length_drop, hw]; omega
    have hstep2 := evalStmt_splitPoly_ok A (f := f1) 4 5 3 0 M₂.wBound e1 (by omega)
    rw [evalStmt_seq_done A f1 _ _ e1 hstep2]
    set e2 := setReg (setReg e1 4 ((e1 3).take (M₂.wBound.eval (e1 0).length)))
                     5 ((e1 3).drop (M₂.wBound.eval (e1 0).length))
    set f2 := f1 - ((e1 3).length + 1)
    have he2_0 : e2 0 = x := by simp [e2, he1_0]
    have he2_2 : e2 2 = w.take (M₁.wBound.eval x.length) := by simp [e2, he1_2]
    have he2_4 : e2 4 = (w.drop (M₁.wBound.eval x.length)).take (M₂.wBound.eval x.length) := by
      simp [e2, he1_0, he1_3]
    have he2_5 : e2 5 = (w.drop (M₁.wBound.eval x.length)).drop (M₂.wBound.eval x.length) := by
      simp [e2, he1_0, he1_3]
    have h5len : (e2 5).length ≤ m := by rw [he2_5]; simp [hw]
    have hstep3 := evalStmt_allBit_ok A (f := f2) 6 5 false e2 (by omega)
    rw [evalStmt_seq_done A f2 _ _ e2 hstep3]
    set e3 := setReg e2 6 (if (e2 5).all (· == false) then [true] else [])
    set f3 := f2 - ((e2 5).length + 1)
    have he3_0 : e3 0 = x := by simp [e3, he2_0]
    have he3_2 : e3 2 = w.take (M₁.wBound.eval x.length) := by simp [e3, he2_2]
    have he3_4 : e3 4 = (w.drop (M₁.wBound.eval x.length)).take (M₂.wBound.eval x.length) := by
      simp [e3, he2_4]
    have he3_6 : e3 6 = if ((w.drop (M₁.wBound.eval x.length)).drop
        (M₂.wBound.eval x.length)).all (· == false) then [true] else [] := by
      simp [e3, he2_5]
    rw [evalStmt_ite, he3_6]
    cases hall : ((w.drop (M₁.wBound.eval x.length)).drop
        (M₂.wBound.eval x.length)).all (· == false)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, Bool.not_true, Bool.false_and]
      have hstep4 := evalStmt_setConst_ok A (f := f3) 0 [] e3 (by simp; omega)
      rw [hstep4]; simp
    · simp only [↓reduceIte, List.isEmpty_cons, Bool.not_false, Bool.true_and]
      have hstep4 := evalStmt_runSubWord_ok A (f := f3) 7 0 2 M₁.tBound M₁.body e3
        (by rw [he3_0]; omega)
      rw [evalStmt_seq_done A f3 _ _ e3 hstep4]
      set r1 := evalStmt A (M₁.tBound.eval (e3 0).length) M₁.body (initEnv (e3 0) (e3 2))
      set e4 := setReg e3 7 (if r1.done then r1.env 0 else [])
      set f4 := f3 - (M₁.tBound.eval (e3 0).length + 1)
      have he4_0 : e4 0 = x := by simp [e4, he3_0]
      have he4_4 : e4 4 = (w.drop (M₁.wBound.eval x.length)).take (M₂.wBound.eval x.length) := by
        simp [e4, he3_4]
      have he4_7 : e4 7 = if r1.done then r1.env 0 else [] := by simp [e4]
      have hf4_ge : M₂.tBound.eval x.length + 2 ≤ f4 := by
        simp only [f4, f3, f2, f1, he3_0]
        omega
      have hr1_eq : r1 = evalStmt A (M₁.tBound.eval x.length) M₁.body
          (initEnv x (w.take (M₁.wBound.eval x.length))) := by
        simp [r1, he3_0, he3_2]
      rw [evalStmt_ite, he4_7]
      cases hd1 : r1.done
      · simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, Bool.not_true]
        have hstep5 := evalStmt_setConst_ok A (f := f4) 0 [] e4 (by simp; omega)
        rw [hstep5]
        rw [← hr1_eq, hd1]
        simp
      · cases hemp1 : (r1.env 0).isEmpty
        · simp only [↓reduceIte, hemp1, Bool.not_false]
          have hstep5 := evalStmt_runSubWord_ok A (f := f4) 0 0 4 M₂.tBound M₂.body e4
            (by rw [he4_0]; omega)
          rw [hstep5]
          simp only [he4_0, he4_4, setReg_self, Bool.true_and]
          rw [← hr1_eq, hd1, hemp1]
          simp only [Bool.not_false, Bool.true_and]
          set r2 := evalStmt A (M₂.tBound.eval x.length) M₂.body
              (initEnv x ((w.drop (M₁.wBound.eval x.length)).take (M₂.wBound.eval x.length)))
          cases r2.done <;> simp
        · simp only [↓reduceIte, hemp1, Bool.not_true]
          have hstep5 := evalStmt_setConst_ok A (f := f4) 0 [] e4 (by simp; omega)
          rw [hstep5]
          rw [← hr1_eq, hd1, hemp1]
          simp
  unfold accPaths
  change ((wordsOfLen m).filter (fun w => (interProg M₁ M₂).acceptsPath A x w)).length = _
  have hfilt : (wordsOfLen m).filter (fun w => (interProg M₁ M₂).acceptsPath A x w) =
      (wordsOfLen m).filter (fun w =>
        ((w.drop (M₁.wBound.eval x.length)).drop (M₂.wBound.eval x.length)).all (· == false) &&
        M₁.acceptsPath A x (w.take (M₁.wBound.eval x.length)) &&
        M₂.acceptsPath A x ((w.drop (M₁.wBound.eval x.length)).take
          (M₂.wBound.eval x.length))) := by
    apply List.filter_congr
    intro w hw
    exact hpath w (mem_wordsOfLen.mp hw)
  rw [hfilt, count_split_pair_words hsum]

/-- `UP_{k₁}^A` and `UP_{k₂}^A` close under intersection into `UP_{k₁ · k₂}^A`. -/
theorem inUPkRel_inter {k₁ k₂ : Nat} {A L₁ L₂ : Word → Bool}
    (h₁ : InUPkRel k₁ A L₁) (h₂ : InUPkRel k₂ A L₂) :
    InUPkRel (k₁ * k₂) A (fun x => L₁ x && L₂ x) := by
  rcases h₁ with ⟨M₁, hd₁, hb₁⟩
  rcases h₂ with ⟨M₂, hd₂, hb₂⟩
  refine ⟨interProg M₁ M₂, fun x => ?_, fun x => ?_⟩
  · rw [accPaths_interProg, Bool.and_eq_true, hd₁ x, hd₂ x]
    exact ⟨fun ⟨h1, h2⟩ => Nat.mul_pos h1 h2,
           fun h => ⟨Nat.pos_of_mul_pos_right h, Nat.pos_of_mul_pos_left h⟩⟩
  · rw [accPaths_interProg]
    exact Nat.mul_le_mul (hb₁ x) (hb₂ x)

/-- Composes a nondeterministic oracle machine `M` with a deterministic polynomial-time oracle
transducer `(redBody, redTime)`. -/
def composeRedProg (M : NondetOracleProg) (redBody : OracleStmt) (redTime : PolyBound) :
    NondetOracleProg :=
  let outLen := PolyBound.idPoly.addBound redTime
  let wTot := M.wBound.compBound outLen
  let tSub := M.tBound.compBound outLen
  let tTot := (redTime.addBound tSub).addBound
    ((wTot.addBound wTot).addBound (PolyBound.const 12))
  let body : OracleStmt :=
    .seq (.runSubWord 2 0 9 redTime redBody)
      (.seq (.splitPoly 3 4 1 2 M.wBound)
        (.seq (.allBit 5 4 false)
          (.ite 5 (.runSubWord 0 2 3 M.tBound M.body) (.setConst 0 []))))
  ⟨body, tTot, wTot⟩

/-- Exact path-count preservation under deterministic polynomial-time oracle reductions:
`accPaths (composeRedProg M redBody redTime) A x = accPaths M A y` where `y` is the reduced word. -/
theorem accPaths_composeRedProg (M : NondetOracleProg) (redBody : OracleStmt)
    (redTime : PolyBound) (A : Word → Bool) (x : Word) :
    accPaths (composeRedProg M redBody redTime) A x =
      accPaths M A (let r := evalStmt A (redTime.eval x.length) redBody (initEnv x [])
                    if r.done then r.env 0 else []) := by
  let y := let r := evalStmt A (redTime.eval x.length) redBody (initEnv x [])
           if r.done then r.env 0 else []
  let outLen := PolyBound.idPoly.addBound redTime
  let wTot := M.wBound.compBound outLen
  let tSub := M.tBound.compBound outLen
  let m := wTot.eval x.length
  have hy_len : y.length ≤ outLen.eval x.length := by
    have hinit : ∀ r, (initEnv x [] r).length ≤ x.length := by
      intro r
      cases r with
      | zero => exact le_refl _
      | succ r' => cases r' <;> simp [initEnv]
    have hb := (evalStmt_length_bound A redBody (redTime.eval x.length) x.length
      (initEnv x []) hinit).1 0
    have hadd := PolyBound.idPoly.le_addBound redTime x.length
    simp only [PolyBound.eval_idPoly] at hadd
    dsimp only [y, outLen]
    split_ifs
    · omega
    · simp
  have hwy : M.wBound.eval y.length ≤ m :=
    le_trans (M.wBound.eval_mono hy_len) (M.wBound.le_compBound outLen x.length)
  have hty : M.tBound.eval y.length ≤ tSub.eval x.length :=
    le_trans (M.tBound.eval_mono hy_len) (M.tBound.le_compBound outLen x.length)
  have ht_ge : redTime.eval x.length + tSub.eval x.length + 2 * m + 12 ≤
      (composeRedProg M redBody redTime).tBound.eval x.length := by
    have h1 := redTime.le_addBound tSub x.length
    have h2 := wTot.le_addBound wTot x.length
    have h3 := (wTot.addBound wTot).le_addBound (PolyBound.const 12) x.length
    have h4 := (redTime.addBound tSub).le_addBound
      ((wTot.addBound wTot).addBound (PolyBound.const 12)) x.length
    simp only [PolyBound.eval_const] at h3
    change _ ≤ ((redTime.addBound tSub).addBound
      ((wTot.addBound wTot).addBound (PolyBound.const 12))).eval x.length
    omega
  have hpath : ∀ w : Word, w.length = m →
      (composeRedProg M redBody redTime).acceptsPath A x w =
        padPred (M.wBound.eval y.length) (fun u => M.acceptsPath A y u) w := by
    intro w hw
    let fuelTot := (composeRedProg M redBody redTime).tBound.eval x.length
    unfold NondetOracleProg.acceptsPath NondetOracleProg.run
    change (let r := evalStmt A fuelTot (composeRedProg M redBody redTime).body (initEnv x w)
      r.done && !(r.env 0).isEmpty) = _
    dsimp only [composeRedProg]
    have hstep1 := evalStmt_runSubWord_ok A (f := fuelTot) 2 0 9 redTime redBody (initEnv x w)
      (by simp; omega)
    rw [evalStmt_seq_done A fuelTot _ _ _ hstep1]
    have h9 : initEnv x w 9 = [] := rfl
    rw [initEnv_zero, h9]
    set e1 := setReg (initEnv x w) 2 y
    set f1 := fuelTot - (redTime.eval x.length + 1)
    have he1_1 : e1 1 = w := by simp [e1]
    have he1_2 : e1 2 = y := by simp [e1]
    have hstep2 := evalStmt_splitPoly_ok A (f := f1) 3 4 1 2 M.wBound e1 (by rw [he1_1]; omega)
    rw [evalStmt_seq_done A f1 _ _ e1 hstep2]
    set e2 := setReg (setReg e1 3 ((e1 1).take (M.wBound.eval (e1 2).length)))
                     4 ((e1 1).drop (M.wBound.eval (e1 2).length))
    set f2 := f1 - ((e1 1).length + 1)
    have he2_2 : e2 2 = y := by simp [e2, he1_2]
    have he2_3 : e2 3 = w.take (M.wBound.eval y.length) := by simp [e2, he1_1, he1_2]
    have he2_4 : e2 4 = w.drop (M.wBound.eval y.length) := by simp [e2, he1_1, he1_2]
    have h4len : (e2 4).length ≤ m := by rw [he2_4]; simp [hw]
    have hstep3 := evalStmt_allBit_ok A (f := f2) 5 4 false e2 (by simp only [f2, f1, he1_1]; omega)
    rw [evalStmt_seq_done A f2 _ _ e2 hstep3]
    set e3 := setReg e2 5 (if (e2 4).all (· == false) then [true] else [])
    set f3 := f2 - ((e2 4).length + 1)
    have he3_2 : e3 2 = y := by simp [e3, he2_2]
    have he3_3 : e3 3 = w.take (M.wBound.eval y.length) := by simp [e3, he2_3]
    have he3_5 : e3 5 = if (w.drop (M.wBound.eval y.length)).all (· == false)
        then [true] else [] := by simp [e3, he2_4]
    have hf3_ge : M.tBound.eval y.length + 2 ≤ f3 := by
      simp only [f3, f2, f1, he1_1]
      omega
    rw [evalStmt_ite, he3_5]
    cases hall : (w.drop (M.wBound.eval y.length)).all (· == false)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, Bool.not_true]
      have hstep4 := evalStmt_setConst_ok A (f := f3) 0 [] e3 (by simp; omega)
      rw [hstep4]
      unfold padPred
      rw [hall]
      simp
    · simp only [↓reduceIte, List.isEmpty_cons, Bool.not_false]
      have hstep4 := evalStmt_runSubWord_ok A (f := f3) 0 2 3 M.tBound M.body e3
        (by rw [he3_2]; omega)
      rw [hstep4]
      unfold padPred
      rw [hall]
      simp only [he3_2, he3_3, setReg_self, Bool.true_and]
      set rsub := evalStmt A (M.tBound.eval y.length) M.body
          (initEnv y (w.take (M.wBound.eval y.length)))
      cases rsub.done <;> simp
  unfold accPaths
  change ((wordsOfLen m).filter (fun w =>
    (composeRedProg M redBody redTime).acceptsPath A x w)).length = _
  have hfilt : (wordsOfLen m).filter (fun w =>
      (composeRedProg M redBody redTime).acceptsPath A x w) =
      (wordsOfLen m).filter
        (padPred (M.wBound.eval y.length) (fun u => M.acceptsPath A y u)) := by
    apply List.filter_congr
    intro w hw
    exact hpath w (mem_wordsOfLen.mp hw)
  rw [hfilt, count_padded_words hwy]

/-- `UP_k^A` is closed downward under `≤_m^{p, A}` reductions. -/
theorem inUPkRel_closed_polyRed {k : Nat} {A L₁ L₂ : Word → Bool}
    (hred : PolyOracleRed A L₁ L₂) (h₂ : InUPkRel k A L₂) :
    InUPkRel k A L₁ := by
  rcases hred with ⟨redBody, redTime, hEq⟩
  rcases h₂ with ⟨M, hdec, hle⟩
  refine ⟨composeRedProg M redBody redTime, fun x => ?_, fun x => ?_⟩
  · rw [hEq x, accPaths_composeRedProg, hdec]
  · rw [accPaths_composeRedProg]; exact hle _

/-- `FewP^A` is closed under union. -/
theorem inFewPRel_union {A L₁ L₂ : Word → Bool}
    (h₁ : InFewPRel A L₁) (h₂ : InFewPRel A L₂) :
    InFewPRel A (fun x => L₁ x || L₂ x) := by
  rcases h₁ with ⟨M₁, p₁, hd₁, hb₁⟩
  rcases h₂ with ⟨M₂, p₂, hd₂, hb₂⟩
  refine ⟨unionProg M₁ M₂, p₁.addBound p₂, fun x => ?_, fun x => ?_⟩
  · rw [accPaths_unionProg, Bool.or_eq_true, hd₁ x, hd₂ x]; omega
  · rw [accPaths_unionProg]
    exact le_trans (Nat.add_le_add (hb₁ x) (hb₂ x)) (p₁.le_addBound p₂ x.length)

/-- `FewP^A` is closed under intersection. -/
theorem inFewPRel_inter {A L₁ L₂ : Word → Bool}
    (h₁ : InFewPRel A L₁) (h₂ : InFewPRel A L₂) :
    InFewPRel A (fun x => L₁ x && L₂ x) := by
  rcases h₁ with ⟨M₁, p₁, hd₁, hb₁⟩
  rcases h₂ with ⟨M₂, p₂, hd₂, hb₂⟩
  refine ⟨interProg M₁ M₂, p₁.mulBound p₂, fun x => ?_, fun x => ?_⟩
  · rw [accPaths_interProg, Bool.and_eq_true, hd₁ x, hd₂ x]
    exact ⟨fun ⟨h1, h2⟩ => Nat.mul_pos h1 h2,
           fun h => ⟨Nat.pos_of_mul_pos_right h, Nat.pos_of_mul_pos_left h⟩⟩
  · rw [accPaths_interProg]
    exact le_trans (Nat.mul_le_mul (hb₁ x) (hb₂ x)) (p₁.le_mulBound p₂ x.length)

/-- `FewP^A` is closed downward under `≤_m^{p, A}` reductions. -/
theorem inFewPRel_closed_polyRed {A L₁ L₂ : Word → Bool}
    (hred : PolyOracleRed A L₁ L₂) (h₂ : InFewPRel A L₂) :
    InFewPRel A L₁ := by
  rcases hred with ⟨redBody, redTime, hEq⟩
  rcases h₂ with ⟨M, p, hdec, hle⟩
  let outLen := PolyBound.idPoly.addBound redTime
  refine ⟨composeRedProg M redBody redTime, p.compBound outLen, fun x => ?_, fun x => ?_⟩
  · rw [hEq x, accPaths_composeRedProg, hdec]
  · rw [accPaths_composeRedProg]
    let y := let r := evalStmt A (redTime.eval x.length) redBody (initEnv x [])
             if r.done then r.env 0 else []
    have hy_len : y.length ≤ outLen.eval x.length := by
      have hinit : ∀ r, (initEnv x [] r).length ≤ x.length := by
        intro r; cases r with | zero => exact le_refl _ | succ r' => cases r' <;> simp [initEnv]
      have hb := (evalStmt_length_bound A redBody (redTime.eval x.length) x.length
        (initEnv x []) hinit).1 0
      have hadd := PolyBound.idPoly.le_addBound redTime x.length
      simp only [PolyBound.eval_idPoly] at hadd
      dsimp only [y, outLen]
      split_ifs
      · omega
      · simp
    exact le_trans (hle y) (le_trans (p.eval_mono hy_len) (p.le_compBound outLen x.length))

/-- **Beigel (1989) Structural Lattice & Closure Theorem (`beig89_bounded_path_lattice`):**
Unconditionally for every oracle `A : Word → Bool`:
1. `P^A ⊆ UP^A = UP_1^A ⊆ UP_k^A ⊆ UP_{k+1}^A ⊆ FewP^A ⊆ NP^A`;
2. `P^A` is closed under complement;
3. `UP_{k_1}^A` and `UP_{k_2}^A` close into `UP_{k_1 + k_2}^A` (union) and `UP_{k_1 · k_2}^A`
   (intersection);
4. `UP_k^A` and `FewP^A` are closed under `≤_m^{p, A}` reductions, and `FewP^A` is closed under
   union and intersection. -/
theorem beig89_bounded_path_lattice (A : Word → Bool) :
    (∀ L, InPRel A L → InUPRel A L) ∧
    (∀ k₁ k₂, k₁ ≤ k₂ → ∀ L, InUPkRel k₁ A L → InUPkRel k₂ A L) ∧
    (∀ k L, InUPkRel k A L → InFewPRel A L) ∧
    (∀ L, InFewPRel A L → InNPRel A L) ∧
    (∀ L, InPRel A L → InPRel A (fun x => !L x)) ∧
    (∀ k₁ k₂ L₁ L₂, InUPkRel k₁ A L₁ → InUPkRel k₂ A L₂ →
      InUPkRel (k₁ + k₂) A (fun x => L₁ x || L₂ x) ∧
      InUPkRel (k₁ * k₂) A (fun x => L₁ x && L₂ x)) ∧
    (∀ L₁ L₂, InFewPRel A L₁ → InFewPRel A L₂ →
      InFewPRel A (fun x => L₁ x || L₂ x) ∧
      InFewPRel A (fun x => L₁ x && L₂ x)) ∧
    (∀ L₁ L₂, PolyOracleRed A L₁ L₂ →
      (∀ k, InUPkRel k A L₂ → InUPkRel k A L₁) ∧
      (InFewPRel A L₂ → InFewPRel A L₁)) :=
  ⟨fun _ => inPRel_subset_inUPRel,
   fun _ _ hk _ => inUPkRel_mono hk,
   fun _ _ => inUPkRel_subset_inFewPRel,
   fun _ => inFewPRel_subset_inNPRel,
   fun _ => inPRel_compl,
   fun _ _ _ _ h1 h2 => ⟨inUPkRel_union h1 h2, inUPkRel_inter h1 h2⟩,
   fun _ _ h1 h2 => ⟨inFewPRel_union h1 h2, inFewPRel_inter h1 h2⟩,
   fun _ _ hr => ⟨fun _ => inUPkRel_closed_polyRed hr, inFewPRel_closed_polyRed hr⟩⟩

/-! ## Section 5: Greedy Independent-Set & Witness-Path Bottleneck Adversary -/

/-- Out-neighbors of `v` inside `V` under directed adjacency `adj`. -/
def outNbrs {α : Type*} [DecidableEq α] (V : Finset α) (adj : α → Finset α) (v : α) : Finset α :=
  V.filter (fun u => u ∈ adj v)

/-- In-neighbors of `v` inside `V` under directed adjacency `adj`. -/
def inNbrs {α : Type*} [DecidableEq α] (V : Finset α) (adj : α → Finset α) (v : α) : Finset α :=
  V.filter (fun u => v ∈ adj u)

/-- Helper rewriting `(s.filter p).card` as a sum of `0`/`1` indicators. -/
private theorem card_filter_eq_sum {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.filter_insert, Finset.sum_insert ha]
    split_ifs with hpa
    · rw [Finset.card_insert_of_notMem (by simp [ha]), ih]; omega
    · rw [ih]; omega

/-- Sum of in-degrees equals sum of out-degrees over any finite vertex set `V`. -/
private theorem sum_inNbrs_eq_sum_outNbrs {α : Type*} [DecidableEq α]
    (V : Finset α) (adj : α → Finset α) :
    ∑ v ∈ V, (inNbrs V adj v).card = ∑ u ∈ V, (outNbrs V adj u).card := by
  have h1 : ∀ v ∈ V, (inNbrs V adj v).card = ∑ u ∈ V, if v ∈ adj u then 1 else 0 := by
    intro v _; exact card_filter_eq_sum V (fun u => v ∈ adj u)
  have h2 : ∀ u ∈ V, (outNbrs V adj u).card = ∑ v ∈ V, if v ∈ adj u then 1 else 0 := by
    intro u _; exact card_filter_eq_sum V (fun v => v ∈ adj u)
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]

/-- Averaging lemma: every nonempty finite directed graph with out-degree `≤ t` has a vertex
of total degree (out-degree + in-degree) at most `2 * t`. -/
theorem exists_low_total_deg {α : Type*} [DecidableEq α]
    (V : Finset α) (adj : α → Finset α) (t : Nat)
    (hne : V.Nonempty) (hout : ∀ v ∈ V, (adj v).card ≤ t) :
    ∃ v ∈ V, (outNbrs V adj v).card + (inNbrs V adj v).card ≤ 2 * t := by
  by_contra h
  push Not at h
  have hsum_ge : V.card * (2 * t + 1) ≤
      ∑ v ∈ V, ((outNbrs V adj v).card + (inNbrs V adj v).card) := by
    calc V.card * (2 * t + 1)
        = ∑ _v ∈ V, (2 * t + 1) := by simp
      _ ≤ ∑ v ∈ V, ((outNbrs V adj v).card + (inNbrs V adj v).card) :=
          Finset.sum_le_sum fun v hv => h v hv
  have hout_le : ∑ v ∈ V, (outNbrs V adj v).card ≤ V.card * t := by
    calc ∑ v ∈ V, (outNbrs V adj v).card
        ≤ ∑ _v ∈ V, t := Finset.sum_le_sum fun v hv =>
          le_trans (Finset.card_le_card (fun u hu => (Finset.mem_filter.mp hu).2)) (hout v hv)
      _ = V.card * t := by simp
  have hsum_le : ∑ v ∈ V, ((outNbrs V adj v).card + (inNbrs V adj v).card) ≤
      2 * (V.card * t) := by
    rw [Finset.sum_add_distrib, sum_inNbrs_eq_sum_outNbrs]
    omega
  have hpos : 0 < V.card := Finset.card_pos.mpr hne
  nlinarith

/-- **Beigel (1989) Greedy Independent-Set Lemma (`beig89_greedy_independent_set`):**
Every directed graph on a finite vertex set `V` with out-degree `≤ t` contains an independent set
`S ⊆ V` of size `m` whenever `m = 0` or `(m - 1) * (2 * t + 1) < V.card`. -/
theorem beig89_greedy_independent_set {α : Type*} [DecidableEq α]
    (adj : α → Finset α) (t : Nat) :
    ∀ (m : Nat) (V : Finset α),
      (∀ v ∈ V, (adj v).card ≤ t) →
      (m = 0 ∨ (m - 1) * (2 * t + 1) < V.card) →
      ∃ S : Finset α, S ⊆ V ∧ S.card = m ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → v ∉ adj u
  | 0, V, _, _ => ⟨∅, Finset.empty_subset V, rfl, fun _ hu => by simp at hu⟩
  | m + 1, V, hout, hcard => by
    have hlt : m * (2 * t + 1) < V.card := by
      rcases hcard with h0 | hlt
      · omega
      · simpa using hlt
    have hne : V.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v₀, hv₀, hdeg⟩ := exists_low_total_deg V adj t hne hout
    let banned : Finset α := insert v₀ (outNbrs V adj v₀ ∪ inNbrs V adj v₀)
    let V' : Finset α := V \ banned
    have hb_card : banned.card ≤ 2 * t + 1 := by
      calc banned.card
          ≤ (outNbrs V adj v₀ ∪ inNbrs V adj v₀).card + 1 := Finset.card_insert_le _ _
        _ ≤ (outNbrs V adj v₀).card + (inNbrs V adj v₀).card + 1 :=
            Nat.add_le_add_right (Finset.card_union_le _ _) 1
        _ ≤ 2 * t + 1 := by omega
    have hV'_card : m = 0 ∨ (m - 1) * (2 * t + 1) < V'.card := by
      cases m with
      | zero => exact Or.inl rfl
      | succ m' =>
        right
        have hsdiff : V.card - banned.card ≤ V'.card := Finset.le_card_sdiff banned V
        have hstep : (m' + 1) * (2 * t + 1) = m' * (2 * t + 1) + (2 * t + 1) := by ring
        simp only [Nat.add_sub_cancel] at hlt ⊢
        omega
    have hout' : ∀ v ∈ V', (adj v).card ≤ t := fun v hv =>
      hout v (Finset.mem_sdiff.mp hv).1
    obtain ⟨S', hS'V', hS'card, hS'ind⟩ :=
      beig89_greedy_independent_set adj t m V' hout' hV'_card
    have hv₀_not_S' : v₀ ∉ S' := by
      intro hmem
      have h1 := hS'V' hmem
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_insert_self v₀ _)
    refine ⟨insert v₀ S', ?_, ?_, ?_⟩
    · exact Finset.insert_subset hv₀ (Finset.Subset.trans hS'V' Finset.sdiff_subset)
    · rw [Finset.card_insert_of_notMem hv₀_not_S', hS'card]
    · intro u hu v hv huv
      simp only [Finset.mem_insert] at hu hv
      rcases hu with rfl | hu' <;> rcases hv with rfl | hv'
      · exact (huv rfl).elim
      · have h1 := Finset.mem_sdiff.mp (hS'V' hv')
        intro hmem
        apply h1.2
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨h1.1, hmem⟩))
      · have h1 := Finset.mem_sdiff.mp (hS'V' hu')
        intro hmem
        apply h1.2
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨h1.1, hmem⟩))
      · exact hS'ind u hu' v hv' huv

/-- Single-string oracle extension `O ∪ {q}`. -/
def oracleInsert (O : Word → Bool) (q : Word) : Word → Bool :=
  fun z => if z = q then true else O z

/-- Finite-set oracle extension `O ∪ S`. -/
def oracleInsertSet (O : Word → Bool) (S : Finset Word) : Word → Bool :=
  fun z => if z ∈ S then true else O z

/-- **Beigel (1989) Witness-Path Bottleneck Lemma (`beig89_k_path_covering_obstruction`):**
Let `O` be any oracle, `C : Finset Word` a finite candidate set, and `M` a clocked
nondeterministic oracle machine running in time `t = M.tBound.eval |x|` on input `x`.
If `(m - 1) * (2 * t + 1) < C.card`, `M` rejects `x` under `O` (`accPaths M O x = 0`), and `M`
accepts `x` under every singleton extension `O ∪ {q}` (`q ∈ C`), then there exists a subset
`S ⊆ C` of exact cardinality `m` on which `M` simultaneously exhibits at least `m` distinct
accepting paths: `m ≤ accPaths M (oracleInsertSet O S) x`. -/
theorem beig89_k_path_covering_obstruction
    (O : Word → Bool) (M : NondetOracleProg) (x : Word)
    (C : Finset Word) (m : Nat)
    (hcard : (m - 1) * (2 * M.tBound.eval x.length + 1) < C.card)
    (hrej_base : accPaths M O x = 0)
    (hacc_single : ∀ q ∈ C, 0 < accPaths M (oracleInsert O q) x) :
    ∃ S : Finset Word, S ⊆ C ∧ S.card = m ∧
      m ≤ accPaths M (oracleInsertSet O S) x := by
  -- For each `q ∈ C`, pick an accepting witness `wit q` on `oracleInsert O q`.
  have hwit_ex : ∀ q : Word,
      ∃ w : Word, q ∈ C →
        w.length = M.wBound.eval x.length ∧
        M.acceptsPath (oracleInsert O q) x w = true := by
    intro q
    by_cases hq : q ∈ C
    · obtain ⟨w, hwl, hwa⟩ := (accPaths_pos_iff M (oracleInsert O q) x).mp (hacc_single q hq)
      exact ⟨w, fun _ => ⟨hwl, hwa⟩⟩
    · exact ⟨[], fun h => (hq h).elim⟩
  choose wit hwit using hwit_ex
  -- Every accepting witness `wit q` on `oracleInsert O q` MUST query `q` itself.
  have hmust_query : ∀ q ∈ C, q ∈ M.queriesOn (oracleInsert O q) x (wit q) := by
    intro q hq
    by_contra hnq
    have hcongr : M.run O x (wit q) = M.run (oracleInsert O q) x (wit q) := by
      apply M.run_oracle_congr
      intro z hz
      have hne : z ≠ q := fun h => hnq (h ▸ hz)
      simp [oracleInsert, hne]
    have hacc_O : M.acceptsPath O x (wit q) = true := by
      unfold NondetOracleProg.acceptsPath
      rw [hcongr]
      exact (hwit q hq).2
    have hpos : 0 < accPaths M O x :=
      (accPaths_pos_iff M O x).mpr ⟨wit q, (hwit q hq).1, hacc_O⟩
    omega
  -- Build the directed query graph on `C` with out-degree `≤ M.tBound.eval |x|`.
  let adj : Word → Finset Word :=
    fun q => (M.queriesOn (oracleInsert O q) x (wit q)).toFinset
  have hout : ∀ q ∈ C, (adj q).card ≤ M.tBound.eval x.length := by
    intro q _
    exact le_trans (List.toFinset_card_le _) (M.queriesOn_length_le _ _ _)
  obtain ⟨S, hSC, hScard, hSind⟩ :=
    beig89_greedy_independent_set adj (M.tBound.eval x.length) m C hout (Or.inr hcard)
  -- On `O_S = oracleInsertSet O S`, every `q ∈ S` keeps the exact same run on `wit q`.
  have hrun_S : ∀ q ∈ S,
      M.run (oracleInsertSet O S) x (wit q) = M.run (oracleInsert O q) x (wit q) := by
    intro q hq
    apply M.run_oracle_congr
    intro z hz
    by_cases hzq : z = q
    · subst hzq; simp [oracleInsertSet, oracleInsert, hq]
    · have hz_not_S : z ∉ S := by
        intro hzS
        have hmem_adj : z ∈ adj q := List.mem_toFinset.mpr hz
        exact hSind q hq z hzS (Ne.symm hzq) hmem_adj
      simp [oracleInsertSet, oracleInsert, hzq, hz_not_S]
  -- `wit` is injective on `S`: `wit q₁` queries `q₁`, whereas `wit q₂` (`q₂ ≠ q₁`) does not.
  have hinj : Set.InjOn wit (S : Set Word) := by
    intro q₁ hq₁ q₂ hq₂ heq
    by_contra hne
    have hq₁_in : q₁ ∈ M.queriesOn (oracleInsertSet O S) x (wit q₁) := by
      unfold NondetOracleProg.queriesOn
      rw [hrun_S q₁ hq₁]
      exact hmust_query q₁ (hSC hq₁)
    have hq₁_not_in : q₁ ∉ M.queriesOn (oracleInsertSet O S) x (wit q₂) := by
      unfold NondetOracleProg.queriesOn
      rw [hrun_S q₂ hq₂]
      intro hmem
      exact hSind q₂ hq₂ q₁ hq₁ (Ne.symm hne) (List.mem_toFinset.mpr hmem)
    exact hq₁_not_in (heq ▸ hq₁_in)
  -- Therefore the image `S.image wit` has cardinality `m` and lies inside the accepting filter.
  let accFinset : Finset Word :=
    ((wordsOfLen (M.wBound.eval x.length)).filter
      (fun w => M.acceptsPath (oracleInsertSet O S) x w)).toFinset
  have hsub : S.image wit ⊆ accFinset := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨q, hq, rfl⟩
    simp only [accFinset, List.mem_toFinset, List.mem_filter, mem_wordsOfLen]
    refine ⟨(hwit q (hSC hq)).1, ?_⟩
    unfold NondetOracleProg.acceptsPath
    rw [hrun_S q hq]
    exact (hwit q (hSC hq)).2
  have hnd : ((wordsOfLen (M.wBound.eval x.length)).filter
      (fun w => M.acceptsPath (oracleInsertSet O S) x w)).Nodup :=
    (nodup_wordsOfLen _).filter _
  have hacc_ge : m ≤ accPaths M (oracleInsertSet O S) x := by
    calc m = S.card := hScard.symm
      _ = (S.image wit).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ accFinset.card := Finset.card_le_card hsub
      _ = accPaths M (oracleInsertSet O S) x :=
          List.toFinset_card_of_nodup hnd
  exact ⟨S, hSC, hScard, hacc_ge⟩

end PNP.Beig89
