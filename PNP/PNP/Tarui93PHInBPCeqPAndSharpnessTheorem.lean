/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Tarui93AC0CompositionAndExactZeroCore

/-!
# `PH ⊆ BP·C=P`, `PH ⊆ BP·PP`, and Sharpness Witnesses (`PNP.Tarui93PHInBPCeqPAndSharpnessTheorem`)

This module formalizes Flagship Theorems 3 and 4 of Jun Tarui, *Probabilistic polynomials, `AC⁰`
functions, and the polynomial-time hierarchy*, *Theoretical Computer Science* 113(1), pp. 167–183,
1993 (`doi:10.1016/0304-3975(93)90214-e`):

1. **Concrete Clocked Polynomial-Time Model (`PolyBound`, `ArithExpr`, `ClockedProg`):**
   A purely syntactic, `DecidableEq`-deriving two-tape bit-program language with explicit
   fuel-decrementing step semantics (`runProg`), exact cost accounting (`costProg`), and proven
   clocked halting theorem (`runProg_eq_some_of_le`). Defines concrete clocked polynomial-time
   complexity classes `InP`, `InNP`, `InSigmaP k` (`PH`), `InGapP`, `InCeqP` (`C=P`), `InPP`, and
   the bounded-error probabilistic operator `InBP` (`BP·𝒞`).
2. **`C=P ⊆ PP` & `BP` Monotonicity (`ceqp_subset_pp`, `inBP_mono`):**
   Proves `InCeqP L → InPP L` constructively via the `GapP` squaring identity
   `g(x) = 0 ↔ 1 - 2 * g(x)^2 > 0`, with explicit polynomial path-length and clock bounds.
3. **Flagship Theorem 3 (`tarui93_ph_subset_bp_ceqp`, `tarui93_ph_subset_bp_pp`):**
   Compiles every `k`-alternating `Σ_k^P` predicate into a depth-`k` Tarui probabilistic integer
   polynomial over `ℤ` evaluated directly as a clocked `GapP` path-sum (`P_r(x) = 1 ↔ gap = 0`),
   proving `∀ k L, InSigmaP k L → InBP InCeqP L` (`PH ⊆ BP·C=P`) and
   `∀ k L, InSigmaP k L → InBP InPP L` (`PH ⊆ BP·PP`).
4. **Flagship Theorem 4 (Sharpness & Kernel-Checked `decide` Witnesses):**
   - **Deterministic-vs-Probabilistic Degree Gap (`det_int_poly_or_degree_ge_m`):** via exact
     Möbius inversion (`mobius_top_coeff`), every deterministic `IntPolyExpr m` computing `OR_m` on
     `{0, 1}^m` has `totalDeg ≥ m`, contrasting exponentially with Tarui's `O(log m · log(1/ε))`.
   - **Non-Isolation Collapse Sharpness (`non_isolation_collapse_sharpness`):** shows concretely
     that hashing two `1`-bits to `0` produces `1 - L(x) = -1 ≠ 0`, explaining why unique isolation
     is strictly required over `ℤ`.
   - **Kernel-checked `decide` witnesses:** explicit `m = 4`, `M = 8` pairwise-independent `GF(2)`
     affine hash verification across all `15` nonempty subsets of `Fin 4`, and explicit `m = 3`
     Tarui `P_OR` exact-`0` / exact-`1` seed verification.
-/

set_option autoImplicit false

namespace PNP.Tarui93PHInBPCeqPAndSharpnessTheorem

open PNP.Tarui93ProbIntPolyCore
open PNP.Tarui93AC0CompositionAndExactZeroCore

/-! ## Section 1: Concrete Polynomial Bounds and Clocked Bit-Program Semantics -/

/-- Explicit polynomial bound `n ↦ coeff * (n + 1) ^ deg`. -/
structure PolyBound where
  -- Leading nonnegative coefficient.
  coeff : ℕ
  -- Degree exponent.
  deg : ℕ
  deriving DecidableEq, Repr

namespace PolyBound

/-- Evaluate a `PolyBound` at input length `n`. -/
def eval (p : PolyBound) (n : ℕ) : ℕ := p.coeff * (n + 1) ^ p.deg

/-- Every `PolyBound` is monotone in `n`. -/
theorem eval_mono (p : PolyBound) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b :=
  Nat.mul_le_mul_left p.coeff (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) p.deg)

/-- Constant polynomial bound `n ↦ c`. -/
def const (c : ℕ) : PolyBound := ⟨c, 0⟩

/-- Linear polynomial bound `n ↦ n + 1`. -/
def linear : PolyBound := ⟨1, 1⟩

/-- Pointwise upper-bound sum of two `PolyBound`s. -/
def add (p q : PolyBound) : PolyBound := ⟨p.coeff + q.coeff, max p.deg q.deg⟩

/-- Pointwise product of two `PolyBound`s. -/
def mul (p q : PolyBound) : PolyBound := ⟨p.coeff * q.coeff, p.deg + q.deg⟩

/-- Pointwise upper-bound composition `p(q(n))`. -/
def comp (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * (q.coeff + 1) ^ p.deg, p.deg * q.deg⟩

/-- `const c` evaluates to `c`. -/
@[simp] theorem eval_const (c n : ℕ) : (const c).eval n = c := by simp [const, eval]

/-- `linear` evaluates to `n + 1`. -/
@[simp] theorem eval_linear (n : ℕ) : linear.eval n = n + 1 := by simp [linear, eval]

/-- `(p.add q).eval n` dominates `p.eval n + q.eval n`. -/
theorem eval_add_ge (p q : PolyBound) (n : ℕ) : p.eval n + q.eval n ≤ (p.add q).eval n := by
  unfold add eval
  have h1 : (n + 1) ^ p.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
  have h2 : (n + 1) ^ q.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left p.coeff h1) (Nat.mul_le_mul_left q.coeff h2)

/-- `(p.mul q).eval n` equals `p.eval n * q.eval n`. -/
theorem eval_mul (p q : PolyBound) (n : ℕ) : (p.mul q).eval n = p.eval n * q.eval n := by
  unfold mul eval
  rw [pow_add]
  ring

/-- `(p.comp q).eval n` dominates `p.eval (q.eval n)`. -/
theorem eval_comp_ge (p q : PolyBound) (n : ℕ) : p.eval (q.eval n) ≤ (p.comp q).eval n := by
  unfold comp eval
  have hbase : q.coeff * (n + 1) ^ q.deg + 1 ≤ (q.coeff + 1) * (n + 1) ^ q.deg := by
    have hpow : 1 ≤ (n + 1) ^ q.deg := Nat.one_le_pow _ _ (Nat.succ_pos n)
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left hpow _
  have hpow := Nat.pow_le_pow_left hbase p.deg
  rw [mul_pow, ← pow_mul, mul_comm q.deg p.deg] at hpow
  calc p.coeff * (q.coeff * (n + 1) ^ q.deg + 1) ^ p.deg
      ≤ p.coeff * ((q.coeff + 1) ^ p.deg * (n + 1) ^ (p.deg * q.deg)) :=
        Nat.mul_le_mul_left p.coeff hpow
    _ = p.coeff * (q.coeff + 1) ^ p.deg * (n + 1) ^ (p.deg * q.deg) := by ring

end PolyBound

/-- Purely syntactic index-arithmetic expressions over tape lengths and loop variables. -/
inductive ArithExpr : Type
  | lit (c : ℕ)
  | mainLen
  | auxLen
  | var (idx : ℕ)
  | add (a b : ArithExpr)
  | mul (a b : ArithExpr)
  | sub (a b : ArithExpr)
  deriving DecidableEq, Repr

namespace ArithExpr

/-- Evaluate an `ArithExpr` given tape lengths `mlen`, `alen` and loop environment `env`. -/
def eval : ArithExpr → ℕ → ℕ → List ℕ → ℕ
  | lit c, _, _, _ => c
  | mainLen, mlen, _, _ => mlen
  | auxLen, _, alen, _ => alen
  | var idx, _, _, env => env.getD idx 0
  | add a b, mlen, alen, env => a.eval mlen alen env + b.eval mlen alen env
  | mul a b, mlen, alen, env => a.eval mlen alen env * b.eval mlen alen env
  | sub a b, mlen, alen, env => a.eval mlen alen env - b.eval mlen alen env

/-- Compile a `PolyBound` evaluated at an `ArithExpr` `e` into pure `ArithExpr` syntax. -/
def powNat (base : ArithExpr) : ℕ → ArithExpr
  | 0 => lit 1
  | d + 1 => mul base (powNat base d)

/-- Evaluation of `powNat`. -/
theorem eval_powNat (base : ArithExpr) (d mlen alen : ℕ) (env : List ℕ) :
    (powNat base d).eval mlen alen env = (base.eval mlen alen env) ^ d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [powNat, eval, ih, pow_succ']

/-- Purely syntactic `ArithExpr` representing `p.eval (e.eval ...)`. -/
def ofPoly (p : PolyBound) (e : ArithExpr) : ArithExpr :=
  mul (lit p.coeff) (powNat (add e (lit 1)) p.deg)

/-- `ofPoly p e` evaluates to `p.eval (e.eval ...)`. -/
theorem eval_ofPoly (p : PolyBound) (e : ArithExpr) (mlen alen : ℕ) (env : List ℕ) :
    (ofPoly p e).eval mlen alen env = p.eval (e.eval mlen alen env) := by
  simp [ofPoly, eval, eval_powNat, PolyBound.eval]

/-- Shift every de Bruijn loop variable index in `e` up by `1` (entering a nested loop). -/
def shift : ArithExpr → ArithExpr
  | lit c => lit c
  | mainLen => mainLen
  | auxLen => auxLen
  | var idx => var (idx + 1)
  | add a b => add a.shift b.shift
  | mul a b => mul a.shift b.shift
  | sub a b => sub a.shift b.shift

/-- Evaluating `e.shift` in `i :: env` equals evaluating `e` in `env`. -/
@[simp] theorem eval_shift (e : ArithExpr) (mlen alen i : ℕ) (env : List ℕ) :
    e.shift.eval mlen alen (i :: env) = e.eval mlen alen env := by
  induction e with
  | lit _ => rfl
  | mainLen => rfl
  | auxLen => rfl
  | var _ => rfl
  | add a b iha ihb => simp [shift, eval, iha, ihb]
  | mul a b iha ihb => simp [shift, eval, iha, ihb]
  | sub a b iha ihb => simp [shift, eval, iha, ihb]

end ArithExpr

/-- Tape selector for a two-tape clocked bit-program (`mainTape` for input, `auxTape` for witness
or nondeterministic path). -/
inductive TapeSel : Type
  | mainTape
  | auxTape
  deriving DecidableEq, Repr

/-- Count leading `true` bits in a bit word (used to decode self-delimiting pairs). -/
def countLeadingTrue : List Bool → ℕ
  | true :: xs => 1 + countLeadingTrue xs
  | _ => 0

/-- Extract and concatenate tape slices specified by `(tape, offset, length)`. -/
def buildSlices (m a : List Bool) (env : List ℕ) :
    List (TapeSel × ArithExpr × ArithExpr) → List Bool
  | [] => []
  | (t, off, len) :: rest =>
      let src := match t with | .mainTape => m | .auxTape => a
      let o := off.eval m.length a.length env
      let l := len.eval m.length a.length env
      ((src.drop o).take l) ++ buildSlices m a env rest

/-- Total declared copy length of a slice specification (charged to the clock). -/
def slicesCost (mlen alen : ℕ) (env : List ℕ) :
    List (TapeSel × ArithExpr × ArithExpr) → ℕ
  | [] => 0
  | (_, _, len) :: rest => len.eval mlen alen env + slicesCost mlen alen env rest

/-- Purely syntactic clocked two-tape Boolean bit-program AST. Every primitive operation, slice
copy, leading-ones scan, and loop iteration decrements an explicit fuel clock. -/
inductive ClockedProg : Type
  | const (b : Bool)
  | readBit (t : TapeSel) (idx : ArithExpr)
  | not (p : ClockedProg)
  | and (p q : ClockedProg)
  | xor (p q : ClockedProg)
  | ite (c t e : ClockedProg)
  | letLeadingOnes (p : ClockedProg)
  | withTapes (mSpec aSpec : List (TapeSel × ArithExpr × ArithExpr)) (p : ClockedProg)
  | forAll (bound : ArithExpr) (body : ClockedProg)
  | forXor (bound : ArithExpr) (body : ClockedProg)
  deriving DecidableEq, Repr

/-- Boolean disjunction macro `p || q := !(!p && !q)`. -/
def ClockedProg.or (p q : ClockedProg) : ClockedProg :=
  .not (.and (.not p) (.not q))

/-- Pure functional semantics of `ClockedProg` (matching `runProg` whenever fuel suffices). -/
def evalProg : ClockedProg → List Bool → List Bool → List ℕ → Bool
  | .const b, _, _, _ => b
  | .readBit t idx, m, a, env =>
      let src := match t with | .mainTape => m | .auxTape => a
      src.getD (idx.eval m.length a.length env) false
  | .not p, m, a, env => !evalProg p m a env
  | .and p q, m, a, env => evalProg p m a env && evalProg q m a env
  | .xor p q, m, a, env => xor (evalProg p m a env) (evalProg q m a env)
  | .ite c t e, m, a, env =>
      if evalProg c m a env then evalProg t m a env else evalProg e m a env
  | .letLeadingOnes p, m, a, env => evalProg p m a (countLeadingTrue m :: env)
  | .withTapes mSpec aSpec p, m, a, env =>
      evalProg p (buildSlices m a env mSpec) (buildSlices m a env aSpec) []
  | .forAll bound body, m, a, env =>
      (List.range (bound.eval m.length a.length env)).all fun i => evalProg body m a (i :: env)
  | .forXor bound body, m, a, env =>
      (List.range (bound.eval m.length a.length env)).foldl
        (fun acc i => xor acc (evalProg body m a (i :: env))) false

/-- Exact step count (`≥ 1`) consumed by executing `p` on tapes `(m, a)` with environment `env`. -/
def costProg : ClockedProg → List Bool → List Bool → List ℕ → ℕ
  | .const _, _, _, _ => 1
  | .readBit _ _, _, _, _ => 1
  | .not p, m, a, env => 1 + costProg p m a env
  | .and p q, m, a, env => 1 + costProg p m a env + costProg q m a env
  | .xor p q, m, a, env => 1 + costProg p m a env + costProg q m a env
  | .ite c t e, m, a, env =>
      1 + costProg c m a env +
        (if evalProg c m a env then costProg t m a env else costProg e m a env)
  | .letLeadingOnes p, m, a, env =>
      countLeadingTrue m + 1 + costProg p m a (countLeadingTrue m :: env)
  | .withTapes mSpec aSpec p, m, a, env =>
      1 + slicesCost m.length a.length env mSpec + slicesCost m.length a.length env aSpec +
        costProg p (buildSlices m a env mSpec) (buildSlices m a env aSpec) []
  | .forAll bound body, m, a, env =>
      1 + ((List.range (bound.eval m.length a.length env)).map fun i =>
        1 + costProg body m a (i :: env)).sum
  | .forXor bound body, m, a, env =>
      1 + ((List.range (bound.eval m.length a.length env)).map fun i =>
        1 + costProg body m a (i :: env)).sum

/-- Helper: clocked execution of a `forAll` loop over a list of indices `is`, threading fuel. -/
def runForAll (runBody : ℕ → List ℕ → Option (Bool × ℕ)) (env : List ℕ) :
    List ℕ → ℕ → Bool → Option (Bool × ℕ)
  | [], fuel, acc => some (acc, fuel)
  | _ :: _, 0, _ => none
  | i :: is, fuel + 1, acc =>
      match runBody fuel (i :: env) with
      | none => none
      | some (b, rem) => runForAll runBody env is rem (acc && b)

/-- Helper: clocked execution of a `forXor` loop over a list of indices `is`, threading fuel. -/
def runForXor (runBody : ℕ → List ℕ → Option (Bool × ℕ)) (env : List ℕ) :
    List ℕ → ℕ → Bool → Option (Bool × ℕ)
  | [], fuel, acc => some (acc, fuel)
  | _ :: _, 0, _ => none
  | i :: is, fuel + 1, acc =>
      match runBody fuel (i :: env) with
      | none => none
      | some (b, rem) => runForXor runBody env is rem (xor acc b)

/-- **Fuel-Passing Clocked Interpreter (`runProg`):**
Executes `p` on tapes `(m, a)` with loop environment `env` and explicit step budget `fuel`,
returning `some (result, remainingFuel)` iff `costProg p m a env ≤ fuel`, and `none` on timeout. -/
def runProg : ℕ → ClockedProg → List Bool → List Bool → List ℕ → Option (Bool × ℕ)
  | 0, _, _, _, _ => none
  | fuel + 1, .const b, _, _, _ => some (b, fuel)
  | fuel + 1, .readBit t idx, m, a, env =>
      let src := match t with | .mainTape => m | .auxTape => a
      some (src.getD (idx.eval m.length a.length env) false, fuel)
  | fuel + 1, .not p, m, a, env =>
      match runProg fuel p m a env with
      | none => none
      | some (b, rem) => some (!b, rem)
  | fuel + 1, .and p q, m, a, env =>
      match runProg fuel p m a env with
      | none => none
      | some (b1, rem1) =>
          match runProg rem1 q m a env with
          | none => none
          | some (b2, rem2) => some (b1 && b2, rem2)
  | fuel + 1, .xor p q, m, a, env =>
      match runProg fuel p m a env with
      | none => none
      | some (b1, rem1) =>
          match runProg rem1 q m a env with
          | none => none
          | some (b2, rem2) => some (xor b1 b2, rem2)
  | fuel + 1, .ite c t e, m, a, env =>
      match runProg fuel c m a env with
      | none => none
      | some (bc, rem1) =>
          if bc then runProg rem1 t m a env else runProg rem1 e m a env
  | fuel + 1, .letLeadingOnes p, m, a, env =>
      let k := countLeadingTrue m
      if k ≤ fuel then runProg (fuel - k) p m a (k :: env) else none
  | fuel + 1, .withTapes mSpec aSpec p, m, a, env =>
      let c := slicesCost m.length a.length env mSpec + slicesCost m.length a.length env aSpec
      if c ≤ fuel then
        runProg (fuel - c) p (buildSlices m a env mSpec) (buildSlices m a env aSpec) []
      else none
  | fuel + 1, .forAll bound body, m, a, env =>
      runForAll (fun f e => runProg f body m a e) env
        (List.range (bound.eval m.length a.length env)) fuel true
  | fuel + 1, .forXor bound body, m, a, env =>
      runForXor (fun f e => runProg f body m a e) env
        (List.range (bound.eval m.length a.length env)) fuel false

/-- Helper soundness lemma for `runForAll`. -/
theorem runForAll_eq_some {runBody : ℕ → List ℕ → Option (Bool × ℕ)}
    {evalB : List ℕ → Bool} {costB : List ℕ → ℕ}
    (hbody : ∀ i env f, costB (i :: env) ≤ f →
      runBody f (i :: env) = some (evalB (i :: env), f - costB (i :: env)))
    (env is : List ℕ) (acc : Bool) (fuel : ℕ)
    (hfuel : (is.map fun i => 1 + costB (i :: env)).sum ≤ fuel) :
    runForAll runBody env is fuel acc =
      some (acc && is.all (fun i => evalB (i :: env)),
        fuel - (is.map fun i => 1 + costB (i :: env)).sum) := by
  induction is generalizing acc fuel with
  | nil => simp [runForAll]
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, List.all_cons] at hfuel ⊢
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [runForAll]
      have h1 : costB (i :: env) ≤ f := by omega
      rw [hbody i env f h1]
      dsimp only
      have h2 : (is.map fun j => 1 + costB (j :: env)).sum ≤ f - costB (i :: env) := by omega
      rw [ih (acc && evalB (i :: env)) (f - costB (i :: env)) h2]
      congr 1; congr 1
      · cases acc <;> cases evalB (i :: env) <;> simp
      · omega

/-- Helper soundness lemma for `runForXor`. -/
theorem runForXor_eq_some {runBody : ℕ → List ℕ → Option (Bool × ℕ)}
    {evalB : List ℕ → Bool} {costB : List ℕ → ℕ}
    (hbody : ∀ i env f, costB (i :: env) ≤ f →
      runBody f (i :: env) = some (evalB (i :: env), f - costB (i :: env)))
    (env is : List ℕ) (acc : Bool) (fuel : ℕ)
    (hfuel : (is.map fun i => 1 + costB (i :: env)).sum ≤ fuel) :
    runForXor runBody env is fuel acc =
      some (is.foldl (fun a i => xor a (evalB (i :: env))) acc,
        fuel - (is.map fun i => 1 + costB (i :: env)).sum) := by
  induction is generalizing acc fuel with
  | nil => simp [runForXor]
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, List.foldl_cons] at hfuel ⊢
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [runForXor]
      have h1 : costB (i :: env) ≤ f := by omega
      rw [hbody i env f h1]
      dsimp only
      have h2 : (is.map fun j => 1 + costB (j :: env)).sum ≤ f - costB (i :: env) := by omega
      rw [ih (xor acc (evalB (i :: env))) (f - costB (i :: env)) h2]
      congr 1; congr 1
      omega

/-- **Exact Clocked Soundness (`runProg_eq_some_of_le`):**
Whenever `costProg p m a env ≤ fuel`, the clocked interpreter `runProg fuel p m a env` terminates
without timeout and outputs `some (evalProg p m a env, fuel - costProg p m a env)`. -/
theorem runProg_eq_some_of_le (p : ClockedProg) :
    ∀ (m a : List Bool) (env : List ℕ) (fuel : ℕ),
      costProg p m a env ≤ fuel →
      runProg fuel p m a env = some (evalProg p m a env, fuel - costProg p m a env) := by
  induction p with
  | const b =>
    intro m a env fuel hfuel
    cases fuel with
    | zero => simp [costProg] at hfuel
    | succ f => simp [runProg, evalProg, costProg]
  | readBit t idx =>
    intro m a env fuel hfuel
    cases fuel with
    | zero => simp [costProg] at hfuel
    | succ f => simp [runProg, evalProg, costProg]
  | not p ih =>
    intro m a env fuel hfuel
    cases fuel with
    | zero => simp [costProg] at hfuel
    | succ f =>
      simp only [costProg] at hfuel
      simp only [runProg, evalProg, costProg]
      rw [ih m a env f (by omega)]
      dsimp only
      congr 1; congr 1; omega
  | and p q ihp ihq =>
    intro m a env fuel hfuel
    cases fuel with
    | zero => simp [costProg] at hfuel
    | succ f =>
      simp only [costProg] at hfuel
      simp only [runProg, evalProg, costProg]
      rw [ihp m a env f (by omega)]
      dsimp only
      rw [ihq m a env (f - costProg p m a env) (by omega)]
      dsimp only
      congr 1; congr 1; omega
  | xor p q ihp ihq =>
    intro m a env fuel hfuel
    cases fuel with
    | zero => simp [costProg] at hfuel
    | succ f =>
      simp only [costProg] at hfuel
      simp only [runProg, evalProg, costProg]
      rw [ihp m a env f (by omega)]
      dsimp only
      rw [ihq m a env (f - costProg p m a env) (by omega)]
      dsimp only
      congr 1; congr 1; omega
  | ite c t e ihc iht ihe =>
    intro m a env fuel hfuel
    cases fuel with
    | zero => simp [costProg] at hfuel
    | succ f =>
      simp only [costProg] at hfuel
      simp only [runProg, evalProg, costProg]
      rw [ihc m a env f (by omega)]
      dsimp only
      by_cases hc : evalProg c m a env = true
      · simp only [hc, ↓reduceIte] at hfuel ⊢
        rw [iht m a env (f - costProg c m a env) (by omega)]
        congr 1; congr 1; omega
      · have hcf : evalProg c m a env = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hfuel ⊢
        rw [ihe m a env (f - costProg c m a env) (by omega)]
        congr 1; congr 1; omega
  | letLeadingOnes p ih =>
    intro m a env fuel hfuel
    cases fuel with
    | zero => simp [costProg] at hfuel
    | succ f =>
      simp only [costProg] at hfuel
      simp only [runProg, evalProg, costProg]
      have hk : countLeadingTrue m ≤ f := by omega
      simp only [hk, ↓reduceIte]
      rw [ih m a (countLeadingTrue m :: env) (f - countLeadingTrue m) (by omega)]
      congr 1; congr 1; omega
  | withTapes mSpec aSpec p ih =>
    intro m a env fuel hfuel
    cases fuel with
    | zero => simp [costProg] at hfuel
    | succ f =>
      simp only [costProg] at hfuel
      simp only [runProg, evalProg, costProg]
      have hc : slicesCost m.length a.length env mSpec +
          slicesCost m.length a.length env aSpec ≤ f := by omega
      simp only [hc, ↓reduceIte]
      rw [ih (buildSlices m a env mSpec) (buildSlices m a env aSpec) [] _ (by omega)]
      congr 1; congr 1; omega
  | forAll bound body ih =>
    intro m a env fuel hfuel
    cases fuel with
    | zero => simp [costProg] at hfuel
    | succ f =>
      simp only [costProg] at hfuel
      simp only [runProg, evalProg, costProg]
      have hres := runForAll_eq_some
        (runBody := fun f' e => runProg f' body m a e)
        (evalB := fun e => evalProg body m a e)
        (costB := fun e => costProg body m a e)
        (fun i e f' hf' => ih m a (i :: e) f' hf')
        env (List.range (bound.eval m.length a.length env)) true f (by omega)
      rw [hres]
      simp only [Bool.true_and]
      congr 1; congr 1; omega
  | forXor bound body ih =>
    intro m a env fuel hfuel
    cases fuel with
    | zero => simp [costProg] at hfuel
    | succ f =>
      simp only [costProg] at hfuel
      simp only [runProg, evalProg, costProg]
      have hres := runForXor_eq_some
        (runBody := fun f' e => runProg f' body m a e)
        (evalB := fun e => evalProg body m a e)
        (costB := fun e => costProg body m a e)
        (fun i e f' hf' => ih m a (i :: e) f' hf')
        env (List.range (bound.eval m.length a.length env)) false f (by omega)
      rw [hres]
      congr 1; congr 1; omega

/-- Helper: `evalProg` of `ClockedProg.or`. -/
@[simp] theorem evalProg_or (p q : ClockedProg) (m a : List Bool) (env : List ℕ) :
    evalProg (ClockedProg.or p q) m a env = (evalProg p m a env || evalProg q m a env) := by
  simp [ClockedProg.or, evalProg]

/-- Helper: `costProg` of `ClockedProg.or`. -/
theorem costProg_or (p q : ClockedProg) (m a : List Bool) (env : List ℕ) :
    costProg (ClockedProg.or p q) m a env = 4 + costProg p m a env + costProg q m a env := by
  simp [ClockedProg.or, costProg]; omega

/-! ## Section 2: Clocked Complexity Classes (`InP`, `InNP`, `InSigmaP`, `InGapP`, `InCeqP`,
`InPP`, `InBP`) and `C=P ⊆ PP` -/

/-- Self-delimiting binary pairing `pairWord x r = 1^{|x|} 0 x r`. -/
def pairWord (x r : List Bool) : List Bool :=
  List.replicate x.length true ++ [false] ++ x ++ r

/-- Leading `true` count of `pairWord x r` recovers `x.length` exactly. -/
theorem countLeadingTrue_pairWord (x r : List Bool) :
    countLeadingTrue (pairWord x r) = x.length := by
  unfold pairWord
  have h : ∀ (k : ℕ) (tail : List Bool),
      countLeadingTrue (List.replicate k true ++ false :: tail) = k := by
    intro k tail
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, countLeadingTrue, ih]; omega
  simpa [List.append_assoc] using h x.length (x ++ r)

/-- Slicing `pairWord x r` at `(x.length + 1, x.length)` recovers `x`. -/
theorem slice_left_pairWord (x r : List Bool) :
    ((pairWord x r).drop (x.length + 1)).take x.length = x := by
  unfold pairWord
  have h1 : (List.replicate x.length true ++ [false]).length = x.length + 1 := by simp
  rw [List.append_assoc, List.append_assoc]
  have h2 : List.replicate x.length true ++ ([false] ++ (x ++ r)) =
      (List.replicate x.length true ++ [false]) ++ (x ++ r) := by simp [List.append_assoc]
  rw [h2, List.drop_left' h1, List.take_left]

/-- Slicing `pairWord x r` at `(2 * x.length + 1, r.length)` recovers `r`. -/
theorem slice_right_pairWord (x r : List Bool) :
    ((pairWord x r).drop (2 * x.length + 1)).take r.length = r := by
  unfold pairWord
  have h1 : (List.replicate x.length true ++ [false] ++ x).length = 2 * x.length + 1 := by
    simp; omega
  rw [List.drop_left' h1, List.take_length]

/-- Length of `pairWord x r`. -/
theorem length_pairWord (x r : List Bool) :
    (pairWord x r).length = 2 * x.length + 1 + r.length := by
  simp [pairWord]; omega

/-- Concrete clocked deterministic polynomial time (`P`). -/
def InP (L : List Bool → Bool) : Prop :=
  ∃ (p : ClockedProg) (T : PolyBound),
    ∀ x : List Bool, costProg p x [] [] ≤ T.eval x.length ∧ evalProg p x [] [] = L x

/-- Every `InP` language is decided by `runProg` within `T.eval x.length` ticks. -/
theorem inP_runProg {L : List Bool → Bool} (h : InP L) :
    ∃ (p : ClockedProg) (T : PolyBound),
      ∀ x : List Bool, (runProg (T.eval x.length) p x [] []).map Prod.fst = some (L x) := by
  rcases h with ⟨p, T, hp⟩
  refine ⟨p, T, fun x => ?_⟩
  rw [runProg_eq_some_of_le p x [] [] (T.eval x.length) (hp x).1]
  simp [(hp x).2]

/-- Concrete clocked nondeterministic polynomial time (`NP`). -/
def InNP (L : List Bool → Bool) : Prop :=
  ∃ (p : ClockedProg) (wLen T : PolyBound),
    ∀ x : List Bool,
      (∀ y : List Bool, y.length = wLen.eval x.length → costProg p x y [] ≤ T.eval x.length) ∧
      (L x = true ↔ ∃ y : List Bool, y.length = wLen.eval x.length ∧ evalProg p x y [] = true)

/-- Bounded-alternation `k`-block quantifier evaluation (`isExists = true` starts with `∃`,
alternating between `∃` and `∀` over `m`-bit witnesses). -/
def evalQuant : Bool → ℕ → ℕ → (List Bool → Bool) → Bool
  | _, 0, _, f => f []
  | true, k + 1, m, f =>
      (allWords m).any fun y => evalQuant false k m fun rest => f (y ++ rest)
  | false, k + 1, m, f =>
      (allWords m).all fun y => evalQuant true k m fun rest => f (y ++ rest)

/-- Concrete clocked `k`-th level of the polynomial-time hierarchy (`Σ_k^P`). -/
def InSigmaP (k : ℕ) (L : List Bool → Bool) : Prop :=
  ∃ (p : ClockedProg) (wLen T : PolyBound),
    ∀ x : List Bool,
      (∀ ys : List Bool, ys.length = k * wLen.eval x.length →
        costProg p x ys [] ≤ T.eval x.length) ∧
      L x = evalQuant true k (wLen.eval x.length) fun ys => evalProg p x ys []

/-- `P ⊆ Σ_0^P` (`InP L → InSigmaP 0 L`). -/
theorem inP_subset_sigma0 {L : List Bool → Bool} (h : InP L) : InSigmaP 0 L := by
  rcases h with ⟨p, T, hp⟩
  refine ⟨p, PolyBound.const 0, T, fun x => ⟨fun ys hys => ?_, ?_⟩⟩
  · have hnil : ys = [] := List.eq_nil_of_length_eq_zero (by simpa using hys)
    rw [hnil]; exact (hp x).1
  · simp [evalQuant, (hp x).2]

/-- `NP = Σ_1^P` (`InNP L ↔ InSigmaP 1 L`). -/
theorem inNP_iff_sigma1 (L : List Bool → Bool) : InNP L ↔ InSigmaP 1 L := by
  constructor
  · rintro ⟨p, wLen, T, hp⟩
    refine ⟨p, wLen, T, fun x => ⟨fun ys hys => (hp x).1 ys (by simpa using hys), ?_⟩⟩
    apply Bool.eq_iff_iff.mpr
    rw [(hp x).2]
    simp only [evalQuant, List.any_eq_true, mem_allWords, List.append_nil]
  · rintro ⟨p, wLen, T, hp⟩
    refine ⟨p, wLen, T, fun x => ⟨fun y hy => (hp x).1 y (by simpa using hy), ?_⟩⟩
    rw [(hp x).2]
    simp only [evalQuant, List.any_eq_true, mem_allWords, List.append_nil]

/-- Concrete clocked `GapP` (`#P - #P` over disjoint clocked polynomial-time leaf predicates). -/
def InGapP (g : List Bool → ℤ) : Prop :=
  ∃ (pAcc pRej : ClockedProg) (q T : PolyBound),
    ∀ x : List Bool,
      (∀ w : List Bool, w.length = q.eval x.length →
        costProg pAcc x w [] ≤ T.eval x.length ∧
        costProg pRej x w [] ≤ T.eval x.length ∧
        ¬ (evalProg pAcc x w [] = true ∧ evalProg pRej x w [] = true)) ∧
      g x = (wcount (q.eval x.length) (fun w => evalProg pAcc x w []) : ℤ) -
        (wcount (q.eval x.length) (fun w => evalProg pRej x w []) : ℤ)

/-- Concrete clocked exact-counting class `C=P`: `x ∈ L ↔ g(x) = 0` for a `GapP` function `g`. -/
def InCeqP (L : List Bool → Bool) : Prop :=
  ∃ g : List Bool → ℤ, InGapP g ∧ ∀ x : List Bool, L x = true ↔ g x = 0

/-- Concrete clocked probabilistic polynomial time (`PP`): strictly more than half of all
`2 ^ q(|x|)` nondeterministic paths accept. -/
def InPP (L : List Bool → Bool) : Prop :=
  ∃ (p : ClockedProg) (q T : PolyBound),
    ∀ x : List Bool,
      (∀ w : List Bool, w.length = q.eval x.length → costProg p x w [] ≤ T.eval x.length) ∧
      (L x = true ↔
        2 ^ (q.eval x.length) < 2 * wcount (q.eval x.length) (fun w => evalProg p x w []))

/-- Concrete finite-coin bounded-error probabilistic operator `BP·𝒞` (`≥ 3/4` vs `≤ 1/4`). -/
def InBP (𝒞 : (List Bool → Bool) → Prop) (L : List Bool → Bool) : Prop :=
  ∃ (A : List Bool → Bool) (q : PolyBound),
    𝒞 A ∧
    ∀ x : List Bool,
      (L x = true →
        3 * 2 ^ (q.eval x.length) ≤ 4 * wcount (q.eval x.length) (fun r => A (pairWord x r))) ∧
      (L x = false →
        4 * wcount (q.eval x.length) (fun r => A (pairWord x r)) ≤ 2 ^ (q.eval x.length))

/-- Monotonicity of `BP`: if `𝒞₁ ⊆ 𝒞₂`, then `BP·𝒞₁ ⊆ BP·𝒞₂`. -/
theorem inBP_mono {𝒞₁ 𝒞₂ : (List Bool → Bool) → Prop} (hsub : ∀ A, 𝒞₁ A → 𝒞₂ A)
    {L : List Bool → Bool} (h : InBP 𝒞₁ L) : InBP 𝒞₂ L := by
  rcases h with ⟨A, q, hA, hprob⟩
  exact ⟨A, q, hsub A hA, hprob⟩

/-- Helper: signed leaf value `∈ {-1, 0, 1}` of a disjoint `(pAcc, pRej)` pair. -/
def leafSign (acc rej : Bool) : ℤ :=
  (if acc then 1 else 0) - (if rej then 1 else 0)

/-- Signed sum of `leafSign` over `allWords n` equals `wcount acc - wcount rej`. -/
theorem sum_leafSign_eq (n : ℕ) (acc rej : List Bool → Bool) :
    ((allWords n).map fun w => leafSign (acc w) (rej w)).sum =
      (wcount n acc : ℤ) - (wcount n rej : ℤ) := by
  rw [wcount_eq_sum, wcount_eq_sum]
  induction allWords n with
  | nil => simp
  | cons w l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, leafSign] at ih ⊢
    cases acc w <;> cases rej w <;> simp at ih ⊢ <;> linarith

/-- Helper: product of two `allWords` integer sums equals the sum over concatenated words. -/
theorem sum_allWords_mul (a b : ℕ) (f g : List Bool → ℤ) :
    ((allWords a).map f).sum * ((allWords b).map g).sum =
      ((allWords (a + b)).map fun w => f (w.take a) * g (w.drop a)).sum := by
  rw [sum_allWords_add]
  have hinner : ∀ u ∈ allWords a,
      ((allWords b).map fun v => f ((u ++ v).take a) * g ((u ++ v).drop a)).sum =
        f u * ((allWords b).map g).sum := by
    intro u hu
    have hulen : u.length = a := mem_allWords.mp hu
    have hmap : ((allWords b).map fun v => f ((u ++ v).take a) * g ((u ++ v).drop a)) =
        (allWords b).map fun v => f u * g v :=
      List.map_congr_left fun v _ => by rw [List.take_left' hulen, List.drop_left' hulen]
    rw [hmap]
    clear hmap
    induction allWords b with
    | nil => simp
    | cons v l ih => simp [ih, mul_add]
  rw [List.map_congr_left hinner]
  clear hinner
  induction allWords a with
  | nil => simp
  | cons u l ih => simp [ih, add_mul]

/-- Helper: `ClockedProg` checking that `len` consecutive bits on `auxTape` starting at `off` are
all `false`. -/
def progAllFalseAux (off len : ArithExpr) : ClockedProg :=
  .forAll len (.not (.readBit .auxTape (.add off.shift (.var 0))))

/-- Semantic evaluation of `progAllFalseAux`. -/
theorem evalProg_allFalseAux (off len : ArithExpr) (m a : List Bool) (env : List ℕ) :
    evalProg (progAllFalseAux off len) m a env =
      (List.range (len.eval m.length a.length env)).all fun i =>
        !a.getD (off.eval m.length a.length env + i) false := by
  simp [progAllFalseAux, evalProg, ArithExpr.eval]

/-- Helper: pointwise congruence for `List.all` on a fixed list. -/
theorem list_all_congr_mem {α : Type} (l : List α) {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, h a (by simp), ih fun b hb => h b (by simp [hb])]

/-- Exact count of words in `allWords n` whose bits are all `false` is `1`. -/
theorem wcount_allFalse (n : ℕ) :
    wcount n (fun w => (List.range n).all fun i => !w.getD i false) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wcount_succ]
    have hfalse : wcount n (fun u => (List.range (n + 1)).all fun i => !(false :: u).getD i false) =
        wcount n (fun u => (List.range n).all fun i => !u.getD i false) := by
      refine wcount_congr fun u _ => ?_
      rw [List.range_succ_eq_map, List.all_cons]
      simp only [List.getD_cons_zero, Bool.not_false, Bool.true_and, List.all_map]
      exact list_all_congr_mem (List.range n) fun i _ => rfl
    have htrue : wcount n (fun u => (List.range (n + 1)).all fun i => !(true :: u).getD i false) =
        0 := by
      have hc : wcount n (fun u => (List.range (n + 1)).all fun i => !(true :: u).getD i false) =
          wcount n (fun _ => false) :=
        wcount_congr fun u _ => by
          rw [List.range_succ_eq_map, List.all_cons]; simp
      rw [hc]; simp [wcount]
    rw [hfalse, htrue, ih]

/-- Top-level `ClockedProg` compiling a disjoint `GapP` pair `(pAcc, pRej)` with path length `q`
into a `PP` decider implementing `1 - 2 * g(x)^2 > 0` on `2 * q + 3` bits. -/
def ceqpToPPProg (pAcc pRej : ClockedProg) (q : PolyBound) : ClockedProg :=
  let qExpr := ArithExpr.ofPoly q .mainLen
  let slice1 : List (TapeSel × ArithExpr × ArithExpr) := [(.auxTape, .lit 3, qExpr)]
  let slice2 : List (TapeSel × ArithExpr × ArithExpr) :=
    [(.auxTape, .add (.lit 3) qExpr, qExpr)]
  let mId : List (TapeSel × ArithExpr × ArithExpr) := [(.mainTape, .lit 0, .mainLen)]
  let a1 := ClockedProg.withTapes mId slice1 pAcc
  let r1 := ClockedProg.withTapes mId slice1 pRej
  let a2 := ClockedProg.withTapes mId slice2 pAcc
  let r2 := ClockedProg.withTapes mId slice2 pRej
  let sqPos := ClockedProg.or (.and a1 r2) (.and r1 a2)
  let sqNeg := ClockedProg.or (.and a1 a2) (.and r1 r2)
  let allZero := ClockedProg.and (.not (.readBit .auxTape (.lit 1)))
    (progAllFalseAux (.lit 3) (.add qExpr qExpr))
  let hAcc := ClockedProg.ite (.readBit .auxTape (.lit 0)) sqPos allZero
  let hRej := ClockedProg.ite (.readBit .auxTape (.lit 0)) sqNeg (.const false)
  ClockedProg.ite hAcc (.const true) (.ite hRej (.const false) (.readBit .auxTape (.lit 2)))

/-- Pure Boolean helper giving the output of `ceqpToPPProg` from its 8 local signals. -/
def ppCombBool (b0 b1 c allZ a1 r1 a2 r2 : Bool) : Bool :=
  let hAcc := if b0 then ((a1 && r2) || (r1 && a2)) else (!b1 && allZ)
  let hRej := if b0 then ((a1 && a2) || (r1 && r2)) else false
  if hAcc then true else if hRej then false else c

/-- Exact 8-word sum of `ppCombBool` over `(b0, b1, c) ∈ {0, 1}^3` for disjoint `(a1, r1)` and
`(a2, r2)`. -/
theorem sum_ppCombBool (allZ a1 r1 a2 r2 : Bool)
    (hd1 : ¬ (a1 = true ∧ r1 = true)) (hd2 : ¬ (a2 = true ∧ r2 = true)) :
    (if ppCombBool false false false allZ a1 r1 a2 r2 then (1 : ℤ) else 0) +
    (if ppCombBool false false true allZ a1 r1 a2 r2 then (1 : ℤ) else 0) +
    (if ppCombBool false true false allZ a1 r1 a2 r2 then (1 : ℤ) else 0) +
    (if ppCombBool false true true allZ a1 r1 a2 r2 then (1 : ℤ) else 0) +
    (if ppCombBool true false false allZ a1 r1 a2 r2 then (1 : ℤ) else 0) +
    (if ppCombBool true false true allZ a1 r1 a2 r2 then (1 : ℤ) else 0) +
    (if ppCombBool true true false allZ a1 r1 a2 r2 then (1 : ℤ) else 0) +
    (if ppCombBool true true true allZ a1 r1 a2 r2 then (1 : ℤ) else 0) =
    4 + (if allZ then (1 : ℤ) else 0) - 2 * (leafSign a1 r1 * leafSign a2 r2) := by
  cases allZ <;> cases a1 <;> cases r1 <;> cases a2 <;> cases r2 <;>
    simp [ppCombBool, leafSign] at hd1 hd2 ⊢

/-- Evaluation of `ceqpToPPProg` matches `ppCombBool` on its sliced components. -/
theorem evalProg_ceqpToPPProg (pAcc pRej : ClockedProg) (q : PolyBound) (x w : List Bool) :
    let qn := q.eval x.length
    evalProg (ceqpToPPProg pAcc pRej q) x w [] =
      ppCombBool (w.getD 0 false) (w.getD 1 false) (w.getD 2 false)
        ((List.range (qn + qn)).all fun i => !w.getD (3 + i) false)
        (evalProg pAcc x ((w.drop 3).take qn) [])
        (evalProg pRej x ((w.drop 3).take qn) [])
        (evalProg pAcc x ((w.drop (3 + qn)).take qn) [])
        (evalProg pRej x ((w.drop (3 + qn)).take qn) []) := by
  simp [ceqpToPPProg, ppCombBool, progAllFalseAux, evalProg, evalProg_or, buildSlices,
    ArithExpr.eval, ArithExpr.eval_ofPoly]

/-- Clock bound for `ceqpToPPProg` whenever `pAcc` and `pRej` run in `≤ T.eval x.length` ticks. -/
theorem costProg_ceqpToPPProg_le (pAcc pRej : ClockedProg) (q T : PolyBound) (x w : List Bool)
    (hw1 : costProg pAcc x ((w.drop 3).take (q.eval x.length)) [] ≤ T.eval x.length ∧
           costProg pRej x ((w.drop 3).take (q.eval x.length)) [] ≤ T.eval x.length)
    (hw2 : costProg pAcc x ((w.drop (3 + q.eval x.length)).take (q.eval x.length)) [] ≤ T.eval x.length ∧
           costProg pRej x ((w.drop (3 + q.eval x.length)).take (q.eval x.length)) [] ≤ T.eval x.length) :
    costProg (ceqpToPPProg pAcc pRej q) x w [] ≤
      32 + 8 * x.length + 12 * q.eval x.length + 8 * T.eval x.length := by
  have hsum : ((List.range (q.eval x.length + q.eval x.length)).map fun _ => 1 + (1 + 1)).sum =
      (q.eval x.length + q.eval x.length) * 3 := by
    have h := sum_map_const_nat (List.range (q.eval x.length + q.eval x.length)) 3
    rw [List.length_range] at h
    exact h
  simp only [ceqpToPPProg, progAllFalseAux, costProg, costProg_or, slicesCost, buildSlices,
    ArithExpr.eval, ArithExpr.eval_ofPoly, List.drop_zero, List.take_length, List.append_nil,
    add_zero, hsum]
  split_ifs <;> omega

/-- **Structural Inclusion `C=P ⊆ PP` (`ceqp_subset_pp`):**
Every clocked `C=P` language `L` (`x ∈ L ↔ g(x) = 0` for `g ∈ GapP`) belongs to clocked `PP`,
via the exact integer identity `g(x) = 0 ↔ 1 - 2 * g(x)^2 > 0` compiled into `ceqpToPPProg`. -/
theorem ceqp_subset_pp {L : List Bool → Bool} (hL : InCeqP L) : InPP L := by
  rcases hL with ⟨g, ⟨pAcc, pRej, q, T, hg⟩, hiff⟩
  let qPP : PolyBound := (PolyBound.const 2 |>.mul q).add (PolyBound.const 3)
  let tPP : PolyBound :=
    (PolyBound.const 64 |>.add (PolyBound.const 16 |>.mul T)).add
      ((PolyBound.const 16 |>.mul PolyBound.linear).add (PolyBound.const 32 |>.mul q))
  refine ⟨ceqpToPPProg pAcc pRej q, qPP, tPP, fun x => ⟨?_, ?_⟩⟩
  · intro w hw
    have hqle : 2 * q.eval x.length + 3 ≤ qPP.eval x.length := by
      have h1 := PolyBound.eval_add_ge (PolyBound.const 2 |>.mul q) (PolyBound.const 3) x.length
      rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at h1
      exact h1
    have hlen1 : ((w.drop 3).take (q.eval x.length)).length = q.eval x.length := by
      simp; omega
    have hlen2 : ((w.drop (3 + q.eval x.length)).take (q.eval x.length)).length = q.eval x.length := by
      simp; omega
    have h1 := (hg x).1 _ hlen1
    have h2 := (hg x).1 _ hlen2
    have hcost := costProg_ceqpToPPProg_le pAcc pRej q T x w ⟨h1.1, h1.2.1⟩ ⟨h2.1, h2.2.1⟩
    have ht_lb : 64 + 16 * T.eval x.length + (16 * (x.length + 1) + 32 * q.eval x.length) ≤
        tPP.eval x.length := by
      dsimp only [tPP]
      have ha := PolyBound.eval_add_ge
        (PolyBound.const 64 |>.add (PolyBound.const 16 |>.mul T))
        ((PolyBound.const 16 |>.mul PolyBound.linear).add (PolyBound.const 32 |>.mul q)) x.length
      have hb := PolyBound.eval_add_ge (PolyBound.const 64) (PolyBound.const 16 |>.mul T) x.length
      have hc := PolyBound.eval_add_ge
        (PolyBound.const 16 |>.mul PolyBound.linear) (PolyBound.const 32 |>.mul q) x.length
      simp only [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_linear] at hb hc
      omega
    omega
  · set qn := q.eval x.length
    set M := 2 * qn + 3
    have hMle : M ≤ qPP.eval x.length := by
      have h1 := PolyBound.eval_add_ge (PolyBound.const 2 |>.mul q) (PolyBound.const 3) x.length
      rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at h1
      exact h1
    set pad := qPP.eval x.length - M
    have hsplitLen : qPP.eval x.length = M + pad := by omega
    have hpref : wcount (qPP.eval x.length) (fun w => evalProg (ceqpToPPProg pAcc pRej q) x w []) =
        wcount M (fun u => evalProg (ceqpToPPProg pAcc pRej q) x u []) * 2 ^ pad := by
      rw [hsplitLen]
      refine wcount_prefix fun u v hu _ => ?_
      rw [evalProg_ceqpToPPProg, evalProg_ceqpToPPProg]
      have hget : ∀ i < M, (u ++ v).getD i false = u.getD i false := by
        intro i hi
        simp [List.getD, List.getElem?_append_left (by omega : i < u.length)]
      have hs1 : ((u ++ v).drop 3).take qn = (u.drop 3).take qn := by
        rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
      have hs2 : ((u ++ v).drop (3 + qn)).take qn = (u.drop (3 + qn)).take qn := by
        rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
      have hall : ((List.range (qn + qn)).all fun i => !(u ++ v).getD (3 + i) false) =
          ((List.range (qn + qn)).all fun i => !u.getD (3 + i) false) := by
        refine list_all_congr_mem (List.range (qn + qn)) fun i hi => ?_
        rw [List.mem_range] at hi
        rw [hget (3 + i) (by omega)]
      rw [hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hs1, hs2, hall]
    have hcountM : (wcount M (fun u => evalProg (ceqpToPPProg pAcc pRej q) x u []) : ℤ) =
        (2 ^ (2 * qn + 2) : ℤ) + (1 - 2 * (g x) ^ 2) := by
      have hMsplit : M = 3 + (qn + qn) := by omega
      have hbase_sum : ∀ (u : List Bool), u.length = qn + qn →
          (if evalProg (ceqpToPPProg pAcc pRej q) x (false :: false :: false :: u) [] then (1 : ℤ) else 0) +
          (if evalProg (ceqpToPPProg pAcc pRej q) x (false :: false :: true :: u) [] then (1 : ℤ) else 0) +
          (if evalProg (ceqpToPPProg pAcc pRej q) x (false :: true :: false :: u) [] then (1 : ℤ) else 0) +
          (if evalProg (ceqpToPPProg pAcc pRej q) x (false :: true :: true :: u) [] then (1 : ℤ) else 0) +
          (if evalProg (ceqpToPPProg pAcc pRej q) x (true :: false :: false :: u) [] then (1 : ℤ) else 0) +
          (if evalProg (ceqpToPPProg pAcc pRej q) x (true :: false :: true :: u) [] then (1 : ℤ) else 0) +
          (if evalProg (ceqpToPPProg pAcc pRej q) x (true :: true :: false :: u) [] then (1 : ℤ) else 0) +
          (if evalProg (ceqpToPPProg pAcc pRej q) x (true :: true :: true :: u) [] then (1 : ℤ) else 0) =
          4 + (if (List.range (qn + qn)).all (fun i => !u.getD i false) then (1 : ℤ) else 0) -
            2 * (leafSign (evalProg pAcc x (u.take qn) []) (evalProg pRej x (u.take qn) []) *
                 leafSign (evalProg pAcc x (u.drop qn) []) (evalProg pRej x (u.drop qn) [])) := by
        intro u hu
        have hlen1 : (u.take qn).length = qn := by simp; omega
        have hlen2 : (u.drop qn).length = qn := by simp; omega
        have hdisj1 := ((hg x).1 (u.take qn) hlen1).2.2
        have hdisj2 := ((hg x).1 (u.drop qn) hlen2).2.2
        have hev : ∀ b0 b1 c,
            evalProg (ceqpToPPProg pAcc pRej q) x (b0 :: b1 :: c :: u) [] =
              ppCombBool b0 b1 c ((List.range (qn + qn)).all fun i => !u.getD i false)
                (evalProg pAcc x (u.take qn) []) (evalProg pRej x (u.take qn) [])
                (evalProg pAcc x (u.drop qn) []) (evalProg pRej x (u.drop qn) []) := by
          intro b0 b1 c
          rw [evalProg_ceqpToPPProg]
          have hd2 : ((b0 :: b1 :: c :: u).drop (3 + qn)).take qn = u.drop qn := by
            have : (b0 :: b1 :: c :: u).drop (3 + qn) = u.drop qn := by
              rw [show 3 + qn = qn + 1 + 1 + 1 by omega]
              simp only [List.drop_succ_cons]
            rw [this, List.take_of_length_le (by omega)]
          have hall_eq : ((List.range (qn + qn)).all fun i => !(b0 :: b1 :: c :: u).getD (3 + i) false) =
              ((List.range (qn + qn)).all fun i => !u.getD i false) := by
            refine list_all_congr_mem (List.range (qn + qn)) fun i _ => ?_
            have : (b0 :: b1 :: c :: u).getD (3 + i) false = u.getD i false := by
              rw [show 3 + i = i + 3 by omega]; rfl
            rw [this]
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero]
          rw [hd2, hall_eq]
        simp_rw [hev]
        exact sum_ppCombBool _ _ _ _ _ hdisj1 hdisj2
      have hwcZ : (wcount M (fun w => evalProg (ceqpToPPProg pAcc pRej q) x w []) : ℤ) =
          ((allWords M).map fun w => if evalProg (ceqpToPPProg pAcc pRej q) x w [] then (1 : ℤ) else 0).sum := by
        rw [wcount_eq_sum]
        induction allWords M with
        | nil => simp
        | cons w l ih =>
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
          cases evalProg (ceqpToPPProg pAcc pRej q) x w [] <;> simp
      rw [hwcZ, hMsplit, sum_allWords_add 3 (qn + qn)]
      have hexpand : ((allWords 3).map fun p =>
          ((allWords (qn + qn)).map fun u =>
            if evalProg (ceqpToPPProg pAcc pRej q) x (p ++ u) [] then (1 : ℤ) else 0).sum).sum =
          ((allWords (qn + qn)).map fun u =>
            (if evalProg (ceqpToPPProg pAcc pRej q) x (false :: false :: false :: u) [] then (1 : ℤ) else 0) +
            (if evalProg (ceqpToPPProg pAcc pRej q) x (false :: false :: true :: u) [] then (1 : ℤ) else 0) +
            (if evalProg (ceqpToPPProg pAcc pRej q) x (false :: true :: false :: u) [] then (1 : ℤ) else 0) +
            (if evalProg (ceqpToPPProg pAcc pRej q) x (false :: true :: true :: u) [] then (1 : ℤ) else 0) +
            (if evalProg (ceqpToPPProg pAcc pRej q) x (true :: false :: false :: u) [] then (1 : ℤ) else 0) +
            (if evalProg (ceqpToPPProg pAcc pRej q) x (true :: false :: true :: u) [] then (1 : ℤ) else 0) +
            (if evalProg (ceqpToPPProg pAcc pRej q) x (true :: true :: false :: u) [] then (1 : ℤ) else 0) +
            (if evalProg (ceqpToPPProg pAcc pRej q) x (true :: true :: true :: u) [] then (1 : ℤ) else 0)).sum := by
        simp only [allWords, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
          List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        simp only [← List.sum_map_add]
        congr 1; refine List.map_congr_left fun u _ => by ring
      rw [hexpand]
      have hcongr := List.map_congr_left fun u hu => hbase_sum u (mem_allWords.mp hu)
      rw [hcongr]
      have hsplit_sum :
          ((allWords (qn + qn)).map fun u =>
            4 + (if (List.range (qn + qn)).all (fun i => !u.getD i false) then (1 : ℤ) else 0) -
              2 * (leafSign (evalProg pAcc x (u.take qn) []) (evalProg pRej x (u.take qn) []) *
                   leafSign (evalProg pAcc x (u.drop qn) []) (evalProg pRej x (u.drop qn) []))).sum =
          4 * (2 ^ (qn + qn) : ℤ) +
            (wcount (qn + qn) (fun u => (List.range (qn + qn)).all fun i => !u.getD i false) : ℤ) -
            2 * ((allWords (qn + qn)).map fun u =>
              leafSign (evalProg pAcc x (u.take qn) []) (evalProg pRej x (u.take qn) []) *
              leafSign (evalProg pAcc x (u.drop qn) []) (evalProg pRej x (u.drop qn) [])).sum := by
        have hlenW : ((allWords (qn + qn)).length : ℤ) = (2 ^ (qn + qn) : ℤ) := by
          exact_mod_cast length_allWords (qn + qn)
        have hwcAll : (wcount (qn + qn)
            (fun u => (List.range (qn + qn)).all fun i => !u.getD i false) : ℤ) =
            ((allWords (qn + qn)).map fun u =>
              if (List.range (qn + qn)).all (fun i => !u.getD i false) then (1 : ℤ) else 0).sum := by
          rw [wcount_eq_sum]
          induction allWords (qn + qn) with
          | nil => simp
          | cons u l ih =>
            simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
            cases (List.range (qn + qn)).all (fun i => !u.getD i false) <;> simp
        rw [hwcAll, ← hlenW]
        induction allWords (qn + qn) with
        | nil => simp
        | cons u l ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith
      rw [hsplit_sum, wcount_allFalse, ← sum_allWords_mul qn qn
        (fun w => leafSign (evalProg pAcc x w []) (evalProg pRej x w []))
        (fun w => leafSign (evalProg pAcc x w []) (evalProg pRej x w [])),
        sum_leafSign_eq, ← (hg x).2]
      have hpow : (2 ^ (2 * qn + 2) : ℤ) = 4 * (2 ^ (qn + qn) : ℤ) := by
        rw [show 2 * qn + 2 = (qn + qn) + 2 by omega, pow_add]; ring
      rw [hpow]; ring
    rw [hiff, hpref, hsplitLen, pow_add]
    have hpad_pos : (0 : ℤ) < (2 ^ pad : ℤ) := by positivity
    have hM_pow : (2 ^ M : ℤ) = 2 * (2 ^ (2 * qn + 2) : ℤ) := by
      rw [show M = (2 * qn + 2) + 1 by omega, pow_succ]; ring
    constructor
    · intro hgx
      have hltZ : (2 ^ M : ℤ) * (2 ^ pad : ℤ) <
          2 * ((wcount M (fun u => evalProg (ceqpToPPProg pAcc pRej q) x u []) : ℤ) * (2 ^ pad : ℤ)) := by
        rw [hcountM, hgx, hM_pow]
        nlinarith
      exact_mod_cast hltZ
    · intro hlt
      have hltZ : (2 ^ M : ℤ) * (2 ^ pad : ℤ) <
          2 * ((wcount M (fun u => evalProg (ceqpToPPProg pAcc pRej q) x u []) : ℤ) * (2 ^ pad : ℤ)) := by
        exact_mod_cast hlt
      rw [hcountM, hM_pow] at hltZ
      have hneg : 0 < 2 * (1 - 2 * (g x) ^ 2) * (2 ^ pad : ℤ) := by linarith
      have hpos : 0 < 1 - 2 * (g x) ^ 2 := by nlinarith
      by_contra hne
      have hsq : 1 ≤ (g x) ^ 2 := by
        rcases lt_or_gt_of_ne hne with h1 | h2 <;> nlinarith
      linarith

/-! ## Section 3: Flagship Theorem 3 — `PH ⊆ BP·C=P` and `PH ⊆ BP·PP` via Tarui Polynomials -/

/-- Number of random coin bits consumed by one full scale-sweep trial over `m`-bit witnesses
(`m + 2` rows of length `m + 2`, hashing padded words `y ++ [false]` of length `m + 1`). -/
def wordTrialCoins (m : ℕ) : ℕ := (m + 2) * (m + 2)

/-- Hash hit predicate for `m`-bit words `y` at `r` affine rows (padding `y` with a trailing
`false` so the bit width `m + 1` is always at least `1`). -/
def wordHit (m r : ℕ) (w y : List Bool) : Bool :=
  hitRows r (m + 1) w (y ++ [false])

/-- Exact Valiant–Vazirani isolation lemma directly on subsets `T ⊆ (allWords m).toFinset`. -/
theorem word_vv_isolation_prob {m : ℕ} (T : Finset (List Bool))
    (hsub : T ⊆ (allWords m).toFinset) (hT : 1 ≤ T.card) :
    let r := Nat.log 2 T.card + 2
    2 ^ (r * (m + 2)) ≤
      8 * wcount (r * (m + 2)) (fun w => decide (hitCount (wordHit m r) w T = 1)) := by
  intro r
  set L := m + 1
  set N := r * (L + 1)
  set S := (allWords N).toFinset
  have hScard : S.card = 2 ^ N := by
    rw [List.toFinset_card_of_nodup (nodup_allWords N), length_allWords]
  have hmemLen : ∀ y ∈ T, y.length = m := fun y hy =>
    mem_allWords.mp (List.mem_toFinset.mp (hsub hy))
  have h1 : ∀ y ∈ T, (S.filter fun s => wordHit m r s y).card * 2 ^ r = S.card := by
    intro y hy
    rw [card_filter_allWords_toFinset, hScard]
    have hylen : (y ++ [false]).length = L := by simp [L, hmemLen y hy]
    change wcount (r * (L + 1)) (fun w => hitRows r L w (y ++ [false])) * 2 ^ r = _
    rw [hitRows_count r L _ hylen, ← mul_pow, ← pow_succ, ← pow_mul, mul_comm]
  have h2 : ∀ y₁ ∈ T, ∀ y₂ ∈ T, y₁ ≠ y₂ →
      (S.filter fun s => wordHit m r s y₁ && wordHit m r s y₂).card * (2 ^ r) ^ 2 = S.card := by
    intro y₁ hy₁ y₂ hy₂ hne
    rw [card_filter_allWords_toFinset, hScard]
    have hl1 : (y₁ ++ [false]).length = L := by simp [L, hmemLen y₁ hy₁]
    have hl2 : (y₂ ++ [false]).length = L := by simp [L, hmemLen y₂ hy₂]
    have hne' : y₁ ++ [false] ≠ y₂ ++ [false] := fun h => hne (List.append_cancel_right h)
    change wcount (r * (L + 1))
        (fun w => hitRows r L w (y₁ ++ [false]) && hitRows r L w (y₂ ++ [false])) *
      (2 ^ r) ^ 2 = _
    rw [hitRows_pair_count r L _ _ hl1 hl2 hne']
    have hpow4 : (2 ^ r) ^ 2 = 4 ^ r := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hpow4, ← mul_pow]
    have hbase : 2 ^ (L - 1) * 4 = 2 ^ (L + 1) := by
      have hsplit : L + 1 = (L - 1) + 2 := by omega
      rw [hsplit, pow_add]; norm_num
    rw [hbase, ← pow_mul, mul_comm]
  have hlo : 2 ^ r ≤ 4 * T.card := by
    have hlog : 2 ^ Nat.log 2 T.card ≤ T.card := Nat.pow_log_le_self 2 (by omega)
    have hr : 2 ^ r = 4 * 2 ^ Nat.log 2 T.card := by
      change 2 ^ (Nat.log 2 T.card + 2) = _; rw [pow_add]; ring
    omega
  have hhi : 2 * T.card ≤ 2 ^ r + 1 := by
    have hlt : T.card < 2 ^ (Nat.log 2 T.card + 1) := Nat.lt_pow_succ_log_self (by decide) T.card
    have hr : 2 ^ r = 2 * 2 ^ (Nat.log 2 T.card + 1) := by
      change 2 ^ (Nat.log 2 T.card + 2) = _
      rw [show Nat.log 2 T.card + 2 = (Nat.log 2 T.card + 1) + 1 by omega, pow_succ]; ring
    omega
  have hbound := isolation_card_bound S T (wordHit m r) (2 ^ r) (by positivity) h1 h2 hlo hhi
  rw [hScard] at hbound
  have hfilt : (S.filter fun s => hitCount (wordHit m r) s T = 1).card =
      wcount N (fun w => decide (hitCount (wordHit m r) w T = 1)) := by
    rw [← card_filter_allWords_toFinset]
    congr 1; ext s; simp [S]
  simpa [hfilt, L, N] using hbound

/-- Single scale-sweep trial isolation predicate for `m`-bit words (`s ∈ {0, ..., m}` gives scale
`s + 2 ∈ {2, ..., m + 2}`). -/
def wordTrialIsolates (m : ℕ) (T : Finset (List Bool)) (w : List Bool) : Bool :=
  (List.range (m + 1)).any fun s => decide (hitCount (wordHit m (s + 2)) w T = 1)

/-- Single-trial failure probability bound (`≤ 7 / 8`) for `m`-bit word sets `T`. -/
theorem wordTrialIsolates_fail_bound {m : ℕ} (T : Finset (List Bool))
    (hsub : T ⊆ (allWords m).toFinset) (hT : 1 ≤ T.card) :
    8 * wcount (wordTrialCoins m) (fun w => !wordTrialIsolates m T w) ≤
      7 * 2 ^ wordTrialCoins m := by
  set r := Nat.log 2 T.card + 2
  have hTle : T.card ≤ 2 ^ m := by
    calc T.card ≤ (allWords m).toFinset.card := Finset.card_le_card hsub
      _ = 2 ^ m := by rw [List.toFinset_card_of_nodup (nodup_allWords m), length_allWords]
  have hlog_le : Nat.log 2 T.card ≤ m := by
    calc Nat.log 2 T.card ≤ Nat.log 2 (2 ^ m) := Nat.log_mono_right hTle
      _ = m := Nat.log_pow (by decide) m
  have hr_le : r ≤ m + 2 := by dsimp only [r]; omega
  have hs_mem : Nat.log 2 T.card ∈ List.range (m + 1) := by rw [List.mem_range]; omega
  have hsplit : wordTrialCoins m = r * (m + 2) + (m + 2 - r) * (m + 2) := by
    unfold wordTrialCoins
    rw [← Nat.add_mul, Nat.add_sub_of_le hr_le]
  have hmono : wcount (wordTrialCoins m) (fun w => decide (hitCount (wordHit m r) w T = 1)) ≤
      wcount (wordTrialCoins m) (wordTrialIsolates m T) := by
    refine wcount_mono fun w _ hw => ?_
    unfold wordTrialIsolates
    rw [List.any_eq_true]
    exact ⟨Nat.log 2 T.card, hs_mem, hw⟩
  have hpref : wcount (wordTrialCoins m) (fun w => decide (hitCount (wordHit m r) w T = 1)) =
      wcount (r * (m + 2)) (fun u => decide (hitCount (wordHit m r) u T = 1)) *
        2 ^ ((m + 2 - r) * (m + 2)) := by
    rw [hsplit]
    refine wcount_prefix fun u v hu _ => ?_
    congr 1; congr 1
    unfold hitCount
    congr 1
    refine Finset.filter_congr fun y hy => ?_
    have hylen : (y ++ [false]).length = m + 1 := by
      simp [mem_allWords.mp (List.mem_toFinset.mp (hsub hy))]
    simp only [wordHit]
    rw [hitRows_append r (m + 1) _ u v hylen hu]
  have hiso := word_vv_isolation_prob T hsub hT
  have hsucc : 2 ^ wordTrialCoins m ≤ 8 * wcount (wordTrialCoins m) (wordTrialIsolates m T) := by
    have hpow : 2 ^ wordTrialCoins m = 2 ^ (r * (m + 2)) * 2 ^ ((m + 2 - r) * (m + 2)) := by
      rw [← pow_add, ← hsplit]
    calc 2 ^ wordTrialCoins m
        = 2 ^ (r * (m + 2)) * 2 ^ ((m + 2 - r) * (m + 2)) := hpow
      _ ≤ (8 * wcount (r * (m + 2)) (fun u => decide (hitCount (wordHit m r) u T = 1))) *
            2 ^ ((m + 2 - r) * (m + 2)) := Nat.mul_le_mul_right _ hiso
      _ = 8 * wcount (wordTrialCoins m) (fun w => decide (hitCount (wordHit m r) w T = 1)) := by
          rw [hpref]; ring
      _ ≤ 8 * wcount (wordTrialCoins m) (wordTrialIsolates m T) := Nat.mul_le_mul_left 8 hmono
  have hcomp := wcount_add_not (wordTrialCoins m) (wordTrialIsolates m T)
  omega

/-- Multi-trial isolation predicate on `t` independent `wordTrialCoins m`-bit slices of `r`. -/
def wordAnyTrialIsolates (m t : ℕ) (T : Finset (List Bool)) (r : List Bool) : Bool :=
  (List.range t).any fun u =>
    wordTrialIsolates m T ((r.drop (u * wordTrialCoins m)).take (wordTrialCoins m))

/-- `wordAnyTrialIsolates` obeys the one-step recursion splitting off the first trial block. -/
theorem wordAnyTrialIsolates_succ (m t : ℕ) (T : Finset (List Bool)) (u v : List Bool)
    (hu : u.length = wordTrialCoins m) :
    wordAnyTrialIsolates m (t + 1) T (u ++ v) =
      (wordTrialIsolates m T u || wordAnyTrialIsolates m t T v) := by
  unfold wordAnyTrialIsolates
  rw [List.range_succ_eq_map, List.any_cons, List.any_map]
  simp only [zero_mul, List.drop_zero, List.take_left' hu]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Function.comp_def]
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨i, hi, ?_⟩
    have hd : (u ++ v).drop ((i + 1) * wordTrialCoins m) = v.drop (i * wordTrialCoins m) := by
      rw [show (i + 1) * wordTrialCoins m = u.length + i * wordTrialCoins m by rw [hu]; ring]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        Nat.add_sub_cancel_left]
    simpa [hd] using h
  · rintro ⟨i, hi, h⟩
    refine ⟨i, hi, ?_⟩
    have hd : (u ++ v).drop ((i + 1) * wordTrialCoins m) = v.drop (i * wordTrialCoins m) := by
      rw [show (i + 1) * wordTrialCoins m = u.length + i * wordTrialCoins m by rw [hu]; ring]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        Nat.add_sub_cancel_left]
    simpa [hd] using h

/-- Multi-trial failure probability bound (`≤ (7 / 8) ^ t`) for `m`-bit word sets `T`. -/
theorem word_vv_amplified {m : ℕ} (t : ℕ) (T : Finset (List Bool))
    (hsub : T ⊆ (allWords m).toFinset) (hT : 1 ≤ T.card) :
    8 ^ t * wcount (t * wordTrialCoins m) (fun w => !wordAnyTrialIsolates m t T w) ≤
      7 ^ t * 2 ^ (t * wordTrialCoins m) := by
  induction t with
  | zero => simp [wordAnyTrialIsolates, wcount_true]
  | succ t ih =>
    have hlen : (t + 1) * wordTrialCoins m = wordTrialCoins m + t * wordTrialCoins m := by ring
    rw [hlen, wcount_mul_of_split
      (Q := fun u => !wordTrialIsolates m T u)
      (R := fun v => !wordAnyTrialIsolates m t T v)]
    · have h1 := wordTrialIsolates_fail_bound T hsub hT
      have hpow : 2 ^ (wordTrialCoins m + t * wordTrialCoins m) =
          2 ^ wordTrialCoins m * 2 ^ (t * wordTrialCoins m) := pow_add _ _ _
      rw [hpow, pow_succ', pow_succ']
      calc 8 * 8 ^ t * (wcount (wordTrialCoins m) (fun u => !wordTrialIsolates m T u) *
              wcount (t * wordTrialCoins m) (fun v => !wordAnyTrialIsolates m t T v))
          = (8 * wcount (wordTrialCoins m) (fun u => !wordTrialIsolates m T u)) *
            (8 ^ t * wcount (t * wordTrialCoins m) (fun v => !wordAnyTrialIsolates m t T v)) := by ring
        _ ≤ (7 * 2 ^ wordTrialCoins m) * (7 ^ t * 2 ^ (t * wordTrialCoins m)) :=
            Nat.mul_le_mul h1 ih
        _ = 7 * 7 ^ t * (2 ^ wordTrialCoins m * 2 ^ (t * wordTrialCoins m)) := by ring
    · intro u v hu _
      rw [wordAnyTrialIsolates_succ m t T u v hu, Bool.not_or]

/-- Tarui's recursive integer polynomial value for a `j`-level alternating quantifier tree over
`m`-bit witnesses using `t`-trial shared coin word `r`. -/
def taruiQuantPoly : Bool → ℕ → ℕ → ℕ → List Bool → (List Bool → Bool) → ℤ
  | _, 0, _, _, _, f => boolToInt (f [])
  | true, j + 1, m, t, r, f =>
      1 - ((List.range t).map fun u =>
        ((List.range (m + 1)).map fun s =>
          1 - ((allWords m).map fun y =>
            if wordHit m (s + 2) ((r.drop (u * wordTrialCoins m)).take (wordTrialCoins m)) y then
              taruiQuantPoly false j m t r fun rest => f (y ++ rest)
            else 0).sum).prod).prod
  | false, j + 1, m, t, r, f =>
      ((List.range t).map fun u =>
        ((List.range (m + 1)).map fun s =>
          1 - ((allWords m).map fun y =>
            if wordHit m (s + 2) ((r.drop (u * wordTrialCoins m)).take (wordTrialCoins m)) y then
              1 - taruiQuantPoly true j m t r fun rest => f (y ++ rest)
            else 0).sum).prod).prod

/-- Helper: exact evaluation of Tarui's word-level grid product `∏_{u, s} (1 - ∑_{y : hit} [y ∈ T])`
when `T` is empty (`= 1`) or isolated by some `(u, s)` (`= 0`). -/
theorem wordGridProd_eval (m t : ℕ) (r : List Bool) (g : List Bool → Bool) :
    let T := (allWords m).toFinset.filter fun y => g y = true
    let P := ((List.range t).map fun u =>
      ((List.range (m + 1)).map fun s =>
        1 - ((allWords m).map fun y =>
          if wordHit m (s + 2) ((r.drop (u * wordTrialCoins m)).take (wordTrialCoins m)) y then
            boolToInt (g y)
          else 0).sum).prod).prod
    ((∀ y ∈ allWords m, g y = false) → P = 1) ∧
    (wordAnyTrialIsolates m t T r = true → P = 0) := by
  intro T P
  have hsum_eq : ∀ (u s : ℕ),
      ((allWords m).map fun y =>
        if wordHit m (s + 2) ((r.drop (u * wordTrialCoins m)).take (wordTrialCoins m)) y then
          boolToInt (g y)
        else 0).sum =
      (hitCount (wordHit m (s + 2)) ((r.drop (u * wordTrialCoins m)).take (wordTrialCoins m)) T : ℤ) := by
    intro u s
    set tw := (r.drop (u * wordTrialCoins m)).take (wordTrialCoins m)
    have hlist : ∀ (l : List (List Bool)),
        (l.map fun y => if wordHit m (s + 2) tw y then boolToInt (g y) else 0).sum =
        (l.countP (fun y => wordHit m (s + 2) tw y && g y) : ℤ) := by
      intro l
      induction l with
      | nil => simp
      | cons y l ih =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons]
        rw [ih]
        cases wordHit m (s + 2) tw y <;> cases g y
        · simp
        · simp
        · simp [boolToInt]
        · simp [boolToInt]; ring
    rw [hlist]
    congr 1
    unfold hitCount T
    rw [List.countP_eq_length_filter]
    have hnd := (nodup_allWords m).filter (fun y => wordHit m (s + 2) tw y && g y)
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext y
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, Bool.and_eq_true]
    tauto
  constructor
  · intro hfalse
    have hT0 : T = ∅ := by
      ext y; simp only [T, Finset.mem_filter, List.mem_toFinset, Finset.notMem_empty, iff_false,
        not_and]
      intro hy; simp [hfalse y hy]
    have hinner : ∀ u ∈ List.range t,
        ((List.range (m + 1)).map fun s =>
          1 - ((allWords m).map fun y =>
            if wordHit m (s + 2) ((r.drop (u * wordTrialCoins m)).take (wordTrialCoins m)) y then
              boolToInt (g y)
            else 0).sum).prod = 1 := by
      intro u _
      have hm : ((List.range (m + 1)).map fun s =>
          1 - ((allWords m).map fun y =>
            if wordHit m (s + 2) ((r.drop (u * wordTrialCoins m)).take (wordTrialCoins m)) y then
              boolToInt (g y)
            else 0).sum) = (List.range (m + 1)).map fun _ => (1 : ℤ) :=
        List.map_congr_left fun s _ => by rw [hsum_eq, hT0]; simp [hitCount]
      rw [hm]
      induction List.range (m + 1) with
      | nil => rfl
      | cons _ _ _ => simp
    have houter : ((List.range t).map fun u =>
        ((List.range (m + 1)).map fun s =>
          1 - ((allWords m).map fun y =>
            if wordHit m (s + 2) ((r.drop (u * wordTrialCoins m)).take (wordTrialCoins m)) y then
              boolToInt (g y)
            else 0).sum).prod) = (List.range t).map fun _ => (1 : ℤ) :=
      List.map_congr_left hinner
    dsimp only [P]
    rw [houter]
    induction List.range t with
    | nil => rfl
    | cons _ _ _ => simp
  · intro hiso
    unfold wordAnyTrialIsolates at hiso
    rw [List.any_eq_true] at hiso
    rcases hiso with ⟨u, hu, htr⟩
    unfold wordTrialIsolates at htr
    rw [List.any_eq_true] at htr
    rcases htr with ⟨s, hs, hhit⟩
    rw [decide_eq_true_eq] at hhit
    have hs0 : ((List.range (m + 1)).map fun s' =>
        1 - ((allWords m).map fun y =>
          if wordHit m (s' + 2) ((r.drop (u * wordTrialCoins m)).take (wordTrialCoins m)) y then
            boolToInt (g y)
          else 0).sum).prod = 0 := by
      refine List.prod_eq_zero (List.mem_map.mpr ⟨s, hs, ?_⟩)
      rw [hsum_eq, hhit]; norm_num
    exact List.prod_eq_zero (List.mem_map.mpr ⟨u, hu, hs0⟩)

/-- **Inductive Error Bound for Depth-`j` Quantifier Polynomials (`taruiQuantPoly_err_bound`):**
For every alternation depth `j`, starting quantifier `ex`, witness width `m`, and trial count `t`,
`taruiQuantPoly ex j m t r f` disagrees with `boolToInt (evalQuant ex j m f)` on at most a
`j * 2 ^ (j * m) * (7 / 8) ^ t` fraction of all `t * wordTrialCoins m`-bit seeds `r`. -/
theorem taruiQuantPoly_err_bound (j m t : ℕ) :
    ∀ (ex : Bool) (f : List Bool → Bool),
      8 ^ t * wcount (t * wordTrialCoins m)
        (fun r => decide (taruiQuantPoly ex j m t r f ≠ boolToInt (evalQuant ex j m f))) ≤
        j * 2 ^ (j * m) * 7 ^ t * 2 ^ (t * wordTrialCoins m) := by
  induction j with
  | zero =>
    intro ex f
    have h0 : wcount (t * wordTrialCoins m)
        (fun r => decide (taruiQuantPoly ex 0 m t r f ≠ boolToInt (evalQuant ex 0 m f))) = 0 := by
      have hc : wcount (t * wordTrialCoins m)
          (fun r => decide (taruiQuantPoly ex 0 m t r f ≠ boolToInt (evalQuant ex 0 m f))) =
          wcount (t * wordTrialCoins m) (fun _ => false) :=
        wcount_congr fun _ _ => by simp [taruiQuantPoly, evalQuant]
      rw [hc]; simp [wcount]
    rw [h0]; simp
  | succ j ih =>
    intro ex f
    set coins := t * wordTrialCoins m
    let subVal : List Bool → Bool := fun y => evalQuant (!ex) j m fun rest => f (y ++ rest)
    let subBad : List Bool → List Bool → Bool := fun y r =>
      decide (taruiQuantPoly (!ex) j m t r (fun rest => f (y ++ rest)) ≠ boolToInt (subVal y))
    let gTop : List Bool → Bool := fun y => if ex then subVal y else !subVal y
    let T := (allWords m).toFinset.filter fun y => gTop y = true
    let topBad : List Bool → Bool := fun r =>
      if 1 ≤ T.card then !wordAnyTrialIsolates m t T r else false
    have hsub : wcount coins
        (fun r => decide (taruiQuantPoly ex (j + 1) m t r f ≠ boolToInt (evalQuant ex (j + 1) m f))) ≤
        wcount coins (fun r => ((allWords m).any fun y => subBad y r) || topBad r) := by
      refine wcount_mono fun r _ hne => ?_
      rw [decide_eq_true_eq] at hne
      by_cases hsb : (allWords m).any (fun y => subBad y r) = true
      · simp [hsb]
      · have hsbf : (allWords m).any (fun y => subBad y r) = false := Bool.eq_false_iff.mpr hsb
        simp only [hsbf, Bool.false_or]
        have hexact : ∀ y ∈ allWords m,
            taruiQuantPoly (!ex) j m t r (fun rest => f (y ++ rest)) = boolToInt (subVal y) := by
          intro y hy
          have h := List.any_eq_false.mp hsbf y hy
          simpa [subBad] using h
        have hgrid := wordGridProd_eval m t r gTop
        have htop_eq :
            taruiQuantPoly ex (j + 1) m t r f =
              if ex then
                1 - ((List.range t).map fun u =>
                  ((List.range (m + 1)).map fun s =>
                    1 - ((allWords m).map fun y =>
                      if wordHit m (s + 2) ((r.drop (u * wordTrialCoins m)).take (wordTrialCoins m)) y then
                        boolToInt (gTop y)
                      else 0).sum).prod).prod
              else
                ((List.range t).map fun u =>
                  ((List.range (m + 1)).map fun s =>
                    1 - ((allWords m).map fun y =>
                      if wordHit m (s + 2) ((r.drop (u * wordTrialCoins m)).take (wordTrialCoins m)) y then
                        boolToInt (gTop y)
                      else 0).sum).prod).prod := by
          cases ex
          · simp only [taruiQuantPoly, Bool.false_eq_true, ↓reduceIte]
            congr 1; refine List.map_congr_left fun u _ => ?_
            congr 1; refine List.map_congr_left fun s _ => ?_
            congr 1; congr 1
            refine List.map_congr_left fun y hy => ?_
            split_ifs
            · have hy' : taruiQuantPoly true j m t r (fun rest => f (y ++ rest)) =
                  boolToInt (subVal y) := by simpa using hexact y hy
              rw [hy']; simp only [gTop, Bool.false_eq_true, ↓reduceIte, boolToInt]
              cases subVal y <;> norm_num
            · rfl
          · simp only [taruiQuantPoly, ↓reduceIte]
            congr 1; congr 1; refine List.map_congr_left fun u _ => ?_
            congr 1; refine List.map_congr_left fun s _ => ?_
            congr 1; congr 1
            refine List.map_congr_left fun y hy => ?_
            split_ifs
            · have hy' : taruiQuantPoly false j m t r (fun rest => f (y ++ rest)) =
                  boolToInt (subVal y) := by simpa using hexact y hy
              rw [hy']; simp [gTop]
            · rfl
        by_cases hT : 1 ≤ T.card
        · simp only [topBad, hT, ↓reduceIte]
          cases hiso : wordAnyTrialIsolates m t T r
          · rfl
          · exfalso
            apply hne
            rw [htop_eq, hgrid.2 hiso]
            have hexT : ∃ y ∈ allWords m, gTop y = true := by
              obtain ⟨y, hy⟩ := Finset.card_pos.mp hT
              simp only [T, Finset.mem_filter, List.mem_toFinset] at hy
              exact ⟨y, hy.1, hy.2⟩
            cases ex
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hallf : evalQuant false (j + 1) m f = false := by
                simp only [evalQuant, List.all_eq_false]
                rcases hexT with ⟨y, hy, hg⟩
                refine ⟨y, hy, ?_⟩
                simp only [gTop, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hg
                simp only [subVal, Bool.not_false] at hg
                exact Bool.eq_false_iff.mp hg
              rw [hallf]; rfl
            · simp only [↓reduceIte]
              have hext : evalQuant true (j + 1) m f = true := by
                simp only [evalQuant, List.any_eq_true]
                rcases hexT with ⟨y, hy, hg⟩
                exact ⟨y, hy, by simpa [gTop, subVal] using hg⟩
              rw [hext]; norm_num [boolToInt]
        · exfalso
          apply hne
          have hall0 : ∀ y ∈ allWords m, gTop y = false := by
            intro y hy
            cases hg : gTop y
            · rfl
            · exfalso; apply hT
              exact Finset.card_pos.mpr ⟨y, by simp [T, hy, hg]⟩
          rw [htop_eq, hgrid.1 hall0]
          cases ex
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hallt : evalQuant false (j + 1) m f = true := by
              simp only [evalQuant, List.all_eq_true]
              intro y hy
              have h := hall0 y hy
              simpa [gTop, subVal] using h
            rw [hallt]; rfl
          · simp only [↓reduceIte]
            have hexf : evalQuant true (j + 1) m f = false := by
              simp only [evalQuant, List.any_eq_false]
              intro y hy
              have h := hall0 y hy
              simp [gTop, subVal] at h
              simp [h]
            rw [hexf]; norm_num [boolToInt]
    have hsum_sub : 8 ^ t * ((allWords m).map fun y => wcount coins (subBad y)).sum ≤
        j * 2 ^ ((j + 1) * m) * 7 ^ t * 2 ^ coins := by
      have hdist : ∀ (l : List (List Bool)),
          8 ^ t * (l.map fun y => wcount coins (subBad y)).sum ≤
            l.length * (j * 2 ^ (j * m) * 7 ^ t * 2 ^ coins) := by
        intro l
        induction l with
        | nil => simp
        | cons y l ihl =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]
          have hy := ih (!ex) (fun rest => f (y ++ rest))
          calc 8 ^ t * wcount coins (subBad y) +
                8 ^ t * (l.map fun y => wcount coins (subBad y)).sum
              ≤ j * 2 ^ (j * m) * 7 ^ t * 2 ^ coins +
                l.length * (j * 2 ^ (j * m) * 7 ^ t * 2 ^ coins) := Nat.add_le_add hy ihl
            _ = (l.length + 1) * (j * 2 ^ (j * m) * 7 ^ t * 2 ^ coins) := by ring
      have h1 := hdist (allWords m)
      rw [length_allWords] at h1
      have hpow : 2 ^ m * 2 ^ (j * m) = 2 ^ ((j + 1) * m) := by
        rw [← pow_add, show m + j * m = (j + 1) * m by ring]
      calc 8 ^ t * ((allWords m).map fun y => wcount coins (subBad y)).sum
          ≤ 2 ^ m * (j * 2 ^ (j * m) * 7 ^ t * 2 ^ coins) := h1
        _ = j * (2 ^ m * 2 ^ (j * m)) * 7 ^ t * 2 ^ coins := by ring
        _ = j * 2 ^ ((j + 1) * m) * 7 ^ t * 2 ^ coins := by rw [hpow]
    have htop_bd : 8 ^ t * wcount coins topBad ≤
        2 ^ ((j + 1) * m) * 7 ^ t * 2 ^ coins := by
      have h1 : 8 ^ t * wcount coins topBad ≤ 7 ^ t * 2 ^ coins := by
        by_cases hT : 1 ≤ T.card
        · have hsubT : T ⊆ (allWords m).toFinset := Finset.filter_subset _ _
          simpa [topBad, hT] using word_vv_amplified t T hsubT hT
        · have h0 : wcount coins topBad = 0 := by
            have hc : wcount coins topBad = wcount coins (fun _ => false) :=
              wcount_congr fun _ _ => by simp [topBad, hT]
            rw [hc]; simp [wcount]
          rw [h0]; simp
      have hpos : 1 ≤ 2 ^ ((j + 1) * m) := Nat.one_le_two_pow
      calc 8 ^ t * wcount coins topBad
          ≤ 1 * (7 ^ t * 2 ^ coins) := by simpa using h1
        _ ≤ 2 ^ ((j + 1) * m) * (7 ^ t * 2 ^ coins) := Nat.mul_le_mul_right _ hpos
        _ = 2 ^ ((j + 1) * m) * 7 ^ t * 2 ^ coins := by ring
    have hunion : wcount coins (fun r => ((allWords m).any fun y => subBad y r) || topBad r) ≤
        ((allWords m).map fun y => wcount coins (subBad y)).sum + wcount coins topBad :=
      (wcount_or_le _ _ _).trans (Nat.add_le_add_right (wcount_any_le_sum _ _ _) _)
    calc 8 ^ t * wcount coins
          (fun r => decide (taruiQuantPoly ex (j + 1) m t r f ≠ boolToInt (evalQuant ex (j + 1) m f)))
        ≤ 8 ^ t * (((allWords m).map fun y => wcount coins (subBad y)).sum + wcount coins topBad) :=
          Nat.mul_le_mul_left _ (hsub.trans hunion)
      _ = 8 ^ t * ((allWords m).map fun y => wcount coins (subBad y)).sum +
          8 ^ t * wcount coins topBad := Nat.mul_add _ _ _
      _ ≤ j * 2 ^ ((j + 1) * m) * 7 ^ t * 2 ^ coins +
          2 ^ ((j + 1) * m) * 7 ^ t * 2 ^ coins := Nat.add_le_add hsum_sub htop_bd
      _ = (j + 1) * 2 ^ ((j + 1) * m) * 7 ^ t * 2 ^ coins := by ring

/-- **Quarter-Error Specialization (`taruiQuantPoly_quarter_err`):**
With `t = 6 * (k * m + k + 2)`, `taruiQuantPoly true k m t r f` agrees with
`boolToInt (evalQuant true k m f)` on at least `3 / 4` of all `t * wordTrialCoins m`-bit seeds. -/
theorem taruiQuantPoly_quarter_err (k m : ℕ) (f : List Bool → Bool) :
    let t := 6 * (k * m + k + 2)
    4 * wcount (t * wordTrialCoins m)
      (fun r => decide (taruiQuantPoly true k m t r f ≠ boolToInt (evalQuant true k m f))) ≤
      2 ^ (t * wordTrialCoins m) := by
  intro t
  have hbd := taruiQuantPoly_err_bound k m t true f
  have hk_le : k ≤ 2 ^ k := le_of_lt Nat.lt_two_pow_self
  have hamp : 4 * (k * 2 ^ (k * m)) * 7 ^ t ≤ 8 ^ t := by
    have h4 : 4 * (k * 2 ^ (k * m)) ≤ 2 ^ (k * m + k + 2) := by
      have hpow : 2 ^ (k * m + k + 2) = 4 * (2 ^ k * 2 ^ (k * m)) := by
        rw [pow_add, pow_add]; ring
      rw [hpow]
      exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hk_le)
    calc 4 * (k * 2 ^ (k * m)) * 7 ^ t
        ≤ 2 ^ (k * m + k + 2) * 7 ^ (6 * (k * m + k + 2)) := Nat.mul_le_mul_right _ h4
      _ ≤ 8 ^ (6 * (k * m + k + 2)) := two_pow_mul_seven_pow_le_eight_pow (k * m + k + 2)
  have h8pos : 0 < 8 ^ t := by positivity
  have hmul : 8 ^ t * (4 * wcount (t * wordTrialCoins m)
      (fun r => decide (taruiQuantPoly true k m t r f ≠ boolToInt (evalQuant true k m f)))) ≤
      8 ^ t * 2 ^ (t * wordTrialCoins m) := by
    calc 8 ^ t * (4 * wcount (t * wordTrialCoins m)
            (fun r => decide (taruiQuantPoly true k m t r f ≠ boolToInt (evalQuant true k m f))))
        = 4 * (8 ^ t * wcount (t * wordTrialCoins m)
            (fun r => decide (taruiQuantPoly true k m t r f ≠ boolToInt (evalQuant true k m f)))) := by ring
      _ ≤ 4 * (k * 2 ^ (k * m) * 7 ^ t * 2 ^ (t * wordTrialCoins m)) := Nat.mul_le_mul_left 4 hbd
      _ = (4 * (k * 2 ^ (k * m)) * 7 ^ t) * 2 ^ (t * wordTrialCoins m) := by ring
      _ ≤ 8 ^ t * 2 ^ (t * wordTrialCoins m) := Nat.mul_le_mul_right _ hamp
  exact Nat.le_of_mul_le_mul_left hmul h8pos

/-! ### Section 3b: Clocked `GapP` Compilation of Depth-`k` Tarui Polynomials -/

/-- `countLeadingTrue z` never exceeds `z.length`. -/
theorem countLeadingTrue_le_length (z : List Bool) : countLeadingTrue z ≤ z.length := by
  induction z with
  | nil => simp [countLeadingTrue]
  | cons b bs ih =>
    cases b
    · simp [countLeadingTrue]
    · simp [countLeadingTrue]; omega

/-- Shifting the initial accumulator out of a `Bool` XOR fold. -/
theorem foldl_xor_init {α : Type} (l : List α) (f : α → Bool) (init : Bool) :
    l.foldl (fun acc a => xor acc (f a)) init =
      xor init (l.foldl (fun acc a => xor acc (f a)) false) := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (xor init (f a)), ih (f a), Bool.xor_assoc]

/-- Exact equivalence between recursive `rowBit (y ++ [false]) row` and a `List.range` XOR fold. -/
theorem rowBit_pad_eq_foldl (y row : List Bool) :
    rowBit (y ++ [false]) row =
      xor (row.getD (y.length + 1) false)
        ((List.range y.length).foldl
          (fun acc i => xor acc (y.getD i false && row.getD i false)) false) := by
  induction y generalizing row with
  | nil =>
    cases row with
    | nil => rfl
    | cons a rs =>
      cases rs with
      | nil => rfl
      | cons b rs' => simp [rowBit]
  | cons yi ys ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    simp only [List.getD_cons_zero, Bool.false_xor, List.getD_cons_succ]
    cases row with
    | nil =>
      have h0 : ∀ (l : List ℕ), l.foldl (fun acc _ => xor acc false) false = false := by
        intro l
        induction l with
        | nil => rfl
        | cons _ l _ => simp
      simp [rowBit]
    | cons a rs =>
      simp only [List.cons_append, rowBit, List.getD_cons_zero, List.getD_cons_succ]
      rw [ih rs, foldl_xor_init (List.range ys.length) _ (yi && a)]
      cases yi && a <;> cases rs.getD (ys.length + 1) false <;>
        cases (List.range ys.length).foldl
          (fun acc i => xor acc (ys.getD i false && rs.getD i false)) false <;> rfl

/-- Clocked program computing `rowBit (y ++ [false]) row` where `y` is at `aux[yOff..yOff+m)` and
`row` is at `main[rowOff..rowOff+m+2)`. -/
def progRowBit (yOff rowOff mExpr : ArithExpr) : ClockedProg :=
  .xor (.readBit .mainTape (.add rowOff (.add mExpr (.lit 1))))
    (.forXor mExpr
      (.and (.readBit .auxTape (.add yOff.shift (.var 0)))
            (.readBit .mainTape (.add rowOff.shift (.var 0)))))

/-- Evaluation of `progRowBit` equals `rowBit (y ++ [false]) (main.drop rowOff)`. -/
theorem evalProg_progRowBit (yOff rowOff mExpr : ArithExpr) (main aux : List Bool) (env : List ℕ)
    (hy : yOff.eval main.length aux.length env + mExpr.eval main.length aux.length env ≤ aux.length) :
    evalProg (progRowBit yOff rowOff mExpr) main aux env =
      rowBit (((aux.drop (yOff.eval main.length aux.length env)).take
        (mExpr.eval main.length aux.length env)) ++ [false])
        (main.drop (rowOff.eval main.length aux.length env)) := by
  set yO := yOff.eval main.length aux.length env
  set rO := rowOff.eval main.length aux.length env
  set m := mExpr.eval main.length aux.length env
  set y := (aux.drop yO).take m
  have hylen : y.length = m := by simp [y]; omega
  rw [rowBit_pad_eq_foldl y (main.drop rO), hylen]
  simp only [progRowBit, evalProg, ArithExpr.eval, ArithExpr.eval_shift]
  have hbias : main.getD (rO + (m + 1)) false = (main.drop rO).getD (m + 1) false := by
    simp [List.getD]
  rw [hbias]
  congr 1
  have hfold : ∀ (l : List ℕ), (∀ i ∈ l, i < m) →
      l.foldl (fun acc i => xor acc (aux.getD (yO + i) false && main.getD (rO + i) false)) false =
      l.foldl (fun acc i => xor acc (y.getD i false && (main.drop rO).getD i false)) false := by
    intro l hl
    suffices ∀ init,
        l.foldl (fun acc i => xor acc (aux.getD (yO + i) false && main.getD (rO + i) false)) init =
        l.foldl (fun acc i => xor acc (y.getD i false && (main.drop rO).getD i false)) init from
      this false
    induction l with
    | nil => intro _; rfl
    | cons i l ihl =>
      intro init
      simp only [List.foldl_cons]
      have hi : i < m := hl i (by simp)
      have hyi : y.getD i false = aux.getD (yO + i) false := by
        simp [y, List.getD, List.getElem?_take_of_lt hi]
      have hri : (main.drop rO).getD i false = main.getD (rO + i) false := by
        simp [List.getD]
      rw [hyi, hri]
      exact ihl (fun j hj => hl j (by simp [hj])) _
  exact hfold (List.range m) fun i hi => List.mem_range.mp hi

/-- Clock cost of `progRowBit` is at most `3 + 4 * m`. -/
theorem costProg_progRowBit_le (yOff rowOff mExpr : ArithExpr) (main aux : List Bool)
    (env : List ℕ) :
    costProg (progRowBit yOff rowOff mExpr) main aux env ≤
      3 + 4 * mExpr.eval main.length aux.length env := by
  simp only [progRowBit, costProg]
  have hsum := sum_map_const_nat (List.range (mExpr.eval main.length aux.length env)) (1 + (1 + 1 + 1))
  rw [List.length_range] at hsum
  rw [hsum]; omega

/-- Clocked program computing `wordHit m r (main.drop trialOff) y`. -/
def progHitRows (rExpr yOff trialOff mExpr : ArithExpr) : ClockedProg :=
  .forAll rExpr
    (.not (progRowBit yOff.shift
      (.add trialOff.shift (.mul (.var 0) (.add mExpr.shift (.lit 2))))
      mExpr.shift))

/-- Evaluation of `progHitRows` equals `wordHit m r (main.drop trialOff) y`. -/
theorem evalProg_progHitRows (rExpr yOff trialOff mExpr : ArithExpr) (main aux : List Bool)
    (env : List ℕ)
    (hy : yOff.eval main.length aux.length env + mExpr.eval main.length aux.length env ≤ aux.length) :
    evalProg (progHitRows rExpr yOff trialOff mExpr) main aux env =
      wordHit (mExpr.eval main.length aux.length env) (rExpr.eval main.length aux.length env)
        (main.drop (trialOff.eval main.length aux.length env))
        ((aux.drop (yOff.eval main.length aux.length env)).take
          (mExpr.eval main.length aux.length env)) := by
  set r := rExpr.eval main.length aux.length env
  set yO := yOff.eval main.length aux.length env
  set tO := trialOff.eval main.length aux.length env
  set m := mExpr.eval main.length aux.length env
  have hylen : ((aux.drop yO).take m).length = m := by simp; omega
  have hall : ∀ (k : ℕ) (tr : List Bool),
      wordHit m k tr ((aux.drop yO).take m) =
        (List.range k).all fun j =>
          !rowBit (((aux.drop yO).take m) ++ [false]) (tr.drop (j * (m + 2))) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro tr
      simp only [wordHit, hitRows]
      rw [List.range_succ_eq_map, List.all_cons, List.all_map]
      simp only [zero_mul, List.drop_zero]
      congr 1
      have hsub := ih (tr.drop (m + 2))
      simp only [wordHit] at hsub
      rw [hsub]
      refine list_all_congr_mem (List.range k) fun j _ => ?_
      simp only [Function.comp_def, List.drop_drop]
      have hidx : m + 1 + 1 + j * (m + 2) = (j + 1) * (m + 2) := by ring
      rw [hidx]
  rw [hall r (main.drop tO)]
  simp only [progHitRows, evalProg]
  refine list_all_congr_mem (List.range r) fun j _ => ?_
  rw [evalProg_progRowBit _ _ _ main aux (j :: env) (by simpa [ArithExpr.eval_shift] using hy)]
  simp only [ArithExpr.eval, ArithExpr.eval_shift, List.drop_drop]
  rfl

/-- Clock cost of `progHitRows` is at most `1 + r * (5 + 4 * m)`. -/
theorem costProg_progHitRows_le (rExpr yOff trialOff mExpr : ArithExpr) (main aux : List Bool)
    (env : List ℕ) :
    costProg (progHitRows rExpr yOff trialOff mExpr) main aux env ≤
      1 + rExpr.eval main.length aux.length env * (5 + 4 * mExpr.eval main.length aux.length env) := by
  simp only [progHitRows, costProg]
  have hle : ∀ (l : List ℕ),
      (l.map fun j => 1 + (1 + costProg (progRowBit yOff.shift
        (.add trialOff.shift (.mul (.var 0) (.add mExpr.shift (.lit 2))))
        mExpr.shift) main aux (j :: env))).sum ≤
      l.length * (5 + 4 * mExpr.eval main.length aux.length env) := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := costProg_progRowBit_le yOff.shift
        (.add trialOff.shift (.mul (.var 0) (.add mExpr.shift (.lit 2))))
        mExpr.shift main aux (j :: env)
      simp only [ArithExpr.eval_shift] at h1
      calc 1 + (1 + costProg _ main aux (j :: env)) + _
          ≤ (5 + 4 * mExpr.eval main.length aux.length env) +
            l.length * (5 + 4 * mExpr.eval main.length aux.length env) :=
            Nat.add_le_add (by omega) ih
        _ = (l.length + 1) * (5 + 4 * mExpr.eval main.length aux.length env) := by ring
  have h1 := hle (List.range (rExpr.eval main.length aux.length env))
  rw [List.length_range] at h1
  omega

/-- Purely syntactic unary polynomial expression in `var 0 = n`, bundling independence of tape
lengths and trailing environment entries, monotonicity, and an explicit `PolyBound` majorant. -/
structure NExpr where
  -- Syntactic expression referencing only `var 0`.
  expr : ArithExpr
  -- Explicit polynomial upper bound.
  poly : PolyBound
  -- Evaluation depends only on the head entry `n` of the environment.
  indep : ∀ mlen alen n tail, expr.eval mlen alen (n :: tail) = expr.eval 0 0 [n]
  -- Monotonicity in `n`.
  mono : ∀ {a b}, a ≤ b → expr.eval 0 0 [a] ≤ expr.eval 0 0 [b]
  -- Pointwise domination by `poly`.
  le_poly : ∀ n, expr.eval 0 0 [n] ≤ poly.eval n

namespace NExpr

/-- Evaluate an `NExpr` at `n`. -/
def eval (e : NExpr) (n : ℕ) : ℕ := e.expr.eval 0 0 [n]

/-- Constant `NExpr`. -/
def lit (c : ℕ) : NExpr where
  expr := .lit c
  poly := PolyBound.const c
  indep _ _ _ _ := rfl
  mono _ := le_rfl
  le_poly _ := by simp [ArithExpr.eval]

/-- `NExpr` representing `p.eval n` for a `PolyBound` `p`. -/
def ofPoly (p : PolyBound) : NExpr where
  expr := ArithExpr.ofPoly p (.var 0)
  poly := p
  indep mlen alen n tail := by simp [ArithExpr.eval_ofPoly, ArithExpr.eval]
  mono h := by simpa [ArithExpr.eval_ofPoly, ArithExpr.eval] using p.eval_mono h
  le_poly n := by simp [ArithExpr.eval_ofPoly, ArithExpr.eval]

/-- Sum of two `NExpr`s. -/
def add (a b : NExpr) : NExpr where
  expr := .add a.expr b.expr
  poly := a.poly.add b.poly
  indep mlen alen n tail := by simp [ArithExpr.eval, a.indep, b.indep]
  mono h := Nat.add_le_add (a.mono h) (b.mono h)
  le_poly n := (Nat.add_le_add (a.le_poly n) (b.le_poly n)).trans (a.poly.eval_add_ge b.poly n)

/-- Product of two `NExpr`s. -/
def mul (a b : NExpr) : NExpr where
  expr := .mul a.expr b.expr
  poly := a.poly.mul b.poly
  indep mlen alen n tail := by simp [ArithExpr.eval, a.indep, b.indep]
  mono h := Nat.mul_le_mul (a.mono h) (b.mono h)
  le_poly n := by
    rw [PolyBound.eval_mul]
    exact Nat.mul_le_mul (a.le_poly n) (b.le_poly n)

/-- Evaluation of `NExpr.lit`. -/
@[simp] theorem eval_lit (c n : ℕ) : (lit c).eval n = c := rfl

/-- Evaluation of `NExpr.ofPoly`. -/
@[simp] theorem eval_ofPoly (p : PolyBound) (n : ℕ) : (ofPoly p).eval n = p.eval n := by
  simp [eval, ofPoly, ArithExpr.eval_ofPoly, ArithExpr.eval]

/-- Evaluation of `NExpr.add`. -/
@[simp] theorem eval_add (a b : NExpr) (n : ℕ) : (add a b).eval n = a.eval n + b.eval n := rfl

/-- Evaluation of `NExpr.mul`. -/
@[simp] theorem eval_mul (a b : NExpr) (n : ℕ) : (mul a b).eval n = a.eval n * b.eval n := rfl

/-- Evaluating a shifted `NExpr` under `i :: n :: tail` yields `e.eval n`. -/
@[simp] theorem eval_shift_cons (e : NExpr) (mlen alen i n : ℕ) (tail : List ℕ) :
    e.expr.shift.eval mlen alen (i :: n :: tail) = e.eval n := by
  rw [ArithExpr.eval_shift, e.indep]; rfl

/-- Evaluating a doubly-shifted `NExpr` under `s :: u :: n :: tail` yields `e.eval n`. -/
@[simp] theorem eval_shift2_cons (e : NExpr) (mlen alen s u n : ℕ) (tail : List ℕ) :
    e.expr.shift.shift.eval mlen alen (s :: u :: n :: tail) = e.eval n := by
  rw [ArithExpr.eval_shift, ArithExpr.eval_shift, e.indep]; rfl

end NExpr

/-- A disjoint pair `(acc, rej)` of clocked programs realizing a `GapP` computation. -/
structure GapPair where
  -- Accepting leaf predicate (`+1`).
  acc : ClockedProg
  -- Rejecting leaf predicate (`-1`).
  rej : ClockedProg

/-- Exact integer path-sum of a `GapPair` over `q`-bit suffixes appended to `pref`. -/
def gapVal (G : GapPair) (z pref : List Bool) (q : ℕ) : ℤ :=
  ((allWords q).map fun w =>
    leafSign (evalProg G.acc z (pref ++ w) []) (evalProg G.rej z (pref ++ w) [])).sum

/-- Invariant certifying that `G : GapPair` is clocked by `T`, disjoint on all inputs `z` and
auxiliary tapes of length `prefLen + q`, and computes `val x r pref` on every `pairWord x r`. -/
def ValidGap (G : GapPair) (prefLen q : NExpr) (T : PolyBound)
    (val : List Bool → List Bool → List Bool → ℤ) : Prop :=
  (∀ (z aux : List Bool),
    aux.length = prefLen.eval (countLeadingTrue z) + q.eval (countLeadingTrue z) →
      costProg G.acc z aux [] ≤ T.eval z.length ∧
      costProg G.rej z aux [] ≤ T.eval z.length ∧
      ¬ (evalProg G.acc z aux [] = true ∧ evalProg G.rej z aux [] = true)) ∧
  (∀ (x r pref : List Bool), pref.length = prefLen.eval x.length →
    gapVal G (pairWord x r) pref (q.eval x.length) = val x r pref)

/-- Base `GapPair` wrapping a `Σ_k^P` verifier `V` at depth `0` (`prefLen = k * wLen`, `q = 0`).
Trims `aux` to `k * wLen(|x'|)` inside the nested `withTapes` so `costProg V` stays bounded even
on malformed inputs `z`. -/
def gapBase (V : ClockedProg) (k : ℕ) (wLen : PolyBound) : GapPair where
  acc := .letLeadingOnes
    (.withTapes [(.mainTape, .add (.var 0) (.lit 1), .var 0)]
      [(.auxTape, .lit 0, .auxLen)]
      (.withTapes [(.mainTape, .lit 0, .mainLen)]
        [(.auxTape, .lit 0, .mul (.lit k) (ArithExpr.ofPoly wLen .mainLen))] V))
  rej := .const false

/-- Validity of `gapBase` for any clocked `Σ_k^P` verifier `V`. -/
theorem validGap_base (V : ClockedProg) (k : ℕ) (wLen T : PolyBound)
    (hV : ∀ x ys, ys.length = k * wLen.eval x.length → costProg V x ys [] ≤ T.eval x.length) :
    ∃ T' : PolyBound,
      ValidGap (gapBase V k wLen) ((NExpr.lit k).mul (NExpr.ofPoly wLen)) (NExpr.lit 0) T'
        (fun x _ pref => boolToInt (evalProg V x pref [])) := by
  let prefLen := (NExpr.lit k).mul (NExpr.ofPoly wLen)
  let T' : PolyBound :=
    ((PolyBound.const 8 |>.add (PolyBound.const 4 |>.mul PolyBound.linear)).add
      ((PolyBound.const 4 |>.mul prefLen.poly).add T))
  refine ⟨T', ⟨?_, ?_⟩⟩
  · intro z aux haux
    set n := countLeadingTrue z
    have hnle : n ≤ z.length := countLeadingTrue_le_length z
    set x' := (z.drop (n + 1)).take n
    have hx'le : x'.length ≤ n := by simp [x']
    have hx'z : x'.length ≤ z.length := le_trans hx'le hnle
    have hpref_le : k * wLen.eval x'.length ≤ aux.length := by
      rw [haux]
      have h1 : wLen.eval x'.length ≤ wLen.eval n := wLen.eval_mono hx'le
      simp only [NExpr.eval_mul, NExpr.eval_lit, NExpr.eval_ofPoly, add_zero]
      exact Nat.mul_le_mul_left k h1
    have hys_len : (aux.take (k * wLen.eval x'.length)).length = k * wLen.eval x'.length := by
      simp; omega
    have hVc : costProg V x' (aux.take (k * wLen.eval x'.length)) [] ≤ T.eval z.length :=
      (hV x' _ hys_len).trans (T.eval_mono hx'z)
    have haux_le : aux.length ≤ prefLen.poly.eval z.length := by
      rw [haux]
      simp only [NExpr.eval_lit, add_zero]
      exact (prefLen.mono hnle).trans (prefLen.le_poly z.length)
    have hkm_le : k * wLen.eval x'.length ≤ prefLen.poly.eval z.length :=
      le_trans hpref_le haux_le
    have ht_lb : 8 + 4 * (z.length + 1) + (4 * prefLen.poly.eval z.length + T.eval z.length) ≤
        T'.eval z.length := by
      dsimp only [T']
      have h1 := PolyBound.eval_add_ge
        (PolyBound.const 8 |>.add (PolyBound.const 4 |>.mul PolyBound.linear))
        ((PolyBound.const 4 |>.mul prefLen.poly).add T) z.length
      have h2 := PolyBound.eval_add_ge (PolyBound.const 8)
        (PolyBound.const 4 |>.mul PolyBound.linear) z.length
      have h3 := PolyBound.eval_add_ge (PolyBound.const 4 |>.mul prefLen.poly) T z.length
      simp only [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_linear] at h2 h3
      omega
    refine ⟨?_, ?_, by simp [gapBase, evalProg]⟩
    · simp only [gapBase, costProg, slicesCost, buildSlices, ArithExpr.eval, ArithExpr.eval_ofPoly,
        List.drop_zero, List.take_length, List.append_nil, add_zero]
      change n + 1 + (1 + n + aux.length + (1 + x'.length + k * wLen.eval x'.length +
        costProg V x' (aux.take (k * wLen.eval x'.length)) [])) ≤ T'.eval z.length
      omega
    · simp only [gapBase, costProg]; omega
  · intro x r pref hpref
    simp only [gapVal, NExpr.eval_lit, allWords, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.append_nil, add_zero, gapBase, evalProg, countLeadingTrue_pairWord,
      buildSlices, ArithExpr.eval, ArithExpr.eval_ofPoly, List.getD_cons_zero,
      slice_left_pairWord, List.drop_zero, List.take_length, leafSign]
    have htake : pref.take (k * wLen.eval x.length) = pref := by
      rw [List.take_of_length_le]
      simpa [prefLen, NExpr.eval_mul, NExpr.eval_lit, NExpr.eval_ofPoly] using le_of_eq hpref
    rw [htake]
    cases evalProg V x pref [] <;> rfl

/-- `1 - G` combinator on a `GapPair` (adds `1` leading path bit right after `pref`). -/
def gapOneMinus (G : GapPair) (prefLen q : NExpr) : GapPair :=
  let mAll : List (TapeSel × ArithExpr × ArithExpr) := [(.mainTape, .lit 0, .mainLen)]
  let aSub : List (TapeSel × ArithExpr × ArithExpr) :=
    [(.auxTape, .lit 0, prefLen.expr), (.auxTape, .add prefLen.expr (.lit 1), q.expr)]
  { acc := .letLeadingOnes
      (.ite (.readBit .auxTape prefLen.expr)
        (.withTapes mAll aSub G.rej)
        (progAllFalseAux (.add prefLen.expr (.lit 1)) q.expr))
    rej := .letLeadingOnes
      (.ite (.readBit .auxTape prefLen.expr)
        (.withTapes mAll aSub G.acc)
        (.const false)) }

/-- Validity of `gapOneMinus`: preserves clockability/disjointness and maps `val` to `1 - val`. -/
theorem validGap_oneMinus {G : GapPair} {prefLen q : NExpr} {T : PolyBound}
    {val : List Bool → List Bool → List Bool → ℤ}
    (hG : ValidGap G prefLen q T val) :
    ∃ T' : PolyBound,
      ValidGap (gapOneMinus G prefLen q) prefLen ((NExpr.lit 1).add q) T'
        (fun x r pref => 1 - val x r pref) := by
  let T' : PolyBound :=
    ((PolyBound.const 16 |>.add (PolyBound.const 4 |>.mul PolyBound.linear)).add
      ((PolyBound.const 4 |>.mul prefLen.poly).add ((PolyBound.const 8 |>.mul q.poly).add T)))
  refine ⟨T', ⟨?_, ?_⟩⟩
  · intro z aux haux
    set n := countLeadingTrue z with hn_def
    have hnle : n ≤ z.length := countLeadingTrue_le_length z
    set subAux := aux.take (prefLen.eval n) ++ (aux.drop (prefLen.eval n + 1)).take (q.eval n)
    have hsubLen : subAux.length = prefLen.eval n + q.eval n := by
      simp only [subAux, List.length_append, List.length_take, List.length_drop]
      simp only [NExpr.eval_add, NExpr.eval_lit] at haux
      omega
    have hsub := hG.1 z subAux hsubLen
    have hp_le : prefLen.eval n ≤ prefLen.poly.eval z.length :=
      (prefLen.mono hnle).trans (prefLen.le_poly z.length)
    have hq_le : q.eval n ≤ q.poly.eval z.length := (q.mono hnle).trans (q.le_poly z.length)
    have ht_lb : 16 + 4 * (z.length + 1) +
        (4 * prefLen.poly.eval z.length + (8 * q.poly.eval z.length + T.eval z.length)) ≤
        T'.eval z.length := by
      dsimp only [T']
      have h1 := PolyBound.eval_add_ge
        (PolyBound.const 16 |>.add (PolyBound.const 4 |>.mul PolyBound.linear))
        ((PolyBound.const 4 |>.mul prefLen.poly).add ((PolyBound.const 8 |>.mul q.poly).add T))
        z.length
      have h2 := PolyBound.eval_add_ge (PolyBound.const 16)
        (PolyBound.const 4 |>.mul PolyBound.linear) z.length
      have h3 := PolyBound.eval_add_ge (PolyBound.const 4 |>.mul prefLen.poly)
        ((PolyBound.const 8 |>.mul q.poly).add T) z.length
      have h4 := PolyBound.eval_add_ge (PolyBound.const 8 |>.mul q.poly) T z.length
      simp only [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_linear] at h2 h3 h4
      omega
    have hsumAllF : ((List.range (q.eval n)).map fun _ => 1 + (1 + 1)).sum = q.eval n * 3 := by
      have h := sum_map_const_nat (List.range (q.eval n)) 3
      rw [List.length_range] at h; exact h
    refine ⟨?_, ?_, ?_⟩
    · simp only [gapOneMinus, costProg, evalProg, ← hn_def, slicesCost, buildSlices,
        progAllFalseAux, ArithExpr.eval, prefLen.indep, q.indep, List.drop_zero,
        List.take_length, List.append_nil, add_zero]
      have h1 : costProg G.rej z (aux.take (prefLen.eval n) ++
          (aux.drop (prefLen.eval n + 1)).take (q.eval n)) [] ≤ T.eval z.length := hsub.2.1
      change n + 1 + (1 + 1 + if aux.getD (prefLen.eval n) false = true then
          1 + z.length + (prefLen.eval n + q.eval n) +
            costProg G.rej z (aux.take (prefLen.eval n) ++
              (aux.drop (prefLen.eval n + 1)).take (q.eval n)) []
        else 1 + ((List.range (q.eval n)).map fun _ => 1 + (1 + 1)).sum) ≤ T'.eval z.length
      rw [hsumAllF]
      split_ifs <;> omega
    · simp only [gapOneMinus, costProg, evalProg, ← hn_def, slicesCost, buildSlices,
        ArithExpr.eval, prefLen.indep, q.indep, List.drop_zero, List.take_length,
        List.append_nil, add_zero]
      have h1 : costProg G.acc z (aux.take (prefLen.eval n) ++
          (aux.drop (prefLen.eval n + 1)).take (q.eval n)) [] ≤ T.eval z.length := hsub.1
      change n + 1 + (1 + 1 + if aux.getD (prefLen.eval n) false = true then
          1 + z.length + (prefLen.eval n + q.eval n) +
            costProg G.acc z (aux.take (prefLen.eval n) ++
              (aux.drop (prefLen.eval n + 1)).take (q.eval n)) []
        else 1) ≤ T'.eval z.length
      split_ifs <;> omega
    · simp only [gapOneMinus, evalProg, ← hn_def, buildSlices, ArithExpr.eval, prefLen.indep,
        q.indep, List.drop_zero, List.take_length, List.append_nil]
      change ¬ ((if aux.getD (prefLen.eval n) false = true then evalProg G.rej z subAux []
          else evalProg (progAllFalseAux (.add prefLen.expr (.lit 1)) q.expr) z aux [n]) = true ∧
        (if aux.getD (prefLen.eval n) false = true then evalProg G.acc z subAux [] else false) = true)
      split_ifs
      · exact fun ⟨hr, ha⟩ => hsub.2.2 ⟨ha, hr⟩
      · simp
  · intro x r pref hpref
    set n := x.length
    set qn := q.eval n
    have hq1 : ((NExpr.lit 1).add q).eval n = qn + 1 := by simp [qn]; omega
    rw [gapVal, hq1, sum_allWords_succ]
    have hfalse_term : ∀ w ∈ allWords qn,
        leafSign (evalProg (gapOneMinus G prefLen q).acc (pairWord x r) (pref ++ false :: w) [])
          (evalProg (gapOneMinus G prefLen q).rej (pairWord x r) (pref ++ false :: w) []) =
        if (List.range qn).all (fun i => !w.getD i false) then (1 : ℤ) else 0 := by
      intro w _
      simp only [gapOneMinus, evalProg, evalProg_allFalseAux, countLeadingTrue_pairWord,
        ArithExpr.eval, prefLen.indep, q.indep]
      have hbit : (pref ++ false :: w).getD (prefLen.eval n) false = false := by
        rw [← hpref]; simp [List.getD]
      have hall : ((List.range qn).all fun i =>
          !(pref ++ false :: w).getD (prefLen.eval n + 1 + i) false) =
          ((List.range qn).all fun i => !w.getD i false) := by
        refine list_all_congr_mem (List.range qn) fun i _ => ?_
        have hg : (pref ++ false :: w).getD (prefLen.eval n + 1 + i) false = w.getD i false := by
          rw [← hpref, show pref.length + 1 + i = pref.length + (i + 1) by omega]
          simp [List.getD, List.getElem?_append_right]
        rw [hg]
      change leafSign (if (pref ++ false :: w).getD (prefLen.eval n) false = true then _ else _)
        (if (pref ++ false :: w).getD (prefLen.eval n) false = true then _ else false) = _
      rw [hbit]
      simp only [Bool.false_eq_true, ↓reduceIte, leafSign]
      change (if ((List.range qn).all fun i =>
          !(pref ++ false :: w).getD (prefLen.eval n + 1 + i) false) = true then 1 else 0) - 0 = _
      rw [hall, sub_zero]
    have htrue_term : ∀ w ∈ allWords qn,
        leafSign (evalProg (gapOneMinus G prefLen q).acc (pairWord x r) (pref ++ true :: w) [])
          (evalProg (gapOneMinus G prefLen q).rej (pairWord x r) (pref ++ true :: w) []) =
        -leafSign (evalProg G.acc (pairWord x r) (pref ++ w) [])
          (evalProg G.rej (pairWord x r) (pref ++ w) []) := by
      intro w hw
      have hwlen : w.length = qn := mem_allWords.mp hw
      simp only [gapOneMinus, evalProg, countLeadingTrue_pairWord, buildSlices, ArithExpr.eval,
        prefLen.indep, q.indep, List.drop_zero, List.take_length, List.append_nil]
      have hbit : (pref ++ true :: w).getD (prefLen.eval n) false = true := by
        rw [← hpref]; simp [List.getD]
      have hs : (pref ++ true :: w).take (prefLen.eval n) ++
          ((pref ++ true :: w).drop (prefLen.eval n + 1)).take qn = pref ++ w := by
        rw [← hpref, List.take_left]
        have hd : (pref ++ true :: w).drop (pref.length + 1) = w := by
          rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
            Nat.add_sub_cancel_left]
          rfl
        rw [hd, List.take_of_length_le (by omega)]
      change leafSign (if (pref ++ true :: w).getD (prefLen.eval n) false = true then
          evalProg G.rej (pairWord x r) ((pref ++ true :: w).take (prefLen.eval n) ++
            ((pref ++ true :: w).drop (prefLen.eval n + 1)).take qn) [] else _)
        (if (pref ++ true :: w).getD (prefLen.eval n) false = true then
          evalProg G.acc (pairWord x r) ((pref ++ true :: w).take (prefLen.eval n) ++
            ((pref ++ true :: w).drop (prefLen.eval n + 1)).take qn) [] else false) = _
      rw [hbit, hs]
      simp only [↓reduceIte, leafSign]; ring
    have hcongr : ((allWords qn).map fun w =>
        leafSign (evalProg (gapOneMinus G prefLen q).acc (pairWord x r) (pref ++ false :: w) [])
          (evalProg (gapOneMinus G prefLen q).rej (pairWord x r) (pref ++ false :: w) []) +
        leafSign (evalProg (gapOneMinus G prefLen q).acc (pairWord x r) (pref ++ true :: w) [])
          (evalProg (gapOneMinus G prefLen q).rej (pairWord x r) (pref ++ true :: w) [])) =
        (allWords qn).map fun w =>
          (if (List.range qn).all (fun i => !w.getD i false) then (1 : ℤ) else 0) +
          -leafSign (evalProg G.acc (pairWord x r) (pref ++ w) [])
            (evalProg G.rej (pairWord x r) (pref ++ w) []) :=
      List.map_congr_left fun w hw => by rw [hfalse_term w hw, htrue_term w hw]
    rw [hcongr, List.sum_map_add]
    have hwcAll : ((allWords qn).map fun w =>
        if (List.range qn).all (fun i => !w.getD i false) then (1 : ℤ) else 0).sum = 1 := by
      have h1 : (wcount qn (fun w => (List.range qn).all fun i => !w.getD i false) : ℤ) =
          ((allWords qn).map fun w =>
            if (List.range qn).all (fun i => !w.getD i false) then (1 : ℤ) else 0).sum := by
        rw [wcount_eq_sum]
        induction allWords qn with
        | nil => simp
        | cons w l ih =>
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
          cases (List.range qn).all (fun i => !w.getD i false) <;> simp
      rw [← h1, wcount_allFalse]; rfl
    have hneg : ((allWords qn).map fun w =>
        -leafSign (evalProg G.acc (pairWord x r) (pref ++ w) [])
          (evalProg G.rej (pairWord x r) (pref ++ w) [])).sum = -val x r pref := by
      have h2 := hG.2 x r pref hpref
      unfold gapVal at h2
      rw [← h2]
      induction allWords qn with
      | nil => simp
      | cons w l ih => simp [ih]; ring
    rw [hwcAll, hneg]; ring

/-- Helper: multiplying a list of disjoint `{-1, 0, 1}` leaf signals via `all (a || r)` and
`foldl xor r`. -/
theorem leafSign_prod_list (l : List (Bool × Bool))
    (hdisj : ∀ p ∈ l, ¬ (p.1 = true ∧ p.2 = true)) :
    leafSign (l.all (fun p => p.1 || p.2) && !(l.foldl (fun acc p => xor acc p.2) false))
      (l.all (fun p => p.1 || p.2) && l.foldl (fun acc p => xor acc p.2) false) =
    (l.map fun p => leafSign p.1 p.2).prod := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨a, r⟩
    have h1 := hdisj (a, r) (by simp)
    have hrest := ih fun q hq => hdisj q (by simp [hq])
    simp only [List.all_cons, List.foldl_cons, Bool.false_xor, List.map_cons, List.prod_cons]
    rw [foldl_xor_init l Prod.snd r]
    cases a <;> cases r
    · simp [leafSign]
    · simp only [Bool.false_or, Bool.true_and, Bool.true_xor] at hrest ⊢
      rw [← hrest]
      cases l.all (fun p => p.1 || p.2) <;>
        cases l.foldl (fun acc p => xor acc p.2) false <;>
        simp [leafSign]
    · simp only [Bool.true_or, Bool.true_and, Bool.false_xor] at hrest ⊢
      rw [← hrest]; simp [leafSign]
    · exact False.elim (h1 ⟨rfl, rfl⟩)

/-- Helper: product of `B` block sums over `allWords stride` equals the sum over `allWords (B * stride)`. -/
theorem sum_allWords_prod_blocks (B stride : ℕ) (F : ℕ → List Bool → ℤ) :
    ((allWords (B * stride)).map fun w =>
      ((List.range B).map fun j => F j ((w.drop (j * stride)).take stride)).prod).sum =
    ((List.range B).map fun j => ((allWords stride).map fun u => F j u).sum).prod := by
  induction B generalizing F with
  | zero => simp [allWords]
  | succ B ih =>
    have hlen : (B + 1) * stride = stride + B * stride := by ring
    rw [hlen, List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
    simp only [Function.comp_def]
    rw [← ih (fun j => F (j + 1)), sum_allWords_mul stride (B * stride)]
    refine congrArg List.sum (List.map_congr_left fun w hw => ?_)
    have hwlen : w.length = stride + B * stride := mem_allWords.mp hw
    simp only [List.map_cons, List.prod_cons, List.map_map, Function.comp_def, zero_mul,
      List.drop_zero]
    congr 1; congr 1
    refine List.map_congr_left fun j _ => ?_
    have hd : w.drop ((j + 1) * stride) = (w.drop stride).drop (j * stride) := by
      rw [List.drop_drop]; congr 1; ring
    rw [hd]

/-- Single grid factor `(u, s)` inside `gapGridStep` (evaluating `1 - ∑_{y : hit} G(pref ++ y)`
on block `(u, s)` with `env = [s, u, n]`). -/
def gapGridFactor (G : GapPair) (prefLen wExpr q : NExpr) : GapPair :=
  -- `env = [s, u, n]`, so `s = var 0`, `u = var 1`, `n = var 2`.
  let nE : ArithExpr := .var 2
  let mE : ArithExpr := wExpr.expr.shift.shift
  let pE : ArithExpr := prefLen.expr.shift.shift
  let qE : ArithExpr := q.expr.shift.shift
  let strideE : ArithExpr := .add (.lit 1) (.add mE qE)
  let blockOff : ArithExpr :=
    .add pE (.mul (.add (.mul (.var 1) (.add mE (.lit 1))) (.var 0)) strideE)
  let yOff : ArithExpr := .add blockOff (.lit 1)
  let wOff : ArithExpr := .add yOff mE
  let trialOff : ArithExpr :=
    .add (.add (.mul (.lit 2) nE) (.lit 1))
      (.mul (.var 1) (.mul (.add mE (.lit 2)) (.add mE (.lit 2))))
  let hitProg : ClockedProg := progHitRows (.add (.var 0) (.lit 2)) yOff trialOff mE
  let mAll : List (TapeSel × ArithExpr × ArithExpr) := [(.mainTape, .lit 0, .mainLen)]
  let aSub : List (TapeSel × ArithExpr × ArithExpr) :=
    [(.auxTape, .lit 0, pE), (.auxTape, yOff, mE), (.auxTape, wOff, qE)]
  { acc := .ite (.readBit .auxTape blockOff)
      (.and hitProg (.withTapes mAll aSub G.rej))
      (progAllFalseAux yOff (.add mE qE))
    rej := .ite (.readBit .auxTape blockOff)
      (.and hitProg (.withTapes mAll aSub G.acc))
      (.const false) }

/-- Grid-product `GapPair` combinator compiling
`∏_{u < t} ∏_{s < m + 1} (1 - ∑_{y ∈ allWords m : hit} G(pref ++ y))` using nested `forAll`/`forXor`. -/
def gapGridStep (G : GapPair) (prefLen wExpr tExpr q : NExpr) : GapPair :=
  let fac := gapGridFactor G prefLen wExpr q
  let alive := ClockedProg.letLeadingOnes
    (.forAll tExpr.expr (.forAll (.add wExpr.expr.shift (.lit 1)) (ClockedProg.or fac.acc fac.rej)))
  let neg := ClockedProg.letLeadingOnes
    (.forXor tExpr.expr (.forXor (.add wExpr.expr.shift (.lit 1)) fac.rej))
  { acc := .and alive (.not neg)
    rej := .and alive neg }

/-- Path-length `NExpr` for `gapGridStep`: `t * (m + 1) * (1 + m + q)`. -/
def gridPathExpr (wExpr tExpr q : NExpr) : NExpr :=
  tExpr.mul ((wExpr.add (NExpr.lit 1)).mul ((NExpr.lit 1).add (wExpr.add q)))

/-- Helper: flattening nested `forAll` / `forXor` over `t` × `(m + 1)` into a single `List.range`
product of `leafSign` values. -/
theorem nested_grid_leafSign (t M : ℕ) (fAcc fRej : ℕ → ℕ → Bool)
    (hdisj : ∀ u < t, ∀ s < M, ¬ (fAcc u s = true ∧ fRej u s = true)) :
    let alive := (List.range t).all fun u => (List.range M).all fun s => fAcc u s || fRej u s
    let neg := (List.range t).foldl
      (fun a u => xor a ((List.range M).foldl (fun b s => xor b (fRej u s)) false)) false
    leafSign (alive && !neg) (alive && neg) =
      ((List.range t).map fun u =>
        ((List.range M).map fun s => leafSign (fAcc u s) (fRej u s)).prod).prod := by
  intro alive neg
  let pairs : List (Bool × Bool) :=
    (List.range t).flatMap fun u => (List.range M).map fun s => (fAcc u s, fRej u s)
  have hall_eq : alive = pairs.all (fun p => p.1 || p.2) := by
    dsimp only [alive, pairs]
    induction List.range t with
    | nil => rfl
    | cons u us ih =>
      simp only [List.all_cons, List.flatMap_cons, List.all_append, List.all_map, ih]
      rfl
  have hneg_eq : neg = pairs.foldl (fun acc p => xor acc p.2) false := by
    dsimp only [neg, pairs]
    suffices ∀ init, (List.range t).foldl
        (fun a u => xor a ((List.range M).foldl (fun b s => xor b (fRej u s)) false)) init =
        ((List.range t).flatMap fun u => (List.range M).map fun s => (fAcc u s, fRej u s)).foldl
          (fun acc p => xor acc p.2) init from this false
    induction List.range t with
    | nil => intro _; rfl
    | cons u us ih =>
      intro init
      simp only [List.foldl_cons, List.flatMap_cons, List.foldl_append, List.foldl_map]
      rw [ih, foldl_xor_init (List.range M) (fun s => fRej u s) init]
  have hdisjP : ∀ p ∈ pairs, ¬ (p.1 = true ∧ p.2 = true) := by
    intro p hp
    simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map] at hp
    rcases hp with ⟨u, hu, s, hs, rfl⟩
    exact hdisj u hu s hs
  rw [hall_eq, hneg_eq, leafSign_prod_list pairs hdisjP]
  dsimp only [pairs]
  induction List.range t with
  | nil => rfl
  | cons u us ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_map,
      List.map_cons, List.prod_cons, ih]
    rfl

/-- Helper: uniform upper bound on `costProg (forAll bound body)`. -/
theorem costProg_forAll_le (bound : ArithExpr) (body : ClockedProg) (m a : List Bool) (env : List ℕ)
    (B : ℕ) (hB : ∀ i < bound.eval m.length a.length env, costProg body m a (i :: env) ≤ B) :
    costProg (.forAll bound body) m a env ≤ 1 + bound.eval m.length a.length env * (1 + B) := by
  simp only [costProg]
  have hgen : ∀ (l : List ℕ), (∀ i ∈ l, i < bound.eval m.length a.length env) →
      (l.map fun i => 1 + costProg body m a (i :: env)).sum ≤ l.length * (1 + B) := by
    intro l hl
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hi := hB i (hl i (by simp))
      have hrest := ih fun j hj => hl j (by simp [hj])
      calc 1 + costProg body m a (i :: env) + _
          ≤ (1 + B) + l.length * (1 + B) := Nat.add_le_add (by omega) hrest
        _ = (l.length + 1) * (1 + B) := by ring
  have h1 := hgen (List.range (bound.eval m.length a.length env)) fun i hi => List.mem_range.mp hi
  rw [List.length_range] at h1
  omega

/-- Helper: uniform upper bound on `costProg (forXor bound body)`. -/
theorem costProg_forXor_le (bound : ArithExpr) (body : ClockedProg) (m a : List Bool) (env : List ℕ)
    (B : ℕ) (hB : ∀ i < bound.eval m.length a.length env, costProg body m a (i :: env) ≤ B) :
    costProg (.forXor bound body) m a env ≤ 1 + bound.eval m.length a.length env * (1 + B) := by
  simp only [costProg]
  have hgen : ∀ (l : List ℕ), (∀ i ∈ l, i < bound.eval m.length a.length env) →
      (l.map fun i => 1 + costProg body m a (i :: env)).sum ≤ l.length * (1 + B) := by
    intro l hl
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hi := hB i (hl i (by simp))
      have hrest := ih fun j hj => hl j (by simp [hj])
      calc 1 + costProg body m a (i :: env) + _
          ≤ (1 + B) + l.length * (1 + B) := Nat.add_le_add (by omega) hrest
        _ = (l.length + 1) * (1 + B) := by ring
  have h1 := hgen (List.range (bound.eval m.length a.length env)) fun i hi => List.mem_range.mp hi
  rw [List.length_range] at h1
  omega

/-- Validity of `gapGridStep`: compiles `∏_{u < t} ∏_{s < m + 1} (1 - ∑_{y : hit} val(pref ++ y))`
with explicit polynomial path-length and clock bounds. -/
theorem validGap_gridStep {G : GapPair} {prefLen wExpr tExpr q : NExpr} {T : PolyBound}
    {val : List Bool → List Bool → List Bool → ℤ}
    (hG : ValidGap G (prefLen.add wExpr) q T val) :
    ∃ T' : PolyBound,
      ValidGap (gapGridStep G prefLen wExpr tExpr q) prefLen (gridPathExpr wExpr tExpr q) T'
        (fun x r pref =>
          let m := wExpr.eval x.length
          let t := tExpr.eval x.length
          ((List.range t).map fun u =>
            ((List.range (m + 1)).map fun s =>
              1 - ((allWords m).map fun y =>
                if wordHit m (s + 2) (r.drop (u * wordTrialCoins m)) y then
                  val x r (pref ++ y)
                else 0).sum).prod).prod) := by
  let strideBound : PolyBound := (PolyBound.const 1).add (wExpr.poly.add q.poly)
  let mPlus2 : PolyBound := wExpr.poly.add (PolyBound.const 2)
  let perCell : PolyBound :=
    ((PolyBound.const 128 |>.add ((PolyBound.const 64 |>.mul mPlus2).mul mPlus2)).add
      ((PolyBound.const 8 |>.mul PolyBound.linear).add
        ((PolyBound.const 8 |>.mul prefLen.poly).add
          ((PolyBound.const 32 |>.mul strideBound).add (PolyBound.const 8 |>.mul T)))))
  let T' : PolyBound :=
    (PolyBound.const 32 |>.add (PolyBound.const 4 |>.mul PolyBound.linear)).add
      ((PolyBound.const 4 |>.mul tExpr.poly).mul
        (mPlus2.mul perCell))
  refine ⟨T', ⟨?_, ?_⟩⟩
  · intro z aux haux
    set n := countLeadingTrue z
    have hnle : n ≤ z.length := countLeadingTrue_le_length z
    set m := wExpr.eval n
    set t := tExpr.eval n
    set pL := prefLen.eval n
    set qn := q.eval n
    set stride := 1 + (m + qn)
    have haux' : aux.length = pL + t * ((m + 1) * stride) := by
      simpa [gridPathExpr, NExpr.eval_mul, NExpr.eval_add, NExpr.eval_lit, pL, t, m, qn, stride]
        using haux
    have hdisj_top : ¬ (evalProg (gapGridStep G prefLen wExpr tExpr q).acc z aux [] = true ∧
        evalProg (gapGridStep G prefLen wExpr tExpr q).rej z aux [] = true) := by
      simp only [gapGridStep, evalProg, Bool.and_eq_true, Bool.not_eq_true']
      rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
      rw [h1] at h2; cases h2
    -- Bound cost of a single factor `(u, s)` for `u < t`, `s < m + 1`.
    have hcell_cost : ∀ u < t, ∀ s < m + 1,
        costProg (gapGridFactor G prefLen wExpr q).acc z aux [s, u, n] ≤
          32 + 16 * (m + 2) * (m + 2) + z.length + pL + 6 * (m + qn) + T.eval z.length ∧
        costProg (gapGridFactor G prefLen wExpr q).rej z aux [s, u, n] ≤
          32 + 16 * (m + 2) * (m + 2) + z.length + pL + 6 * (m + qn) + T.eval z.length := by
      intro u hu s hs
      set idx := u * (m + 1) + s
      have hidx_lt : idx < t * (m + 1) := by
        have h1 : u * (m + 1) + s < (u + 1) * (m + 1) := by
          have : (u + 1) * (m + 1) = u * (m + 1) + (m + 1) := by ring
          omega
        have h2 : (u + 1) * (m + 1) ≤ t * (m + 1) := Nat.mul_le_mul_right _ hu
        omega
      have hblk_le : pL + idx * stride + stride ≤ aux.length := by
        rw [haux']
        have h1 : (idx + 1) * stride ≤ t * (m + 1) * stride := Nat.mul_le_mul_right _ hidx_lt
        have h2 : t * (m + 1) * stride = t * ((m + 1) * stride) := by ring
        have h3 : idx * stride + stride = (idx + 1) * stride := by ring
        omega
      set blkOff := pL + idx * stride
      set subAux := aux.take pL ++ ((aux.drop (blkOff + 1)).take m ++
        (aux.drop (blkOff + 1 + m)).take qn)
      have hsubLen : subAux.length = (prefLen.add wExpr).eval n + q.eval n := by
        simp only [subAux, List.length_append, List.length_take, List.length_drop, NExpr.eval_add]
        change min pL aux.length + (min m (aux.length - (blkOff + 1)) +
          min qn (aux.length - (blkOff + 1 + m))) = pL + m + qn
        omega
      have hGsub := hG.1 z subAux hsubLen
      set hitP := progHitRows (.add (.var 0) (.lit 2))
        (.add (.add prefLen.expr.shift.shift (.mul (.add (.mul (.var 1)
          (.add wExpr.expr.shift.shift (.lit 1))) (.var 0))
          (.add (.lit 1) (.add wExpr.expr.shift.shift q.expr.shift.shift)))) (.lit 1))
        (.add (.add (.mul (.lit 2) (.var 2)) (.lit 1))
          (.mul (.var 1) (.mul (.add wExpr.expr.shift.shift (.lit 2))
            (.add wExpr.expr.shift.shift (.lit 2)))))
        wExpr.expr.shift.shift
      have hhitC := costProg_progHitRows_le
        (.add (.var 0) (.lit 2))
        (.add (.add prefLen.expr.shift.shift (.mul (.add (.mul (.var 1)
          (.add wExpr.expr.shift.shift (.lit 1))) (.var 0))
          (.add (.lit 1) (.add wExpr.expr.shift.shift q.expr.shift.shift)))) (.lit 1))
        (.add (.add (.mul (.lit 2) (.var 2)) (.lit 1))
          (.mul (.var 1) (.mul (.add wExpr.expr.shift.shift (.lit 2))
            (.add wExpr.expr.shift.shift (.lit 2)))))
        wExpr.expr.shift.shift z aux [s, u, n]
      simp only [ArithExpr.eval, NExpr.eval_shift2_cons] at hhitC
      have hhitC' : costProg hitP z aux [s, u, n] ≤ 1 + (m + 2) * (5 + 4 * m) := by
        have h1 : s + 2 ≤ m + 2 := by omega
        exact hhitC.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h1) 1)
      have hsumAF : ((List.range (m + qn)).map fun _ => 1 + (1 + 1)).sum = (m + qn) * 3 := by
        have h := sum_map_const_nat (List.range (m + qn)) 3
        rw [List.length_range] at h; exact h
      have hquad : (m + 2) * (5 + 4 * m) ≤ 16 * (m + 2) * (m + 2) := by nlinarith
      have hGacc : costProg G.acc z subAux [] ≤ T.eval z.length := hGsub.1
      have hGrej : costProg G.rej z subAux [] ≤ T.eval z.length := hGsub.2.1
      constructor
      · simp only [gapGridFactor, costProg, slicesCost, buildSlices, progAllFalseAux, ArithExpr.eval,
          NExpr.eval_shift2_cons, List.drop_zero, List.take_length, List.append_nil, add_zero]
        split_ifs
        · change 1 + 1 + (1 + costProg hitP z aux [s, u, n] +
            (1 + z.length + (pL + (m + qn)) + costProg G.rej z subAux [])) ≤ _
          omega
        · change 1 + 1 + (1 + ((List.range (m + qn)).map fun _ => 1 + (1 + 1)).sum) ≤ _
          rw [hsumAF]; omega
      · simp only [gapGridFactor, costProg, slicesCost, buildSlices, ArithExpr.eval,
          NExpr.eval_shift2_cons, List.drop_zero, List.take_length, List.append_nil, add_zero]
        split_ifs
        · change 1 + 1 + (1 + costProg hitP z aux [s, u, n] +
            (1 + z.length + (pL + (m + qn)) + costProg G.acc z subAux [])) ≤ _
          omega
        · omega
    -- Bound the nested loops by `T'.eval z.length` without unfolding `gapGridFactor`.
    set C := 32 + 16 * (m + 2) * (m + 2) + z.length + pL + 6 * (m + qn) + T.eval z.length
    have halive_c : costProg (ClockedProg.letLeadingOnes
        (.forAll tExpr.expr (.forAll (.add wExpr.expr.shift (.lit 1))
          (ClockedProg.or (gapGridFactor G prefLen wExpr q).acc
            (gapGridFactor G prefLen wExpr q).rej)))) z aux [] ≤
        n + 2 + t * (2 + (m + 1) * (5 + 2 * C)) := by
      change n + 1 + costProg (.forAll tExpr.expr _) z aux [n] ≤ _
      have ho := costProg_forAll_le tExpr.expr
        (.forAll (.add wExpr.expr.shift (.lit 1))
          (ClockedProg.or (gapGridFactor G prefLen wExpr q).acc
            (gapGridFactor G prefLen wExpr q).rej))
        z aux [n] (1 + (m + 1) * (5 + 2 * C)) fun u hu => by
        have hu' : u < t := by simpa [t, NExpr.eval, tExpr.indep] using hu
        have hi := costProg_forAll_le (.add wExpr.expr.shift (.lit 1))
          (ClockedProg.or (gapGridFactor G prefLen wExpr q).acc
            (gapGridFactor G prefLen wExpr q).rej)
          z aux [u, n] (4 + 2 * C) fun s hs => by
          have hs' : s < m + 1 := by
            simpa [m, NExpr.eval, ArithExpr.eval, wExpr.indep] using hs
          rw [costProg_or]
          have hc := hcell_cost u hu' s hs'
          omega
        have h5 : 1 + (4 + 2 * C) = 5 + 2 * C := by omega
        rw [← h5]
        simpa [m, NExpr.eval, ArithExpr.eval, wExpr.indep] using hi
      simp only [tExpr.indep] at ho
      change n + 1 + costProg _ z aux [n] ≤ n + 2 + tExpr.expr.eval 0 0 [n] * (2 + (m + 1) * (5 + 2 * C))
      have h2 : 1 + (1 + (m + 1) * (5 + 2 * C)) = 2 + (m + 1) * (5 + 2 * C) := by omega
      rw [h2] at ho; omega
    have hneg_c : costProg (ClockedProg.letLeadingOnes
        (.forXor tExpr.expr (.forXor (.add wExpr.expr.shift (.lit 1))
          (gapGridFactor G prefLen wExpr q).rej))) z aux [] ≤
        n + 2 + t * (2 + (m + 1) * (1 + C)) := by
      change n + 1 + costProg (.forXor tExpr.expr _) z aux [n] ≤ _
      have ho := costProg_forXor_le tExpr.expr
        (.forXor (.add wExpr.expr.shift (.lit 1)) (gapGridFactor G prefLen wExpr q).rej)
        z aux [n] (1 + (m + 1) * (1 + C)) fun u hu => by
        have hu' : u < t := by simpa [t, NExpr.eval, tExpr.indep] using hu
        have hi := costProg_forXor_le (.add wExpr.expr.shift (.lit 1))
          (gapGridFactor G prefLen wExpr q).rej
          z aux [u, n] C fun s hs => by
          have hs' : s < m + 1 := by
            simpa [m, NExpr.eval, ArithExpr.eval, wExpr.indep] using hs
          exact (hcell_cost u hu' s hs').2
        simpa [m, NExpr.eval, ArithExpr.eval, wExpr.indep] using hi
      simp only [tExpr.indep] at ho
      change n + 1 + costProg _ z aux [n] ≤ n + 2 + tExpr.expr.eval 0 0 [n] * (2 + (m + 1) * (1 + C))
      have h2 : 1 + (1 + (m + 1) * (1 + C)) = 2 + (m + 1) * (1 + C) := by omega
      rw [h2] at ho; omega
    -- Compare `2 * (n + 2) + 2 + t * (4 + (m + 1) * (6 + 3 * C))` against `T'.eval z.length`.
    have hm_le : m ≤ wExpr.poly.eval z.length := (wExpr.mono hnle).trans (wExpr.le_poly z.length)
    have ht_le : t ≤ tExpr.poly.eval z.length := (tExpr.mono hnle).trans (tExpr.le_poly z.length)
    have hp_le : pL ≤ prefLen.poly.eval z.length :=
      (prefLen.mono hnle).trans (prefLen.le_poly z.length)
    have hq_le : qn ≤ q.poly.eval z.length := (q.mono hnle).trans (q.le_poly z.length)
    have hstr_le : 1 + (m + qn) ≤ strideBound.eval z.length := by
      have h1 := PolyBound.eval_add_ge (PolyBound.const 1) (wExpr.poly.add q.poly) z.length
      have h2 := PolyBound.eval_add_ge wExpr.poly q.poly z.length
      simp only [PolyBound.eval_const] at h1
      dsimp only [strideBound]; omega
    have hmp2_le : m + 2 ≤ mPlus2.eval z.length := by
      have h1 := PolyBound.eval_add_ge wExpr.poly (PolyBound.const 2) z.length
      simp only [PolyBound.eval_const] at h1
      dsimp only [mPlus2]; omega
    have hcell_le : 12 + 3 * C ≤ perCell.eval z.length := by
      have hsq : (m + 2) * (m + 2) ≤ mPlus2.eval z.length * mPlus2.eval z.length :=
        Nat.mul_le_mul hmp2_le hmp2_le
      have hp1 : 128 + 64 * mPlus2.eval z.length * mPlus2.eval z.length +
          (8 * (z.length + 1) + (8 * prefLen.poly.eval z.length +
            (32 * strideBound.eval z.length + 8 * T.eval z.length))) ≤ perCell.eval z.length := by
        dsimp only [perCell]
        have ha := PolyBound.eval_add_ge
          (PolyBound.const 128 |>.add ((PolyBound.const 64 |>.mul mPlus2).mul mPlus2))
          ((PolyBound.const 8 |>.mul PolyBound.linear).add
            ((PolyBound.const 8 |>.mul prefLen.poly).add
              ((PolyBound.const 32 |>.mul strideBound).add (PolyBound.const 8 |>.mul T)))) z.length
        have hb := PolyBound.eval_add_ge (PolyBound.const 128)
          ((PolyBound.const 64 |>.mul mPlus2).mul mPlus2) z.length
        have hc := PolyBound.eval_add_ge (PolyBound.const 8 |>.mul PolyBound.linear)
          ((PolyBound.const 8 |>.mul prefLen.poly).add
            ((PolyBound.const 32 |>.mul strideBound).add (PolyBound.const 8 |>.mul T))) z.length
        have hd := PolyBound.eval_add_ge (PolyBound.const 8 |>.mul prefLen.poly)
          ((PolyBound.const 32 |>.mul strideBound).add (PolyBound.const 8 |>.mul T)) z.length
        have he := PolyBound.eval_add_ge (PolyBound.const 32 |>.mul strideBound)
          (PolyBound.const 8 |>.mul T) z.length
        simp only [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_linear] at hb hc hd he
        omega
      dsimp only [C]
      nlinarith
    have hT_lb : 32 + 4 * (z.length + 1) +
        4 * tExpr.poly.eval z.length * (mPlus2.eval z.length * perCell.eval z.length) ≤
        T'.eval z.length := by
      dsimp only [T']
      have ha := PolyBound.eval_add_ge
        (PolyBound.const 32 |>.add (PolyBound.const 4 |>.mul PolyBound.linear))
        ((PolyBound.const 4 |>.mul tExpr.poly).mul (mPlus2.mul perCell)) z.length
      have hb := PolyBound.eval_add_ge (PolyBound.const 32)
        (PolyBound.const 4 |>.mul PolyBound.linear) z.length
      simp only [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_linear] at ha hb
      omega
    have hloop_le : t * (4 + (m + 1) * (6 + 3 * C)) ≤
        4 * tExpr.poly.eval z.length * (mPlus2.eval z.length * perCell.eval z.length) := by
      have h1 : 4 + (m + 1) * (6 + 3 * C) ≤ (m + 2) * (12 + 3 * C) := by nlinarith
      have h2 : (m + 2) * (12 + 3 * C) ≤ mPlus2.eval z.length * perCell.eval z.length :=
        Nat.mul_le_mul hmp2_le hcell_le
      have h3 : t * (4 + (m + 1) * (6 + 3 * C)) ≤
          tExpr.poly.eval z.length * (mPlus2.eval z.length * perCell.eval z.length) :=
        Nat.mul_le_mul ht_le (h1.trans h2)
      have h4 : 4 * tExpr.poly.eval z.length * (mPlus2.eval z.length * perCell.eval z.length) =
          4 * (tExpr.poly.eval z.length * (mPlus2.eval z.length * perCell.eval z.length)) := by ring
      omega
    have hsum_loops : t * (2 + (m + 1) * (5 + 2 * C)) + t * (2 + (m + 1) * (1 + C)) =
        t * (4 + (m + 1) * (6 + 3 * C)) := by ring
    refine ⟨?_, ?_, hdisj_top⟩
    · change 1 + costProg _ z aux [] + (1 + costProg _ z aux []) ≤ T'.eval z.length
      omega
    · change 1 + costProg _ z aux [] + costProg _ z aux [] ≤ T'.eval z.length
      omega
  · intro x r pref hpref
    set z := pairWord x r
    set n := x.length
    set m := wExpr.eval n
    set t := tExpr.eval n
    set pL := prefLen.eval n
    set qn := q.eval n
    set stride := 1 + (m + qn)
    have hlead : countLeadingTrue z = n := countLeadingTrue_pairWord x r
    have hq_eq : (gridPathExpr wExpr tExpr q).eval n = t * ((m + 1) * stride) := by
      simp [gridPathExpr, m, t, qn, stride]
    -- Single-block evaluation helper: on block `blk` of length `stride`, the factor `(u, s)`
    -- evaluates to `facAcc_blk, facRej_blk` depending ONLY on `blk` (independent of other blocks).
    let facAccBlk : ℕ → ℕ → List Bool → Bool := fun u s blk =>
      if blk.getD 0 false then
        wordHit m (s + 2) (r.drop (u * wordTrialCoins m)) ((blk.drop 1).take m) &&
          evalProg G.rej z (pref ++ (blk.drop 1).take m ++ (blk.drop (1 + m)).take qn) []
      else (List.range (m + qn)).all fun i => !blk.getD (1 + i) false
    let facRejBlk : ℕ → ℕ → List Bool → Bool := fun u s blk =>
      if blk.getD 0 false then
        wordHit m (s + 2) (r.drop (u * wordTrialCoins m)) ((blk.drop 1).take m) &&
          evalProg G.acc z (pref ++ (blk.drop 1).take m ++ (blk.drop (1 + m)).take qn) []
      else false
    have hfac_eval : ∀ (w : List Bool), w.length = t * ((m + 1) * stride) →
        ∀ u < t, ∀ s < m + 1,
          let blk := ((w.drop (u * ((m + 1) * stride))).take ((m + 1) * stride) |>.drop (s * stride)).take stride
          evalProg (gapGridFactor G prefLen wExpr q).acc z (pref ++ w) [s, u, n] =
            facAccBlk u s blk ∧
          evalProg (gapGridFactor G prefLen wExpr q).rej z (pref ++ w) [s, u, n] =
            facRejBlk u s blk := by
      intro w hw u hu s hs
      set idx := u * (m + 1) + s
      set off := idx * stride
      have hidx_lt : idx < t * (m + 1) := by
        have h1 : u * (m + 1) + s < (u + 1) * (m + 1) := by
          have : (u + 1) * (m + 1) = u * (m + 1) + (m + 1) := by ring
          omega
        have h2 : (u + 1) * (m + 1) ≤ t * (m + 1) := Nat.mul_le_mul_right _ hu
        omega
      have hoff_le : off + stride ≤ w.length := by
        rw [hw]
        have h1 : (idx + 1) * stride ≤ t * (m + 1) * stride := Nat.mul_le_mul_right _ hidx_lt
        have h2 : t * (m + 1) * stride = t * ((m + 1) * stride) := by ring
        have h3 : off + stride = (idx + 1) * stride := by dsimp only [off]; ring
        omega
      set blk := ((w.drop (u * ((m + 1) * stride))).take ((m + 1) * stride) |>.drop (s * stride)).take stride
      have hblk_eq : blk = (w.drop off).take stride := by
        dsimp only [blk]
        have h1 : s * stride + stride ≤ (m + 1) * stride := by
          have : s + 1 ≤ m + 1 := hs
          have hmul := Nat.mul_le_mul_right stride this
          linarith
        rw [List.drop_take, List.take_take, min_eq_left (by omega), List.drop_drop]
        congr 1; congr 1; dsimp only [off, idx]; ring
      have hblk_get : ∀ i < stride, (pref ++ w).getD (pL + off + i) false = blk.getD i false := by
        intro i hi
        rw [hblk_eq, ← hpref]
        have h1 : (pref ++ w).getD (pref.length + off + i) false = w.getD (off + i) false := by
          rw [show pref.length + off + i = pref.length + (off + i) by omega]
          simp [List.getD, List.getElem?_append_right]
        rw [h1]
        simp [List.getD, List.getElem?_take_of_lt hi]
      have hy_eq : ((pref ++ w).drop (pL + off + 1)).take m = (blk.drop 1).take m := by
        rw [hblk_eq, ← hpref]
        have hd1 : (pref ++ w).drop (pref.length + off + 1) = w.drop (off + 1) := by
          rw [show pref.length + off + 1 = pref.length + (off + 1) by omega, List.drop_append,
            List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
        rw [hd1, List.drop_take, List.take_take, min_eq_left (by dsimp only [stride]; omega),
          List.drop_drop]
      have hw_eq : ((pref ++ w).drop (pL + off + 1 + m)).take qn = (blk.drop (1 + m)).take qn := by
        rw [hblk_eq, ← hpref]
        have hd1 : (pref ++ w).drop (pref.length + off + 1 + m) = w.drop (off + (1 + m)) := by
          rw [show pref.length + off + 1 + m = pref.length + (off + (1 + m)) by omega,
            List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
            Nat.add_sub_cancel_left]
        rw [hd1, List.drop_take, List.take_take, min_eq_left (by dsimp only [stride]; omega),
          List.drop_drop]
      have htrial_eq : z.drop (2 * n + 1 + u * ((m + 2) * (m + 2))) =
          r.drop (u * wordTrialCoins m) := by
        have hpre : (List.replicate x.length true ++ [false] ++ x).length = 2 * n + 1 := by
          simp [n]; omega
        dsimp only [z, pairWord, wordTrialCoins]
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hpre,
          Nat.add_sub_cancel_left]
      have hpref_take : (pref ++ w).take pL = pref := by rw [← hpref, List.take_left]
      have hy_bd : pL + off + 1 + m ≤ (pref ++ w).length := by
        simp only [List.length_append, hpref]; dsimp only [stride] at hoff_le; omega
      set hitP := progHitRows (.add (.var 0) (.lit 2))
        (.add (.add prefLen.expr.shift.shift (.mul (.add (.mul (.var 1)
          (.add wExpr.expr.shift.shift (.lit 1))) (.var 0))
          (.add (.lit 1) (.add wExpr.expr.shift.shift q.expr.shift.shift)))) (.lit 1))
        (.add (.add (.mul (.lit 2) (.var 2)) (.lit 1))
          (.mul (.var 1) (.mul (.add wExpr.expr.shift.shift (.lit 2))
            (.add wExpr.expr.shift.shift (.lit 2)))))
        wExpr.expr.shift.shift
      have hhit_ev := evalProg_progHitRows
        (.add (.var 0) (.lit 2))
        (.add (.add prefLen.expr.shift.shift (.mul (.add (.mul (.var 1)
          (.add wExpr.expr.shift.shift (.lit 1))) (.var 0))
          (.add (.lit 1) (.add wExpr.expr.shift.shift q.expr.shift.shift)))) (.lit 1))
        (.add (.add (.mul (.lit 2) (.var 2)) (.lit 1))
          (.mul (.var 1) (.mul (.add wExpr.expr.shift.shift (.lit 2))
            (.add wExpr.expr.shift.shift (.lit 2)))))
        wExpr.expr.shift.shift z (pref ++ w) [s, u, n]
        (by simpa [ArithExpr.eval, prefLen.indep, wExpr.indep, q.indep, NExpr.eval, pL, idx, off,
          m, qn, stride] using hy_bd)
      simp only [ArithExpr.eval, NExpr.eval_shift2_cons] at hhit_ev
      have hhit_ev' : evalProg hitP z (pref ++ w) [s, u, n] =
          wordHit m (s + 2) (r.drop (u * wordTrialCoins m)) ((blk.drop 1).take m) := by
        simpa [pL, idx, off, m, qn, stride, htrial_eq, hy_eq] using hhit_ev
      have hall_ev : ((List.range (m + qn)).all fun i => !(pref ++ w).getD (pL + off + 1 + i) false) =
          ((List.range (m + qn)).all fun i => !blk.getD (1 + i) false) := by
        refine list_all_congr_mem (List.range (m + qn)) fun i hi => ?_
        rw [List.mem_range] at hi
        rw [show pL + off + 1 + i = pL + off + (1 + i) by omega, hblk_get (1 + i) (by dsimp only [stride]; omega)]
      have hbit0 : (pref ++ w).getD (pL + off) false = blk.getD 0 false := by
        simpa using hblk_get 0 (by dsimp only [stride]; omega)
      constructor
      · simp only [gapGridFactor, evalProg, evalProg_allFalseAux, buildSlices, ArithExpr.eval,
          NExpr.eval_shift2_cons, List.drop_zero, List.take_length, List.append_nil]
        change (if (pref ++ w).getD (pL + off) false = true then
            evalProg hitP z (pref ++ w) [s, u, n] &&
              evalProg G.rej z ((pref ++ w).take pL ++
                (((pref ++ w).drop (pL + off + 1)).take m ++
                  ((pref ++ w).drop (pL + off + 1 + m)).take qn)) []
          else (List.range (m + qn)).all fun i => !(pref ++ w).getD (pL + off + 1 + i) false) = _
        rw [hbit0, hhit_ev', hpref_take, hy_eq, hw_eq, hall_ev, ← List.append_assoc]
      · simp only [gapGridFactor, evalProg, buildSlices, ArithExpr.eval,
          NExpr.eval_shift2_cons, List.drop_zero, List.take_length, List.append_nil]
        change (if (pref ++ w).getD (pL + off) false = true then
            evalProg hitP z (pref ++ w) [s, u, n] &&
              evalProg G.acc z ((pref ++ w).take pL ++
                (((pref ++ w).drop (pL + off + 1)).take m ++
                  ((pref ++ w).drop (pL + off + 1 + m)).take qn)) []
          else false) = _
        rw [hbit0, hhit_ev', hpref_take, hy_eq, hw_eq, ← List.append_assoc]
    -- Disjointness of `facAccBlk` and `facRejBlk` on any block `blk` of length `stride`.
    have hfac_disj : ∀ u s (blk : List Bool), blk.length = stride →
        ¬ (facAccBlk u s blk = true ∧ facRejBlk u s blk = true) := by
      intro u s blk hblk
      dsimp only [facAccBlk, facRejBlk]
      split_ifs
      · simp only [Bool.and_eq_true]
        rintro ⟨⟨_, hr⟩, ⟨_, ha⟩⟩
        have hlen : (pref ++ (blk.drop 1).take m ++ (blk.drop (1 + m)).take qn).length =
            (prefLen.add wExpr).eval (countLeadingTrue z) + q.eval (countLeadingTrue z) := by
          simp only [List.length_append, List.length_take, List.length_drop, hpref, hlead,
            NExpr.eval_add]
          dsimp only [stride, pL, m, qn] at hblk ⊢
          omega
        exact (hG.1 z _ hlen).2.2 ⟨ha, hr⟩
      · simp
    -- Compute the single-block sum over `blk ∈ allWords stride`.
    have hblk_sum : ∀ u s,
        ((allWords stride).map fun blk => leafSign (facAccBlk u s blk) (facRejBlk u s blk)).sum =
          1 - ((allWords m).map fun y =>
            if wordHit m (s + 2) (r.drop (u * wordTrialCoins m)) y then
              val x r (pref ++ y)
            else 0).sum := by
      intro u s
      have hstr_eq : stride = (m + qn) + 1 := by dsimp only [stride]; omega
      rw [hstr_eq, sum_allWords_succ]
      have h0 : ∀ v ∈ allWords (m + qn),
          leafSign (facAccBlk u s (false :: v)) (facRejBlk u s (false :: v)) =
            if (List.range (m + qn)).all (fun i => !v.getD i false) then (1 : ℤ) else 0 := by
        intro v _
        dsimp only [facAccBlk, facRejBlk]
        simp only [List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte, leafSign, sub_zero]
        have hall : ((List.range (m + qn)).all fun i => !(false :: v).getD (1 + i) false) =
            ((List.range (m + qn)).all fun i => !v.getD i false) := by
          refine list_all_congr_mem (List.range (m + qn)) fun i _ => ?_
          rw [show 1 + i = i + 1 by omega]; rfl
        rw [hall]
      have h1 : ∀ v ∈ allWords (m + qn),
          leafSign (facAccBlk u s (true :: v)) (facRejBlk u s (true :: v)) =
            if wordHit m (s + 2) (r.drop (u * wordTrialCoins m)) (v.take m) then
              -leafSign (evalProg G.acc z (pref ++ v.take m ++ (v.drop m).take qn) [])
                (evalProg G.rej z (pref ++ v.take m ++ (v.drop m).take qn) [])
            else 0 := by
        intro v _
        dsimp only [facAccBlk, facRejBlk]
        have hd : (true :: v).drop (1 + m) = v.drop m := by
          rw [show 1 + m = m + 1 by omega]; rfl
        simp only [List.getD_cons_zero, ↓reduceIte, List.drop_succ_cons, List.drop_zero, hd]
        cases wordHit m (s + 2) (r.drop (u * wordTrialCoins m)) (v.take m)
        · simp [leafSign]
        · simp only [Bool.true_and, ↓reduceIte, leafSign]; ring
      rw [List.map_congr_left fun v hv => by rw [h0 v hv, h1 v hv], List.sum_map_add]
      have hwc1 : ((allWords (m + qn)).map fun v =>
          if (List.range (m + qn)).all (fun i => !v.getD i false) then (1 : ℤ) else 0).sum = 1 := by
        have ha : (wcount (m + qn) (fun v => (List.range (m + qn)).all fun i => !v.getD i false) : ℤ) =
            ((allWords (m + qn)).map fun v =>
              if (List.range (m + qn)).all (fun i => !v.getD i false) then (1 : ℤ) else 0).sum := by
          rw [wcount_eq_sum]
          induction allWords (m + qn) with
          | nil => simp
          | cons v l ih =>
            simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
            cases (List.range (m + qn)).all (fun i => !v.getD i false) <;> simp
        rw [← ha, wcount_allFalse]; rfl
      rw [hwc1, sum_allWords_add m qn]
      have hneg_sum : ((allWords m).map fun y =>
          ((allWords qn).map fun w' =>
            if wordHit m (s + 2) (r.drop (u * wordTrialCoins m)) ((y ++ w').take m) then
              -leafSign (evalProg G.acc z (pref ++ (y ++ w').take m ++ ((y ++ w').drop m).take qn) [])
                (evalProg G.rej z (pref ++ (y ++ w').take m ++ ((y ++ w').drop m).take qn) [])
            else 0).sum).sum =
          -((allWords m).map fun y =>
            if wordHit m (s + 2) (r.drop (u * wordTrialCoins m)) y then
              val x r (pref ++ y)
            else 0).sum := by
        have hinner : ∀ y ∈ allWords m,
            ((allWords qn).map fun w' =>
              if wordHit m (s + 2) (r.drop (u * wordTrialCoins m)) ((y ++ w').take m) then
                -leafSign (evalProg G.acc z (pref ++ (y ++ w').take m ++ ((y ++ w').drop m).take qn) [])
                  (evalProg G.rej z (pref ++ (y ++ w').take m ++ ((y ++ w').drop m).take qn) [])
              else 0).sum =
            -(if wordHit m (s + 2) (r.drop (u * wordTrialCoins m)) y then val x r (pref ++ y) else 0) := by
          intro y hy
          have hylen : y.length = m := mem_allWords.mp hy
          have hmap : ((allWords qn).map fun w' =>
              if wordHit m (s + 2) (r.drop (u * wordTrialCoins m)) ((y ++ w').take m) then
                -leafSign (evalProg G.acc z (pref ++ (y ++ w').take m ++ ((y ++ w').drop m).take qn) [])
                  (evalProg G.rej z (pref ++ (y ++ w').take m ++ ((y ++ w').drop m).take qn) [])
              else 0) =
              (allWords qn).map fun w' =>
                if wordHit m (s + 2) (r.drop (u * wordTrialCoins m)) y then
                  -leafSign (evalProg G.acc z ((pref ++ y) ++ w') [])
                    (evalProg G.rej z ((pref ++ y) ++ w') [])
                else 0 :=
            List.map_congr_left fun w' hw' => by
              have hw'len : w'.length = qn := mem_allWords.mp hw'
              rw [List.take_left' hylen, List.drop_left' hylen, List.take_of_length_le (by omega)]
          rw [hmap]
          cases wordHit m (s + 2) (r.drop (u * wordTrialCoins m)) y
          · simp
          · simp only [↓reduceIte]
            have hpy : (pref ++ y).length = (prefLen.add wExpr).eval n := by
              simp [hpref, hylen, pL, m]
            have hgv := hG.2 x r (pref ++ y) hpy
            unfold gapVal at hgv
            rw [← hgv]
            induction allWords qn with
            | nil => simp
            | cons w' l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
        rw [List.map_congr_left hinner]
        induction allWords m with
        | nil => simp
        | cons y l ih => simp [ih]; ring
      rw [hneg_sum]; ring
    -- Combine via `nested_grid_leafSign` and two applications of `sum_allWords_prod_blocks`.
    rw [gapVal, hq_eq]
    have hpoint : ∀ w ∈ allWords (t * ((m + 1) * stride)),
        leafSign (evalProg (gapGridStep G prefLen wExpr tExpr q).acc z (pref ++ w) [])
          (evalProg (gapGridStep G prefLen wExpr tExpr q).rej z (pref ++ w) []) =
        ((List.range t).map fun u =>
          ((List.range (m + 1)).map fun s =>
            let blk := ((w.drop (u * ((m + 1) * stride))).take ((m + 1) * stride) |>.drop (s * stride)).take stride
            leafSign (facAccBlk u s blk) (facRejBlk u s blk)).prod).prod := by
      intro w hw
      have hwlen : w.length = t * ((m + 1) * stride) := mem_allWords.mp hw
      simp only [gapGridStep, evalProg, evalProg_or, hlead, ArithExpr.eval, tExpr.indep,
        NExpr.eval_shift_cons]
      have hall_congr : ((List.range t).all fun u =>
          (List.range (m + 1)).all fun s =>
            evalProg (gapGridFactor G prefLen wExpr q).acc z (pref ++ w) [s, u, n] ||
            evalProg (gapGridFactor G prefLen wExpr q).rej z (pref ++ w) [s, u, n]) =
          ((List.range t).all fun u =>
            (List.range (m + 1)).all fun s =>
              let blk := ((w.drop (u * ((m + 1) * stride))).take ((m + 1) * stride) |>.drop (s * stride)).take stride
              facAccBlk u s blk || facRejBlk u s blk) := by
        refine list_all_congr_mem (List.range t) fun u hu => ?_
        refine list_all_congr_mem (List.range (m + 1)) fun s hs => ?_
        have hf := hfac_eval w hwlen u (List.mem_range.mp hu) s (List.mem_range.mp hs)
        rw [hf.1, hf.2]
      have hxor_congr : ((List.range t).foldl
          (fun a u => xor a ((List.range (m + 1)).foldl
            (fun b s => xor b (evalProg (gapGridFactor G prefLen wExpr q).rej z (pref ++ w) [s, u, n])) false))
          false) =
          ((List.range t).foldl
            (fun a u => xor a ((List.range (m + 1)).foldl
              (fun b s => xor b (facRejBlk u s
                (((w.drop (u * ((m + 1) * stride))).take ((m + 1) * stride) |>.drop
                  (s * stride)).take stride)))
              false))
            false) := by
        have hfold_congr : ∀ {α : Type} (l : List α) (f₁ f₂ : α → Bool),
            (∀ a ∈ l, f₁ a = f₂ a) →
            l.foldl (fun acc a => xor acc (f₁ a)) false =
              l.foldl (fun acc a => xor acc (f₂ a)) false := by
          intro α l f₁ f₂ hf
          suffices ∀ init, l.foldl (fun acc a => xor acc (f₁ a)) init =
              l.foldl (fun acc a => xor acc (f₂ a)) init from this false
          induction l with
          | nil => intro _; rfl
          | cons a l ihl =>
            intro init; simp only [List.foldl_cons, hf a (by simp)]
            exact ihl (fun b hb => hf b (by simp [hb])) _
        refine hfold_congr (List.range t) _ _ fun u hu => ?_
        refine hfold_congr (List.range (m + 1)) _ _ fun s hs => ?_
        exact (hfac_eval w hwlen u (List.mem_range.mp hu) s (List.mem_range.mp hs)).2
      change leafSign
        (((List.range t).all fun u =>
            (List.range (m + 1)).all fun s =>
              evalProg (gapGridFactor G prefLen wExpr q).acc z (pref ++ w) [s, u, n] ||
              evalProg (gapGridFactor G prefLen wExpr q).rej z (pref ++ w) [s, u, n]) &&
          !((List.range t).foldl
            (fun a u => xor a ((List.range (m + 1)).foldl
              (fun b s => xor b (evalProg (gapGridFactor G prefLen wExpr q).rej z (pref ++ w) [s, u, n]))
              false)) false))
        (((List.range t).all fun u =>
            (List.range (m + 1)).all fun s =>
              evalProg (gapGridFactor G prefLen wExpr q).acc z (pref ++ w) [s, u, n] ||
              evalProg (gapGridFactor G prefLen wExpr q).rej z (pref ++ w) [s, u, n]) &&
          ((List.range t).foldl
            (fun a u => xor a ((List.range (m + 1)).foldl
              (fun b s => xor b (evalProg (gapGridFactor G prefLen wExpr q).rej z (pref ++ w) [s, u, n]))
              false)) false)) = _
      rw [hall_congr, hxor_congr]
      refine nested_grid_leafSign t (m + 1) _ _ fun u hu s hs => ?_
      refine hfac_disj u s _ ?_
      have h1 : (u + 1) * ((m + 1) * stride) ≤ w.length := by
        rw [hwlen]; exact Nat.mul_le_mul_right _ hu
      have h2 : (s + 1) * stride ≤ (m + 1) * stride := Nat.mul_le_mul_right _ hs
      have htake1 : ((w.drop (u * ((m + 1) * stride))).take ((m + 1) * stride)).length =
          (m + 1) * stride := by
        simp only [List.length_take, List.length_drop]
        have : u * ((m + 1) * stride) + (m + 1) * stride = (u + 1) * ((m + 1) * stride) := by ring
        omega
      simp only [List.length_take, List.length_drop, htake1]
      have : s * stride + stride = (s + 1) * stride := by ring
      omega
    rw [List.map_congr_left hpoint]
    rw [sum_allWords_prod_blocks t ((m + 1) * stride)
      (fun u chunk =>
        ((List.range (m + 1)).map fun s =>
          let blk := (chunk.drop (s * stride)).take stride
          leafSign (facAccBlk u s blk) (facRejBlk u s blk)).prod)]
    refine congrArg List.prod (List.map_congr_left fun u _ => ?_)
    rw [sum_allWords_prod_blocks (m + 1) stride
      (fun s blk => leafSign (facAccBlk u s blk) (facRejBlk u s blk))]
    refine congrArg List.prod (List.map_congr_left fun s _ => ?_)
    exact hblk_sum u s

/-- Helper: when `u < t`, `s < m + 1`, and `t * wordTrialCoins m ≤ r.length`, `wordHit m (s + 2)`
gives the same result on `r.drop (u * wordTrialCoins m)` and on its `wordTrialCoins m`-bit prefix. -/
theorem wordHit_drop_eq_drop_take (m t u s : ℕ) (r y : List Bool)
    (hu : u < t) (hs : s < m + 1) (hr : t * wordTrialCoins m ≤ r.length) (hy : y.length = m) :
    wordHit m (s + 2) (r.drop (u * wordTrialCoins m)) y =
      wordHit m (s + 2) ((r.drop (u * wordTrialCoins m)).take (wordTrialCoins m)) y := by
  set slice := r.drop (u * wordTrialCoins m)
  have hlen : wordTrialCoins m ≤ slice.length := by
    simp only [slice, List.length_drop]
    have h1 : (u + 1) * wordTrialCoins m ≤ t * wordTrialCoins m := Nat.mul_le_mul_right _ hu
    have h2 : u * wordTrialCoins m + wordTrialCoins m = (u + 1) * wordTrialCoins m := by ring
    omega
  have htake_len : (slice.take (wordTrialCoins m)).length = wordTrialCoins m := by
    simp; omega
  have hneed : (s + 2) * (m + 2) ≤ wordTrialCoins m := by
    unfold wordTrialCoins
    exact Nat.mul_le_mul_right (m + 2) (by omega)
  set pref := slice.take ((s + 2) * (m + 2))
  have hpref_len : pref.length = (s + 2) * (m + 2) := by simp [pref]; omega
  have hylen : (y ++ [false]).length = m + 1 := by simp [hy]
  have hs1 : slice = pref ++ slice.drop ((s + 2) * (m + 2)) := (List.take_append_drop _ _).symm
  have hs2 : slice.take (wordTrialCoins m) =
      pref ++ (slice.take (wordTrialCoins m)).drop ((s + 2) * (m + 2)) := by
    have hpt : (slice.take (wordTrialCoins m)).take ((s + 2) * (m + 2)) = pref := by
      rw [List.take_take, min_eq_left hneed]
    conv_lhs => rw [← List.take_append_drop ((s + 2) * (m + 2)) (slice.take (wordTrialCoins m)), hpt]
  unfold wordHit
  conv_lhs => rw [hs1, hitRows_append (s + 2) (m + 1) _ pref _ hylen hpref_len]
  conv_rhs => rw [hs2, hitRows_append (s + 2) (m + 1) _ pref _ hylen hpref_len]

/-- Top-level padding wrapper `gapPadToMainLen` turning a `ValidGap` with `prefLen = 0` into a
true `InGapP` function over `allWords (q.poly.eval z.length)`. -/
def gapPadToMainLen (G : GapPair) (q : NExpr) : GapPair :=
  let mAll : List (TapeSel × ArithExpr × ArithExpr) := [(.mainTape, .lit 0, .mainLen)]
  let aSub : List (TapeSel × ArithExpr × ArithExpr) := [(.auxTape, .lit 0, q.expr)]
  let padZero : ClockedProg := progAllFalseAux q.expr (.sub .auxLen q.expr)
  { acc := .letLeadingOnes (.and padZero (.withTapes mAll aSub G.acc))
    rej := .letLeadingOnes (.and padZero (.withTapes mAll aSub G.rej)) }

/-- Convert any `ValidGap` with empty prefix into a genuine clocked `InGapP` witness agreeing with
`val x r []` on every `pairWord x r`. -/
theorem validGap_to_inGapP {G : GapPair} {q : NExpr} {T : PolyBound}
    {val : List Bool → List Bool → List Bool → ℤ}
    (hG : ValidGap G (NExpr.lit 0) q T val) :
    ∃ g : List Bool → ℤ, InGapP g ∧ ∀ x r : List Bool, g (pairWord x r) = val x r [] := by
  let P := gapPadToMainLen G q
  let g : List Bool → ℤ := fun z =>
    (wcount (q.poly.eval z.length) (fun w => evalProg P.acc z w []) : ℤ) -
      (wcount (q.poly.eval z.length) (fun w => evalProg P.rej z w []) : ℤ)
  let T' : PolyBound :=
    (PolyBound.const 16 |>.add (PolyBound.const 4 |>.mul PolyBound.linear)).add
      ((PolyBound.const 8 |>.mul q.poly).add T)
  refine ⟨g, ⟨P.acc, P.rej, q.poly, T', fun z => ⟨?_, rfl⟩⟩, ?_⟩
  · intro w hw
    set n := countLeadingTrue z with hn_def
    have hnle : n ≤ z.length := countLeadingTrue_le_length z
    have hqle : q.eval n ≤ q.poly.eval z.length := (q.mono hnle).trans (q.le_poly z.length)
    have htake : (w.take (q.eval n)).length = (NExpr.lit 0).eval n + q.eval n := by
      simp [hw]; omega
    have hsub := hG.1 z (w.take (q.eval n)) htake
    have hsumAF : ((List.range (w.length - q.eval n)).map fun _ => 1 + (1 + 1)).sum =
        (w.length - q.eval n) * 3 := by
      have h := sum_map_const_nat (List.range (w.length - q.eval n)) 3
      rw [List.length_range] at h; exact h
    have ht_lb : 16 + 4 * (z.length + 1) + (8 * q.poly.eval z.length + T.eval z.length) ≤
        T'.eval z.length := by
      dsimp only [T']
      have h1 := PolyBound.eval_add_ge
        (PolyBound.const 16 |>.add (PolyBound.const 4 |>.mul PolyBound.linear))
        ((PolyBound.const 8 |>.mul q.poly).add T) z.length
      have h2 := PolyBound.eval_add_ge (PolyBound.const 16)
        (PolyBound.const 4 |>.mul PolyBound.linear) z.length
      have h3 := PolyBound.eval_add_ge (PolyBound.const 8 |>.mul q.poly) T z.length
      simp only [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_linear] at h2 h3
      omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [P, gapPadToMainLen, costProg, ← hn_def, slicesCost, buildSlices, progAllFalseAux,
        ArithExpr.eval, q.indep, List.drop_zero, List.take_length, List.append_nil, add_zero]
      change n + 1 + (1 + (1 + ((List.range (w.length - q.eval n)).map fun _ => 1 + (1 + 1)).sum) +
        (1 + z.length + q.eval n + costProg G.acc z (w.take (q.eval n)) [])) ≤ T'.eval z.length
      rw [hsumAF]; omega
    · simp only [P, gapPadToMainLen, costProg, ← hn_def, slicesCost, buildSlices, progAllFalseAux,
        ArithExpr.eval, q.indep, List.drop_zero, List.take_length, List.append_nil, add_zero]
      change n + 1 + (1 + (1 + ((List.range (w.length - q.eval n)).map fun _ => 1 + (1 + 1)).sum) +
        (1 + z.length + q.eval n + costProg G.rej z (w.take (q.eval n)) [])) ≤ T'.eval z.length
      rw [hsumAF]; omega
    · simp only [P, gapPadToMainLen, evalProg, ← hn_def, buildSlices, ArithExpr.eval, q.indep,
        List.drop_zero, List.take_length, List.append_nil, Bool.and_eq_true]
      rintro ⟨⟨_, ha⟩, ⟨_, hr⟩⟩
      exact hsub.2.2 ⟨ha, hr⟩
  · intro x r
    set z := pairWord x r
    set n := x.length
    have hlead : countLeadingTrue z = n := countLeadingTrue_pairWord x r
    have hnle : n ≤ z.length := by rw [← hlead]; exact countLeadingTrue_le_length z
    have hqle : q.eval n ≤ q.poly.eval z.length := (q.mono hnle).trans (q.le_poly z.length)
    set pad := q.poly.eval z.length - q.eval n
    have hsplit : q.poly.eval z.length = q.eval n + pad := by omega
    dsimp only [g]
    rw [← sum_leafSign_eq, hsplit, sum_allWords_add]
    have hinner : ∀ u ∈ allWords (q.eval n),
        ((allWords pad).map fun v =>
          leafSign (evalProg P.acc z (u ++ v) []) (evalProg P.rej z (u ++ v) [])).sum =
        leafSign (evalProg G.acc z u []) (evalProg G.rej z u []) := by
      intro u hu
      have hulen : u.length = q.eval n := mem_allWords.mp hu
      have hterm : ∀ v ∈ allWords pad,
          leafSign (evalProg P.acc z (u ++ v) []) (evalProg P.rej z (u ++ v) []) =
          (if (List.range pad).all (fun i => !v.getD i false) then (1 : ℤ) else 0) *
            leafSign (evalProg G.acc z u []) (evalProg G.rej z u []) := by
        intro v hv
        have hvlen : v.length = pad := mem_allWords.mp hv
        simp only [P, gapPadToMainLen, evalProg, evalProg_allFalseAux, hlead, buildSlices,
          ArithExpr.eval, q.indep, List.drop_zero, List.take_length, List.append_nil]
        have hlen_sub : (u ++ v).length - q.eval n = pad := by simp [hulen, hvlen]
        have htake : (u ++ v).take (q.eval n) = u := List.take_left' hulen
        have hall : ((List.range ((u ++ v).length - q.eval n)).all fun i =>
            !(u ++ v).getD (q.eval n + i) false) =
            ((List.range pad).all fun i => !v.getD i false) := by
          rw [hlen_sub]
          refine list_all_congr_mem (List.range pad) fun i _ => ?_
          rw [← hulen]; simp [List.getD, List.getElem?_append_right]
        change leafSign
          (((List.range ((u ++ v).length - q.eval n)).all fun i =>
              !(u ++ v).getD (q.eval n + i) false) &&
            evalProg G.acc z ((u ++ v).take (q.eval n)) [])
          (((List.range ((u ++ v).length - q.eval n)).all fun i =>
              !(u ++ v).getD (q.eval n + i) false) &&
            evalProg G.rej z ((u ++ v).take (q.eval n)) []) = _
        rw [htake, hall]
        cases (List.range pad).all (fun i => !v.getD i false) <;> simp [leafSign]
      rw [List.map_congr_left hterm]
      have hfactor : ((allWords pad).map fun v =>
          (if (List.range pad).all (fun i => !v.getD i false) then (1 : ℤ) else 0) *
            leafSign (evalProg G.acc z u []) (evalProg G.rej z u [])).sum =
          ((allWords pad).map fun v =>
            if (List.range pad).all (fun i => !v.getD i false) then (1 : ℤ) else 0).sum *
            leafSign (evalProg G.acc z u []) (evalProg G.rej z u []) := by
        induction allWords pad with
        | nil => simp
        | cons v l ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]
      rw [hfactor]
      have hwc1 : ((allWords pad).map fun v =>
          if (List.range pad).all (fun i => !v.getD i false) then (1 : ℤ) else 0).sum = 1 := by
        have h1 : (wcount pad (fun v => (List.range pad).all fun i => !v.getD i false) : ℤ) =
            ((allWords pad).map fun v =>
              if (List.range pad).all (fun i => !v.getD i false) then (1 : ℤ) else 0).sum := by
          rw [wcount_eq_sum]
          induction allWords pad with
          | nil => simp
          | cons v l ih =>
            simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
            cases (List.range pad).all (fun i => !v.getD i false) <;> simp
        rw [← h1, wcount_allFalse]; rfl
      rw [hwc1, one_mul]
    rw [List.map_congr_left hinner]
    simpa [gapVal, z] using hG.2 x r [] rfl

/-- **Inductive `GapP` Compiler for Depth-`j` Alternating Quantifiers (`compileQuantGap`):**
For any clocked `Σ_k^P` verifier `V` (with witness length `wLen` and trial count `tPoly`), every
depth `j ≤ k` and starting quantifier `ex : Bool` compiles into a `ValidGap` realizing
`taruiQuantPoly ex j (wLen.eval |x|) (tPoly.eval |x|) r (V x)` on all valid coin words `r`. -/
theorem compileQuantGap (V : ClockedProg) (k : ℕ) (wLen tPoly T : PolyBound)
    (hV : ∀ x ys, ys.length = k * wLen.eval x.length → costProg V x ys [] ≤ T.eval x.length) :
    ∀ (j : ℕ), j ≤ k → ∀ (ex : Bool),
      ∃ (G : GapPair) (q : NExpr) (TG : PolyBound) (val : List Bool → List Bool → List Bool → ℤ),
        ValidGap G ((NExpr.lit (k - j)).mul (NExpr.ofPoly wLen)) q TG val ∧
        (∀ x r pref,
          tPoly.eval x.length * wordTrialCoins (wLen.eval x.length) ≤ r.length →
          pref.length = (k - j) * wLen.eval x.length →
          val x r pref = taruiQuantPoly ex j (wLen.eval x.length) (tPoly.eval x.length) r
            fun rest => evalProg V x (pref ++ rest) []) := by
  intro j
  induction j with
  | zero =>
    intro _ ex
    obtain ⟨T0, hG0⟩ := validGap_base V k wLen T hV
    refine ⟨gapBase V k wLen, NExpr.lit 0, T0,
      fun x _ pref => boolToInt (evalProg V x pref []), ?_, fun x r pref _ _ => ?_⟩
    · simpa [Nat.sub_zero] using hG0
    · simp [taruiQuantPoly]
  | succ j ih =>
    intro hjk ex
    have hjk' : j ≤ k := by omega
    obtain ⟨Gsub, qsub, Tsub, valSub, hGsub, hvalSub⟩ := ih hjk' (!ex)
    have hpref_eq : ((NExpr.lit (k - (j + 1))).mul (NExpr.ofPoly wLen)).add (NExpr.ofPoly wLen) =
        (NExpr.lit (k - j)).mul (NExpr.ofPoly wLen) → True := fun _ => trivial
    -- Rewrite `ValidGap Gsub` from `(k - j) * wLen` to `(k - (j + 1)) * wLen + wLen`.
    have hGsub_rew : ValidGap Gsub
        (((NExpr.lit (k - (j + 1))).mul (NExpr.ofPoly wLen)).add (NExpr.ofPoly wLen))
        qsub Tsub valSub := by
      have hev_eq : ∀ n,
          (((NExpr.lit (k - (j + 1))).mul (NExpr.ofPoly wLen)).add (NExpr.ofPoly wLen)).eval n =
          ((NExpr.lit (k - j)).mul (NExpr.ofPoly wLen)).eval n := by
        intro n
        simp only [NExpr.eval_add, NExpr.eval_mul, NExpr.eval_lit, NExpr.eval_ofPoly]
        have hsub : k - j = (k - (j + 1)) + 1 := by omega
        rw [hsub]; ring
      refine ⟨fun z aux haux => hGsub.1 z aux (by rw [← hev_eq]; exact haux),
        fun x r pref hpref => hGsub.2 x r pref (by rw [← hev_eq]; exact hpref)⟩
    cases ex
    · -- Universal quantifier `∀`: `gapGridStep (gapOneMinus Gsub)`
      obtain ⟨T1, hG1⟩ := validGap_oneMinus hGsub_rew
      obtain ⟨T2, hG2⟩ := validGap_gridStep (tExpr := NExpr.ofPoly tPoly) hG1
      refine ⟨_, _, T2, _, hG2, fun x r pref hr hpref => ?_⟩
      simp only [taruiQuantPoly, NExpr.eval_ofPoly]
      refine congrArg List.prod (List.map_congr_left fun u hu => ?_)
      refine congrArg List.prod (List.map_congr_left fun s hs => ?_)
      congr 1; congr 1
      refine List.map_congr_left fun y hy => ?_
      have hylen : y.length = wLen.eval x.length := mem_allWords.mp hy
      have hhit := wordHit_drop_eq_drop_take (wLen.eval x.length) (tPoly.eval x.length) u s r y
        (List.mem_range.mp hu) (List.mem_range.mp hs) hr hylen
      rw [hhit]
      split_ifs
      · have hpy : (pref ++ y).length = (k - j) * wLen.eval x.length := by
          simp only [List.length_append, hpref, hylen]
          have hsub : k - j = (k - (j + 1)) + 1 := by omega
          rw [hsub]; ring
        have hv := hvalSub x r (pref ++ y) hr hpy
        simp only [Bool.not_false] at hv
        rw [hv]
        congr 1; congr 1; funext rest; rw [List.append_assoc]
      · rfl
    · -- Existential quantifier `∃`: `gapOneMinus (gapGridStep Gsub)`
      obtain ⟨T1, hG1⟩ := validGap_gridStep (tExpr := NExpr.ofPoly tPoly) hGsub_rew
      obtain ⟨T2, hG2⟩ := validGap_oneMinus hG1
      refine ⟨_, _, T2, _, hG2, fun x r pref hr hpref => ?_⟩
      simp only [taruiQuantPoly, NExpr.eval_ofPoly]
      congr 1
      refine congrArg List.prod (List.map_congr_left fun u hu => ?_)
      refine congrArg List.prod (List.map_congr_left fun s hs => ?_)
      congr 1; congr 1
      refine List.map_congr_left fun y hy => ?_
      have hylen : y.length = wLen.eval x.length := mem_allWords.mp hy
      have hhit := wordHit_drop_eq_drop_take (wLen.eval x.length) (tPoly.eval x.length) u s r y
        (List.mem_range.mp hu) (List.mem_range.mp hs) hr hylen
      rw [hhit]
      split_ifs
      · have hpy : (pref ++ y).length = (k - j) * wLen.eval x.length := by
          simp only [List.length_append, hpref, hylen]
          have hsub : k - j = (k - (j + 1)) + 1 := by omega
          rw [hsub]; ring
        have hv := hvalSub x r (pref ++ y) hr hpy
        simp only [Bool.not_true] at hv
        rw [hv]
        congr 1; funext rest; rw [List.append_assoc]
      · rfl

/-- **Flagship Theorem 3a (`tarui93_ph_subset_bp_ceqp` — `PH ⊆ BP·C=P`, Tarui 1993 Theorem 1):**
Every language `L` in any level `Σ_k^P` of the clocked polynomial-time hierarchy belongs to
`BP·C=P`, via Tarui's modular-free probabilistic integer polynomial `P_r(x)` compiled into a
clocked `GapP` path-sum realizing `1 - P_r(x) = 0 ↔ P_r(x) = 1`. -/
theorem tarui93_ph_subset_bp_ceqp (k : ℕ) {L : List Bool → Bool} (hL : InSigmaP k L) :
    InBP InCeqP L := by
  rcases hL with ⟨V, wLen, TV, hV⟩
  -- Trial count `t(n) = tPoly.eval n ≥ 6 * (k * wLen.eval n + k + 2)`.
  -- Construct `tPoly` explicitly as a `PolyBound` dominating `6 * (k * wLen.eval n + k + 2)`.
  let tBase : PolyBound := ((PolyBound.const k).mul wLen).add (PolyBound.const (k + 2))
  let tPoly : PolyBound := (PolyBound.const 6).mul tBase
  have ht_ge : ∀ n, 6 * (k * wLen.eval n + k + 2) ≤ tPoly.eval n := by
    intro n
    dsimp only [tPoly, tBase]
    rw [PolyBound.eval_mul, PolyBound.eval_const]
    have h1 := PolyBound.eval_add_ge ((PolyBound.const k).mul wLen) (PolyBound.const (k + 2)) n
    rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at h1
    omega
  obtain ⟨Gk, qk, Tk, valK, hGk, hvalK⟩ :=
    compileQuantGap V k wLen tPoly TV (fun x ys hys => (hV x).1 ys hys) k le_rfl true
  have hGk0 : ValidGap Gk (NExpr.lit 0) qk Tk valK := by
    have h0 : ∀ n, ((NExpr.lit (k - k)).mul (NExpr.ofPoly wLen)).eval n = (NExpr.lit 0).eval n := by
      intro n; simp
    refine ⟨fun z aux haux => hGk.1 z aux (by rw [h0]; exact haux),
      fun x r pref hpref => hGk.2 x r pref (by rw [h0]; exact hpref)⟩
  obtain ⟨T1, hG1⟩ := validGap_oneMinus hGk0
  obtain ⟨g, hgGap, hgPair⟩ := validGap_to_inGapP hG1
  let A : List Bool → Bool := fun z => decide (g z = 0)
  have hACeq : InCeqP A := ⟨g, hgGap, fun z => by simp [A]⟩
  -- Coin length `qCoins` for `InBP`: exact `tPoly.eval n * wordTrialCoins (wLen.eval n)` padded to
  -- a `PolyBound` `qCoins` — wait: `wordTrialCoins (wLen.eval n) = (wLen.eval n + 2)^2`!
  -- Pad `r` if needed? Better: `r` of length `qCoins.eval n` where `qCoins` dominates
  -- `tPoly.eval n * wordTrialCoins (wLen.eval n)` — since `hitRows` ignores trailing bits past
  -- `tPoly.eval n * wordTrialCoins (wLen.eval n)`, wait: `wordHit_drop_eq_drop_take` only used
  -- `t * wordTrialCoins m ≤ r.length`! Let's use `wcount_prefix` with `qCoins`!
  let mPlus2 : PolyBound := wLen.add (PolyBound.const 2)
  let qCoins : PolyBound := tPoly.mul (mPlus2.mul mPlus2)
  refine ⟨A, qCoins, hACeq, fun x => ?_⟩
  set n := x.length
  set m := wLen.eval n
  set t := tPoly.eval n
  set need := t * wordTrialCoins m
  have hneed_le : need ≤ qCoins.eval n := by
    change tPoly.eval n * ((wLen.eval n + 2) * (wLen.eval n + 2)) ≤
      (tPoly.mul (mPlus2.mul mPlus2)).eval n
    rw [PolyBound.eval_mul tPoly (mPlus2.mul mPlus2), PolyBound.eval_mul mPlus2 mPlus2]
    have h1 : wLen.eval n + 2 ≤ mPlus2.eval n := by
      have h := PolyBound.eval_add_ge wLen (PolyBound.const 2) n
      simpa only [PolyBound.eval_const] using h
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h1)
  set pad := qCoins.eval n - need
  have hsplit : qCoins.eval n = need + pad := by omega
  -- On any `u` of length `need` and any `v` of length `pad`, `g (pairWord x (u ++ v))` depends only on `u`.
  have htarui_prefix : ∀ (j : ℕ) (ex : Bool) (u v : List Bool) (f : List Bool → Bool),
      u.length = need →
      taruiQuantPoly ex j m t (u ++ v) f = taruiQuantPoly ex j m t u f := by
    intro j
    induction j with
    | zero => intro _ _ _ _ _; rfl
    | succ j ih =>
      intro ex u v f hu
      have hslice : ∀ i ∈ List.range t,
          ((u ++ v).drop (i * wordTrialCoins m)).take (wordTrialCoins m) =
            (u.drop (i * wordTrialCoins m)).take (wordTrialCoins m) := by
        intro i hi
        have hilt : i < t := List.mem_range.mp hi
        have h1 : (i + 1) * wordTrialCoins m ≤ need := Nat.mul_le_mul_right _ hilt
        have h2 : i * wordTrialCoins m + wordTrialCoins m = (i + 1) * wordTrialCoins m := by ring
        rw [List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by simp [hu]; omega)]
      cases ex
      · simp only [taruiQuantPoly]
        refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
        refine congrArg List.prod (List.map_congr_left fun s _ => ?_)
        congr 1; congr 1
        refine List.map_congr_left fun y _ => ?_
        rw [hslice i hi, ih true u v _ hu]
      · simp only [taruiQuantPoly]
        congr 1
        refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
        refine congrArg List.prod (List.map_congr_left fun s _ => ?_)
        congr 1; congr 1
        refine List.map_congr_left fun y _ => ?_
        rw [hslice i hi, ih false u v _ hu]
  have hg_prefix : ∀ u v : List Bool, u.length = need → v.length = pad →
      A (pairWord x (u ++ v)) =
        decide (taruiQuantPoly true k m t u (fun ys => evalProg V x ys []) = 1) := by
    intro u v hu _
    dsimp only [A]
    rw [hgPair x (u ++ v)]
    have hv := hvalK x (u ++ v) [] (by simp [need, t, m, n, hu]) (by simp)
    rw [hv, htarui_prefix k true u v _ hu]
    by_cases h1 : taruiQuantPoly true k m t u (fun ys => evalProg V x ys []) = 1
    · simp [h1]
    · have hne : 1 - taruiQuantPoly true k m t u (fun ys => evalProg V x ys []) ≠ 0 := by omega
      simp [h1, hne]
  have hpref : wcount (qCoins.eval n) (fun r => A (pairWord x r)) =
      wcount need (fun u => decide (taruiQuantPoly true k m t u (fun ys => evalProg V x ys []) = 1)) *
        2 ^ pad := by
    rw [hsplit]
    exact wcount_prefix hg_prefix
  -- Show `4 * err ≤ 2 ^ need` using `t ≥ 6 * (k * m + k + 2)`.
  have herr_need : 4 * wcount need
      (fun u => decide (taruiQuantPoly true k m t u (fun ys => evalProg V x ys []) ≠
        boolToInt (evalQuant true k m fun ys => evalProg V x ys []))) ≤ 2 ^ need := by
    have hbd := taruiQuantPoly_err_bound k m t true (fun ys => evalProg V x ys [])
    set t0 := 6 * (k * m + k + 2)
    have ht0_le : t0 ≤ t := ht_ge n
    have hk_le : k ≤ 2 ^ k := le_of_lt Nat.lt_two_pow_self
    have hamp0 : 4 * (k * 2 ^ (k * m)) * 7 ^ t0 ≤ 8 ^ t0 := by
      have h4 : 4 * (k * 2 ^ (k * m)) ≤ 2 ^ (k * m + k + 2) := by
        have hpow : 2 ^ (k * m + k + 2) = 4 * (2 ^ k * 2 ^ (k * m)) := by
          rw [pow_add, pow_add]; ring
        rw [hpow]
        exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hk_le)
      calc 4 * (k * 2 ^ (k * m)) * 7 ^ t0
          ≤ 2 ^ (k * m + k + 2) * 7 ^ (6 * (k * m + k + 2)) := Nat.mul_le_mul_right _ h4
        _ ≤ 8 ^ (6 * (k * m + k + 2)) := two_pow_mul_seven_pow_le_eight_pow (k * m + k + 2)
    have hamp : 4 * (k * 2 ^ (k * m)) * 7 ^ t ≤ 8 ^ t := by
      obtain ⟨d, hd_eq⟩ := Nat.exists_eq_add_of_le ht0_le
      rw [hd_eq, pow_add, pow_add]
      have hd : 7 ^ d ≤ 8 ^ d := Nat.pow_le_pow_left (by decide) d
      calc 4 * (k * 2 ^ (k * m)) * (7 ^ t0 * 7 ^ d)
          = (4 * (k * 2 ^ (k * m)) * 7 ^ t0) * 7 ^ d := by ring
        _ ≤ 8 ^ t0 * 8 ^ d := Nat.mul_le_mul hamp0 hd
    have h8pos : 0 < 8 ^ t := by positivity
    have hmul : 8 ^ t * (4 * wcount need
        (fun u => decide (taruiQuantPoly true k m t u (fun ys => evalProg V x ys []) ≠
          boolToInt (evalQuant true k m fun ys => evalProg V x ys [])))) ≤
        8 ^ t * 2 ^ need := by
      calc 8 ^ t * (4 * wcount need _)
          = 4 * (8 ^ t * wcount need _) := by ring
        _ ≤ 4 * (k * 2 ^ (k * m) * 7 ^ t * 2 ^ need) := Nat.mul_le_mul_left 4 hbd
        _ = (4 * (k * 2 ^ (k * m)) * 7 ^ t) * 2 ^ need := by ring
        _ ≤ 8 ^ t * 2 ^ need := Nat.mul_le_mul_right _ hamp
    exact Nat.le_of_mul_le_mul_left hmul h8pos
  have hLx : L x = evalQuant true k m fun ys => evalProg V x ys [] := (hV x).2
  rw [hpref, hsplit, pow_add]
  constructor
  · intro htrue
    have heval1 : boolToInt (evalQuant true k m fun ys => evalProg V x ys []) = 1 := by
      rw [← hLx, htrue]; rfl
    have hcomp := wcount_add_not need
      (fun u => decide (taruiQuantPoly true k m t u (fun ys => evalProg V x ys []) = 1))
    have hnot : wcount need
        (fun u => !decide (taruiQuantPoly true k m t u (fun ys => evalProg V x ys []) = 1)) =
        wcount need
          (fun u => decide (taruiQuantPoly true k m t u (fun ys => evalProg V x ys []) ≠ 1)) :=
      wcount_congr fun u _ => by
        by_cases h : taruiQuantPoly true k m t u (fun ys => evalProg V x ys []) = 1 <;> simp [h]
    rw [hnot] at hcomp
    rw [heval1] at herr_need
    have h3 : 3 * 2 ^ need ≤
        4 * wcount need (fun u => decide (taruiQuantPoly true k m t u (fun ys => evalProg V x ys []) = 1)) := by
      omega
    calc 3 * (2 ^ need * 2 ^ pad) = (3 * 2 ^ need) * 2 ^ pad := by ring
      _ ≤ (4 * wcount need _) * 2 ^ pad := Nat.mul_le_mul_right _ h3
      _ = 4 * (wcount need _ * 2 ^ pad) := by ring
  · intro hfalse
    have heval0 : boolToInt (evalQuant true k m fun ys => evalProg V x ys []) = 0 := by
      rw [← hLx, hfalse]; rfl
    rw [heval0] at herr_need
    have hmono : wcount need
        (fun u => decide (taruiQuantPoly true k m t u (fun ys => evalProg V x ys []) = 1)) ≤
        wcount need
          (fun u => decide (taruiQuantPoly true k m t u (fun ys => evalProg V x ys []) ≠ 0)) :=
      wcount_mono fun u _ hu => by rw [decide_eq_true_eq] at hu ⊢; omega
    have h1 : 4 * wcount need
        (fun u => decide (taruiQuantPoly true k m t u (fun ys => evalProg V x ys []) = 1)) ≤
        2 ^ need := (Nat.mul_le_mul_left 4 hmono).trans herr_need
    calc 4 * (wcount need _ * 2 ^ pad) = (4 * wcount need _) * 2 ^ pad := by ring
      _ ≤ 2 ^ need * 2 ^ pad := Nat.mul_le_mul_right _ h1

/-- **Flagship Theorem 3b (`tarui93_ph_subset_bp_pp` — `PH ⊆ BP·PP`):**
Combining `tarui93_ph_subset_bp_ceqp` (`PH ⊆ BP·C=P`) with `ceqp_subset_pp` (`C=P ⊆ PP`) and
`inBP_mono` yields `PH ⊆ BP·PP` unconditionally. -/
theorem tarui93_ph_subset_bp_pp (k : ℕ) {L : List Bool → Bool} (hL : InSigmaP k L) :
    InBP InPP L :=
  inBP_mono (fun _ => ceqp_subset_pp) (tarui93_ph_subset_bp_ceqp k hL)

/-! ## Section 4: Flagship Theorem 4 — Sharpness and Kernel-Checked `decide` Witnesses -/

/-- **Flagship Theorem 4a (Deterministic vs. Probabilistic Degree Gap —
`det_int_poly_or_degree_ge_m`):**
Any deterministic integer polynomial `p : IntPolyExpr m` (`m ≥ 1`) computing `OR_m` on `{0, 1}^m`
must satisfy `m ≤ p.totalDeg`, contrasting exponentially with Tarui's `O(log m · log(1 / ε))`
probabilistic degree (`tarui93_or_poly`). -/
theorem det_int_poly_or_degree_ge_m {m : ℕ} (hm : 1 ≤ m) (p : IntPolyExpr m)
    (hor : ∀ x : Fin m → Bool, p.eval (boolPt x) = if ∃ i, x i = true then 1 else 0) :
    m ≤ p.totalDeg := by
  have hmob := mobius_top_coeff p
  have hev : ∀ T : Finset (Fin m),
      p.eval (boolPt fun i => decide (i ∈ T)) = if T = ∅ then 0 else 1 := by
    intro T
    rw [hor]
    by_cases hT : T = ∅
    · simp [hT]
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hT
      have hex : ∃ j : Fin m, j ∈ T := ⟨i, hi⟩
      simp [hT, hex]
  simp_rw [hev] at hmob
  have hall_zero : ∑ T : Finset (Fin m), (-1 : ℤ) ^ (m - T.card) = 0 := by
    have hne : (∅ : Finset (Fin m)) ≠ Finset.univ := by
      intro h
      have hcard := congrArg Finset.card h
      simp at hcard
      omega
    have hfilt : (Finset.univ : Finset (Finset (Fin m))).filter (fun T => (∅ : Finset (Fin m)) ⊆ T) =
        Finset.univ := by ext T; simp
    simpa [hfilt] using sum_neg_one_pow_supersets_eq_zero (∅ : Finset (Fin m)) hne
  have hsplit : ∑ T : Finset (Fin m), (-1 : ℤ) ^ (m - T.card) * (if T = ∅ then (0 : ℤ) else 1) =
      (∑ T : Finset (Fin m), (-1 : ℤ) ^ (m - T.card)) - (-1 : ℤ) ^ m := by
    have hdiff : ∑ T : Finset (Fin m),
        ((-1 : ℤ) ^ (m - T.card) - (-1 : ℤ) ^ (m - T.card) * (if T = ∅ then (0 : ℤ) else 1)) =
        (-1 : ℤ) ^ m := by
      rw [Finset.sum_eq_single (∅ : Finset (Fin m))]
      · simp
      · intro T _ hne; simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  rw [hsplit, hall_zero, zero_sub] at hmob
  have hnz : multilinCoeff p Finset.univ ≠ 0 := by
    rw [← hmob]
    intro h0
    have hpow : (-1 : ℤ) ^ m = 0 := by linarith
    have hpow_ne : (-1 : ℤ) ^ m ≠ 0 := pow_ne_zero m (by decide)
    exact hpow_ne hpow
  by_contra hlt
  have hlt' : p.totalDeg < m := Nat.lt_of_not_ge hlt
  have hcard : (Finset.univ : Finset (Fin m)).card = m := by simp
  exact hnz (multilinCoeff_eq_zero_of_deg_lt p Finset.univ (by omega))

/-- **Flagship Theorem 4b (Non-Isolation Collapse Sharpness — `non_isolation_collapse_sharpness`):**
Over `ℤ`, if a hash trial collides two `1`-bits into `0` (`L(x) = 2`), the factor `1 - L(x)`
evaluates to `-1 ≠ 0` and fails to annihilate the product — concretely `1 - (1 - 2) = 2 ≠ 1` on
`m = 2`, `x = (true, true)` under the all-zero hash `r = 0`. Thus Valiant–Vazirani unique
isolation (`L(x) = 1`) is strictly essential over `ℤ`. -/
theorem non_isolation_collapse_sharpness :
    (hashedSumPoly 2 0 []).eval (boolPt fun _ : Fin 2 => true) = 2 ∧
    ((hashedSumPoly 2 0 []).oneMinus).eval (boolPt fun _ : Fin 2 => true) = -1 ∧
    ((hashedSumPoly 2 0 []).oneMinus.oneMinus).eval (boolPt fun _ : Fin 2 => true) = 2 ∧
    ((hashedSumPoly 2 0 []).oneMinus.oneMinus).eval (boolPt fun _ : Fin 2 => true) ≠ 1 := by
  decide

/-- Concrete `m = 4`, `M = 8` (`r = 3` rows, 9-bit seed `s ∈ Fin 512`) `GF(2)`-affine hash hit
predicate on `Fin 4`. Each row `j ∈ {0, 1, 2}` uses 3 bits `(a0, a1, b)` from `s`. -/
def hashM4R3Hit (s : Nat) (i : Nat) : Bool :=
  let row0 := Nat.xor (Nat.xor ((i % 2) * ((s / 1) % 2)) (((i / 2) % 2) * ((s / 2) % 2))) ((s / 4) % 2)
  let row1 := Nat.xor (Nat.xor ((i % 2) * ((s / 8) % 2)) (((i / 2) % 2) * ((s / 16) % 2))) ((s / 32) % 2)
  let row2 := Nat.xor (Nat.xor ((i % 2) * ((s / 64) % 2)) (((i / 2) % 2) * ((s / 128) % 2))) ((s / 256) % 2)
  row0 == 0 && row1 == 0 && row2 == 0

/-- Count of `512` affine seeds isolating the nonempty subset of `Fin 4` encoded by `mask ∈ 1..15`
(structured as `16 × 32` to keep kernel reduction shallow). -/
def m4M8IsoCount (mask : Nat) : Nat :=
  ((List.range 16).map fun hi =>
    (List.range 32).countP fun lo =>
      let s := hi * 32 + lo
      ((List.range 4).countP fun i => (((mask / (2 ^ i)) % 2) == 1) && hashM4R3Hit s i) == 1).sum

/-- **Kernel-Checked `decide` Witness 1 (`tarui93_vv_m4_M8_decide`):**
Across ALL `15` nonempty subsets `T ⊆ Fin 4` (`mask ∈ {1, ..., 15}`), the concrete `m = 4`, `M = 8`
pairwise-independent `GF(2)`-affine hash family isolates `T` on at least `1 / 8` (`≥ 64 / 512`) of
all `512` seeds (exact counts: `64` for `|T| = 1`, `112` for `|T| = 2`, `147` for `|T| = 3`,
`168` for `|T| = 4`). -/
theorem tarui93_vv_m4_M8_decide :
    (List.range' 1 15).all (fun mask => decide (512 ≤ 8 * m4M8IsoCount mask)) = true ∧
    m4M8IsoCount 1 = 64 ∧ m4M8IsoCount 3 = 112 ∧ m4M8IsoCount 7 = 147 ∧ m4M8IsoCount 15 = 168 := by
  decide

/-- Concrete `m = 3`, `r = 2` (`M = 4`, 6-bit seed `s ∈ Fin 64`, 2-bit index) Tarui single-scale
`OR_3` polynomial `1 - (1 - L_s(x))` evaluated at bitmask `xmask ∈ {0, ..., 7}` over `ℤ`. -/
def m3R2OrVal (s xmask : Nat) : Int :=
  let hit (i : Nat) : Bool :=
    let r0 := Nat.xor (Nat.xor ((i % 2) * ((s / 1) % 2)) (((i / 2) % 2) * ((s / 2) % 2))) ((s / 4) % 2)
    let r1 := Nat.xor (Nat.xor ((i % 2) * ((s / 8) % 2)) (((i / 2) % 2) * ((s / 16) % 2))) ((s / 32) % 2)
    r0 == 0 && r1 == 0
  let L : Int := ((List.range 3).countP fun i => (((xmask / (2 ^ i)) % 2) == 1) && hit i : Nat)
  1 - (1 - L)

/-- **Kernel-Checked `decide` Witness 2 (`tarui93_or_m3_decide`):**
For concrete `m = 3`, `r = 2` (`64` affine seeds):
1. On `x = (0, 0, 0)` (`xmask = 0`), `P_OR = 0` on ALL `64` seeds (zero false positives!).
2. On EVERY nonzero `x ∈ {0, 1}^3 \ {(0, 0, 0)}` (`xmask ∈ {1, ..., 7}`), at least `1 / 8`
   (`≥ 8 / 64`, in fact `≥ 16 / 64`) of all seeds evaluate to `1` EXACTLY over `ℤ`.
3. On `taruiOrPoly 3 1`, the all-zero input evaluates to `0` on every seed, and the all-false seed
   isolates `(true, false, false)` to exact value `1` over `ℤ`. -/
theorem tarui93_or_m3_decide :
    (List.range 64).all (fun s => decide (m3R2OrVal s 0 = 0)) = true ∧
    (List.range' 1 7).all (fun xm =>
      decide (64 ≤ 8 * (List.range 64).countP fun s => decide (m3R2OrVal s xm = 1))) = true ∧
    ((taruiOrPoly 3 1).poly (List.replicate (taruiOrPoly 3 1).coinLen false)).eval
      (boolPt fun _ : Fin 3 => false) = 0 ∧
    ((taruiOrPoly 3 1).poly (List.replicate (taruiOrPoly 3 1).coinLen false)).eval
      (boolPt fun i : Fin 3 => decide (i.val = 0)) = 1 := by
  refine ⟨by decide, by decide,
    (tarui93_or_poly 3 1).2.1 (fun _ : Fin 3 => false) (fun _ => rfl) _, by decide⟩

end PNP.Tarui93PHInBPCeqPAndSharpnessTheorem
