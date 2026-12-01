/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Black-Box Query-TFNP Problems, Decision-Tree Reductions, and Classical Inclusions

This module defines deterministic black-box query decision trees (`QueryDT`), syntactic
black-box total search problems (`QueryTFNPProblem`), black-box decision-tree reductions
(`QueryReduces`), and choice-free totality and `O(1)` black-box inclusion reductions among the
classical `TFNP` subclasses:

* `PPAD` via `endOfLineProblem` (`EndOfLine`)
* `PPADS` via `sinkOfLineProblem` (`SinkOfLine` / `Orphan`)
* `PPA` via `lonelyProblem` (`Lonely`)
* `PPA_p` via `modPCountProblem` (`ModPCount`, for primes / integers `p ≥ 2`)
* `PPP` via `pigeonProblem` (`Pigeon`) and `pigeonZeroProblem` (`PigeonZero`)
* `PWPP` via `weakPigeonProblem` (`WeakPigeon`)
* `PLS` via `iterProblem` (`Iter`)

It also proves reflexivity, exact `(qd₁ * qd₂, qd₁ * sd₂ + sd₁)` transitivity, decision-tree
solvability preservation (`queryReduces_dt_le`), and constant-depth inclusions `PPAD ≤ PPADS ≤ PPP`,
`PPAD ≤ PPA = PPA_2`, `PWPP ≤ PPP`, and `PPAD ∩ PLS ≤ PPAD, PLS`.

Complements the finite `TFNP` subclass formalization in `cslib-frontier` (`TFNP/Subclasses/*`)
and `PNP.TFNPSubclassesCore` with black-box query decision-tree composition tailored to
propositional proof-complexity separations.
-/

namespace PNP.QueryTFNP

open Finset

/-! ## Black-Box Query Decision Trees -/

/-- A deterministic black-box query decision tree querying an oracle `Q → Ans` and
returning a value in `Out`. -/
inductive QueryDT (Q Ans Out : Type*) where
  -- Leaf returning a final output value without further queries.
  | leaf (val : Out) : QueryDT Q Ans Out
  -- Internal node querying `q : Q` and branching on the oracle answer `a : Ans`.
  | branch (q : Q) (k : Ans → QueryDT Q Ans Out) : QueryDT Q Ans Out

namespace QueryDT

/-- Evaluate a query decision tree `t` against oracle `x : Q → Ans`. -/
def eval {Q Ans Out : Type*} : QueryDT Q Ans Out → (Q → Ans) → Out
  | .leaf v, _ => v
  | .branch q k, x => (k (x q)).eval x

/-- Predicate `t.DepthLe d` asserting that every path in `t` asks at most `d` queries. -/
def DepthLe {Q Ans Out : Type*} : Nat → QueryDT Q Ans Out → Prop
  | _, .leaf _ => True
  | 0, .branch _ _ => False
  | d + 1, .branch _ k => ∀ a, DepthLe d (k a)

/-- Monotonicity of `DepthLe` with respect to the depth bound. -/
theorem depthLe_mono {Q Ans Out : Type*} {d₁ d₂ : Nat} (h : d₁ ≤ d₂)
    {t : QueryDT Q Ans Out} (ht : t.DepthLe d₁) : t.DepthLe d₂ := by
  induction d₁ generalizing d₂ t with
  | zero =>
    cases t with
    | leaf _ => cases d₂ <;> trivial
    | branch _ _ => cases ht
  | succ d₁ ih =>
    cases t with
    | leaf _ => cases d₂ <;> trivial
    | branch q k =>
      cases d₂ with
      | zero => omega
      | succ d₂ =>
        intro a
        exact ih (Nat.le_of_succ_le_succ h) (ht a)

/-- Map a function `g` over the leaf outputs of `t` without changing query structure or depth. -/
def map {Q Ans A B : Type*} (g : A → B) : QueryDT Q Ans A → QueryDT Q Ans B
  | .leaf v => .leaf (g v)
  | .branch q k => .branch q (fun a => (k a).map g)

/-- Evaluating `t.map g` applies `g` to `t.eval x`. -/
@[simp]
theorem map_eval {Q Ans A B : Type*} (g : A → B) (t : QueryDT Q Ans A) (x : Q → Ans) :
    (t.map g).eval x = g (t.eval x) := by
  induction t with
  | leaf _ => rfl
  | branch _ _ ih => simp [map, eval, ih]

/-- Mapping preserves `DepthLe` identically. -/
theorem map_depthLe {Q Ans A B : Type*} (g : A → B) {d : Nat} {t : QueryDT Q Ans A}
    (ht : t.DepthLe d) : (t.map g).DepthLe d := by
  induction t generalizing d with
  | leaf _ => cases d <;> trivial
  | branch _ _ ih =>
    cases d with
    | zero => cases ht
    | succ d =>
      intro a
      exact ih a (ht a)

/-- Sequential composition: run `t`, then feed its output into continuation `f`. -/
def bind {Q Ans A B : Type*} : QueryDT Q Ans A → (A → QueryDT Q Ans B) → QueryDT Q Ans B
  | .leaf v, f => f v
  | .branch q k, f => .branch q (fun a => (k a).bind f)

/-- Evaluating `t.bind f` passes `t.eval x` into `f` and evaluates on `x`. -/
@[simp]
theorem bind_eval {Q Ans A B : Type*} (t : QueryDT Q Ans A) (f : A → QueryDT Q Ans B)
    (x : Q → Ans) : (t.bind f).eval x = (f (t.eval x)).eval x := by
  induction t with
  | leaf _ => rfl
  | branch _ _ ih => simp [bind, eval, ih]

/-- Depth of `t.bind f` is bounded by `d₁ + d₂` when `t` has depth `≤ d₁` and each `f a` has
depth `≤ d₂`. -/
theorem bind_depthLe {Q Ans A B : Type*} {d₁ d₂ : Nat} {t : QueryDT Q Ans A}
    {f : A → QueryDT Q Ans B} (ht : t.DepthLe d₁) (hf : ∀ a, (f a).DepthLe d₂) :
    (t.bind f).DepthLe (d₁ + d₂) := by
  induction d₁ generalizing t with
  | zero =>
    cases t with
    | leaf v => simpa [bind] using hf v
    | branch _ _ => cases ht
  | succ d₁ ih =>
    cases t with
    | leaf v =>
      exact depthLe_mono (Nat.le_add_left d₂ (d₁ + 1)) (hf v)
    | branch q k =>
      have hsub : (QueryDT.branch q (fun a => (k a).bind f)).DepthLe ((d₁ + d₂) + 1) := by
        intro a
        exact ih (ht a)
      rwa [Nat.add_right_comm] at hsub

/-- Compose an outer decision tree `t` (over `Q₂ → Ans₂`) with an oracle-simulating family
`σ : Q₂ → QueryDT Q₁ Ans₁ Ans₂` into a decision tree over `Q₁ → Ans₁`. -/
def compose {Q₁ Ans₁ Q₂ Ans₂ Out : Type*} (t : QueryDT Q₂ Ans₂ Out)
    (σ : Q₂ → QueryDT Q₁ Ans₁ Ans₂) : QueryDT Q₁ Ans₁ Out :=
  match t with
  | .leaf v => .leaf v
  | .branch q k => (σ q).bind (fun a => (k a).compose σ)

/-- Evaluating `t.compose σ` on `x` equals evaluating `t` on the simulated oracle
`q ↦ (σ q).eval x`. -/
@[simp]
theorem compose_eval {Q₁ Ans₁ Q₂ Ans₂ Out : Type*} (t : QueryDT Q₂ Ans₂ Out)
    (σ : Q₂ → QueryDT Q₁ Ans₁ Ans₂) (x : Q₁ → Ans₁) :
    (t.compose σ).eval x = t.eval (fun q => (σ q).eval x) := by
  induction t with
  | leaf _ => rfl
  | branch q k ih => simp [compose, bind_eval, eval, ih]

/-- Composing a depth-`≤ d₂` outer tree with depth-`≤ d₁` query-simulation trees gives a tree
of depth `≤ d₁ * d₂`. -/
theorem compose_depthLe {Q₁ Ans₁ Q₂ Ans₂ Out : Type*} {d₁ d₂ : Nat}
    {t : QueryDT Q₂ Ans₂ Out} {σ : Q₂ → QueryDT Q₁ Ans₁ Ans₂}
    (ht : t.DepthLe d₂) (hσ : ∀ q, (σ q).DepthLe d₁) :
    (t.compose σ).DepthLe (d₁ * d₂) := by
  induction d₂ generalizing t with
  | zero =>
    cases t with
    | leaf _ => simp [compose, DepthLe]
    | branch _ _ => cases ht
  | succ d₂ ih =>
    cases t with
    | leaf _ =>
      cases hmul : d₁ * (d₂ + 1) <;> simp [compose, DepthLe]
    | branch q k =>
      have hsub : ((σ q).bind (fun a => (k a).compose σ)).DepthLe (d₁ + d₁ * d₂) :=
        bind_depthLe (hσ q) (fun a => ih (ht a))
      have heq : d₁ + d₁ * d₂ = d₁ * (d₂ + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      rw [← heq]
      exact hsub

/-- List of queries issued by `t` on oracle `x`, in execution order. -/
def trace {Q Ans Out : Type*} : QueryDT Q Ans Out → (Q → Ans) → List Q
  | .leaf _, _ => []
  | .branch q k, x => q :: (k (x q)).trace x

/-- The trace length of a depth-`≤ d` tree is at most `d`. -/
theorem trace_length_le {Q Ans Out : Type*} {d : Nat} {t : QueryDT Q Ans Out}
    (ht : t.DepthLe d) (x : Q → Ans) : (t.trace x).length ≤ d := by
  induction d generalizing t with
  | zero =>
    cases t with
    | leaf _ => simp [trace]
    | branch _ _ => cases ht
  | succ d ih =>
    cases t with
    | leaf _ => simp [trace]
    | branch q k =>
      simp only [trace, List.length_cons]
      exact Nat.succ_le_succ (ih (ht (x q)))

/-- If two oracles agree on every query in `t.trace x`, then `t` evaluates identically on them. -/
theorem eval_eq_of_trace_eq {Q Ans Out : Type*} (t : QueryDT Q Ans Out) {x y : Q → Ans}
    (h : ∀ q ∈ t.trace x, x q = y q) : t.eval x = t.eval y := by
  induction t with
  | leaf _ => rfl
  | branch q k ih =>
    have hq : x q = y q := h q (by simp [trace])
    simp only [eval, hq]
    have hrest : ∀ q' ∈ (k (y q)).trace x, x q' = y q' := by
      intro q' hq'
      apply h q'
      simp [trace, hq, hq']
    rw [← hq] at hrest
    simpa [hq] using ih (x q) hrest

/-- If two oracles agree on every query in `t.trace x`, they produce the exact same trace. -/
theorem trace_eq_of_trace_eq {Q Ans Out : Type*} (t : QueryDT Q Ans Out) {x y : Q → Ans}
    (h : ∀ q ∈ t.trace x, x q = y q) : t.trace x = t.trace y := by
  induction t with
  | leaf _ => rfl
  | branch q k ih =>
    have hq : x q = y q := h q (by simp [trace])
    simp only [trace, hq]
    congr 1
    rw [← hq]
    apply ih (x q)
    intro q' hq'
    exact h q' (by simp [trace, hq'])

end QueryDT

/-! ## Black-Box Total Search Problems and Reductions -/

/-- A syntactic black-box total search problem (`TFNP`) where every oracle `x : Q → Ans`
admits at least one solution `s : Sol` accepted by `Verify x s`. -/
structure QueryTFNPProblem where
  -- Query type posed to the black-box oracle.
  Q : Type
  -- Answer type returned by the black-box oracle.
  Ans : Type
  -- Candidate solution type.
  Sol : Type
  -- Solution verification predicate on `(oracle, solution)`.
  Verify : (Q → Ans) → Sol → Prop
  -- Syntactic totality: every oracle admits at least one valid solution.
  total : ∀ x : Q → Ans, ∃ s : Sol, Verify x s

/-- Decision-tree solvability of `R` in depth `≤ d` (the black-box analogue of `FP`). -/
def SolvesDT (d : Nat) (R : QueryTFNPProblem) : Prop :=
  ∃ t : QueryDT R.Q R.Ans R.Sol, t.DepthLe d ∧ ∀ x, R.Verify x (t.eval x)

/-- A deterministic black-box decision-tree reduction from `R₁` to `R₂` with query-simulation
depth `≤ qd` and solution-recovery depth `≤ sd`. -/
structure QueryReduces (qd sd : Nat) (R₁ R₂ : QueryTFNPProblem) where
  -- Decision tree simulating each query `q₂ : R₂.Q` using queries to `R₁`.
  queryMap : R₂.Q → QueryDT R₁.Q R₁.Ans R₂.Ans
  -- Decision tree decoding a candidate `R₂.Sol` into `R₁.Sol` using queries to `R₁`.
  solMap : R₂.Sol → QueryDT R₁.Q R₁.Ans R₁.Sol
  -- Uniform depth bound `≤ qd` on every simulated query tree.
  queryDepth : ∀ q₂, (queryMap q₂).DepthLe qd
  -- Uniform depth bound `≤ sd` on every solution-decoding tree.
  solDepth : ∀ s₂, (solMap s₂).DepthLe sd
  -- Correctness of solution recovery on the simulated oracle.
  sound : ∀ (x₁ : R₁.Q → R₁.Ans) (s₂ : R₂.Sol),
    R₂.Verify (fun q₂ => (queryMap q₂).eval x₁) s₂ →
    R₁.Verify x₁ ((solMap s₂).eval x₁)

/-- Symmetric-depth abbreviation `QueryReduces d d R₁ R₂`. -/
abbrev QueryReducesSimple (d : Nat) (R₁ R₂ : QueryTFNPProblem) : Type :=
  QueryReduces d d R₁ R₂

namespace QueryReduces

/-- Weakening depth bounds on a query reduction. -/
def mono {qd qd' sd sd' : Nat} {R₁ R₂ : QueryTFNPProblem}
    (hq : qd ≤ qd') (hs : sd ≤ sd') (r : QueryReduces qd sd R₁ R₂) :
    QueryReduces qd' sd' R₁ R₂ where
  queryMap := r.queryMap
  solMap := r.solMap
  queryDepth q₂ := QueryDT.depthLe_mono hq (r.queryDepth q₂)
  solDepth s₂ := QueryDT.depthLe_mono hs (r.solDepth s₂)
  sound := r.sound

/-- Identity query reduction of query depth `1` and solution depth `0`. -/
def refl (R : QueryTFNPProblem) : QueryReduces 1 0 R R where
  queryMap q := .branch q .leaf
  solMap s := .leaf s
  queryDepth _ := fun _ => trivial
  solDepth _ := trivial
  sound _ _ h := h

/-- Exact transitivity of black-box query reductions: composing `(qd₁, sd₁)` with `(qd₂, sd₂)`
yields `(qd₁ * qd₂, qd₁ * sd₂ + sd₁)`. -/
def transExact {qd₁ sd₁ qd₂ sd₂ : Nat} {R₁ R₂ R₃ : QueryTFNPProblem}
    (r₁ : QueryReduces qd₁ sd₁ R₁ R₂) (r₂ : QueryReduces qd₂ sd₂ R₂ R₃) :
    QueryReduces (qd₁ * qd₂) (qd₁ * sd₂ + sd₁) R₁ R₃ where
  queryMap q₃ := (r₂.queryMap q₃).compose r₁.queryMap
  solMap s₃ := ((r₂.solMap s₃).compose r₁.queryMap).bind r₁.solMap
  queryDepth q₃ := QueryDT.compose_depthLe (r₂.queryDepth q₃) r₁.queryDepth
  solDepth s₃ :=
    QueryDT.bind_depthLe
      (QueryDT.compose_depthLe (r₂.solDepth s₃) r₁.queryDepth)
      r₁.solDepth
  sound x₁ s₃ h₃ := by
    let x₂ : R₂.Q → R₂.Ans := fun q₂ => (r₁.queryMap q₂).eval x₁
    have hx₂ : R₂.Verify x₂ ((r₂.solMap s₃).eval x₂) := by
      apply r₂.sound x₂ s₃
      simpa [x₂, QueryDT.compose_eval] using h₃
    have hx₁ : R₁.Verify x₁ ((r₁.solMap ((r₂.solMap s₃).eval x₂)).eval x₁) :=
      r₁.sound x₁ _ hx₂
    simpa [x₂, QueryDT.bind_eval, QueryDT.compose_eval] using hx₁

/-- Pure-solution transitivity when the inner reduction has `sd₁ = 0`, preserving the pure
product depth `(qd₁ * qd₂, qd₁ * sd₂)`. -/
def transPureSol {qd₁ qd₂ sd₂ : Nat} {R₁ R₂ R₃ : QueryTFNPProblem}
    (r₁ : QueryReduces qd₁ 0 R₁ R₂) (r₂ : QueryReduces qd₂ sd₂ R₂ R₃) :
    QueryReduces (qd₁ * qd₂) (qd₁ * sd₂) R₁ R₃ :=
  r₁.transExact r₂

/-- Symmetric transitivity bound for `QueryReducesSimple` when `1 ≤ d₂`. -/
def transSimple {d₁ d₂ : Nat} (hd₂ : 1 ≤ d₂) {R₁ R₂ R₃ : QueryTFNPProblem}
    (r₁ : QueryReducesSimple d₁ R₁ R₂) (r₂ : QueryReducesSimple d₂ R₂ R₃) :
    QueryReducesSimple (2 * d₁ * d₂) R₁ R₃ :=
  (r₁.transExact r₂).mono
    (by nlinarith)
    (by nlinarith)

/-- Decision-tree solvability pulls back along a `QueryReduces`: if `R₁` reduces to `R₂`
in `(qd, sd)` and `R₂` has a depth-`d₂` solver, then `R₁` has a depth-`(qd * d₂ + sd)`
solver. -/
theorem solvesDT {qd sd d₂ : Nat} {R₁ R₂ : QueryTFNPProblem}
    (r : QueryReduces qd sd R₁ R₂) (h₂ : SolvesDT d₂ R₂) :
    SolvesDT (qd * d₂ + sd) R₁ := by
  rcases h₂ with ⟨t₂, ht₂, hv₂⟩
  refine ⟨(t₂.compose r.queryMap).bind r.solMap, ?_, ?_⟩
  · exact QueryDT.bind_depthLe (QueryDT.compose_depthLe ht₂ r.queryDepth) r.solDepth
  · intro x₁
    let x₂ : R₂.Q → R₂.Ans := fun q₂ => (r.queryMap q₂).eval x₁
    have hverify₂ : R₂.Verify x₂ (t₂.eval x₂) := hv₂ x₂
    have hverify₁ := r.sound x₁ (t₂.eval x₂) hverify₂
    simpa [x₂, QueryDT.bind_eval, QueryDT.compose_eval] using hverify₁

end QueryReduces

/-- Convenience wrapper for `QueryReduces.solvesDT` matching `queryReduces_dt_le` naming. -/
theorem queryReduces_dt_le {qd sd d₂ : Nat} {R₁ R₂ : QueryTFNPProblem}
    (r : QueryReduces qd sd R₁ R₂) (h₂ : SolvesDT d₂ R₂) :
    SolvesDT (qd * d₂ + sd) R₁ :=
  r.solvesDT h₂

/-- A black-box problem family `F : Nat → QueryTFNPProblem` polylog-reduces to `G`
if for constants `c, k` and every `n`, `F n` reduces to `G M` for some
`M ≤ 2 ^ (c * (Nat.log 2 (n + 2) + 1) ^ k)` with query/solution depth
`≤ c * (Nat.log 2 (n + 2) + 1) ^ k`. -/
def PolylogReduces (F G : Nat → QueryTFNPProblem) : Prop :=
  ∃ c k : Nat, ∀ n : Nat,
    let b := c * (Nat.log 2 (n + 2) + 1) ^ k
    ∃ M : Nat, M ≤ 2 ^ b ∧ Nonempty (QueryReduces b b (F n) (G M))

/-- Constant-depth linear-size black-box family reduction: depth `≤ D` and target parameter
`M ≤ a * n + b`. -/
def ConstDepthLinearReduces (D a b : Nat) (F G : Nat → QueryTFNPProblem) : Prop :=
  ∀ n : Nat, Nonempty (QueryReduces D D (F n) (G (a * n + b)))

/-- Any `ConstDepthLinearReduces` induces a `PolylogReduces`. -/
theorem constDepthLinear_implies_polylog {D a b : Nat} {F G : Nat → QueryTFNPProblem}
    (h : ConstDepthLinearReduces D a b F G) : PolylogReduces F G := by
  refine ⟨max D (a + b + 2), 1, fun n => ?_⟩
  dsimp only
  let c := max D (a + b + 2)
  have hcD : D ≤ c := le_max_left _ _
  have hcab : a + b + 2 ≤ c := le_max_right _ _
  let logn := Nat.log 2 (n + 2) + 1
  have hlog2_pos : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos (by decide) (by omega)
  have hlog : 2 ≤ logn := by dsimp [logn]; omega
  have hD_le : D ≤ c * logn ^ 1 := by
    have h1 : 1 ≤ logn := by omega
    simpa [pow_one] using Nat.le_trans hcD (Nat.le_mul_of_pos_right c h1)
  have hpow : a * n + b ≤ 2 ^ (c * logn ^ 1) := by
    have hn_le : n + 2 ≤ 2 ^ logn := by
      have hlt : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) :=
        Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
      exact Nat.le_of_lt hlt
    have han_le : a * n + b ≤ (a + b + 1) * (n + 2) := by
      have : a * n ≤ a * (n + 2) := Nat.mul_le_mul_left a (by omega)
      nlinarith
    have hpow_c : (a + b + 1) * (n + 2) ≤ 2 ^ c * 2 ^ logn := by
      have ha : a + b + 1 ≤ 2 ^ c := by
        have h1 : c ≤ 2 ^ c := Nat.le_of_lt Nat.lt_two_pow_self
        omega
      exact Nat.mul_le_mul ha hn_le
    have hadd_le_mul : c + logn ≤ c * logn := by
      have hc2 : 2 ≤ c := by omega
      nlinarith
    calc
      a * n + b ≤ 2 ^ c * 2 ^ logn := Nat.le_trans han_le hpow_c
      _ = 2 ^ (c + logn) := (Nat.pow_add 2 c logn).symm
      _ ≤ 2 ^ (c * logn) := Nat.pow_le_pow_right (by decide) hadd_le_mul
      _ = 2 ^ (c * logn ^ 1) := by simp [pow_one]
  refine ⟨a * n + b, hpow, ?_⟩
  rcases h n with ⟨r⟩
  exact ⟨r.mono hD_le hD_le⟩

/-! ## Canonical Black-Box TFNP Problems and Choice-Free Totality -/

/-! ### `EndOfLine` (`PPAD`) and `SinkOfLine` (`PPADS`) -/

/-- Mutual directed edge predicate in the degree-`≤ 1` graph on `Fin (n + 1)` induced by
an oracle `x : Bool × Fin (n + 1) → Option (Fin (n + 1))` (`false` = `next`, `true` = `prev`). -/
def lineEdge {n : Nat} (x : Bool × Fin (n + 1) → Option (Fin (n + 1)))
    (u v : Fin (n + 1)) : Bool :=
  decide (u ≠ v ∧ x (false, u) = some v ∧ x (true, v) = some u)

/-- Verified outgoing neighbor of `u` in the induced degree-`≤ 1` line graph. -/
def lineNext {n : Nat} (x : Bool × Fin (n + 1) → Option (Fin (n + 1)))
    (u : Fin (n + 1)) : Option (Fin (n + 1)) :=
  match x (false, u) with
  | some v => if u ≠ v ∧ x (true, v) = some u then some v else none
  | none => none

/-- Verified incoming neighbor of `v` in the induced degree-`≤ 1` line graph. -/
def linePrev {n : Nat} (x : Bool × Fin (n + 1) → Option (Fin (n + 1)))
    (v : Fin (n + 1)) : Option (Fin (n + 1)) :=
  match x (true, v) with
  | some u => if u ≠ v ∧ x (false, u) = some v then some u else none
  | none => none

/-- `lineEdge x u v = true` iff `lineNext x u = some v`. -/
theorem lineEdge_iff_lineNext {n : Nat} (x : Bool × Fin (n + 1) → Option (Fin (n + 1)))
    (u v : Fin (n + 1)) : lineEdge x u v = true ↔ lineNext x u = some v := by
  simp only [lineEdge, lineNext, decide_eq_true_eq]
  cases h : x (false, u) with
  | none => simp
  | some w =>
    dsimp only
    split_ifs with hw
    · simp only [Option.some.injEq]
      constructor
      · rintro ⟨_, heq, _⟩
        exact heq
      · intro hvw; subst hvw; exact ⟨hw.1, rfl, hw.2⟩
    · simp only [iff_false]
      rintro ⟨hne, heq, hp⟩
      injection heq with hwv
      subst hwv
      exact hw ⟨hne, hp⟩

/-- `lineEdge x u v = true` iff `linePrev x v = some u`. -/
theorem lineEdge_iff_linePrev {n : Nat} (x : Bool × Fin (n + 1) → Option (Fin (n + 1)))
    (u v : Fin (n + 1)) : lineEdge x u v = true ↔ linePrev x v = some u := by
  simp only [lineEdge, linePrev, decide_eq_true_eq]
  cases h : x (true, v) with
  | none => simp
  | some w =>
    dsimp only
    split_ifs with hw
    · simp only [Option.some.injEq]
      constructor
      · rintro ⟨_, _, heq⟩
        exact heq
      · intro hwu; subst hwu; exact ⟨hw.1, hw.2, rfl⟩
    · simp only [iff_false]
      rintro ⟨hne, hn, hpu⟩
      injection hpu with hwu
      subst hwu
      exact hw ⟨hne, hn⟩

/-- Whether vertex `u` has an outgoing edge in `lineEdge x`. -/
def lineHasOut {n : Nat} (x : Bool × Fin (n + 1) → Option (Fin (n + 1)))
    (u : Fin (n + 1)) : Bool :=
  (lineNext x u).isSome

/-- Whether vertex `v` has an incoming edge in `lineEdge x`. -/
def lineHasIn {n : Nat} (x : Bool × Fin (n + 1) → Option (Fin (n + 1)))
    (v : Fin (n + 1)) : Bool :=
  (linePrev x v).isSome

/-- `lineHasOut x u = true` iff `∃ v, lineEdge x u v = true`. -/
theorem lineHasOut_iff {n : Nat} (x : Bool × Fin (n + 1) → Option (Fin (n + 1)))
    (u : Fin (n + 1)) : lineHasOut x u = true ↔ ∃ v, lineEdge x u v = true := by
  simp only [lineHasOut, lineEdge_iff_lineNext, Option.isSome_iff_exists]

/-- `lineHasIn x v = true` iff `∃ u, lineEdge x u v = true`. -/
theorem lineHasIn_iff {n : Nat} (x : Bool × Fin (n + 1) → Option (Fin (n + 1)))
    (v : Fin (n + 1)) : lineHasIn x v = true ↔ ∃ u, lineEdge x u v = true := by
  simp only [lineHasIn, lineEdge_iff_linePrev, Option.isSome_iff_exists]

/-- Total outgoing degree equals total incoming degree in any induced degree-`≤ 1` graph. -/
theorem line_sum_out_eq_sum_in {n : Nat}
    (x : Bool × Fin (n + 1) → Option (Fin (n + 1))) :
    (∑ u : Fin (n + 1), if lineHasOut x u = true then (1 : Nat) else 0) =
      (∑ v : Fin (n + 1), if lineHasIn x v = true then (1 : Nat) else 0) := by
  have hout :
      ∀ u : Fin (n + 1),
        (if lineHasOut x u = true then (1 : Nat) else 0) =
          ∑ v : Fin (n + 1), if lineEdge x u v = true then (1 : Nat) else 0 := by
    intro u
    cases h : lineNext x u with
    | none =>
      have hn : lineHasOut x u = false := by simp [lineHasOut, h]
      simp only [hn, Bool.false_eq_true, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro v _
      have he : lineEdge x u v = false := by
        cases hle : lineEdge x u v with
        | false => rfl
        | true =>
          have := (lineEdge_iff_lineNext x u v).1 hle
          rw [h] at this
          cases this
      simp [he]
    | some v₀ =>
      have hy : lineHasOut x u = true := by simp [lineHasOut, h]
      simp only [hy, ↓reduceIte]
      rw [Finset.sum_eq_single v₀]
      · have he : lineEdge x u v₀ = true := (lineEdge_iff_lineNext x u v₀).2 h
        simp [he]
      · intro v _ hne
        have he : lineEdge x u v = false := by
          cases hle : lineEdge x u v with
          | false => rfl
          | true =>
            have := (lineEdge_iff_lineNext x u v).1 hle
            rw [h] at this
            injection this with hvv
            exact False.elim (hne hvv.symm)
        simp [he]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ v₀))
  have hin :
      ∀ v : Fin (n + 1),
        (if lineHasIn x v = true then (1 : Nat) else 0) =
          ∑ u : Fin (n + 1), if lineEdge x u v = true then (1 : Nat) else 0 := by
    intro v
    cases h : linePrev x v with
    | none =>
      have hn : lineHasIn x v = false := by simp [lineHasIn, h]
      simp only [hn, Bool.false_eq_true, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro u _
      have he : lineEdge x u v = false := by
        cases hle : lineEdge x u v with
        | false => rfl
        | true =>
          have := (lineEdge_iff_linePrev x u v).1 hle
          rw [h] at this
          cases this
      simp [he]
    | some u₀ =>
      have hy : lineHasIn x v = true := by simp [lineHasIn, h]
      simp only [hy, ↓reduceIte]
      rw [Finset.sum_eq_single u₀]
      · have he : lineEdge x u₀ v = true := (lineEdge_iff_linePrev x u₀ v).2 h
        simp [he]
      · intro u _ hne
        have he : lineEdge x u v = false := by
          cases hle : lineEdge x u v with
          | false => rfl
          | true =>
            have := (lineEdge_iff_linePrev x u v).1 hle
            rw [h] at this
            injection this with huu
            exact False.elim (hne huu.symm)
        simp [he]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ u₀))
  calc
    (∑ u : Fin (n + 1), if lineHasOut x u = true then (1 : Nat) else 0)
        = ∑ u : Fin (n + 1), ∑ v : Fin (n + 1), if lineEdge x u v = true then (1 : Nat) else 0 :=
          Finset.sum_congr rfl (fun u _ => hout u)
    _ = ∑ v : Fin (n + 1), ∑ u : Fin (n + 1), if lineEdge x u v = true then (1 : Nat) else 0 :=
          Finset.sum_comm
    _ = ∑ v : Fin (n + 1), if lineHasIn x v = true then (1 : Nat) else 0 :=
          Finset.sum_congr rfl (fun v _ => (hin v).symm)

/-- Computable verifier for `SinkOfLine` (`PPADS`) on `Fin (n + 1)`: `0` is a solution if it
is not a proper source (`lineHasIn x 0 || !lineHasOut x 0`), and any `v ≠ 0` is a solution iff
it is a sink (`lineHasIn x v && !lineHasOut x v`). -/
def sinkOfLineVerify {n : Nat} (x : Bool × Fin (n + 1) → Option (Fin (n + 1)))
    (v : Fin (n + 1)) : Bool :=
  if v = 0 then lineHasIn x 0 || !lineHasOut x 0
  else lineHasIn x v && !lineHasOut x v

/-- Choice-free totality for `SinkOfLine` (`PPADS`). -/
theorem sinkOfLine_total {n : Nat} (x : Bool × Fin (n + 1) → Option (Fin (n + 1))) :
    ∃ v : Fin (n + 1), sinkOfLineVerify x v = true := by
  by_cases h0 : sinkOfLineVerify x 0 = true
  · exact ⟨0, h0⟩
  · have h0_spec : lineHasIn x 0 = false ∧ lineHasOut x 0 = true := by
      have h0f : sinkOfLineVerify x 0 = false := Bool.eq_false_iff.mpr h0
      simp only [sinkOfLineVerify, ↓reduceIte, Bool.or_eq_false_iff, Bool.not_eq_false'] at h0f
      exact h0f
    have hsum_pos :
        0 < ∑ v : Fin (n + 1), if sinkOfLineVerify x v = true then (1 : Nat) else 0 := by
      have hbal := line_sum_out_eq_sum_in x
      have hout_split :
          (∑ u : Fin (n + 1), if lineHasOut x u = true then (1 : Nat) else 0) =
            1 + ∑ u ∈ Finset.univ.erase (0 : Fin (n + 1)),
              if lineHasOut x u = true then (1 : Nat) else 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 1)))]
        simp [h0_spec.2]
      have hin_split :
          (∑ v : Fin (n + 1), if lineHasIn x v = true then (1 : Nat) else 0) =
            ∑ v ∈ Finset.univ.erase (0 : Fin (n + 1)),
              if lineHasIn x v = true then (1 : Nat) else 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 1)))]
        simp [h0_spec.1]
      have hdiff :
          1 + ∑ u ∈ Finset.univ.erase (0 : Fin (n + 1)),
              (if lineHasOut x u = true then (1 : Nat) else 0) =
            ∑ v ∈ Finset.univ.erase (0 : Fin (n + 1)),
              (if lineHasIn x v = true then (1 : Nat) else 0) := by
        rw [← hout_split, ← hin_split, hbal]
      have hle_sum :
          (∑ v ∈ Finset.univ.erase (0 : Fin (n + 1)),
              (if lineHasIn x v = true then (1 : Nat) else 0)) ≤
            ∑ v ∈ Finset.univ.erase (0 : Fin (n + 1)),
              ((if lineHasOut x v = true then (1 : Nat) else 0) +
                (if sinkOfLineVerify x v = true then (1 : Nat) else 0)) := by
        apply Finset.sum_le_sum
        intro v hv
        have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
        cases hi : lineHasIn x v <;> cases ho : lineHasOut x v <;>
          simp [sinkOfLineVerify, hv0, hi, ho]
      rw [Finset.sum_add_distrib] at hle_sum
      have hsub_le :
          1 ≤ ∑ v : Fin (n + 1), if sinkOfLineVerify x v = true then (1 : Nat) else 0 := by
        have hsub :
            ∑ v ∈ Finset.univ.erase (0 : Fin (n + 1)),
                (if sinkOfLineVerify x v = true then (1 : Nat) else 0) ≤
              ∑ v : Fin (n + 1), if sinkOfLineVerify x v = true then (1 : Nat) else 0 :=
          Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
        omega
      exact Nat.succ_le_iff.mp hsub_le
    obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hsum_pos)
    by_cases hvv : sinkOfLineVerify x v = true
    · exact ⟨v, hvv⟩
    · simp [hvv] at hv

/-- Canonical `PPADS` complete problem `SinkOfLine` (`Orphan`) on `n + 1` vertices. -/
def sinkOfLineProblem (n : Nat) : QueryTFNPProblem where
  Q := Bool × Fin (n + 1)
  Ans := Option (Fin (n + 1))
  Sol := Fin (n + 1)
  Verify x v := sinkOfLineVerify x v = true
  total := sinkOfLine_total

/-- Computable verifier for `EndOfLine` (`PPAD`) on `Fin (n + 1)`: `0` is a solution if it
is not a proper source, and any `v ≠ 0` is a solution iff its in-degree differs from its
out-degree. -/
def endOfLineVerify {n : Nat} (x : Bool × Fin (n + 1) → Option (Fin (n + 1)))
    (v : Fin (n + 1)) : Bool :=
  if v = 0 then lineHasIn x 0 || !lineHasOut x 0
  else lineHasIn x v != lineHasOut x v

/-- Every valid `SinkOfLine` solution is also a valid `EndOfLine` solution. -/
theorem endOfLineVerify_of_sinkOfLineVerify {n : Nat}
    {x : Bool × Fin (n + 1) → Option (Fin (n + 1))} {v : Fin (n + 1)}
    (h : sinkOfLineVerify x v = true) : endOfLineVerify x v = true := by
  by_cases hv : v = 0
  · subst hv; simpa [sinkOfLineVerify, endOfLineVerify] using h
  · simp only [sinkOfLineVerify, hv, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [endOfLineVerify, hv, h.1, h.2]

/-- Canonical `PPAD` complete problem `EndOfLine` on `n + 1` vertices. -/
def endOfLineProblem (n : Nat) : QueryTFNPProblem where
  Q := Bool × Fin (n + 1)
  Ans := Option (Fin (n + 1))
  Sol := Fin (n + 1)
  Verify x v := endOfLineVerify x v = true
  total x :=
    let ⟨v, hv⟩ := sinkOfLine_total x
    ⟨v, endOfLineVerify_of_sinkOfLineVerify hv⟩

/-! ### `ModPCount` (`PPA_p`) and `Lonely` (`PPA`) -/

/-- A candidate block `B : Fin p → Fin (p * m + 1)` is valid under oracle `x` iff `B` is
strictly increasing and every vertex in the image of `B` points back to `B`. -/
def validPBlock {p m : Nat}
    (x : Fin (p * m + 1) → (Fin p → Fin (p * m + 1)))
    (B : Fin p → Fin (p * m + 1)) : Bool :=
  decide ((∀ i j : Fin p, i < j → B i < B j) ∧ ∀ k : Fin p, x (B k) = B)

/-- Whether vertex `v` belongs to a mutually agreed valid `p`-block `x v`. -/
def inValidPBlock {p m : Nat}
    (x : Fin (p * m + 1) → (Fin p → Fin (p * m + 1)))
    (v : Fin (p * m + 1)) : Bool :=
  validPBlock x (x v) && decide (∃ k : Fin p, (x v) k = v)

/-- Uniqueness of valid `p`-blocks: if `B` and `B'` are valid and share a vertex, then
`B = B'`. -/
theorem validPBlock_eq_of_mem {p m : Nat}
    {x : Fin (p * m + 1) → (Fin p → Fin (p * m + 1))}
    {B B' : Fin p → Fin (p * m + 1)}
    (hB : validPBlock x B = true) (hB' : validPBlock x B' = true)
    {k k' : Fin p} (heq : B k = B' k') : B = B' := by
  simp only [validPBlock, decide_eq_true_eq] at hB hB'
  have h1 : x (B k) = B := hB.2 k
  have h2 : x (B' k') = B' := hB'.2 k'
  rw [heq] at h1
  exact h1.symm.trans h2

/-- A valid `p`-block is injective (`Fin p → Fin (p * m + 1)`). -/
theorem validPBlock_injective {p m : Nat}
    {x : Fin (p * m + 1) → (Fin p → Fin (p * m + 1))}
    {B : Fin p → Fin (p * m + 1)} (hB : validPBlock x B = true) :
    Function.Injective B := by
  simp only [validPBlock, decide_eq_true_eq] at hB
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim ((Nat.ne_of_lt (hB.1 i j hlt)) (congrArg Fin.val hij))
  · rfl
  · exact False.elim ((Nat.ne_of_gt (hB.1 j i hgt)) (congrArg Fin.val hij))

/-- Choice-free totality for `ModPCount p m` (`2 ≤ p`): a partition into `p`-blocks cannot
cover all `p * m + 1` vertices. -/
theorem modPCount_total {p m : Nat} (hp : 2 ≤ p)
    (x : Fin (p * m + 1) → (Fin p → Fin (p * m + 1))) :
    ∃ v : Fin (p * m + 1), inValidPBlock x v = false := by
  have hsum_pos :
      0 < ∑ v : Fin (p * m + 1), if inValidPBlock x v = false then (1 : Nat) else 0 := by
    by_contra hnot
    have hzero :
        (∑ v : Fin (p * m + 1), if inValidPBlock x v = false then (1 : Nat) else 0) = 0 :=
      Nat.eq_zero_of_not_pos hnot
    have hall : ∀ v : Fin (p * m + 1), inValidPBlock x v = true := by
      intro v
      have hv0 : (if inValidPBlock x v = false then (1 : Nat) else 0) = 0 :=
        (Finset.sum_eq_zero_iff.mp hzero) v (Finset.mem_univ v)
      cases hb : inValidPBlock x v with
      | true => rfl
      | false => simp [hb] at hv0
    let S : Finset (Fin p → Fin (p * m + 1)) := Finset.univ.image x
    have hdisj : (S : Set (Fin p → Fin (p * m + 1))).PairwiseDisjoint
        (fun B => Finset.univ.image B) := by
      intro B₁ hB₁_mem B₂ hB₂_mem hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      rcases Finset.mem_image.mp hw₁ with ⟨k₁, _, hk₁⟩
      rcases Finset.mem_image.mp hw₂ with ⟨k₂, _, hk₂⟩
      have hB₁ : validPBlock x B₁ = true := by
        rcases Finset.mem_image.mp hB₁_mem with ⟨v₁, _, rfl⟩
        exact ((Bool.and_eq_true _ _).mp (hall v₁)).1
      have hB₂ : validPBlock x B₂ = true := by
        rcases Finset.mem_image.mp hB₂_mem with ⟨v₂, _, rfl⟩
        exact ((Bool.and_eq_true _ _).mp (hall v₂)).1
      exact hne (validPBlock_eq_of_mem hB₁ hB₂ (hk₁.trans hk₂.symm))
    have hcover : S.biUnion (fun B => Finset.univ.image B) = Finset.univ := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      have hv := (Bool.and_eq_true _ _).mp (hall v)
      rcases decide_eq_true_eq.mp hv.2 with ⟨k, hk⟩
      exact ⟨x v, Finset.mem_image_of_mem x (Finset.mem_univ v), k, hk⟩
    have hcard_eq : Fintype.card (Fin (p * m + 1)) = S.card * p := by
      calc
        Fintype.card (Fin (p * m + 1))
            = (Finset.univ : Finset (Fin (p * m + 1))).card := rfl
        _ = (S.biUnion (fun B => Finset.univ.image B)).card := by rw [hcover]
        _ = ∑ B ∈ S, (Finset.univ.image B).card := Finset.card_biUnion hdisj
        _ = ∑ _B ∈ S, p := by
            apply Finset.sum_congr rfl
            intro B hB
            rcases Finset.mem_image.mp hB with ⟨v, _, rfl⟩
            have hBv : validPBlock x (x v) = true := ((Bool.and_eq_true _ _).mp (hall v)).1
            rw [Finset.card_image_of_injective _ (validPBlock_injective hBv)]
            simp
        _ = S.card * p := by simp [Finset.sum_const, smul_eq_mul]
    rw [Fintype.card_fin] at hcard_eq
    have hdvd : p ∣ p * m + 1 :=
      ⟨S.card, hcard_eq.trans (Nat.mul_comm S.card p)⟩
    have hdvd1 : p ∣ 1 := (Nat.dvd_add_right ⟨m, rfl⟩).mp hdvd
    exact absurd (Nat.le_of_dvd Nat.zero_lt_one hdvd1) (by omega)
  obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hsum_pos)
  cases hb : inValidPBlock x v with
  | false => exact ⟨v, hb⟩
  | true => simp [hb] at hv

/-- Canonical `PPA_p` problem `ModPCount p m` on `p * m + 1` vertices (`2 ≤ p`).
We prove totality for arbitrary `p ≥ 2` and restrict to primes in separation statements. -/
def modPCountProblem (p m : Nat) (hp : 2 ≤ p := by decide) : QueryTFNPProblem where
  Q := Fin (p * m + 1)
  Ans := Fin p → Fin (p * m + 1)
  Sol := Fin (p * m + 1)
  Verify x v := inValidPBlock x v = false
  total := modPCount_total hp

/-- Partner predicate for `Lonely` on `Fin (2 * n + 1)`: `v` is mutually paired with
`x v ≠ v` iff `x v ≠ v ∧ x (x v) = v`. -/
def lonelyPaired {n : Nat} (x : Fin (2 * n + 1) → Fin (2 * n + 1))
    (v : Fin (2 * n + 1)) : Bool :=
  decide (x v ≠ v ∧ x (x v) = v)

/-- Canonical `Fin 2`-block mapping for `Lonely` to `ModPCount 2`. -/
def lonelyToMod2BlockFn {n : Nat} (x : Fin (2 * n + 1) → Fin (2 * n + 1))
    (q : Fin (2 * n + 1)) : Fin 2 → Fin (2 * n + 1) :=
  match decide (x q ≠ q ∧ x (x q) = q) with
  | true => if q < x q then ![q, x q] else ![x q, q]
  | false => ![q, q]

/-- A mutually paired vertex in `Lonely` maps to a valid 2-block in `lonelyToMod2BlockFn`. -/
theorem lonely_paired_inValidPBlock {n : Nat}
    {x : Fin (2 * n + 1) → Fin (2 * n + 1)} {v : Fin (2 * n + 1)}
    (hmem : x v ≠ v ∧ x (x v) = v) :
    inValidPBlock (lonelyToMod2BlockFn x) v = true := by
  let y := lonelyToMod2BlockFn x
  have hmem2 : x (x v) ≠ x v ∧ x (x (x v)) = x v :=
    ⟨by rw [hmem.2]; exact hmem.1.symm, by rw [hmem.2]⟩
  have hy_v : y v = if v < x v then ![v, x v] else ![x v, v] := by
    dsimp only [y, lonelyToMod2BlockFn]
    rw [decide_eq_true hmem]
  have hy_xv : y (x v) = if x v < v then ![x v, v] else ![v, x v] := by
    dsimp only [y, lonelyToMod2BlockFn]
    rw [decide_eq_true hmem2, hmem.2]
  have hxy : y (x v) = y v := by
    rw [hy_v, hy_xv]
    by_cases h1 : v < x v
    · have h2 : ¬ (x v < v) := not_lt_of_gt h1
      simp [h1, h2]
    · have h2 : x v < v := lt_of_le_of_ne (not_lt.mp h1) hmem.1
      simp [h1, h2]
  have hvalid : validPBlock y (y v) = true := by
    simp only [validPBlock, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
      rw [hy_v]
      by_cases hlt : v < x v
      · simp [hlt]
      · have hlt2 : x v < v := lt_of_le_of_ne (not_lt.mp hlt) hmem.1
        simp [hlt, hlt2]
    · intro k
      fin_cases k
      · rw [hy_v]
        by_cases hlt : v < x v
        · simp [hlt, hy_v]
        · simp [hlt, hxy, hy_v]
      · rw [hy_v]
        by_cases hlt : v < x v
        · simp [hlt, hxy, hy_v]
        · simp [hlt, hy_v]
  have hex : ∃ k : Fin 2, y v k = v := by
    rw [hy_v]
    by_cases hlt : v < x v
    · refine ⟨0, ?_⟩; simp [hlt]
    · refine ⟨1, ?_⟩; simp [hlt]
  unfold inValidPBlock
  rw [hvalid, decide_eq_true hex]
  rfl

/-- Choice-free totality for `Lonely` on `2 * n + 1` vertices. -/
theorem lonely_total {n : Nat} (x : Fin (2 * n + 1) → Fin (2 * n + 1)) :
    ∃ v : Fin (2 * n + 1), lonelyPaired x v = false := by
  obtain ⟨v, hv⟩ := modPCount_total (p := 2) (m := n) (by decide) (lonelyToMod2BlockFn x)
  refine ⟨v, ?_⟩
  cases hlp : lonelyPaired x v with
  | false => rfl
  | true =>
    have hmem : x v ≠ v ∧ x (x v) = v := decide_eq_true_eq.mp (by simpa [lonelyPaired] using hlp)
    have hin := lonely_paired_inValidPBlock hmem
    rw [hin] at hv
    cases hv

/-- Canonical `PPA` complete problem `Lonely` on `2 * n + 1` vertices. -/
def lonelyProblem (n : Nat) : QueryTFNPProblem where
  Q := Fin (2 * n + 1)
  Ans := Fin (2 * n + 1)
  Sol := Fin (2 * n + 1)
  Verify x v := lonelyPaired x v = false
  total := lonely_total

/-! ### `Pigeon` (`PPP`), `PigeonZero`, and `WeakPigeon` (`PWPP`) -/

/-- Choice-free pigeonhole principle for `Fin m → Fin n` when `n < m`. -/
theorem pigeon_total_gen {m n : Nat} (hlt : n < m) (f : Fin m → Fin n) :
    ∃ p : Fin m × Fin m, p.1 ≠ p.2 ∧ f p.1 = f p.2 := by
  by_contra hnone
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    exact hnone ⟨(a, b), hne, hab⟩
  have hcard : (Finset.univ.image f).card = Fintype.card (Fin m) :=
    Finset.card_image_of_injective Finset.univ hinj
  have hsub : (Finset.univ.image f).card ≤ Fintype.card (Fin n) :=
    Finset.card_le_univ _
  simp only [Fintype.card_fin] at hcard hsub
  omega

/-- Canonical `PPP` complete problem `Pigeon`: find a collision in `f : Fin (n + 1) → Fin n`. -/
def pigeonProblem (n : Nat) : QueryTFNPProblem where
  Q := Fin (n + 1)
  Ans := Fin n
  Sol := Fin (n + 1) × Fin (n + 1)
  Verify f s := s.1 ≠ s.2 ∧ f s.1 = f s.2
  total := pigeon_total_gen (Nat.lt_succ_self n)

/-- Variant `PigeonZero` on `f : Fin (n + 1) → Fin (n + 1)`: find either a zero preimage
`f i = 0` or a collision `i₁ ≠ i₂ ∧ f i₁ = f i₂`. -/
def pigeonZeroProblem (n : Nat) : QueryTFNPProblem where
  Q := Fin (n + 1)
  Ans := Fin (n + 1)
  Sol := Fin (n + 1) × Fin (n + 1)
  Verify f s := (s.1 = s.2 ∧ f s.1 = 0) ∨ (s.1 ≠ s.2 ∧ f s.1 = f s.2)
  total f := by
    cases hfil : (List.finRange (n + 1)).filter (fun i => decide (f i = 0)) with
    | cons i _ =>
      have hmem : i ∈ (List.finRange (n + 1)).filter (fun i => decide (f i = 0)) := by
        rw [hfil]; exact List.mem_cons_self
      have hi : f i = 0 := decide_eq_true_eq.mp (List.mem_filter.mp hmem).2
      exact ⟨(i, i), Or.inl ⟨rfl, hi⟩⟩
    | nil =>
      have hpos : ∀ i : Fin (n + 1), 0 < (f i).val := by
        intro i
        by_contra hnot
        have h0 : f i = 0 := Fin.ext (Nat.eq_zero_of_not_pos hnot)
        have hmem : i ∈ (List.finRange (n + 1)).filter (fun i => decide (f i = 0)) :=
          List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true h0⟩
        rw [hfil] at hmem
        cases hmem
      let g : Fin (n + 1) → Fin n := fun i => ⟨(f i).val - 1, by
        have hlt := (f i).isLt
        have hp := hpos i
        omega⟩
      obtain ⟨p, hpne, hpeq⟩ := pigeon_total_gen (Nat.lt_succ_self n) g
      refine ⟨p, Or.inr ⟨hpne, Fin.ext ?_⟩⟩
      have hval : (f p.1).val - 1 = (f p.2).val - 1 := congrArg Fin.val hpeq
      have hp1 := hpos p.1
      have hp2 := hpos p.2
      omega

/-- Generalized `Pigeon` on `Fin m → Fin n` (`n < m`). -/
def pigeonGenProblem (m n : Nat) (hlt : n < m) : QueryTFNPProblem where
  Q := Fin m
  Ans := Fin n
  Sol := Fin m × Fin m
  Verify f s := s.1 ≠ s.2 ∧ f s.1 = f s.2
  total := pigeon_total_gen hlt

/-- Canonical `PWPP` problem `WeakPigeon`: find a collision in `f : Fin (2 * (n + 1)) → Fin (n + 1)`. -/
def weakPigeonProblem (n : Nat) : QueryTFNPProblem :=
  pigeonGenProblem (2 * (n + 1)) (n + 1) (by omega)

/-! ### `Iter` (`PLS`) -/

/-- Recursive sink-finder on `Fin (n + 1)` witnessing constructive totality of `Iter`. -/
def findIterSink {n : Nat} (x : Fin (n + 1) → Fin (n + 1)) (v : Fin (n + 1)) : Fin (n + 1) :=
  if v < x v then
    if x (x v) ≤ x v then v
    else findIterSink x (x v)
  else v
termination_by (n + 1) - v.val
decreasing_by
  exact Nat.sub_lt_sub_left (Nat.lt_trans ‹v < x v› (x v).isLt) ‹v < x v›

/-- Correctness of `findIterSink` whenever `v = 0 ∨ v < x v`. -/
theorem findIterSink_verify {n : Nat} (x : Fin (n + 1) → Fin (n + 1)) (v : Fin (n + 1))
    (hv : (v = 0 ∧ x 0 = 0) ∨ v < x v) :
    let s := findIterSink x v
    (s = 0 ∧ x 0 = 0) ∨ (s < x s ∧ x (x s) ≤ x s) := by
  unfold findIterSink
  split_ifs with hlt hle
  · exact Or.inr ⟨hlt, hle⟩
  · have hnext : x v < x (x v) := lt_of_not_ge hle
    exact findIterSink_verify x (x v) (Or.inr hnext)
  · rcases hv with ⟨rfl, hx0⟩ | hbad
    · exact Or.inl ⟨rfl, hx0⟩
    · exact False.elim (hlt hbad)
termination_by (n + 1) - v.val
decreasing_by
  exact Nat.sub_lt_sub_left (Nat.lt_trans hlt (x v).isLt) hlt

/-- Solution verifier for `Iter` (`PLS`): either `0` has `x 0 = 0`, or `v < x v` is a local
sink (`x (x v) ≤ x v`). -/
def iterVerify {n : Nat} (x : Fin (n + 1) → Fin (n + 1)) (v : Fin (n + 1)) : Bool :=
  decide ((v = 0 ∧ x 0 = 0) ∨ (v < x v ∧ x (x v) ≤ x v))

/-- Choice-free totality for `Iter` (`PLS`). -/
theorem iter_total {n : Nat} (x : Fin (n + 1) → Fin (n + 1)) :
    ∃ v : Fin (n + 1), iterVerify x v = true := by
  have h0 : (0 = (0 : Fin (n + 1)) ∧ x 0 = 0) ∨ (0 : Fin (n + 1)) < x 0 := by
    by_cases hx : x 0 = 0
    · exact Or.inl ⟨rfl, hx⟩
    · exact Or.inr (Fin.pos_of_ne_zero hx)
  exact ⟨findIterSink x 0, decide_eq_true_eq.mpr (findIterSink_verify x 0 h0)⟩

/-- Canonical `PLS` complete problem `Iter` (`SinkOfDAG` on total order `Fin (n + 1)`). -/
def iterProblem (n : Nat) : QueryTFNPProblem where
  Q := Fin (n + 1)
  Ans := Fin (n + 1)
  Sol := Fin (n + 1)
  Verify x v := iterVerify x v = true
  total := iter_total

/-! ## Classical O(1) Black-Box Inclusion Reductions -/

/-- `PPAD ≤ PPADS`: `EndOfLine n` reduces directly to `SinkOfLine n` in depth `(1, 0)`. -/
def ppad_reduces_to_ppads (n : Nat) :
    QueryReduces 1 0 (endOfLineProblem n) (sinkOfLineProblem n) where
  queryMap q := .branch q .leaf
  solMap s := .leaf s
  queryDepth _ := fun _ => trivial
  solDepth _ := trivial
  sound _ _ hv := endOfLineVerify_of_sinkOfLineVerify hv

/-- Helper decision tree querying `lineNext x u` in depth `≤ 2`. -/
def dtLineNext (n : Nat) (u : Fin (n + 1)) :
    QueryDT (Bool × Fin (n + 1)) (Option (Fin (n + 1))) (Option (Fin (n + 1))) :=
  .branch (false, u) fun opt =>
    match opt with
    | none => .leaf none
    | some v =>
      .branch (true, v) fun prev =>
        if u ≠ v ∧ prev = some u then .leaf (some v) else .leaf none

/-- Evaluation of `dtLineNext` equals `lineNext`. -/
@[simp]
theorem dtLineNext_eval (n : Nat) (u : Fin (n + 1))
    (x : Bool × Fin (n + 1) → Option (Fin (n + 1))) :
    (dtLineNext n u).eval x = lineNext x u := by
  simp only [dtLineNext, QueryDT.eval, lineNext]
  cases h : x (false, u) with
  | none => rfl
  | some v =>
    by_cases hw : u ≠ v ∧ x (true, v) = some u <;> simp [hw, QueryDT.eval]

/-- `dtLineNext` has depth `≤ 2`. -/
theorem dtLineNext_depthLe (n : Nat) (u : Fin (n + 1)) :
    (dtLineNext n u).DepthLe 2 := by
  intro opt
  cases opt with
  | none => trivial
  | some v =>
    intro prev
    by_cases hw : u ≠ v ∧ prev = some u <;> simp [hw, QueryDT.DepthLe]

/-- Helper decision tree querying `linePrev x v` in depth `≤ 2`. -/
def dtLinePrev (n : Nat) (v : Fin (n + 1)) :
    QueryDT (Bool × Fin (n + 1)) (Option (Fin (n + 1))) (Option (Fin (n + 1))) :=
  .branch (true, v) fun opt =>
    match opt with
    | none => .leaf none
    | some u =>
      .branch (false, u) fun nxt =>
        if u ≠ v ∧ nxt = some v then .leaf (some u) else .leaf none

/-- Evaluation of `dtLinePrev` equals `linePrev`. -/
@[simp]
theorem dtLinePrev_eval (n : Nat) (v : Fin (n + 1))
    (x : Bool × Fin (n + 1) → Option (Fin (n + 1))) :
    (dtLinePrev n v).eval x = linePrev x v := by
  simp only [dtLinePrev, QueryDT.eval, linePrev]
  cases h : x (true, v) with
  | none => rfl
  | some u =>
    by_cases hw : u ≠ v ∧ x (false, u) = some v <;> simp [hw, QueryDT.eval]

/-- `dtLinePrev` has depth `≤ 2`. -/
theorem dtLinePrev_depthLe (n : Nat) (v : Fin (n + 1)) :
    (dtLinePrev n v).DepthLe 2 := by
  intro opt
  cases opt with
  | none => trivial
  | some u =>
    intro nxt
    by_cases hw : u ≠ v ∧ nxt = some v <;> simp [hw, QueryDT.DepthLe]

/-- Query-map helper for `SinkOfLine n ≤ PigeonZero n`. -/
def ppadsToPppZeroQuery (n : Nat) (u : Fin (n + 1)) :
    QueryDT (Bool × Fin (n + 1)) (Option (Fin (n + 1))) (Fin (n + 1)) :=
  (dtLineNext n u).bind fun nxt =>
    match nxt with
    | some v => .leaf v
    | none =>
      if u = 0 then .leaf 0
      else (dtLinePrev n u).map fun prev => if prev.isSome then 0 else u

/-- Solution-map helper for `SinkOfLine n ≤ PigeonZero n`. -/
def ppadsToPppZeroSol (n : Nat) (s : Fin (n + 1) × Fin (n + 1)) :
    QueryDT (Bool × Fin (n + 1)) (Option (Fin (n + 1))) (Fin (n + 1)) :=
  if s.1 = 0 then .leaf 0
  else (dtLineNext n s.1).map fun nxt => if nxt = some 0 then 0 else s.1

/-- Closed-form target function for `SinkOfLine n ≤ PigeonZero n`. -/
def ppadsToPppZeroFn {n : Nat} (x : Bool × Fin (n + 1) → Option (Fin (n + 1)))
    (u : Fin (n + 1)) : Fin (n + 1) :=
  match lineNext x u with
  | some v => v
  | none => if u = 0 then 0 else if lineHasIn x u then 0 else u

/-- Evaluation of `ppadsToPppZeroQuery` equals `ppadsToPppZeroFn`. -/
theorem ppadsToPppZeroQuery_eval {n : Nat}
    (x : Bool × Fin (n + 1) → Option (Fin (n + 1))) (u : Fin (n + 1)) :
    (ppadsToPppZeroQuery n u).eval x = ppadsToPppZeroFn x u := by
  simp only [ppadsToPppZeroQuery, QueryDT.bind_eval, dtLineNext_eval, ppadsToPppZeroFn]
  cases lineNext x u with
  | some _ => rfl
  | none =>
    by_cases hu : u = 0
    · simp [hu, QueryDT.eval]
    · simp [hu, QueryDT.map_eval, dtLinePrev_eval, lineHasIn]; rfl

/-- `PPADS ≤ PigeonZero`: `SinkOfLine n` reduces to `PigeonZero n` in depth `(4, 2)`. -/
def ppads_reduces_to_ppp_zero (n : Nat) :
    QueryReduces 4 2 (sinkOfLineProblem n) (pigeonZeroProblem n) where
  queryMap := ppadsToPppZeroQuery n
  solMap := ppadsToPppZeroSol n
  queryDepth (u : Fin (n + 1)) := by
    unfold ppadsToPppZeroQuery
    apply QueryDT.bind_depthLe (d₁ := 2) (d₂ := 2) (dtLineNext_depthLe n u)
    intro opt
    cases opt with
    | some _ => trivial
    | none =>
      by_cases hu : u = 0
      · simp [hu, QueryDT.DepthLe]
      · simp only [hu, ↓reduceIte]
        exact QueryDT.map_depthLe _ (dtLinePrev_depthLe n u)
  solDepth (s : Fin (n + 1) × Fin (n + 1)) := by
    unfold ppadsToPppZeroSol
    by_cases hs : s.1 = 0
    · simp [hs, QueryDT.DepthLe]
    · simp only [hs, ↓reduceIte]
      exact QueryDT.map_depthLe _ (dtLineNext_depthLe n s.1)
  sound (x : Bool × Fin (n + 1) → Option (Fin (n + 1))) (s : Fin (n + 1) × Fin (n + 1)) hs := by
    dsimp only [sinkOfLineProblem, pigeonZeroProblem] at hs ⊢
    let g := ppadsToPppZeroFn x
    have hzero_case : ∀ u : Fin (n + 1), g u = 0 →
        sinkOfLineVerify x (if u = 0 then 0 else if lineNext x u = some 0 then 0 else u) = true := by
      intro u hgu
      dsimp only [g, ppadsToPppZeroFn] at hgu
      by_cases hu : u = 0
      · subst hu
        cases hn : lineNext x 0 with
        | none =>
          have hno : lineHasOut x 0 = false := by simp [lineHasOut, hn]
          simp [sinkOfLineVerify, hno]
        | some v =>
          rw [hn] at hgu
          have he : lineEdge x 0 v = true := (lineEdge_iff_lineNext x 0 v).2 hn
          simp only [lineEdge, decide_eq_true_eq] at he
          exact False.elim (he.1 hgu.symm)
      · cases hn : lineNext x u with
        | some v =>
          rw [hn] at hgu
          subst hgu
          have hin0 : lineHasIn x 0 = true := by
            rw [lineHasIn_iff]
            exact ⟨u, (lineEdge_iff_lineNext x u 0).2 hn⟩
          simp [hu, sinkOfLineVerify, hin0]
        | none =>
          rw [hn] at hgu
          dsimp only at hgu
          split_ifs at hgu with hu_eq hin_t
          · exact False.elim (hu hu_eq)
          · have hno : lineHasOut x u = false := by simp [lineHasOut, hn]
            simp [hu, sinkOfLineVerify, hin_t, hno]
          · exact False.elim (hu hgu)
    have hsim_pt : ∀ u, (ppadsToPppZeroQuery n u).eval x = g u :=
      ppadsToPppZeroQuery_eval x
    simp only [hsim_pt] at hs
    have hsol :
        (ppadsToPppZeroSol n s).eval x =
          (if s.1 = 0 then 0 else if lineNext x s.1 = some 0 then 0 else s.1) := by
      unfold ppadsToPppZeroSol
      by_cases h0 : s.1 = 0
      · simp [h0, QueryDT.eval]
      · simp [h0, QueryDT.map_eval, dtLineNext_eval]
    change sinkOfLineVerify x ((ppadsToPppZeroSol n s).eval x) = true
    rw [hsol]
    rcases hs with ⟨_, hs1⟩ | ⟨hne, hs12⟩
    · exact hzero_case s.1 hs1
    · change g s.1 = g s.2 at hs12
      by_cases hg0 : g s.1 = 0
      · exact hzero_case s.1 hg0
      · exfalso
        have h_next_or_iso :
            ∀ u, g u ≠ 0 → lineNext x u = some (g u) ∨ (u ≠ 0 ∧ g u = u ∧ lineHasIn x u = false) := by
          intro u hgu
          cases hn : lineNext x u with
          | some v =>
            have hgv : g u = v := by dsimp only [g, ppadsToPppZeroFn]; rw [hn]
            exact Or.inl (congrArg some hgv.symm)
          | none =>
            by_cases hu0 : u = 0
            · have hgu0 : g u = 0 := by
                dsimp only [g, ppadsToPppZeroFn]; rw [hn]; simp [hu0]
              exact False.elim (hgu hgu0)
            · by_cases hiu : lineHasIn x u = true
              · have hgu0 : g u = 0 := by
                  dsimp only [g, ppadsToPppZeroFn]; rw [hn]; simp [hu0, hiu]
                exact False.elim (hgu hgu0)
              · have hinf : lineHasIn x u = false := Bool.eq_false_iff.mpr hiu
                have hgu_eq : g u = u := by
                  dsimp only [g, ppadsToPppZeroFn]; rw [hn]; simp [hu0, hinf]
                exact Or.inr ⟨hu0, hgu_eq, hinf⟩
        have hg2 : g s.2 ≠ 0 := by rw [← hs12]; exact hg0
        rcases h_next_or_iso s.1 hg0 with h1n | ⟨_, hg1s, hi1⟩ <;>
          rcases h_next_or_iso s.2 hg2 with h2n | ⟨_, hg2s, hi2⟩
        · have he1 : lineEdge x s.1 (g s.1) = true := (lineEdge_iff_lineNext x _ _).2 h1n
          have he2 : lineEdge x s.2 (g s.2) = true := (lineEdge_iff_lineNext x _ _).2 h2n
          rw [← hs12] at he2
          have hp1 := (lineEdge_iff_linePrev x s.1 (g s.1)).1 he1
          have hp2 := (lineEdge_iff_linePrev x s.2 (g s.1)).1 he2
          rw [hp1] at hp2
          injection hp2 with heqs
          exact hne heqs
        · have hin : lineHasIn x (g s.1) = true := by
            rw [lineHasIn_iff]; exact ⟨s.1, (lineEdge_iff_lineNext x _ _).2 h1n⟩
          rw [hs12, hg2s, hi2] at hin
          cases hin
        · have hin : lineHasIn x (g s.2) = true := by
            rw [lineHasIn_iff]; exact ⟨s.2, (lineEdge_iff_lineNext x _ _).2 h2n⟩
          rw [← hs12, hg1s, hi1] at hin
          cases hin
        · rw [hg1s, hg2s] at hs12
          exact hne hs12

/-- Query-map helper for `PigeonZero n ≤ Pigeon n`. -/
def pigeonZeroToPigeonQuery (n : Nat) (hn : 1 ≤ n) (i : Fin (n + 1)) :
    QueryDT (Fin (n + 1)) (Fin (n + 1)) (Fin n) :=
  .branch i fun a =>
    if _h0 : a.val = 0 then .leaf ⟨0, hn⟩
    else .leaf ⟨a.val - 1, by omega⟩

/-- Solution-map helper for `PigeonZero n ≤ Pigeon n`. -/
def pigeonZeroToPigeonSol (n : Nat) (p : Fin (n + 1) × Fin (n + 1)) :
    QueryDT (Fin (n + 1)) (Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) :=
  .branch p.1 fun a₁ =>
    if a₁ = 0 then .leaf (p.1, p.1)
    else .branch p.2 fun a₂ =>
      if a₂ = 0 then .leaf (p.2, p.2)
      else .leaf (p.1, p.2)

/-- `PigeonZero n` reduces to `Pigeon n` in depth `(1, 2)` whenever `1 ≤ n`. -/
def pigeonZero_reduces_to_pigeon (n : Nat) (hn : 1 ≤ n) :
    QueryReduces 1 2 (pigeonZeroProblem n) (pigeonProblem n) where
  queryMap := pigeonZeroToPigeonQuery n hn
  solMap := pigeonZeroToPigeonSol n
  queryDepth _ := fun a => by
    dsimp only [pigeonZeroToPigeonQuery]
    split_ifs <;> trivial
  solDepth (_p : Fin (n + 1) × Fin (n + 1)) := fun a₁ => by
    dsimp only [pigeonZeroToPigeonSol]
    split_ifs
    · trivial
    · intro a₂; dsimp only; split_ifs <;> trivial
  sound (f : Fin (n + 1) → Fin (n + 1)) (p : Fin (n + 1) × Fin (n + 1)) hp := by
    dsimp only [pigeonZeroProblem, pigeonProblem] at hp ⊢
    have hq : ∀ i : Fin (n + 1),
        (pigeonZeroToPigeonQuery n hn i).eval f =
        (if (f i).val = 0 then ⟨0, hn⟩ else ⟨(f i).val - 1, by omega⟩) := by
      intro i
      unfold pigeonZeroToPigeonQuery
      dsimp only [QueryDT.eval]
      split_ifs <;> rfl
    rcases hp with ⟨hpne, hpeq⟩
    simp only [hq] at hpeq
    by_cases h1 : f p.1 = 0
    · simp only [pigeonZeroToPigeonSol, QueryDT.eval, h1, ↓reduceIte]
      exact Or.inl ⟨trivial, trivial⟩
    · by_cases h2 : f p.2 = 0
      · simp only [pigeonZeroToPigeonSol, QueryDT.eval, h1, h2, ↓reduceIte]
        exact Or.inl ⟨trivial, trivial⟩
      · have hv1 : (f p.1).val ≠ 0 := fun hz => h1 (Fin.ext hz)
        have hv2 : (f p.2).val ≠ 0 := fun hz => h2 (Fin.ext hz)
        simp only [hv1, hv2, ↓reduceIte] at hpeq
        have hval : (f p.1).val - 1 = (f p.2).val - 1 := congrArg Fin.val hpeq
        simp only [pigeonZeroToPigeonSol, QueryDT.eval, h1, h2, ↓reduceIte]
        exact Or.inr ⟨hpne, Fin.ext (by omega)⟩

/-- `Pigeon n` reduces to `PigeonZero n` in depth `(1, 0)`. -/
def pigeon_reduces_to_pigeonZero (n : Nat) :
    QueryReduces 1 0 (pigeonProblem n) (pigeonZeroProblem n) where
  queryMap (i : Fin (n + 1)) := .branch i fun a => .leaf ⟨a.val + 1, by omega⟩
  solMap (p : Fin (n + 1) × Fin (n + 1)) := .leaf p
  queryDepth _ := fun _ => trivial
  solDepth _ := trivial
  sound (f : Fin (n + 1) → Fin n) (p : Fin (n + 1) × Fin (n + 1)) hp := by
    dsimp only [pigeonProblem, pigeonZeroProblem] at hp ⊢
    rcases hp with ⟨_, h0⟩ | ⟨hpne, hpeq⟩
    · simp [QueryDT.eval] at h0
    · simp only [QueryDT.eval] at hpeq
      exact ⟨hpne, Fin.ext (Nat.succ.inj (congrArg Fin.val hpeq))⟩

/-- `PPADS ≤ PPP`: `SinkOfLine n` reduces to `Pigeon n` in depth `(4, 10)` for `1 ≤ n`. -/
def ppads_reduces_to_ppp (n : Nat) (hn : 1 ≤ n) :
    QueryReduces 4 10 (sinkOfLineProblem n) (pigeonProblem n) :=
  (ppads_reduces_to_ppp_zero n).transExact (pigeonZero_reduces_to_pigeon n hn)

/-- `PPAD ≤ PPP`: `EndOfLine n` reduces to `Pigeon n` in depth `(4, 10)` for `1 ≤ n`. -/
def ppad_reduces_to_ppp (n : Nat) (hn : 1 ≤ n) :
    QueryReduces 4 10 (endOfLineProblem n) (pigeonProblem n) :=
  (ppad_reduces_to_ppads n).transPureSol (ppads_reduces_to_ppp n hn)

/-- `PWPP ≤ PPP`: `WeakPigeon n` (`2*(n+1) → n+1`) reduces to `Pigeon (n + 1)` in depth
`(1, 0)`. -/
def pwpp_reduces_to_ppp (n : Nat) :
    QueryReduces 1 0 (weakPigeonProblem n) (pigeonProblem (n + 1)) where
  queryMap (i : Fin (n + 2)) := .branch ⟨i.val, by omega⟩ .leaf
  solMap (p : Fin (n + 2) × Fin (n + 2)) := .leaf (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩)
  queryDepth _ := fun _ => trivial
  solDepth _ := trivial
  sound (_f : Fin (2 * (n + 1)) → Fin (n + 1)) (p : Fin (n + 2) × Fin (n + 2)) hp := by
    dsimp only [weakPigeonProblem, pigeonGenProblem, pigeonProblem] at hp ⊢
    rcases hp with ⟨hpne, hpeq⟩
    dsimp only [QueryDT.eval]
    exact ⟨fun heq =>
      hpne (Fin.ext (congrArg (Fin.val : Fin (2 * (n + 1)) → Nat) heq)), hpeq⟩

/-- Port-to-vertex projection for the `EndOfLine n ≤ Lonely n` reduction on `Fin (2 * n + 1)`.
Port `0` is `(0, out)`; `2 * k + 1` is `(k + 1, in)`; `2 * k + 2` is `(k + 1, out)`. -/
def portVertex (n : Nat) (p : Fin (2 * n + 1)) : Fin (n + 1) :=
  if p.val = 0 then 0
  else ⟨(p.val + 1) / 2, by omega⟩

/-- Construct the outgoing port of vertex `v` (`0` for `v = 0`, `2 * v` for `v ≥ 1`). -/
def outPort (n : Nat) (v : Fin (n + 1)) : Fin (2 * n + 1) :=
  ⟨2 * v.val, by omega⟩

/-- Construct the incoming port of non-zero vertex `v` (`2 * v - 1`). -/
def inPort (n : Nat) (v : Fin (n + 1)) (hv : v ≠ 0) : Fin (2 * n + 1) :=
  ⟨2 * v.val - 1, by
    have hpos : 0 < v.val := Fin.pos_of_ne_zero hv
    omega⟩

/-- Projection recovers `u` from `outPort n u`. -/
theorem portVertex_outPort (n : Nat) (u : Fin (n + 1)) :
    portVertex n (outPort n u) = u := by
  apply Fin.ext
  unfold portVertex outPort
  split_ifs with h
  · dsimp only at h; simp only [Fin.val_zero]; omega
  · dsimp only; omega

/-- Projection recovers `v` from `inPort n v hv`. -/
theorem portVertex_inPort (n : Nat) (v : Fin (n + 1)) (hv : v ≠ 0) :
    portVertex n (inPort n v hv) = v := by
  have hpos : 0 < v.val := Fin.pos_of_ne_zero hv
  apply Fin.ext
  unfold portVertex inPort
  split_ifs with h
  · dsimp only at h; simp only [Fin.val_zero]; omega
  · dsimp only; omega

/-- Non-zero incoming ports have positive index. -/
theorem inPort_val_nz (n : Nat) (v : Fin (n + 1)) (hv : v ≠ 0) :
    (inPort n v hv).val ≠ 0 := by
  have hpos : 0 < v.val := Fin.pos_of_ne_zero hv
  simp [inPort]; omega

/-- Incoming ports have odd index. -/
theorem inPort_val_odd (n : Nat) (v : Fin (n + 1)) (hv : v ≠ 0) :
    (inPort n v hv).val % 2 = 1 := by
  have hpos : 0 < v.val := Fin.pos_of_ne_zero hv
  simp [inPort]; omega

/-- Outgoing ports of non-zero vertices have positive even index. -/
theorem outPort_val_nz (n : Nat) (v : Fin (n + 1)) (hv : v ≠ 0) :
    (outPort n v).val ≠ 0 := by
  have hpos : 0 < v.val := Fin.pos_of_ne_zero hv
  simp [outPort]; omega

/-- Outgoing ports have even index. -/
theorem outPort_val_even (n : Nat) (v : Fin (n + 1)) :
    (outPort n v).val % 2 ≠ 1 := by
  simp [outPort]

/-- Query-map helper for `EndOfLine n ≤ Lonely n` at port `p : Fin (2 * n + 1)`. -/
def eolToLonelyPortDT (n : Nat) (p : Fin (2 * n + 1)) :
    QueryDT (Bool × Fin (n + 1)) (Option (Fin (n + 1))) (Fin (2 * n + 1)) :=
  if _hp0 : p.val = 0 then
    (dtLineNext n 0).map fun opt =>
      match opt with
      | some v => if hv0 : v = 0 then p else inPort n v hv0
      | none => p
  else if _hpodd : p.val % 2 = 1 then
    let v : Fin (n + 1) := portVertex n p
    (dtLinePrev n v).bind fun prev =>
      match prev with
      | some u => .leaf (outPort n u)
      | none =>
        (dtLineNext n v).map fun nxt =>
          if nxt.isSome then p else outPort n v
  else
    let v : Fin (n + 1) := portVertex n p
    (dtLineNext n v).bind fun nxt =>
      match nxt with
      | some w => .leaf (if hw0 : w = 0 then p else inPort n w hw0)
      | none =>
        (dtLinePrev n v).map fun prev =>
          if prev.isSome then p
          else if hv0 : v = 0 then p else inPort n v hv0

/-- `eolToLonelyPortDT` has depth `≤ 4`. -/
theorem eolToLonelyPortDT_depthLe (n : Nat) (p : Fin (2 * n + 1)) :
    (eolToLonelyPortDT n p).DepthLe 4 := by
  unfold eolToLonelyPortDT
  split_ifs
  · exact QueryDT.depthLe_mono (by decide) (QueryDT.map_depthLe _ (dtLineNext_depthLe n 0))
  · apply QueryDT.bind_depthLe (d₁ := 2) (d₂ := 2) (dtLinePrev_depthLe n (portVertex n p))
    intro opt
    cases opt with
    | some _ => trivial
    | none => exact QueryDT.map_depthLe _ (dtLineNext_depthLe n (portVertex n p))
  · apply QueryDT.bind_depthLe (d₁ := 2) (d₂ := 2) (dtLineNext_depthLe n (portVertex n p))
    intro opt
    cases opt with
    | some _ => trivial
    | none => exact QueryDT.map_depthLe _ (dtLinePrev_depthLe n (portVertex n p))

/-- Closed-form specification of `eolToLonelyPortDT.eval x p`. -/
def eolToLonelyFn {n : Nat} (x : Bool × Fin (n + 1) → Option (Fin (n + 1)))
    (p : Fin (2 * n + 1)) : Fin (2 * n + 1) :=
  if p.val = 0 then
    match lineNext x 0 with
    | some v => if hv0 : v = 0 then p else inPort n v hv0
    | none => p
  else if p.val % 2 = 1 then
    let v := portVertex n p
    match linePrev x v with
    | some u => outPort n u
    | none => if lineHasOut x v then p else outPort n v
  else
    let v := portVertex n p
    match lineNext x v with
    | some w => if hw0 : w = 0 then p else inPort n w hw0
    | none =>
      if lineHasIn x v then p
      else if hv0 : v = 0 then p else inPort n v hv0

/-- `eolToLonelyPortDT` evaluates to `eolToLonelyFn`. -/
theorem eolToLonelyPortDT_eval (n : Nat) (p : Fin (2 * n + 1))
    (x : Bool × Fin (n + 1) → Option (Fin (n + 1))) :
    (eolToLonelyPortDT n p).eval x = eolToLonelyFn x p := by
  unfold eolToLonelyPortDT eolToLonelyFn
  split_ifs with hp0 hpodd
  · simp [QueryDT.map_eval, dtLineNext_eval]
  · simp only [QueryDT.bind_eval, dtLinePrev_eval]
    cases linePrev x (portVertex n p)
    · simp [QueryDT.map_eval, dtLineNext_eval, lineHasOut]; rfl
    · rfl
  · simp only [QueryDT.bind_eval, dtLineNext_eval]
    cases lineNext x (portVertex n p)
    · simp [QueryDT.map_eval, dtLinePrev_eval, lineHasIn]; rfl
    · rfl

/-- Solution-map helper for `EndOfLine n ≤ Lonely n`. -/
def eolToLonelySol (n : Nat) (p : Fin (2 * n + 1)) :
    QueryDT (Bool × Fin (n + 1)) (Option (Fin (n + 1))) (Fin (n + 1)) :=
  let v := portVertex n p
  (dtLineNext n v).map fun nxt => if nxt = some 0 then 0 else v

/-- `PPAD ≤ PPA`: `EndOfLine n` reduces to `Lonely n` in depth `(4, 2)`. -/
def ppad_reduces_to_ppa (n : Nat) :
    QueryReduces 4 2 (endOfLineProblem n) (lonelyProblem n) where
  queryMap := eolToLonelyPortDT n
  solMap := eolToLonelySol n
  queryDepth := eolToLonelyPortDT_depthLe n
  solDepth (p : Fin (2 * n + 1)) :=
    QueryDT.map_depthLe _ (dtLineNext_depthLe n (portVertex n p))
  sound (x : Bool × Fin (n + 1) → Option (Fin (n + 1))) (p : Fin (2 * n + 1)) hp := by
    dsimp only [endOfLineProblem, lonelyProblem] at hp ⊢
    let y := eolToLonelyFn x
    have hy_eval : (fun q : Fin (2 * n + 1) => (eolToLonelyPortDT n q).eval x) = y := by
      funext q; exact eolToLonelyPortDT_eval n q x
    rw [hy_eval] at hp
    have hnot : ¬ (y p ≠ p ∧ y (y p) = p) := by
      simpa [lonelyPaired, decide_eq_true_eq] using hp
    have hsol :
        (eolToLonelySol n p).eval x =
          (if lineNext x (portVertex n p) = some 0 then 0 else portVertex n p) := by
      simp [eolToLonelySol, QueryDT.map_eval, dtLineNext_eval]
    change endOfLineVerify x _ = true
    rw [hsol]
    by_cases hp0 : p.val = 0
    · have hv0 : portVertex n p = 0 := by simp [portVertex, hp0]
      rw [hv0]
      cases hn0 : lineNext x 0 with
      | none =>
        have hno : lineHasOut x 0 = false := by simp [lineHasOut, hn0]
        simp [endOfLineVerify, hno]
      | some w =>
        exfalso
        have hne0 : w ≠ 0 := by
          have he := (lineEdge_iff_lineNext x 0 w).2 hn0
          simp only [lineEdge, decide_eq_true_eq] at he
          exact he.1.symm
        have hyp : y p = inPort n w hne0 := by simp [y, eolToLonelyFn, hp0, hn0, hne0]
        have hy_odd := inPort_val_odd n w hne0
        have hy_nz := inPort_val_nz n w hne0
        have hpv := portVertex_inPort n w hne0
        have hprw : linePrev x w = some 0 :=
          (lineEdge_iff_linePrev x 0 w).1 ((lineEdge_iff_lineNext x 0 w).2 hn0)
        have hyyp : y (y p) = outPort n 0 := by
          rw [hyp]
          simp [y, eolToLonelyFn, hy_nz, hy_odd, hpv, hprw]
        have h_out0 : outPort n 0 = p := Fin.ext (by simp [outPort, hp0])
        have hne_p : y p ≠ p := by rw [hyp]; exact fun heq => hy_nz (by rw [heq, hp0])
        exact hnot ⟨hne_p, by rw [hyyp, h_out0]⟩
    · have hv_nz : portVertex n p ≠ 0 := by
        intro hzero
        have : (portVertex n p).val = 0 := congrArg Fin.val hzero
        simp [portVertex, hp0] at this
        omega
      by_cases hln0 : lineNext x (portVertex n p) = some 0
      · have hin0 : lineHasIn x 0 = true := by
          rw [lineHasIn_iff]; exact ⟨portVertex n p, (lineEdge_iff_lineNext x _ _).2 hln0⟩
        simp [hln0, endOfLineVerify, hin0]
      · simp only [hln0, ↓reduceIte, endOfLineVerify, hv_nz]
        by_cases hpodd : p.val % 2 = 1
        · let v := portVertex n p
          have hpin : p = inPort n v hv_nz := Fin.ext (by
            simp only [v, portVertex, hp0, ↓reduceIte, inPort]; omega)
          cases hlp : linePrev x v with
          | some u =>
            exfalso
            have hyp : y p = outPort n u := by simp [y, eolToLonelyFn, hp0, hpodd, hlp, v]
            have hne_p : y p ≠ p := by
              rw [hyp]
              intro heq
              have hval := congrArg Fin.val heq
              simp [outPort] at hval
              omega
            have heuv : lineEdge x u v = true := (lineEdge_iff_linePrev x u v).2 hlp
            have hnuv : lineNext x u = some v := (lineEdge_iff_lineNext x u v).1 heuv
            have hyyp : y (y p) = inPort n v hv_nz := by
              rw [hyp]
              by_cases hu0 : u = 0
              · subst hu0
                have h00 : (outPort n 0).val = 0 := by simp [outPort]
                simp only [y, eolToLonelyFn, h00, ↓reduceIte, hnuv]
                split_ifs with hv0
                · exact False.elim (hv_nz hv0)
                · rfl
              · have hunz := outPort_val_nz n u hu0
                have huev := outPort_val_even n u
                have hpu := portVertex_outPort n u
                simp only [y, eolToLonelyFn, hunz, huev, hpu, hnuv, ↓reduceIte]
                split_ifs with hw0
                · exact False.elim (hv_nz hw0)
                · rfl
            exact hnot ⟨hne_p, by rw [hyyp, ← hpin]⟩
          | none =>
            have hi_f : lineHasIn x v = false := by simp [lineHasIn, hlp]
            cases ho : lineHasOut x v with
            | true => simp [v, hi_f]
            | false =>
              exfalso
              have hno_n : lineNext x v = none := by
                cases hnx : lineNext x v with
                | none => rfl
                | some _ => simp [lineHasOut, hnx] at ho
              have hyp : y p = outPort n v := by simp [y, eolToLonelyFn, hp0, hpodd, hlp, ho, v]
              have hv_out_nz := outPort_val_nz n v hv_nz
              have hv_out_ev := outPort_val_even n v
              have hne_p : y p ≠ p := by
                rw [hyp]; intro heq
                have := congrArg Fin.val heq; simp [outPort] at this; omega
              have hpv_out := portVertex_outPort n v
              have hyyp : y (y p) = inPort n v hv_nz := by
                rw [hyp]
                simp only [y, eolToLonelyFn, hv_out_nz, hv_out_ev, hpv_out, hno_n, hi_f,
                  Bool.false_eq_true, ↓reduceIte]
                split_ifs with hv0
                · exact False.elim (hv_nz hv0)
                · rfl
              exact hnot ⟨hne_p, by rw [hyyp, ← hpin]⟩
        · let v := portVertex n p
          have hpout : p = outPort n v := Fin.ext (by
            simp only [v, portVertex, hp0, ↓reduceIte, outPort]; omega)
          cases hn : lineNext x v with
          | some w =>
            have hw0 : w ≠ 0 := by intro hwz; rw [hwz] at hn; exact hln0 hn
            exfalso
            have hyp : y p = inPort n w hw0 := by
              simp [y, eolToLonelyFn, hp0, hpodd, hn, hw0, v]
            have hwnz := inPort_val_nz n w hw0
            have hwodd := inPort_val_odd n w hw0
            have hne_p : y p ≠ p := by
              rw [hyp]; intro heq
              have := congrArg Fin.val heq; simp [inPort] at this; omega
            have hpw := portVertex_inPort n w hw0
            have hpw_prev : linePrev x w = some v :=
              (lineEdge_iff_linePrev x v w).1 ((lineEdge_iff_lineNext x v w).2 hn)
            have hyyp : y (y p) = outPort n v := by
              rw [hyp]
              simp [y, eolToLonelyFn, hwnz, hwodd, hpw, hpw_prev]
            exact hnot ⟨hne_p, by rw [hyyp, ← hpout]⟩
          | none =>
            have ho_f : lineHasOut x v = false := by simp [lineHasOut, hn]
            cases hi : lineHasIn x v with
            | true => simp [v, ho_f]
            | false =>
              exfalso
              have hp_prev_n : linePrev x v = none := by
                cases hpr : linePrev x v with
                | none => rfl
                | some _ => simp [lineHasIn, hpr] at hi
              have hyp : y p = inPort n v hv_nz := by
                simp [y, eolToLonelyFn, hp0, hpodd, hn, hi, hv_nz, v]
              have hvnz := inPort_val_nz n v hv_nz
              have hvodd := inPort_val_odd n v hv_nz
              have hne_p : y p ≠ p := by
                rw [hyp]; intro heq
                have := congrArg Fin.val heq; simp [inPort] at this; omega
              have hpv_in := portVertex_inPort n v hv_nz
              have hyyp : y (y p) = outPort n v := by
                rw [hyp]
                simp [y, eolToLonelyFn, hvnz, hvodd, hpv_in, hp_prev_n, ho_f]
              exact hnot ⟨hne_p, by rw [hyyp, ← hpout]⟩

/-- Query-map helper for `Lonely n ≤ ModPCount 2 n`. -/
def lonelyToMod2BlockDT (n : Nat) (q : Fin (2 * n + 1)) :
    QueryDT (Fin (2 * n + 1)) (Fin (2 * n + 1)) (Fin 2 → Fin (2 * n + 1)) :=
  .branch q fun u =>
    if u = q then .leaf ![q, q]
    else
      .branch u fun w =>
        if w = q then
          if q < u then .leaf ![q, u] else .leaf ![u, q]
        else .leaf ![q, q]

/-- Evaluation of `lonelyToMod2BlockDT` equals `lonelyToMod2BlockFn`. -/
theorem lonelyToMod2BlockDT_eval (n : Nat) (q : Fin (2 * n + 1))
    (x : Fin (2 * n + 1) → Fin (2 * n + 1)) :
    (lonelyToMod2BlockDT n q).eval x = lonelyToMod2BlockFn x q := by
  unfold lonelyToMod2BlockDT lonelyToMod2BlockFn
  by_cases h1 : x q = q
  · have hn : ¬ (x q ≠ q ∧ x (x q) = q) := fun h => h.1 h1
    rw [decide_eq_false hn]
    simp [QueryDT.eval, h1]
  · by_cases h2 : x (x q) = q
    · have hy : x q ≠ q ∧ x (x q) = q := ⟨h1, h2⟩
      rw [decide_eq_true hy]
      by_cases hlt : q < x q <;> simp [QueryDT.eval, h1, h2, hlt]
    · have hn : ¬ (x q ≠ q ∧ x (x q) = q) := fun h => h2 h.2
      rw [decide_eq_false hn]
      simp [QueryDT.eval, h1, h2]

/-- `lonelyToMod2BlockDT` has depth `≤ 2`. -/
theorem lonelyToMod2BlockDT_depthLe (n : Nat) (q : Fin (2 * n + 1)) :
    (lonelyToMod2BlockDT n q).DepthLe 2 := by
  intro u
  dsimp only [lonelyToMod2BlockDT]
  by_cases hu : u = q
  · simp [hu, QueryDT.DepthLe]
  · simp only [hu, ↓reduceIte]
    intro w
    dsimp only
    split_ifs <;> trivial

/-- `Lonely n ≤ ModPCount 2 n` (`PPA ≤ PPA_2`) in depth `(2, 0)`. -/
def lonely_reduces_to_mod2Count (n : Nat) :
    QueryReduces 2 0 (lonelyProblem n) (modPCountProblem 2 n) where
  queryMap := lonelyToMod2BlockDT n
  solMap v := .leaf v
  queryDepth := lonelyToMod2BlockDT_depthLe n
  solDepth _ := trivial
  sound x (v : Fin (2 * n + 1)) hv := by
    dsimp only [lonelyProblem, modPCountProblem] at x hv ⊢
    change lonelyPaired x v = false
    let y := lonelyToMod2BlockFn x
    have hy_eval : (fun q : Fin (2 * n + 1) => (lonelyToMod2BlockDT n q).eval x) = y := by
      funext q; exact lonelyToMod2BlockDT_eval n q x
    rw [hy_eval] at hv
    cases hlp : lonelyPaired x v with
    | false => rfl
    | true =>
      exfalso
      have hmem : x v ≠ v ∧ x (x v) = v :=
        decide_eq_true_eq.mp (by simpa [lonelyPaired] using hlp)
      have hin := lonely_paired_inValidPBlock hmem
      change inValidPBlock y v = false at hv
      rw [hin] at hv
      cases hv

/-- Query-map helper for `ModPCount 2 n ≤ Lonely n`. -/
def mod2ToLonelyQuery (n : Nat) (v : Fin (2 * n + 1)) :
    QueryDT (Fin (2 * n + 1)) (Fin 2 → Fin (2 * n + 1)) (Fin (2 * n + 1)) :=
  .branch v fun B =>
    if B 0 < B 1 ∧ (B 0 = v ∨ B 1 = v) then
      .leaf (if B 0 = v then B 1 else B 0)
    else .leaf v

/-- Closed-form target function for `ModPCount 2 n ≤ Lonely n`. -/
def mod2ToLonelyFn {n : Nat} (x : Fin (2 * n + 1) → (Fin 2 → Fin (2 * n + 1)))
    (q : Fin (2 * n + 1)) : Fin (2 * n + 1) :=
  let B := x q
  if B 0 < B 1 ∧ (B 0 = q ∨ B 1 = q) then
    if B 0 = q then B 1 else B 0
  else q

/-- Evaluation of `mod2ToLonelyQuery` equals `mod2ToLonelyFn`. -/
theorem mod2ToLonelyQuery_eval (n : Nat) (q : Fin (2 * n + 1))
    (x : Fin (2 * n + 1) → (Fin 2 → Fin (2 * n + 1))) :
    (mod2ToLonelyQuery n q).eval x = mod2ToLonelyFn x q := by
  unfold mod2ToLonelyQuery mod2ToLonelyFn
  dsimp only [QueryDT.eval]
  split_ifs <;> rfl

/-- `ModPCount 2 n ≤ Lonely n` (`PPA_2 ≤ PPA`) in depth `(1, 0)`. -/
def mod2Count_reduces_to_lonely (n : Nat) :
    QueryReduces 1 0 (modPCountProblem 2 n) (lonelyProblem n) where
  queryMap := mod2ToLonelyQuery n
  solMap v := .leaf v
  queryDepth _ := fun _ => by dsimp only [mod2ToLonelyQuery]; split_ifs <;> trivial
  solDepth _ := trivial
  sound x (v : Fin (2 * n + 1)) hv := by
    dsimp only [modPCountProblem, lonelyProblem] at x hv ⊢
    let y : Fin (2 * n + 1) → Fin (2 * n + 1) := mod2ToLonelyFn x
    have hy_eval : (fun q : Fin (2 * n + 1) => (mod2ToLonelyQuery n q).eval x) = y := by
      funext q; exact mod2ToLonelyQuery_eval n q x
    change lonelyPaired _ v = false at hv
    rw [hy_eval] at hv
    change inValidPBlock x v = false
    by_contra hnot
    have hin : inValidPBlock x v = true := by
      cases hb : inValidPBlock x v <;> [exact False.elim (hnot hb); rfl]
    have hparts := (Bool.and_eq_true _ _).mp hin
    have hvb : validPBlock x (x v) = true := hparts.1
    rcases decide_eq_true_eq.mp hparts.2 with ⟨kv, hkv⟩
    simp only [validPBlock, decide_eq_true_eq] at hvb
    have hlt01 : (x v) 0 < (x v) 1 := hvb.1 0 1 (by decide)
    have hvmem : (x v) 0 = v ∨ (x v) 1 = v := by
      fin_cases kv
      · exact Or.inl hkv
      · exact Or.inr hkv
    let w := y v
    have hw_def : w = if (x v) 0 = v then (x v) 1 else (x v) 0 := by
      simp [w, y, mod2ToLonelyFn, hlt01, hvmem]
    have hne : w ≠ v := by
      by_cases hv0 : (x v) 0 = v
      · simp only [hw_def, hv0, ↓reduceIte]
        intro heq
        rw [hv0, heq] at hlt01
        exact Nat.lt_irrefl _ hlt01
      · simp only [hw_def, hv0, ↓reduceIte]
        exact hv0
    have hwmem_orig : ∃ kw : Fin 2, (x v) kw = w := by
      by_cases hv0 : (x v) 0 = v
      · exact ⟨1, by simp [hw_def, hv0]⟩
      · exact ⟨0, by simp [hw_def, hv0]⟩
    rcases hwmem_orig with ⟨kw, hkw⟩
    have hxw : x w = x v := by rw [← hkw]; exact hvb.2 kw
    have hwmem : (x w) 0 = w ∨ (x w) 1 = w := by
      rw [hxw]; fin_cases kw <;> [exact Or.inl hkw; exact Or.inr hkw]
    have hyw : y w = v := by
      dsimp only [y, mod2ToLonelyFn]
      rw [hxw]
      by_cases hv0 : (x v) 0 = v
      · have hw1 : w = (x v) 1 := by simp [hw_def, hv0]
        have hcond : (x v) 0 < (x v) 1 ∧ ((x v) 0 = w ∨ (x v) 1 = w) :=
          ⟨hlt01, Or.inr hw1.symm⟩
        split_ifs with ha hb
        · exact False.elim (hne.symm (hv0.symm.trans hb))
        · exact hv0
        · exact False.elim (ha hcond)
        · exact False.elim (ha hcond)
      · have hw0 : w = (x v) 0 := by simp [hw_def, hv0]
        have hv1 : (x v) 1 = v := by
          rcases hvmem with h | h
          · exact False.elim (hv0 h)
          · exact h
        have hcond : (x v) 0 < (x v) 1 ∧ ((x v) 0 = w ∨ (x v) 1 = w) :=
          ⟨hlt01, Or.inl hw0.symm⟩
        split_ifs with ha hb
        · exact hv1
        · exact False.elim (hb hw0.symm)
        · exact False.elim (ha hcond)
        · exact False.elim (ha hcond)
    have hpair : lonelyPaired y v = true := decide_eq_true ⟨hne, hyw⟩
    rw [hpair] at hv
    cases hv

/-- `PPAD ≤ PPA_2`: `EndOfLine n` reduces to `ModPCount 2 n` in depth `(8, 2)`. -/
def ppad_reduces_to_ppa2 (n : Nat) :
    QueryReduces 8 2 (endOfLineProblem n) (modPCountProblem 2 n) :=
  (ppad_reduces_to_ppa n).transExact (lonely_reduces_to_mod2Count n)

/-! ## Black-Box TFNP Subclasses and Lattice Inclusions -/

/-- Problem family `F : Nat → QueryTFNPProblem` lies in black-box `PPAD`. -/
def InPPAD (F : Nat → QueryTFNPProblem) : Prop := PolylogReduces F endOfLineProblem

/-- Problem family `F : Nat → QueryTFNPProblem` lies in black-box `PPADS`. -/
def InPPADS (F : Nat → QueryTFNPProblem) : Prop := PolylogReduces F sinkOfLineProblem

/-- Problem family `F : Nat → QueryTFNPProblem` lies in black-box `PPA`. -/
def InPPA (F : Nat → QueryTFNPProblem) : Prop := PolylogReduces F lonelyProblem

/-- Problem family `F : Nat → QueryTFNPProblem` lies in black-box `PPA_p`. -/
def InPPAP (p : Nat) (hp : 2 ≤ p) (F : Nat → QueryTFNPProblem) : Prop :=
  PolylogReduces F (fun m => modPCountProblem p m hp)

/-- Problem family `F : Nat → QueryTFNPProblem` lies in black-box `PPP`. -/
def InPPP (F : Nat → QueryTFNPProblem) : Prop := PolylogReduces F pigeonProblem

/-- Problem family `F : Nat → QueryTFNPProblem` lies in black-box `PWPP`. -/
def InPWPP (F : Nat → QueryTFNPProblem) : Prop := PolylogReduces F weakPigeonProblem

/-- Problem family `F : Nat → QueryTFNPProblem` lies in black-box `PLS`. -/
def InPLS (F : Nat → QueryTFNPProblem) : Prop := PolylogReduces F iterProblem

/-- Intersection class `PPAD ∩ PLS`. -/
def InPPADCapPLS (F : Nat → QueryTFNPProblem) : Prop := InPPAD F ∧ InPLS F

/-- Reflexivity of `PolylogReduces`. -/
theorem polylogReduces_refl (F : Nat → QueryTFNPProblem) : PolylogReduces F F := by
  refine ⟨1, 1, fun n => ?_⟩
  dsimp only
  simp only [one_mul, pow_one]
  have hlt : n < 2 ^ (Nat.log 2 (n + 2) + 1) :=
    Nat.lt_trans (by omega) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2))
  exact ⟨n, Nat.le_of_lt hlt,
    ⟨(QueryReduces.refl (F n)).mono (Nat.le_add_left 1 _) (Nat.zero_le _)⟩⟩

/-- Composition of `PolylogReduces` with a uniform `O(1)` family-to-family reduction
`∀ m, QueryReduces d₀ d₀ (G m) (H (g m))` where `g m ≤ a * m + b`. -/
theorem polylogReduces_comp_linear {d₀ a b : Nat} {g : Nat → Nat}
    {F G H : Nat → QueryTFNPProblem}
    (hd₀ : 1 ≤ d₀) (hg : ∀ m, g m ≤ a * m + b) (hFG : PolylogReduces F G)
    (hGH : ∀ m, Nonempty (QueryReduces d₀ d₀ (G m) (H (g m)))) :
    PolylogReduces F H := by
  rcases hFG with ⟨c, k, hck⟩
  let c' := 2 * (c + 1) * d₀ + a + b + 1
  refine ⟨c', k, fun n => ?_⟩
  dsimp only
  let logn := Nat.log 2 (n + 2) + 1
  have hlog : 1 ≤ logn := Nat.le_add_left 1 _
  have hL1 : 1 ≤ logn ^ k := Nat.one_le_pow k logn hlog
  rcases hck n with ⟨M, hMpow, ⟨rFG⟩⟩
  rcases hGH M with ⟨rGH⟩
  let bOld := c * logn ^ k
  let bNew := c' * logn ^ k
  have hcomp := QueryReduces.transSimple hd₀ rFG rGH
  have hb_le : 2 * bOld * d₀ ≤ bNew := by
    have hc1 : c ≤ c + 1 := Nat.le_succ c
    have h2 : 2 * c * d₀ ≤ 2 * (c + 1) * d₀ :=
      Nat.mul_le_mul_right d₀ (Nat.mul_le_mul_left 2 hc1)
    have h1 : 2 * c * d₀ ≤ c' := by dsimp [c']; omega
    calc
      2 * (c * logn ^ k) * d₀ = (2 * c * d₀) * logn ^ k := by ring
      _ ≤ c' * logn ^ k := Nat.mul_le_mul_right _ h1
  have haM_le : g M ≤ 2 ^ bNew := by
    have ha_le_pow : a + b + 1 ≤ 2 ^ ((c + a + b + 1) * logn ^ k) := by
      have h1 : a + b + 1 ≤ c + a + b + 1 := by omega
      have h2 : c + a + b + 1 ≤ (c + a + b + 1) * logn ^ k :=
        Nat.le_mul_of_pos_right _ hL1
      exact Nat.le_trans (Nat.le_trans h1 h2) (Nat.le_of_lt Nat.lt_two_pow_self)
    have hmul_pow : a * M + b ≤ (a + b + 1) * (M + 1) := by
      have haM : a * M ≤ a * (M + 1) := Nat.mul_le_mul_left a (Nat.le_succ M)
      have hbM : b ≤ b * (M + 1) := Nat.le_mul_of_pos_right b (Nat.succ_pos M)
      calc
        a * M + b ≤ a * (M + 1) + b * (M + 1) := Nat.add_le_add haM hbM
        _ ≤ a * (M + 1) + b * (M + 1) + (M + 1) := Nat.le_add_right _ _
        _ = (a + b + 1) * (M + 1) := by ring
    have hM1 : M + 1 ≤ 2 ^ (bOld + 1) := by
      have hMpow' : M ≤ 2 ^ bOld := hMpow
      have hpos : 1 ≤ 2 ^ bOld := Nat.one_le_two_pow
      rw [Nat.pow_succ]
      omega
    have hsum : (c + a + b + 1) * logn ^ k + (bOld + 1) ≤ bNew := by
      have hc_le : 2 * c + a + b + 2 ≤ c' := by
        have hmul_d0 : 2 * (c + 1) ≤ 2 * (c + 1) * d₀ :=
          Nat.le_mul_of_pos_right _ hd₀
        dsimp [c']
        omega
      calc
        (c + a + b + 1) * logn ^ k + (bOld + 1)
            = (2 * c + a + b + 1) * logn ^ k + 1 := by dsimp [bOld]; ring
        _ ≤ (2 * c + a + b + 1) * logn ^ k + logn ^ k := Nat.add_le_add_left hL1 _
        _ = (2 * c + a + b + 2) * logn ^ k := by ring
        _ ≤ c' * logn ^ k := Nat.mul_le_mul_right _ hc_le
    calc
      g M ≤ a * M + b := hg M
      _ ≤ (a + b + 1) * (M + 1) := hmul_pow
      _ ≤ 2 ^ ((c + a + b + 1) * logn ^ k) * 2 ^ (bOld + 1) :=
        Nat.mul_le_mul ha_le_pow hM1
      _ = 2 ^ ((c + a + b + 1) * logn ^ k + (bOld + 1)) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ bNew := Nat.pow_le_pow_right (by decide) hsum
  exact ⟨g M, haM_le, ⟨hcomp.mono hb_le hb_le⟩⟩

/-- `PPAD ⊆ PPADS`. -/
theorem ppad_subset_ppads {F : Nat → QueryTFNPProblem} (h : InPPAD F) : InPPADS F :=
  polylogReduces_comp_linear (d₀ := 1) (a := 1) (b := 0) (g := id)
    (by decide) (fun m => by simp) h
    (fun m => ⟨((ppad_reduces_to_ppads m).mono (qd' := 1) (sd' := 1) (by decide) (by decide))⟩)

/-- Query tree helper for padding `SinkOfLine m` to `SinkOfLine (m + 1)`. -/
def sinkOfLinePadQuery (m : Nat) (q : Bool × Fin (m + 2)) :
    QueryDT (Bool × Fin (m + 1)) (Option (Fin (m + 1))) (Option (Fin (m + 2))) :=
  if hq : q.2.val ≤ m then
    .branch (q.1, ⟨q.2.val, by omega⟩) fun opt =>
      match opt with
      | none => .leaf none
      | some v => .leaf (some ⟨v.val, by omega⟩)
  else .leaf none

/-- Closed-form oracle induced by `sinkOfLinePadQuery`. -/
def sinkOfLinePadOracle {m : Nat} (x : Bool × Fin (m + 1) → Option (Fin (m + 1)))
    (q : Bool × Fin (m + 2)) : Option (Fin (m + 2)) :=
  if hq : q.2.val ≤ m then
    match x (q.1, ⟨q.2.val, by omega⟩) with
    | none => none
    | some w => some ⟨w.val, by omega⟩
  else none

/-- `sinkOfLinePadQuery m q` evaluates on `x` to `sinkOfLinePadOracle x q`. -/
theorem sinkOfLinePadQuery_eval {m : Nat}
    (x : Bool × Fin (m + 1) → Option (Fin (m + 1))) (q : Bool × Fin (m + 2)) :
    (sinkOfLinePadQuery m q).eval x = sinkOfLinePadOracle x q := by
  unfold sinkOfLinePadQuery sinkOfLinePadOracle
  split_ifs with hq
  · dsimp only [QueryDT.eval]
    cases x (q.1, ⟨q.2.val, by omega⟩) <;> rfl
  · rfl

/-- Padding `SinkOfLine m` to `SinkOfLine (m + 1)` in depth `(1, 0)` by leaving vertex
`m + 1` isolated (`none`), so it can never be a valid solution. -/
def sinkOfLine_pad (m : Nat) :
    QueryReduces 1 0 (sinkOfLineProblem m) (sinkOfLineProblem (m + 1)) where
  queryMap := sinkOfLinePadQuery m
  solMap (v : Fin (m + 2)) := .leaf (if hv : v.val ≤ m then ⟨v.val, by omega⟩ else (0 : Fin (m + 1)))
  queryDepth (q : Bool × Fin (m + 2)) := by
    unfold sinkOfLinePadQuery
    split_ifs
    · intro opt; cases opt <;> trivial
    · trivial
  solDepth _ := trivial
  sound x (v : Fin (m + 2)) hv := by
    dsimp only [sinkOfLineProblem] at x hv ⊢
    let x' : Bool × Fin (m + 2) → Option (Fin (m + 2)) := sinkOfLinePadOracle x
    have hx' : (fun q : Bool × Fin (m + 2) => (sinkOfLinePadQuery m q).eval x) = x' := by
      funext q; exact sinkOfLinePadQuery_eval x q
    rw [hx'] at hv
    have hv_le : v.val ≤ m := by
      by_contra hgt
      have hnv : ¬ v.val ≤ m := hgt
      have hv0 : v ≠ 0 := fun h0 => hgt (by rw [h0]; simp)
      have hnp : linePrev x' v = none := by
        have hnone : x' (true, v) = none := by
          unfold x' sinkOfLinePadOracle
          rw [dite_eq_right_of_eq_false (eq_false hnv)]
        simp [linePrev, hnone]
      have hni : lineHasIn x' v = false := by simp [lineHasIn, hnp]
      simp [sinkOfLineVerify, hv0, hni] at hv
    have h_edge : ∀ (u w : Fin (m + 1)),
        lineEdge x' ⟨u.val, by omega⟩ ⟨w.val, by omega⟩ = lineEdge x u w := by
      intro u w
      simp only [lineEdge, x', sinkOfLinePadOracle]
      split_ifs with hu hw
      · cases h1 : x (false, u) <;> cases h2 : x (true, w) <;> simp [Fin.ext_iff]
      · exact False.elim (hw (Nat.le_of_lt_succ w.isLt))
      · exact False.elim (hu (Nat.le_of_lt_succ u.isLt))
      · exact False.elim (hu (Nat.le_of_lt_succ u.isLt))
    have h_in : ∀ (u : Fin (m + 1)),
        lineHasIn x' ⟨u.val, by omega⟩ = lineHasIn x u := by
      intro u
      apply Bool.eq_iff_iff.mpr
      rw [lineHasIn_iff, lineHasIn_iff]
      constructor
      · rintro ⟨a, ha⟩
        have ha_le : a.val ≤ m := by
          by_contra hna
          have hnone2 : x' (false, a) = none := by
            simp only [x', sinkOfLinePadOracle]
            split_ifs with h
            · exact False.elim (hna h)
            · rfl
          simp only [lineEdge, decide_eq_true_eq, hnone2] at ha
          cases ha.2.1
        have ha' : lineEdge x' ⟨a.val, by omega⟩ ⟨u.val, by omega⟩ = true := by
          have h : (⟨a.val, by omega⟩ : Fin (m + 2)) = a := Fin.ext rfl
          rwa [h]
        rw [h_edge ⟨a.val, by omega⟩ u] at ha'
        exact ⟨⟨a.val, by omega⟩, ha'⟩
      · rintro ⟨a, ha⟩
        refine ⟨⟨a.val, by omega⟩, ?_⟩
        rw [h_edge a u]
        exact ha
    have h_out : ∀ (u : Fin (m + 1)),
        lineHasOut x' ⟨u.val, by omega⟩ = lineHasOut x u := by
      intro u
      apply Bool.eq_iff_iff.mpr
      rw [lineHasOut_iff, lineHasOut_iff]
      constructor
      · rintro ⟨b, hb⟩
        have hb_le : b.val ≤ m := by
          by_contra hnb
          simp only [lineEdge, x', sinkOfLinePadOracle, decide_eq_true_eq] at hb
          split_ifs at hb with h
          · cases hx0 : x (false, u) with
            | none => simp [hx0] at hb
            | some w₀ =>
              have hbw : (⟨w₀.val, by omega⟩ : Fin (m + 2)) = b :=
                Option.some.inj (by simpa [hx0] using hb.2.1)
              have hlt := w₀.isLt
              have hbv : b.val = w₀.val := congrArg Fin.val hbw.symm
              omega
          · exact False.elim (h (Nat.le_of_lt_succ u.isLt))
        have hb' : lineEdge x' ⟨u.val, by omega⟩ ⟨b.val, by omega⟩ = true := by
          have h : (⟨b.val, by omega⟩ : Fin (m + 2)) = b := Fin.ext rfl
          rwa [h]
        rw [h_edge u ⟨b.val, by omega⟩] at hb'
        exact ⟨⟨b.val, by omega⟩, hb'⟩
      · rintro ⟨b, hb⟩
        refine ⟨⟨b.val, by omega⟩, ?_⟩
        rw [h_edge u b]
        exact hb
    let v' : Fin (m + 1) := ⟨v.val, by omega⟩
    have hveq : (⟨v'.val, by omega⟩ : Fin (m + 2)) = v := Fin.ext rfl
    have hzero_iff : (v = 0) ↔ (v' = 0) :=
      ⟨fun h => Fin.ext (by simpa [v'] using congrArg Fin.val h),
       fun h => Fin.ext (by simpa [v'] using congrArg Fin.val h)⟩
    have hres : sinkOfLineVerify x v' = true := by
      by_cases hv0 : v' = 0
      · have hv0' : v = 0 := hzero_iff.mpr hv0
        have hin0 := h_in 0
        have hout0 := h_out 0
        have h0eq : (⟨(0 : Fin (m + 1)).val, by omega⟩ : Fin (m + 2)) = 0 := Fin.ext rfl
        rw [h0eq] at hin0 hout0
        have hlhs : sinkOfLineVerify x v' = (lineHasIn x 0 || !lineHasOut x 0) := by
          unfold sinkOfLineVerify
          split_ifs with h
          · rfl
          · exact False.elim (h hv0)
        have hrhs : sinkOfLineVerify x' v = (lineHasIn x' 0 || !lineHasOut x' 0) := by
          unfold sinkOfLineVerify
          split_ifs with h
          · rfl
          · exact False.elim (h hv0')
        rw [hlhs, ← hin0, ← hout0, ← hrhs]
        exact hv
      · have hv0' : v ≠ 0 := fun h => hv0 (hzero_iff.mp h)
        have hin := h_in v'
        have hout := h_out v'
        rw [hveq] at hin hout
        have hlhs : sinkOfLineVerify x v' = (lineHasIn x v' && !lineHasOut x v') := by
          unfold sinkOfLineVerify
          split_ifs with h
          · exact False.elim (hv0 h)
          · rfl
        have hrhs : sinkOfLineVerify x' v = (lineHasIn x' v && !lineHasOut x' v) := by
          unfold sinkOfLineVerify
          split_ifs with h
          · exact False.elim (hv0' h)
          · rfl
        rw [hlhs, ← hin, ← hout, ← hrhs]
        exact hv
    dsimp only [QueryDT.eval]
    split_ifs
    exact hres

/-- `PPADS ⊆ PPP`. -/
theorem ppads_subset_ppp {F : Nat → QueryTFNPProblem} (h : InPPADS F) : InPPP F :=
  polylogReduces_comp_linear (d₀ := 10) (a := 1) (b := 1) (g := fun m => m + 1)
    (by decide) (fun m => by omega) h (fun m =>
      ⟨(((sinkOfLine_pad m).transPureSol (ppads_reduces_to_ppp (m + 1) (by omega))).mono
        (qd' := 10) (sd' := 10) (by decide) (by decide))⟩)

/-- `PPAD ⊆ PPA`. -/
theorem ppad_subset_ppa {F : Nat → QueryTFNPProblem} (h : InPPAD F) : InPPA F :=
  polylogReduces_comp_linear (d₀ := 4) (a := 1) (b := 0) (g := id)
    (by decide) (fun m => by simp) h
    (fun m => ⟨((ppad_reduces_to_ppa m).mono (qd' := 4) (sd' := 4) (by decide) (by decide))⟩)

/-- `PPA ⊆ PPA_2`. -/
theorem ppa_subset_ppa2 {F : Nat → QueryTFNPProblem} (h : InPPA F) : InPPAP 2 (by decide) F :=
  polylogReduces_comp_linear (d₀ := 2) (a := 1) (b := 0) (g := id)
    (by decide) (fun m => by simp) h
    (fun m => ⟨((lonely_reduces_to_mod2Count m).mono (qd' := 2) (sd' := 2) (by decide) (by decide))⟩)

/-- `PPA_2 ⊆ PPA`. -/
theorem ppa2_subset_ppa {F : Nat → QueryTFNPProblem} (h : InPPAP 2 (by decide) F) : InPPA F :=
  polylogReduces_comp_linear (d₀ := 1) (a := 1) (b := 0) (g := id)
    (by decide) (fun m => by simp) h
    (fun m => ⟨((mod2Count_reduces_to_lonely m).mono (qd' := 1) (sd' := 1) (by decide) (by decide))⟩)

/-- `PPA = PPA_2` under black-box polylog reductions. -/
theorem ppa_eq_ppa2 (F : Nat → QueryTFNPProblem) : InPPA F ↔ InPPAP 2 (by decide) F :=
  ⟨ppa_subset_ppa2, ppa2_subset_ppa⟩

/-- `PWPP ⊆ PPP`. -/
theorem pwpp_subset_ppp {F : Nat → QueryTFNPProblem} (h : InPWPP F) : InPPP F :=
  polylogReduces_comp_linear (d₀ := 1) (a := 1) (b := 1) (g := fun m => m + 1)
    (by decide) (fun m => by omega) h
    (fun m => ⟨((pwpp_reduces_to_ppp m).mono (qd' := 1) (sd' := 1) (by decide) (by decide))⟩)

/-- `PPAD ∩ PLS ⊆ PPAD`. -/
theorem ppad_cap_pls_subset_ppad {F : Nat → QueryTFNPProblem} (h : InPPADCapPLS F) : InPPAD F :=
  h.1

/-- `PPAD ∩ PLS ⊆ PLS`. -/
theorem ppad_cap_pls_subset_pls {F : Nat → QueryTFNPProblem} (h : InPPADCapPLS F) : InPLS F :=
  h.2

end PNP.QueryTFNP

