/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NisanZuckermanExtractorCore
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Program Checkers, Self-Testers/Correctors, and Freivalds Core (Blum–Kannan 1995)

This module formalizes the foundational definitions, amplification laws, self-testing/self-correcting
bridges, and concrete algebraic program checkers from Manuel Blum and Sampath Kannan,
*Designing programs that check their work*, *Journal of the ACM* 42(1):269–291 (1995),
`doi:10.1145/200836.200880`.

## Contents

1. **Adaptive Oracle Query Trees & Probabilistic Program Checkers (`Section 1`):**
   - `OracleTree α β γ`: explicit adaptive oracle decision trees with worst-case query budget
     predicate `OracleTree.BoundedBy`, execution trace `OracleTree.visitedQueries`, and
     disagreement-witness extraction `OracleTree.exists_disagreeing_query`.
   - `ProgramChecker α β R`: finite `ℚ`-distribution probabilistic program checkers built atop
     `PNP.NisanZuckermanExtractorCore.Dist`, with exact completeness (`HasCompleteness`,
     `HasPerfectCompleteness`), worst-case soundness over ALL untrusted programs `P : α → β`
     (`HasSoundness`), and `k`-fold independent AND-repetition (`repeatAnd`, boosting soundness
     `ε → ε ^ k` while preserving perfect completeness and controlling two-sided error).
2. **Self-Testers & Self-Correctors Bridge (`Section 2`):**
   - Finite-domain error fraction `errorRate`, `SelfTester`, `SelfCorrector`, and the
     Blum–Luby–Rubinfeld / Blum–Kannan composition theorem
     `programChecker_of_selfTester_and_selfCorrector`, turning any `(ε, c₁, s₁)` self-tester and
     `(ε, δ)` self-corrector into a worst-case single-instance program checker with soundness
     `≤ max s₁ δ`.
3. **Freivalds's `O(n²)` Matrix-Product & Matrix-Inverse Program Checkers (`Section 3`):**
   - Over EVERY field `F` (instantiated for `ℚ` and prime fields `ZMod p`), proves the
     characteristic-independent kernel-halving lemma `freivalds_nonzero_matrix_half_bound` via an
     explicit single-bit flip involution on `{0, 1}^n`.
   - Proves `bk95_freivalds_matmul_checker` (completeness `1`, soundness `≤ 1/2`, `1` oracle query,
     only `3` matrix-vector products) and `bk95_freivalds_matmul_checker_k` (soundness `≤ (1/2)^k`
     in `k` trials), together with `bk95_freivalds_matinv_checker` for matrix inversion.
4. **Deterministic `0`-Error Extended-GCD, Determinant-Inverse, & Rank-Factor Checkers (`Section 4`):**
   - `bk95_ext_gcd_checker`: deterministic `1`-query `0`-error program checker for extended GCD via
     Bézout certificates `g ∣ a ∧ g ∣ b ∧ a * u + b * v = g`.
   - `bk95_det_inv_cert_checker`: deterministic `0`-error certificate checker for matrix inverse and
     determinant invertibility (`A * B = 1 → IsUnit A.det ∧ B = A⁻¹`).
   - `bk95_rank_factor_checker`: Freivalds-assisted matrix rank checker certifying `rank A = r` via
     a rank-`r` factorization `A = U * V` (`U : m × r`, `V : r × n`) and left/right inverses
     `L * A * R = 1_r` (`rank A ≤ r` checked with soundness `1/2`, `rank A ≥ r` checked with
     soundness `0`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BK95ProgramCheckerCore

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore

/-! ## Section 1: Adaptive Oracle Query Trees and Probabilistic Program Checkers -/

section OracleTrees

/-- An adaptive oracle query tree over input type `α`, oracle output type `β`, returning `γ`. -/
inductive OracleTree (α β γ : Type) : Type where
  -- Terminate and return `out : γ` without further oracle queries.
  | done (out : γ) : OracleTree α β γ
  -- Query the oracle at `q : α` and branch adaptively on its answer `b : β`.
  | query (q : α) (cont : β → OracleTree α β γ) : OracleTree α β γ

/-- Evaluate an `OracleTree` against a black-box program `P : α → β`. -/
def OracleTree.eval {α β γ : Type} (P : α → β) : OracleTree α β γ → γ
  | .done out => out
  | .query q cont => (cont (P q)).eval P

/-- Exact list of queries issued during the execution of `t` against oracle `P`. -/
def OracleTree.visitedQueries {α β γ : Type} (P : α → β) : OracleTree α β γ → List α
  | .done _ => []
  | .query q cont => q :: (cont (P q)).visitedQueries P

/-- Number of oracle queries issued during the execution of `t` against oracle `P`. -/
def OracleTree.queriesUsed {α β γ : Type} (P : α → β) (t : OracleTree α β γ) : Nat :=
  (t.visitedQueries P).length

/-- Worst-case query-budget predicate: `t` makes at most `budget` queries along every branch. -/
def OracleTree.BoundedBy {α β γ : Type} (budget : Nat) : OracleTree α β γ → Prop
  | .done _ => True
  | .query _ cont =>
    match budget with
    | 0 => False
    | b + 1 => ∀ x : β, OracleTree.BoundedBy b (cont x)

/-- Monotonicity of `OracleTree.BoundedBy` in the query budget. -/
theorem OracleTree.BoundedBy.mono {α β γ : Type} {m n : Nat} {t : OracleTree α β γ}
    (hmn : m ≤ n) (ht : t.BoundedBy m) : t.BoundedBy n := by
  induction t generalizing m n with
  | done _ => simp [OracleTree.BoundedBy]
  | query q cont ih =>
    cases m with
    | zero => exact False.elim ht
    | succ m' =>
      cases n with
      | zero => omega
      | succ n' =>
        intro b
        exact ih b (Nat.le_of_succ_le_succ hmn) (ht b)

/-- Every execution of a `budget`-bounded tree uses at most `budget` queries. -/
theorem OracleTree.queriesUsed_le_of_boundedBy {α β γ : Type} {budget : Nat}
    {t : OracleTree α β γ} (ht : t.BoundedBy budget) (P : α → β) :
    t.queriesUsed P ≤ budget := by
  induction t generalizing budget with
  | done _ => exact Nat.zero_le _
  | query q cont ih =>
    cases budget with
    | zero => exact False.elim ht
    | succ b =>
      simp only [OracleTree.queriesUsed, OracleTree.visitedQueries, List.length_cons]
      exact Nat.succ_le_succ (ih (P q) (ht (P q)))

/-- Post-composition of an `OracleTree`'s return value. -/
def OracleTree.map {α β γ δ : Type} (f : γ → δ) : OracleTree α β γ → OracleTree α β δ
  | .done out => .done (f out)
  | .query q cont => .query q (fun b => (cont b).map f)

/-- `OracleTree.map` commutes with `OracleTree.eval`. -/
@[simp] theorem OracleTree.eval_map {α β γ δ : Type} (f : γ → δ) (P : α → β)
    (t : OracleTree α β γ) : (t.map f).eval P = f (t.eval P) := by
  induction t with
  | done _ => rfl
  | query q cont ih => exact ih (P q)

/-- `OracleTree.map` preserves query bounds. -/
theorem OracleTree.BoundedBy.map {α β γ δ : Type} {budget : Nat} {t : OracleTree α β γ}
    (f : γ → δ) (ht : t.BoundedBy budget) : (t.map f).BoundedBy budget := by
  induction t generalizing budget with
  | done _ => simp [OracleTree.BoundedBy, OracleTree.map]
  | query q cont ih =>
    cases budget with
    | zero => exact False.elim ht
    | succ b => intro x; exact ih x (ht x)

/-- Sequential monadic composition of adaptive oracle trees. -/
def OracleTree.bind {α β γ δ : Type} :
    OracleTree α β γ → (γ → OracleTree α β δ) → OracleTree α β δ
  | .done out, k => k out
  | .query q cont, k => .query q (fun b => (cont b).bind k)

/-- `OracleTree.bind` evaluates sequentially against `P`. -/
@[simp] theorem OracleTree.eval_bind {α β γ δ : Type} (P : α → β)
    (t : OracleTree α β γ) (k : γ → OracleTree α β δ) :
    (t.bind k).eval P = (k (t.eval P)).eval P := by
  induction t with
  | done _ => rfl
  | query q cont ih => exact ih (P q)

/-- Query budgets add under sequential `OracleTree.bind`. -/
theorem OracleTree.BoundedBy.bind {α β γ δ : Type} {b₁ b₂ : Nat}
    {t : OracleTree α β γ} {k : γ → OracleTree α β δ}
    (ht : t.BoundedBy b₁) (hk : ∀ g, (k g).BoundedBy b₂) :
    (t.bind k).BoundedBy (b₁ + b₂) := by
  induction t generalizing b₁ with
  | done out => exact (hk out).mono (Nat.le_add_left b₂ b₁)
  | query q cont ih =>
    cases b₁ with
    | zero => exact False.elim ht
    | succ m =>
      rw [Nat.succ_add]
      intro x
      exact ih x (ht x)

/-- Issue a single oracle query `q` and return the answer. -/
def OracleTree.singleQuery {α β : Type} (q : α) : OracleTree α β β :=
  .query q .done

/-- `OracleTree.singleQuery q` evaluates to `P q`. -/
@[simp] theorem OracleTree.eval_singleQuery {α β : Type} (P : α → β) (q : α) :
    (OracleTree.singleQuery q).eval P = P q := rfl

/-- `OracleTree.singleQuery q` uses at most `1` query. -/
theorem OracleTree.boundedBy_singleQuery {α β : Type} (q : α) :
    (OracleTree.singleQuery (β := β) q).BoundedBy 1 := fun _ => trivial

/-- Sequential Boolean conjunction of a list of oracle trees (without short-circuiting so query
budgets remain uniform across branches). -/
def OracleTree.allList {α β : Type} : List (OracleTree α β Bool) → OracleTree α β Bool
  | [] => .done true
  | t :: ts => t.bind fun b₁ => (OracleTree.allList ts).map (fun b₂ => b₁ && b₂)

/-- `OracleTree.allList ts` evaluates to `true` iff every tree in `ts` evaluates to `true`. -/
theorem OracleTree.eval_allList {α β : Type} (P : α → β) (ts : List (OracleTree α β Bool)) :
    (OracleTree.allList ts).eval P = ts.all (fun t => t.eval P) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [OracleTree.allList, OracleTree.eval_bind, OracleTree.eval_map, ih, List.all_cons]

/-- If every tree in `ts` is `q`-bounded, then `OracleTree.allList ts` is `(ts.length * q)`-bounded. -/
theorem OracleTree.BoundedBy.allList {α β : Type} {q : Nat} (ts : List (OracleTree α β Bool))
    (hts : ∀ t ∈ ts, t.BoundedBy q) :
    (OracleTree.allList ts).BoundedBy (ts.length * q) := by
  induction ts with
  | nil => simp [OracleTree.allList, OracleTree.BoundedBy]
  | cons t ts ih =>
    simp only [OracleTree.allList, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm]
    refine OracleTree.BoundedBy.bind (hts t (List.mem_cons_self ..)) fun b₁ => ?_
    exact (ih fun s hs => hts s (List.mem_cons_of_mem _ hs)).map _

/-- If two oracles `P₁` and `P₂` agree on every query visited by `t` under `P₁`, then `t` produces
the exact same output and visited-query list under `P₁` and `P₂`. -/
theorem OracleTree.eval_eq_of_agree_on_visited {α β γ : Type} {P₁ P₂ : α → β}
    (t : OracleTree α β γ) (h : ∀ q ∈ t.visitedQueries P₁, P₁ q = P₂ q) :
    t.eval P₁ = t.eval P₂ := by
  induction t with
  | done _ => rfl
  | query q cont ih =>
    have hq : P₁ q = P₂ q := h q (List.mem_cons_self ..)
    simp only [OracleTree.eval, ← hq]
    exact ih (P₁ q) fun q' hq' => h q' (List.mem_cons_of_mem _ hq')

/-- **Disagreement-Query Extraction (`OracleTree.exists_disagreeing_query`):**
Whenever `t.eval P₁ ≠ t.eval P₂`, there exists a query `q` visited along `t`'s execution under `P₁`
at which `P₁ q ≠ P₂ q`. -/
theorem OracleTree.exists_disagreeing_query {α β γ : Type} {P₁ P₂ : α → β}
    (t : OracleTree α β γ) (hne : t.eval P₁ ≠ t.eval P₂) :
    ∃ q ∈ t.visitedQueries P₁, P₁ q ≠ P₂ q := by
  by_contra hall
  push Not at hall
  exact hne (t.eval_eq_of_agree_on_visited hall)

/-- Substitute every oracle query `q : α` in a tree over `α → β` by an inner oracle tree
`sub q : OracleTree γ δ β` over a second oracle `γ → δ`. -/
def OracleTree.subst {α β γ δ ρ : Type} (sub : α → OracleTree γ δ β) :
    OracleTree α β ρ → OracleTree γ δ ρ
  | .done out => .done out
  | .query q cont => (sub q).bind (fun b => (cont b).subst sub)

/-- `OracleTree.subst` evaluates identically to running the outer tree against the derived oracle
`fun q => (sub q).eval P`. -/
theorem OracleTree.eval_subst {α β γ δ ρ : Type} (sub : α → OracleTree γ δ β) (P : γ → δ)
    (t : OracleTree α β ρ) :
    (t.subst sub).eval P = t.eval (fun q => (sub q).eval P) := by
  induction t with
  | done _ => rfl
  | query q cont ih =>
    simp only [OracleTree.subst, OracleTree.eval_bind, OracleTree.eval]
    exact ih ((sub q).eval P)

/-- Multiplicative query bound for `OracleTree.subst`. -/
theorem OracleTree.BoundedBy.subst {α β γ δ ρ : Type} {b₁ b₂ : Nat}
    {sub : α → OracleTree γ δ β} {t : OracleTree α β ρ}
    (ht : t.BoundedBy b₁) (hsub : ∀ q, (sub q).BoundedBy b₂) :
    (t.subst sub).BoundedBy (b₁ * b₂) := by
  induction t generalizing b₁ with
  | done _ => simp [OracleTree.subst, OracleTree.BoundedBy]
  | query q cont ih =>
    cases b₁ with
    | zero => exact False.elim ht
    | succ m =>
      rw [Nat.succ_mul, Nat.add_comm]
      exact (hsub q).bind (fun b => ih b (ht b))

/-- Predicate stating that an oracle tree `t` never queries `x₀` along any branch. -/
def OracleTree.NeverQueries {α β γ : Type} (x₀ : α) : OracleTree α β γ → Prop
  | .done _ => True
  | .query q cont => q ≠ x₀ ∧ ∀ b : β, (cont b).NeverQueries x₀

/-- If `t` never queries `x₀`, then modifying `P` solely at `x₀` leaves `t.eval P` unchanged. -/
theorem OracleTree.eval_eq_of_neverQueries {α β γ : Type} {x₀ : α} {P₁ P₂ : α → β}
    (t : OracleTree α β γ) (hnever : t.NeverQueries x₀)
    (hagree : ∀ q, q ≠ x₀ → P₁ q = P₂ q) :
    t.eval P₁ = t.eval P₂ := by
  induction t with
  | done _ => rfl
  | query q cont ih =>
    obtain ⟨hq, hcont⟩ := hnever
    simp only [OracleTree.eval, ← hagree q hq]
    exact ih (P₁ q) (hcont (P₁ q))

end OracleTrees

section ProductDist

/-- Independent `k`-fold product distribution on `Fin k → R` induced by `D : Dist R`. -/
def piDist {R : Type} [Fintype R] (D : Dist R) (k : Nat) : Dist (Fin k → R) where
  p rs := ∏ i : Fin k, D.p (rs i)
  nonneg rs := Finset.prod_nonneg fun i _ => D.nonneg (rs i)
  sum_one := by
    have h := (Fintype.prod_sum (fun (_ : Fin k) (r : R) => D.p r)).symm
    rw [h]
    simp only [D.sum_one, Finset.prod_const_one]

/-- Exact probability of an independent `k`-fold conjunction under `piDist D k`. -/
theorem probEvent_piDist_all {R : Type} [Fintype R] (D : Dist R) (k : Nat) (E : R → Bool) :
    probEvent (piDist D k) (fun rs => (List.finRange k).all fun i => E (rs i)) =
      (probEvent D E) ^ k := by
  unfold probEvent piDist
  have hterm : ∀ rs : Fin k → R,
      (if ((List.finRange k).all fun i => E (rs i)) = true then ∏ i : Fin k, D.p (rs i) else 0) =
        ∏ i : Fin k, (if E (rs i) = true then D.p (rs i) else 0) := by
    intro rs
    by_cases hall : ∀ i : Fin k, E (rs i) = true
    · have htrue : ((List.finRange k).all fun i => E (rs i)) = true := by
        rw [List.all_eq_true]
        intro i _
        exact hall i
      simp only [htrue, ↓reduceIte]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [hall i, ↓reduceIte]
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have hfalse : ¬(((List.finRange k).all fun i => E (rs i)) = true) := by
        intro ht
        rw [List.all_eq_true] at ht
        exact hi₀ (ht i₀ (List.mem_finRange i₀))
      simp only [hfalse, ↓reduceIte]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (r : R) => if E r = true then D.p r else 0)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact probability of a conjunction under a binary product distribution `prodDist D₁ D₂`. -/
theorem probEvent_prodDist_and {α β : Type} [Fintype α] [Fintype β]
    (D₁ : Dist α) (D₂ : Dist β) (E₁ : α → Bool) (E₂ : β → Bool) :
    probEvent (prodDist D₁ D₂) (fun p => E₁ p.1 && E₂ p.2) =
      probEvent D₁ E₁ * probEvent D₂ E₂ := by
  unfold probEvent prodDist
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  cases E₁ a <;> cases E₂ b <;> simp

/-- `probEvent D E = 1` whenever `E r = true` on every point in the support of `D`. -/
theorem probEvent_eq_one_of_forall {α : Type} [Fintype α] (D : Dist α) (E : α → Bool)
    (h : ∀ x, 0 < D.p x → E x = true) : probEvent D E = 1 := by
  unfold probEvent
  rw [← D.sum_one]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases lt_or_eq_of_le (D.nonneg x) with hpos | hzero
  · simp [h x hpos]
  · rw [← hzero]; simp

/-- `probEvent D E = 0` whenever `E r = false` on every point in the support of `D`. -/
theorem probEvent_eq_zero_of_forall {α : Type} [Fintype α] (D : Dist α) (E : α → Bool)
    (h : ∀ x, 0 < D.p x → E x = false) : probEvent D E = 0 := by
  unfold probEvent
  refine Finset.sum_eq_zero fun x _ => ?_
  rcases lt_or_eq_of_le (D.nonneg x) with hpos | hzero
  · simp [h x hpos]
  · rw [← hzero]; simp

/-- Exact uniform-distribution counting formula for `probEvent (unifDist α) E`. -/
theorem probEvent_unifDist_eq_card_div {α : Type} [Fintype α] [Nonempty α] (E : α → Bool) :
    probEvent (unifDist α) E =
      ((Finset.univ.filter fun x : α => E x = true).card : ℚ) / (Fintype.card α : ℚ) := by
  unfold probEvent unifDist
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Union bound for a finite `List` of Boolean events over any `Dist α`. -/
theorem probEvent_list_any_le {α β : Type} [Fintype α] (D : Dist α) (xs : List β)
    (E : β → α → Bool) :
    probEvent D (fun r => xs.any (fun b => E b r)) ≤
      (xs.map fun b => probEvent D (E b)).sum := by
  induction xs with
  | nil =>
    simp only [List.any_nil, List.map_nil, List.sum_nil]
    rw [probEvent_eq_zero_of_forall _ _ (fun _ _ => rfl)]
  | cons b bs ih =>
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    have hstep : probEvent D (fun r => E b r || bs.any (fun b' => E b' r)) ≤
        probEvent D (E b) + probEvent D (fun r => bs.any (fun b' => E b' r)) := by
      unfold probEvent
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r _ => ?_
      cases h1 : E b r <;> cases h2 : bs.any (fun b' => E b' r) <;>
        simp [h1, h2, D.nonneg r]
    linarith

/-- Bernoulli's inequality over `ℚ`: for `0 ≤ δ ≤ 1`, `1 - k * δ ≤ (1 - δ) ^ k`. -/
theorem one_sub_mul_le_one_sub_pow {δ : ℚ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (k : Nat) :
    1 - (k : ℚ) * δ ≤ (1 - δ) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    push_cast
    have h1m : 0 ≤ 1 - δ := by linarith
    have hmul : (1 - (m : ℚ) * δ) * (1 - δ) ≤ (1 - δ) ^ m * (1 - δ) :=
      mul_le_mul_of_nonneg_right ih h1m
    have hsq : 0 ≤ (m : ℚ) * (δ * δ) := by positivity
    rw [pow_succ]
    linarith

end ProductDist

section ProgramCheckerDefs

/-- A probabilistic program checker `C` for functions `α → β` using finite randomness `R` distributed
according to `dist : Dist R` and making at most `queryBound x` adaptive oracle queries on input `x`. -/
structure ProgramChecker (α β R : Type) [Fintype R] : Type where
  -- Exact `ℚ` probability distribution over the checker's random coins.
  dist : Dist R
  -- Worst-case adaptive oracle query budget as a function of the input `x : α`.
  queryBound : α → Nat
  -- Adaptive oracle query tree executed on input `x` and randomness `r`.
  tree : α → R → OracleTree α β Bool
  -- Proof that every coin outcome `r` respects `queryBound x`.
  tree_bounded : ∀ x r, (tree x r).BoundedBy (queryBound x)

/-- Run checker `C` on untrusted program `P`, input `x`, and random coins `r`. -/
def ProgramChecker.run {α β R : Type} [Fintype R] (C : ProgramChecker α β R)
    (P : α → β) (x : α) (r : R) : Bool :=
  (C.tree x r).eval P

/-- Exact `ℚ`-valued acceptance probability `Pr_{r ~ C.dist}[C^P(x; r) = true]`. -/
def ProgramChecker.acceptProb {α β R : Type} [Fintype R] (C : ProgramChecker α β R)
    (P : α → β) (x : α) : ℚ :=
  probEvent C.dist (fun r => C.run P x r)

/-- Every execution of `C` makes at most `C.queryBound x` queries to `P`. -/
theorem ProgramChecker.queriesUsed_le {α β R : Type} [Fintype R] (C : ProgramChecker α β R)
    (P : α → β) (x : α) (r : R) :
    (C.tree x r).queriesUsed P ≤ C.queryBound x :=
  OracleTree.queriesUsed_le_of_boundedBy (C.tree_bounded x r) P

/-- Acceptance probability lies in `[0, 1]`. -/
theorem ProgramChecker.acceptProb_nonneg {α β R : Type} [Fintype R] (C : ProgramChecker α β R)
    (P : α → β) (x : α) : 0 ≤ C.acceptProb P x :=
  probEvent_nonneg _ _

/-- Acceptance probability is at most `1`. -/
theorem ProgramChecker.acceptProb_le_one {α β R : Type} [Fintype R] (C : ProgramChecker α β R)
    (P : α → β) (x : α) : C.acceptProb P x ≤ 1 :=
  probEvent_le_one _ _

/-- Completeness `c`: whenever the program equals the ground truth `f` everywhere, `C` accepts `x`
with probability at least `c`. -/
def HasCompleteness {α β R : Type} [Fintype R] (C : ProgramChecker α β R)
    (f : α → β) (c : ℚ) : Prop :=
  ∀ x : α, c ≤ C.acceptProb f x

/-- Perfect completeness (`c = 1`): whenever `P = f`, `C` accepts every `x` with probability `1`. -/
def HasPerfectCompleteness {α β R : Type} [Fintype R] (C : ProgramChecker α β R)
    (f : α → β) : Prop :=
  ∀ x : α, C.acceptProb f x = 1

/-- Perfect completeness implies completeness `1`. -/
theorem HasPerfectCompleteness.hasCompleteness {α β R : Type} [Fintype R]
    {C : ProgramChecker α β R} {f : α → β} (h : HasPerfectCompleteness C f) :
    HasCompleteness C f 1 :=
  fun x => le_of_eq (h x).symm

/-- Worst-case soundness `ε`: for EVERY untrusted program `P : α → β` (including adversarial
programs differing from `f` only at `x`), if `P x ≠ f x` then `C` accepts `x` with probability
at most `ε`. -/
def HasSoundness {α β R : Type} [Fintype R] (C : ProgramChecker α β R)
    (f : α → β) (ε : ℚ) : Prop :=
  ∀ (P : α → β) (x : α), P x ≠ f x → C.acceptProb P x ≤ ε

/-- A `(c, ε)`-program checker for `f`. -/
def IsProgramChecker {α β R : Type} [Fintype R] (C : ProgramChecker α β R)
    (f : α → β) (c ε : ℚ) : Prop :=
  HasCompleteness C f c ∧ HasSoundness C f ε

/-- A perfect-completeness (`1, ε`)-program checker for `f`. -/
def IsPerfectProgramChecker {α β R : Type} [Fintype R] (C : ProgramChecker α β R)
    (f : α → β) (ε : ℚ) : Prop :=
  HasPerfectCompleteness C f ∧ HasSoundness C f ε

/-- A deterministic `0`-error program checker (`completeness = 1`, `soundness = 0`). -/
def IsDeterministicChecker {α β R : Type} [Fintype R] (C : ProgramChecker α β R)
    (f : α → β) : Prop :=
  IsPerfectProgramChecker C f 0

/-- Construct a deterministic program checker over `Unit` randomness (`unifDist Unit`). -/
def ProgramChecker.deterministic {α β : Type} (queryBound : α → Nat)
    (tree : α → OracleTree α β Bool) (hbound : ∀ x, (tree x).BoundedBy (queryBound x)) :
    ProgramChecker α β Unit where
  dist := unifDist Unit
  queryBound := queryBound
  tree x _ := tree x
  tree_bounded x _ := hbound x

/-- Acceptance probability of a deterministic checker is `1` if `tree x` accepts, else `0`. -/
theorem ProgramChecker.acceptProb_deterministic {α β : Type} (queryBound : α → Nat)
    (tree : α → OracleTree α β Bool) (hbound : ∀ x, (tree x).BoundedBy (queryBound x))
    (P : α → β) (x : α) :
    (ProgramChecker.deterministic queryBound tree hbound).acceptProb P x =
      if (tree x).eval P = true then 1 else 0 := by
  unfold ProgramChecker.acceptProb ProgramChecker.run ProgramChecker.deterministic
    probEvent unifDist
  simp only [Fintype.sum_unique, Fintype.card_unique, Nat.cast_one, div_one, inv_one]

/-- `k`-fold independent AND-repetition of a program checker `C`: runs `C` on `k` independent draws
from `C.dist` and accepts iff all `k` runs accept. -/
def ProgramChecker.repeatAnd {α β R : Type} [Fintype R] (C : ProgramChecker α β R) (k : Nat) :
    ProgramChecker α β (Fin k → R) where
  dist := piDist C.dist k
  queryBound x := k * C.queryBound x
  tree x rs := OracleTree.allList ((List.finRange k).map fun i => C.tree x (rs i))
  tree_bounded x rs := by
    have hall := OracleTree.BoundedBy.allList
      ((List.finRange k).map fun i => C.tree x (rs i)) fun t ht => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
        exact C.tree_bounded x (rs i)
    simpa only [List.length_map, List.length_finRange] using hall

/-- Exact acceptance probability of `C.repeatAnd k` equals `(C.acceptProb P x) ^ k`. -/
theorem ProgramChecker.repeatAnd_acceptProb {α β R : Type} [Fintype R]
    (C : ProgramChecker α β R) (k : Nat) (P : α → β) (x : α) :
    (C.repeatAnd k).acceptProb P x = (C.acceptProb P x) ^ k := by
  unfold ProgramChecker.acceptProb ProgramChecker.run ProgramChecker.repeatAnd
  simp only [OracleTree.eval_allList, List.all_map]
  exact probEvent_piDist_all C.dist k (fun r => (C.tree x r).eval P)

/-- `repeatAnd` preserves perfect completeness (`1 ^ k = 1`). -/
theorem ProgramChecker.repeatAnd_perfectCompleteness {α β R : Type} [Fintype R]
    {C : ProgramChecker α β R} {f : α → β} (h : HasPerfectCompleteness C f) (k : Nat) :
    HasPerfectCompleteness (C.repeatAnd k) f := by
  intro x
  rw [C.repeatAnd_acceptProb, h x, one_pow]

/-- `repeatAnd` amplifies soundness exponentially from `ε` to `ε ^ k`. -/
theorem ProgramChecker.repeatAnd_soundness {α β R : Type} [Fintype R]
    {C : ProgramChecker α β R} {f : α → β} {ε : ℚ}
    (h : HasSoundness C f ε) (k : Nat) :
    HasSoundness (C.repeatAnd k) f (ε ^ k) := by
  intro P x hne
  rw [C.repeatAnd_acceptProb]
  exact pow_le_pow_left₀ (C.acceptProb_nonneg P x) (h P x hne) k

/-- **`k`-Fold Independent AND-Amplification Theorem (`repeatAnd_isPerfectProgramChecker`):**
Boosts any `(1, ε)`-program checker to a `(1, ε ^ k)`-program checker using `k * C.queryBound x`
oracle queries. -/
theorem ProgramChecker.repeatAnd_isPerfectProgramChecker {α β R : Type} [Fintype R]
    {C : ProgramChecker α β R} {f : α → β} {ε : ℚ}
    (h : IsPerfectProgramChecker C f ε) (k : Nat) :
    IsPerfectProgramChecker (C.repeatAnd k) f (ε ^ k) :=
  ⟨C.repeatAnd_perfectCompleteness h.1 k, C.repeatAnd_soundness h.2 k⟩

/-- Two-sided completeness bound for `repeatAnd`: if `C` has completeness `1 - δ` (`0 ≤ δ ≤ 1`),
then `C.repeatAnd k` has completeness `1 - k * δ`. -/
theorem ProgramChecker.repeatAnd_completeness_bernoulli {α β R : Type} [Fintype R]
    {C : ProgramChecker α β R} {f : α → β} {δ : ℚ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (h : HasCompleteness C f (1 - δ)) (k : Nat) :
    HasCompleteness (C.repeatAnd k) f (1 - (k : ℚ) * δ) := by
  intro x
  rw [C.repeatAnd_acceptProb]
  calc 1 - (k : ℚ) * δ ≤ (1 - δ) ^ k := one_sub_mul_le_one_sub_pow hδ0 hδ1 k
    _ ≤ (C.acceptProb f x) ^ k := pow_le_pow_left₀ (by linarith) (h x) k

end ProgramCheckerDefs

/-! ## Section 2: Self-Testers and Self-Correctors (BLR / Blum–Kannan Bridge) -/

section SelfTestingAndCorrecting

/-- Exact `ℚ`-valued error rate of program `P` relative to `f` under finite input distribution `D`. -/
def errorRate {α β : Type} [Fintype α] [DecidableEq β] (D : Dist α) (P f : α → β) : ℚ :=
  probEvent D (fun x => decide (P x ≠ f x))

/-- Error rate is nonnegative. -/
theorem errorRate_nonneg {α β : Type} [Fintype α] [DecidableEq β] (D : Dist α) (P f : α → β) :
    0 ≤ errorRate D P f :=
  probEvent_nonneg _ _

/-- Error rate of `f` against itself is `0`. -/
theorem errorRate_self {α β : Type} [Fintype α] [DecidableEq β] (D : Dist α) (f : α → β) :
    errorRate D f f = 0 := by
  unfold errorRate
  exact probEvent_eq_zero_of_forall D _ fun _ _ => by simp

/-- A probabilistic **self-tester** for `f : α → β` with respect to input distribution `D : Dist α`:
makes at most `queryBound` oracle queries to `P` (without receiving a specific target input `x`)
and outputs `Bool`. -/
structure SelfTester (α β R₁ : Type) [Fintype R₁] : Type where
  -- Exact `ℚ` distribution over the self-tester's random coins.
  dist : Dist R₁
  -- Worst-case oracle query budget of the self-tester.
  queryBound : Nat
  -- Adaptive oracle query tree executed on coins `r`.
  tree : R₁ → OracleTree α β Bool
  -- Proof that every coin outcome respects `queryBound`.
  tree_bounded : ∀ r, (tree r).BoundedBy queryBound

/-- Acceptance probability of a self-tester `T` on program `P`. -/
def SelfTester.acceptProb {α β R₁ : Type} [Fintype R₁] (T : SelfTester α β R₁)
    (P : α → β) : ℚ :=
  probEvent T.dist (fun r => (T.tree r).eval P)

/-- Validity of a `(ε, c₁, s₁)`-self-tester: accepts `f` with probability `≥ c₁`, and accepts any
program with `errorRate D P f > ε` with probability `≤ s₁`. -/
def IsSelfTester {α β R₁ : Type} [Fintype α] [DecidableEq β] [Fintype R₁]
    (T : SelfTester α β R₁) (D : Dist α) (f : α → β) (ε c₁ s₁ : ℚ) : Prop :=
  c₁ ≤ T.acceptProb f ∧ ∀ P : α → β, ε < errorRate D P f → T.acceptProb P ≤ s₁

/-- A probabilistic **self-corrector** for `f : α → β`: given input `x` and randomness `r`, queries
`P` and outputs a corrected value in `β`. -/
structure SelfCorrector (α β R₂ : Type) [Fintype R₂] : Type where
  -- Exact `ℚ` distribution over the self-corrector's random coins.
  dist : Dist R₂
  -- Worst-case oracle query budget as a function of the input `x : α`.
  queryBound : α → Nat
  -- Adaptive oracle query tree outputting a corrected estimate in `β`.
  tree : α → R₂ → OracleTree α β β
  -- Proof that every coin outcome respects `queryBound x`.
  tree_bounded : ∀ x r, (tree x r).BoundedBy (queryBound x)

/-- Probability that self-corrector `SC` outputs `y` on input `x` with oracle `P`. -/
def SelfCorrector.outputProb {α β R₂ : Type} [DecidableEq β] [Fintype R₂]
    (SC : SelfCorrector α β R₂) (P : α → β) (x : α) (y : β) : ℚ :=
  probEvent SC.dist (fun r => decide ((SC.tree x r).eval P = y))

/-- Validity of an `(ε, δ)`-self-corrector: whenever `errorRate D P f ≤ ε`, `SC^P(x)` equals `f x`
with probability at least `1 - δ` for EVERY input `x`. -/
def IsSelfCorrector {α β R₂ : Type} [Fintype α] [DecidableEq β] [Fintype R₂]
    (SC : SelfCorrector α β R₂) (D : Dist α) (f : α → β) (ε δ : ℚ) : Prop :=
  ∀ (P : α → β), errorRate D P f ≤ ε → ∀ x : α, 1 - δ ≤ SC.outputProb P x (f x)

/-- Combine a self-tester `T` and a self-corrector `SC` into a single-instance `ProgramChecker`:
run `T^P`, query `P x`, run `SC^P(x)`, and accept iff `T^P` accepts and `P x = SC^P(x)`. -/
def checkerOfSelfTesterAndCorrector {α β R₁ R₂ : Type} [DecidableEq β]
    [Fintype R₁] [Fintype R₂]
    (T : SelfTester α β R₁) (SC : SelfCorrector α β R₂) :
    ProgramChecker α β (R₁ × R₂) where
  dist := prodDist T.dist SC.dist
  queryBound x := T.queryBound + (1 + SC.queryBound x)
  tree x r :=
    (T.tree r.1).bind fun ok =>
      (OracleTree.singleQuery x).bind fun px =>
        (SC.tree x r.2).map fun y => ok && decide (px = y)
  tree_bounded x r :=
    (T.tree_bounded r.1).bind fun _ =>
      (OracleTree.boundedBy_singleQuery x).bind fun _ =>
        (SC.tree_bounded x r.2).map _

/-- Exact acceptance probability of `checkerOfSelfTesterAndCorrector T SC` factors as the product
of `T.acceptProb P` and `SC.outputProb P x (P x)`. -/
theorem checkerOfSelfTesterAndCorrector_acceptProb {α β R₁ R₂ : Type} [DecidableEq β]
    [Fintype R₁] [Fintype R₂] (T : SelfTester α β R₁) (SC : SelfCorrector α β R₂)
    (P : α → β) (x : α) :
    (checkerOfSelfTesterAndCorrector T SC).acceptProb P x =
      T.acceptProb P * SC.outputProb P x (P x) := by
  have heval : (fun r : R₁ × R₂ => ((checkerOfSelfTesterAndCorrector T SC).tree x r).eval P) =
      (fun r : R₁ × R₂ => (T.tree r.1).eval P && decide ((SC.tree x r.2).eval P = P x)) := by
    funext r
    simp only [checkerOfSelfTesterAndCorrector, OracleTree.eval_bind, OracleTree.eval_singleQuery,
      OracleTree.eval_map]
    congr 1
    exact decide_eq_decide.mpr eq_comm
  unfold ProgramChecker.acceptProb ProgramChecker.run SelfTester.acceptProb SelfCorrector.outputProb
  rw [heval]
  exact probEvent_prodDist_and T.dist SC.dist
    (fun r₁ => (T.tree r₁).eval P) (fun r₂ => decide ((SC.tree x r₂).eval P = P x))

/-- **BLR / Blum–Kannan Self-Testing + Self-Correcting `→` Program Checking Theorem
(`programChecker_of_selfTester_and_selfCorrector`):**
Any `(ε, c₁, s₁)`-self-tester `T` (`0 ≤ ε`) paired with an `(ε, δ)`-self-corrector `SC`
(`δ ≤ 1`) compiles into a worst-case single-instance `(c₁ * (1 - δ), max s₁ δ)`-program checker
for `f`. -/
theorem programChecker_of_selfTester_and_selfCorrector {α β R₁ R₂ : Type}
    [Fintype α] [DecidableEq β] [Fintype R₁] [Fintype R₂]
    {T : SelfTester α β R₁} {SC : SelfCorrector α β R₂}
    {D : Dist α} {f : α → β} {ε c₁ s₁ δ : ℚ}
    (hε : 0 ≤ ε) (hδ1 : δ ≤ 1)
    (hT : IsSelfTester T D f ε c₁ s₁) (hSC : IsSelfCorrector SC D f ε δ) :
    IsProgramChecker (checkerOfSelfTesterAndCorrector T SC) f (c₁ * (1 - δ)) (max s₁ δ) := by
  constructor
  · intro x
    rw [checkerOfSelfTesterAndCorrector_acceptProb]
    have hsc : 1 - δ ≤ SC.outputProb f x (f x) :=
      hSC f (by rw [errorRate_self]; exact hε) x
    exact mul_le_mul hT.1 hsc (by linarith) (probEvent_nonneg _ _)
  · intro P x hne
    rw [checkerOfSelfTesterAndCorrector_acceptProb]
    by_cases herr : errorRate D P f ≤ ε
    · have hsc : 1 - δ ≤ SC.outputProb P x (f x) := hSC P herr x
      have hdisj : SC.outputProb P x (P x) ≤ 1 - SC.outputProb P x (f x) := by
        unfold SelfCorrector.outputProb
        have hcompl := probEvent_compl SC.dist (fun r => decide ((SC.tree x r).eval P = f x))
        rw [← hcompl]
        refine probEvent_mono SC.dist fun r hr => ?_
        have hpeq : (SC.tree x r).eval P = P x := of_decide_eq_true hr
        have hne' : (SC.tree x r).eval P ≠ f x := hpeq.symm ▸ hne
        simp [hne']
      have hsc_le : SC.outputProb P x (P x) ≤ δ := by linarith
      have ht_le : T.acceptProb P ≤ 1 := probEvent_le_one _ _
      have hsc_nn : 0 ≤ SC.outputProb P x (P x) := probEvent_nonneg _ _
      calc T.acceptProb P * SC.outputProb P x (P x)
          ≤ 1 * δ := mul_le_mul ht_le hsc_le hsc_nn (by norm_num)
        _ = δ := one_mul δ
        _ ≤ max s₁ δ := le_max_right _ _
    · push Not at herr
      have ht_le : T.acceptProb P ≤ s₁ := hT.2 P herr
      have hsc_le : SC.outputProb P x (P x) ≤ 1 := probEvent_le_one _ _
      have hsc_nn : 0 ≤ SC.outputProb P x (P x) := probEvent_nonneg _ _
      have ht_nn : 0 ≤ T.acceptProb P := probEvent_nonneg _ _
      calc T.acceptProb P * SC.outputProb P x (P x)
          ≤ s₁ * 1 := mul_le_mul ht_le hsc_le hsc_nn (le_trans ht_nn ht_le)
        _ = s₁ := mul_one s₁
        _ ≤ max s₁ δ := le_max_left _ _

end SelfTestingAndCorrecting

/-! ## Section 3: Freivalds's `O(n²)` Matrix-Product and Matrix-Inverse Program Checkers -/

section FreivaldsChecker

/-- Embed a Boolean vector `v : Fin n → Bool` into `{0, 1}^n ⊆ F^n` over any ring `F`. -/
def boolVec (F : Type) [Zero F] [One F] {n : Nat} (v : Fin n → Bool) : Fin n → F :=
  fun j => if v j then (1 : F) else 0

/-- Flip coordinate `j₀` of a Boolean vector `v : Fin n → Bool`. -/
def flipBit {n : Nat} (j₀ : Fin n) (v : Fin n → Bool) : Fin n → Bool :=
  fun j => if j = j₀ then !(v j) else v j

/-- `flipBit j₀` is an involution. -/
@[simp] theorem flipBit_involutive {n : Nat} (j₀ : Fin n) (v : Fin n → Bool) :
    flipBit j₀ (flipBit j₀ v) = v := by
  funext j
  unfold flipBit
  split_ifs with h
  · simp
  · rfl

/-- `flipBit j₀` has no fixed points. -/
theorem flipBit_ne {n : Nat} (j₀ : Fin n) (v : Fin n → Bool) : flipBit j₀ v ≠ v := by
  intro heq
  have h := congrFun heq j₀
  simp only [flipBit, ↓reduceIte] at h
  cases hv : v j₀ <;> simp [hv] at h

/-- Difference of `D *ᵥ boolVec v` at row `i₀` when flipping bit `j₀` equals `± D i₀ j₀`. -/
theorem mulVec_flipBit_sub {F : Type} [Ring F] {m n : Nat}
    (D : Matrix (Fin m) (Fin n) F) (i₀ : Fin m) (j₀ : Fin n) (v : Fin n → Bool) :
    D.mulVec (boolVec F (flipBit j₀ v)) i₀ - D.mulVec (boolVec F v) i₀ =
      if v j₀ then -D i₀ j₀ else D i₀ j₀ := by
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j₀]
  · unfold boolVec flipBit
    cases hv : v j₀ <;> simp [hv]
  · intro j _ hne
    unfold boolVec flipBit
    simp [hne]
  · intro habs
    exact absurd (Finset.mem_univ j₀) habs

/-- **Freivalds Kernel-Halving Lemma (`freivalds_nonzero_matrix_half_bound`):**
For ANY nonzero `m × n` matrix `D` over ANY field `F` (any characteristic!), at most half of all
`2^n` vectors `v ∈ {0, 1}^n` satisfy `D *ᵥ boolVec F v = 0`. -/
theorem freivalds_nonzero_matrix_half_bound {F : Type} [Field F] [DecidableEq F] {m n : Nat}
    (D : Matrix (Fin m) (Fin n) F) (hD : D ≠ 0) :
    probEvent (unifDist (Fin n → Bool)) (fun v => decide (D.mulVec (boolVec F v) = 0)) ≤ 1 / 2 := by
  have hex : ∃ (i₀ : Fin m) (j₀ : Fin n), D i₀ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hD (Matrix.ext hall)
  obtain ⟨i₀, j₀, hij⟩ := hex
  set S : Finset (Fin n → Bool) :=
    Finset.univ.filter fun v => decide (D.mulVec (boolVec F v) = 0) = true
  have hdisj : Disjoint S (S.image (flipBit j₀)) := by
    rw [Finset.disjoint_left]
    intro v hvS hvImg
    obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hvImg
    have hw0 : D.mulVec (boolVec F w) = 0 := of_decide_eq_true (Finset.mem_filter.mp hwS).2
    have hfw0 : D.mulVec (boolVec F (flipBit j₀ w)) = 0 :=
      of_decide_eq_true (Finset.mem_filter.mp hvS).2
    have hdiff := mulVec_flipBit_sub D i₀ j₀ w
    rw [hfw0, hw0] at hdiff
    simp only [Pi.zero_apply, sub_zero] at hdiff
    cases hw : w j₀
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hdiff
      exact hij hdiff.symm
    · simp only [hw, ↓reduceIte] at hdiff
      exact hij (neg_eq_zero.mp hdiff.symm)
  have hinj : Function.Injective (flipBit j₀) :=
    Function.LeftInverse.injective (flipBit_involutive j₀)
  have hcard_img : (S.image (flipBit j₀)).card = S.card :=
    Finset.card_image_of_injective S hinj
  have hle : 2 * S.card ≤ Fintype.card (Fin n → Bool) := by
    calc 2 * S.card = S.card + (S.image (flipBit j₀)).card := by rw [hcard_img]; omega
      _ = (S ∪ S.image (flipBit j₀)).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_le_univ _
      _ = Fintype.card (Fin n → Bool) := Finset.card_univ
  rw [probEvent_unifDist_eq_card_div]
  have hpos : (0 : ℚ) < (Fintype.card (Fin n → Bool) : ℚ) := by
    have : 0 < Fintype.card (Fin n → Bool) := Fintype.card_pos
    exact_mod_cast this
  rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℚ) < 2)]
  have hleQ : (2 : ℚ) * (S.card : ℚ) ≤ (Fintype.card (Fin n → Bool) : ℚ) := by
    exact_mod_cast hle
  linarith

/-- **Freivalds's `O(n²)` Matrix-Product Program Checker (`freivaldsMatMulChecker`):**
Queries the untrusted matrix-multiplication program `P` ONCE at `(A, B)` to obtain `C = P (A, B)`,
samples uniform `v ∈ {0, 1}^n`, and accepts iff `A *ᵥ (B *ᵥ v) = C *ᵥ v`. -/
def freivaldsMatMulChecker (F : Type) [Field F] [DecidableEq F] (n : Nat) :
    ProgramChecker (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F)
      (Matrix (Fin n) (Fin n) F) (Fin n → Bool) where
  dist := unifDist (Fin n → Bool)
  queryBound _ := 1
  tree p v :=
    (OracleTree.singleQuery p).map fun C =>
      decide (p.1.mulVec (p.2.mulVec (boolVec F v)) = C.mulVec (boolVec F v))
  tree_bounded p _ := (OracleTree.boundedBy_singleQuery p).map _

/-- **Freivalds's Matrix-Product Program Checker Theorem (`bk95_freivalds_matmul_checker`):**
Over EVERY field `F`, `freivaldsMatMulChecker F n` is a `1`-query perfect-completeness program
checker for matrix multiplication `fun (A, B) => A * B` with soundness `≤ 1 / 2`. -/
theorem bk95_freivalds_matmul_checker (F : Type) [Field F] [DecidableEq F] (n : Nat) :
    IsPerfectProgramChecker (freivaldsMatMulChecker F n) (fun p => p.1 * p.2) (1 / 2) := by
  constructor
  · intro ⟨A, B⟩
    refine probEvent_eq_one_of_forall _ _ fun v _ => ?_
    simp only [ProgramChecker.run, freivaldsMatMulChecker, OracleTree.eval_map,
      OracleTree.eval_singleQuery, Matrix.mulVec_mulVec, decide_eq_true_eq]
  · intro P ⟨A, B⟩ hne
    have hD : A * B - P (A, B) ≠ 0 := sub_ne_zero.mpr hne.symm
    have hprob := freivalds_nonzero_matrix_half_bound (A * B - P (A, B)) hD
    have heq : (freivaldsMatMulChecker F n).acceptProb P (A, B) =
        probEvent (unifDist (Fin n → Bool))
          (fun v => decide ((A * B - P (A, B)).mulVec (boolVec F v) = 0)) := by
      unfold ProgramChecker.acceptProb ProgramChecker.run freivaldsMatMulChecker
      congr 1
      funext v
      simp only [OracleTree.eval_map, OracleTree.eval_singleQuery, Matrix.mulVec_mulVec,
        Matrix.sub_mulVec, sub_eq_zero]
      exact decide_eq_decide.mpr Iff.rfl
    rw [heq]
    exact hprob

/-- **`k`-Trial Amplified Freivalds Matrix-Product Checker (`bk95_freivalds_matmul_checker_k`):**
Running `k` independent Freivalds trials preserves perfect completeness (`= 1`) and amplifies
soundness to `≤ (1 / 2) ^ k` using `k` oracle queries (or `1` cached query + `k` vector checks). -/
theorem bk95_freivalds_matmul_checker_k (F : Type) [Field F] [DecidableEq F] (n k : Nat) :
    IsPerfectProgramChecker ((freivaldsMatMulChecker F n).repeatAnd k)
      (fun p => p.1 * p.2) ((1 / 2 : ℚ) ^ k) :=
  ProgramChecker.repeatAnd_isPerfectProgramChecker (bk95_freivalds_matmul_checker F n) k

/-- Cached-query `k`-trial Freivalds matrix-product checker: makes literally `1` query `C = P (A, B)`
and performs `k` independent `O(n²)` matrix-vector checks on `C`. -/
def freivaldsMatMulCachedChecker (F : Type) [Field F] [DecidableEq F] (n k : Nat) :
    ProgramChecker (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F)
      (Matrix (Fin n) (Fin n) F) (Fin k → Fin n → Bool) where
  dist := piDist (unifDist (Fin n → Bool)) k
  queryBound _ := 1
  tree p vs :=
    (OracleTree.singleQuery p).map fun C =>
      (List.finRange k).all fun i =>
        decide (p.1.mulVec (p.2.mulVec (boolVec F (vs i))) = C.mulVec (boolVec F (vs i)))
  tree_bounded p _ := (OracleTree.boundedBy_singleQuery p).map _

/-- `freivaldsMatMulCachedChecker F n k` achieves identical acceptance probability to `repeatAnd k`
using strictly `1` oracle query instead of `k`. -/
theorem bk95_freivalds_matmul_cached_checker (F : Type) [Field F] [DecidableEq F] (n k : Nat) :
    IsPerfectProgramChecker (freivaldsMatMulCachedChecker F n k)
      (fun p => p.1 * p.2) ((1 / 2 : ℚ) ^ k) := by
  have hsame : ∀ (P : _ → _) (p : _),
      (freivaldsMatMulCachedChecker F n k).acceptProb P p =
        ((freivaldsMatMulChecker F n).repeatAnd k).acceptProb P p := by
    intro P p
    unfold ProgramChecker.acceptProb ProgramChecker.run freivaldsMatMulCachedChecker
      ProgramChecker.repeatAnd freivaldsMatMulChecker
    simp only [OracleTree.eval_map, OracleTree.eval_singleQuery, OracleTree.eval_allList,
      List.all_map]
    rfl
  constructor
  · intro p
    rw [hsame]
    exact (bk95_freivalds_matmul_checker_k F n k).1 p
  · intro P p hne
    rw [hsame]
    exact (bk95_freivalds_matmul_checker_k F n k).2 P p hne

/-- Freivalds matrix-inverse checker on the subtype of invertible `n × n` matrices: queries
`C = P A` once and tests `A *ᵥ (C *ᵥ v) = v` on uniform `v ∈ {0, 1}^n`. -/
def freivaldsMatInvChecker (F : Type) [Field F] [DecidableEq F] (n : Nat) :
    ProgramChecker { A : Matrix (Fin n) (Fin n) F // IsUnit A.det }
      (Matrix (Fin n) (Fin n) F) (Fin n → Bool) where
  dist := unifDist (Fin n → Bool)
  queryBound _ := 1
  tree A v :=
    (OracleTree.singleQuery A).map fun C =>
      decide (A.1.mulVec (C.mulVec (boolVec F v)) = boolVec F v)
  tree_bounded A _ := (OracleTree.boundedBy_singleQuery A).map _

/-- **Freivalds Matrix-Inverse Program Checker (`bk95_freivalds_matinv_checker`):**
Over every field `F`, `freivaldsMatInvChecker F n` is a `1`-query perfect-completeness program
checker for `fun A => A.1⁻¹` with soundness `≤ 1 / 2`. -/
theorem bk95_freivalds_matinv_checker (F : Type) [Field F] [DecidableEq F] (n : Nat) :
    IsPerfectProgramChecker (freivaldsMatInvChecker F n) (fun A => A.1⁻¹) (1 / 2) := by
  constructor
  · intro ⟨A, hA⟩
    refine probEvent_eq_one_of_forall _ _ fun v _ => ?_
    simp only [ProgramChecker.run, freivaldsMatInvChecker, OracleTree.eval_map,
      OracleTree.eval_singleQuery, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA,
      Matrix.one_mulVec, decide_eq_true_eq]
  · intro P ⟨A, hA⟩ hne
    have hAC_ne : A * P ⟨A, hA⟩ ≠ 1 := by
      intro hmul
      have hinv : P ⟨A, hA⟩ = A⁻¹ := by
        calc P ⟨A, hA⟩ = 1 * P ⟨A, hA⟩ := (Matrix.one_mul _).symm
          _ = (A⁻¹ * A) * P ⟨A, hA⟩ := by rw [Matrix.nonsing_inv_mul A hA]
          _ = A⁻¹ * (A * P ⟨A, hA⟩) := Matrix.mul_assoc _ _ _
          _ = A⁻¹ * 1 := by rw [hmul]
          _ = A⁻¹ := Matrix.mul_one _
      exact hne hinv
    have hD : A * P ⟨A, hA⟩ - 1 ≠ 0 := sub_ne_zero.mpr hAC_ne
    have hprob := freivalds_nonzero_matrix_half_bound (A * P ⟨A, hA⟩ - 1) hD
    have heq : (freivaldsMatInvChecker F n).acceptProb P ⟨A, hA⟩ =
        probEvent (unifDist (Fin n → Bool))
          (fun v => decide ((A * P ⟨A, hA⟩ - 1).mulVec (boolVec F v) = 0)) := by
      unfold ProgramChecker.acceptProb ProgramChecker.run freivaldsMatInvChecker
      congr 1
      funext v
      simp only [OracleTree.eval_map, OracleTree.eval_singleQuery, Matrix.mulVec_mulVec,
        Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
      exact decide_eq_decide.mpr Iff.rfl
    rw [heq]
    exact hprob

end FreivaldsChecker

/-! ## Section 4: Deterministic `0`-Error Extended-GCD, Inverse-Det, and Rank Checkers -/

section DeterministicCheckers

/-- Canonical honest extended-Euclidean function returning `(gcd a b, gcdA a b, gcdB a b)`. -/
def extGcdTruth (p : Nat × Nat) : Nat × Int × Int :=
  (Nat.gcd p.1 p.2, Nat.gcdA p.1 p.2, Nat.gcdB p.1 p.2)

/-- Deterministic `1`-query Bézout-certificate checker for extended GCD:
accepts `(g, u, v)` iff `g ∣ a`, `g ∣ b`, and `(a : ℤ) * u + (b : ℤ) * v = g`. -/
def extGcdCertValid (p : Nat × Nat) (ans : Nat × Int × Int) : Bool :=
  decide (ans.1 ∣ p.1 ∧ ans.1 ∣ p.2 ∧ (p.1 : Int) * ans.2.1 + (p.2 : Int) * ans.2.2 = (ans.1 : Int))

/-- Any triple `(g, u, v)` passing `extGcdCertValid (a, b)` necessarily satisfies `g = Nat.gcd a b`. -/
theorem extGcdCertValid_sound {a b g : Nat} {u v : Int}
    (h : extGcdCertValid (a, b) (g, u, v) = true) : g = Nat.gcd a b := by
  obtain ⟨hga, hgb, hbez⟩ := of_decide_eq_true h
  have h1 : g ∣ Nat.gcd a b := Nat.dvd_gcd hga hgb
  have hd_a : (Nat.gcd a b : Int) ∣ (a : Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left a b)
  have hd_b : (Nat.gcd a b : Int) ∣ (b : Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right a b)
  have hd_g_int : (Nat.gcd a b : Int) ∣ (g : Int) := by
    rw [← hbez]
    exact dvd_add (dvd_mul_of_dvd_left hd_a u) (dvd_mul_of_dvd_left hd_b v)
  have h2 : Nat.gcd a b ∣ g := Int.ofNat_dvd.mp hd_g_int
  exact Nat.dvd_antisymm h1 h2

/-- The canonical honest `extGcdTruth` always passes `extGcdCertValid`. -/
theorem extGcdCertValid_complete (a b : Nat) :
    extGcdCertValid (a, b) (extGcdTruth (a, b)) = true := by
  unfold extGcdCertValid extGcdTruth
  refine decide_eq_true ⟨Nat.gcd_dvd_left a b, Nat.gcd_dvd_right a b, ?_⟩
  exact (Nat.gcd_eq_gcd_ab a b).symm

/-- Deterministic `1`-query extended-GCD program checker. -/
def extGcdChecker : ProgramChecker (Nat × Nat) (Nat × Int × Int) Unit :=
  ProgramChecker.deterministic (fun _ => 1)
    (fun p => (OracleTree.singleQuery p).map (extGcdCertValid p))
    (fun p => (OracleTree.boundedBy_singleQuery p).map _)

/-- **Blum–Kannan Deterministic `0`-Error Extended-GCD Checker (`bk95_ext_gcd_checker`):**
Accepts `extGcdTruth` with probability `1` and rejects every untrusted program `P` whose GCD
component disagrees with `Nat.gcd a b` with probability `1` (`0` soundness error). -/
theorem bk95_ext_gcd_checker :
    HasPerfectCompleteness extGcdChecker extGcdTruth ∧
      ∀ (P : Nat × Nat → Nat × Int × Int) (p : Nat × Nat),
        (P p).1 ≠ Nat.gcd p.1 p.2 → extGcdChecker.acceptProb P p = 0 := by
  constructor
  · intro ⟨a, b⟩
    rw [extGcdChecker, ProgramChecker.acceptProb_deterministic]
    simp only [OracleTree.eval_map, OracleTree.eval_singleQuery, extGcdCertValid_complete,
      ↓reduceIte]
  · intro P ⟨a, b⟩ hne
    rw [extGcdChecker, ProgramChecker.acceptProb_deterministic]
    simp only [OracleTree.eval_map, OracleTree.eval_singleQuery]
    split_ifs with hvalid
    · exact absurd (extGcdCertValid_sound hvalid) hne
    · rfl

/-- Deterministic matrix-inverse certificate: `A * B = 1` implies both `IsUnit A.det` and
`B = A⁻¹` unconditionally over any commutative ring `R` (and in particular any field `F`). -/
theorem det_inv_cert_sound {F : Type} [Field F] {n : Nat} {A B : Matrix (Fin n) (Fin n) F}
    (h : A * B = 1) : IsUnit A.det ∧ B = A⁻¹ := by
  have hdet : A.det * B.det = 1 := by
    rw [← Matrix.det_mul, h, Matrix.det_one]
  have hunit : IsUnit A.det := isUnit_iff_exists_inv.mpr ⟨B.det, hdet⟩
  refine ⟨hunit, ?_⟩
  calc B = 1 * B := (Matrix.one_mul B).symm
    _ = (A⁻¹ * A) * B := by rw [Matrix.nonsing_inv_mul A hunit]
    _ = A⁻¹ * (A * B) := Matrix.mul_assoc _ _ _
    _ = A⁻¹ * 1 := by rw [h]
    _ = A⁻¹ := Matrix.mul_one _

/-- Deterministic `1`-query matrix-inverse checker via direct `A * B = 1` verification. -/
def detInvCertChecker (F : Type) [Field F] [DecidableEq F] (n : Nat) :
    ProgramChecker { A : Matrix (Fin n) (Fin n) F // IsUnit A.det }
      (Matrix (Fin n) (Fin n) F) Unit :=
  ProgramChecker.deterministic (fun _ => 1)
    (fun A => (OracleTree.singleQuery A).map fun B => decide (A.1 * B = 1))
    (fun A => (OracleTree.boundedBy_singleQuery A).map _)

/-- **Deterministic `0`-Error Matrix-Inverse Certificate Checker (`bk95_det_inv_cert_checker`):**
Has completeness `1` and soundness `0` for `fun A => A.1⁻¹`. -/
theorem bk95_det_inv_cert_checker (F : Type) [Field F] [DecidableEq F] (n : Nat) :
    IsDeterministicChecker (detInvCertChecker F n) (fun A => A.1⁻¹) := by
  constructor
  · intro ⟨A, hA⟩
    rw [detInvCertChecker, ProgramChecker.acceptProb_deterministic]
    simp only [OracleTree.eval_map, OracleTree.eval_singleQuery, Matrix.mul_nonsing_inv A hA,
      decide_true, ↓reduceIte]
  · intro P ⟨A, hA⟩ hne
    rw [detInvCertChecker, ProgramChecker.acceptProb_deterministic]
    simp only [OracleTree.eval_map, OracleTree.eval_singleQuery]
    split_ifs with h
    · exact absurd (det_inv_cert_sound (of_decide_eq_true h)).2 hne
    · rfl

/-- Rank witness for a matrix `A : Matrix (Fin m) (Fin n) F`: claimed rank `r`, low-rank factors
`U : m × r`, `V : r × n` claiming `U * V = A`, and left/right projection matrices `L : r × m`,
`R : n × r` claiming `L * A * R = 1_r`. -/
structure RankCertificate (F : Type) (m n : Nat) : Type where
  -- Claimed matrix rank `r`.
  r : Nat
  -- Left factor `U : Matrix (Fin m) (Fin r) F` witnessing `rank A ≤ r`.
  U : Matrix (Fin m) (Fin r) F
  -- Right factor `V : Matrix (Fin r) (Fin n) F` witnessing `rank A ≤ r`.
  V : Matrix (Fin r) (Fin n) F
  -- Left selector `L : Matrix (Fin r) (Fin m) F` witnessing `rank A ≥ r`.
  L : Matrix (Fin r) (Fin m) F
  -- Right selector `R : Matrix (Fin n) (Fin r) F` witnessing `rank A ≥ r`.
  R : Matrix (Fin n) (Fin r) F

/-- Exact algebraic soundness of a `RankCertificate`: if `U * V = A` and `L * A * R = 1_r`, then
`Matrix.rank A = r`. -/
theorem rankCertificate_sound {F : Type} [Field F] {m n : Nat}
    {A : Matrix (Fin m) (Fin n) F} (cert : RankCertificate F m n)
    (hUV : cert.U * cert.V = A) (hLAR : cert.L * A * cert.R = 1) :
    A.rank = cert.r := by
  have hle : A.rank ≤ cert.r := by
    rw [← hUV]
    calc (cert.U * cert.V).rank ≤ cert.U.rank := Matrix.rank_mul_le_left cert.U cert.V
      _ ≤ cert.r := Matrix.rank_le_width cert.U
  have hge : cert.r ≤ A.rank := by
    have h1 : (1 : Matrix (Fin cert.r) (Fin cert.r) F).rank = cert.r := by
      simp [Matrix.rank_one]
    calc cert.r = (1 : Matrix (Fin cert.r) (Fin cert.r) F).rank := h1.symm
      _ = (cert.L * A * cert.R).rank := by rw [hLAR]
      _ ≤ (cert.L * A).rank := Matrix.rank_mul_le_left (cert.L * A) cert.R
      _ ≤ A.rank := Matrix.rank_mul_le_right cert.L A
  exact le_antisymm hle hge

/-- Freivalds-assisted rank-certificate checker: checks `L * A * R = 1_r` deterministically (or
`L * (A * R) = 1_r`) and checks `U * V = A` with a single Freivalds vector `v ∈ {0, 1}^n`
(`U *ᵥ (V *ᵥ v) = A *ᵥ v`). -/
def freivaldsRankCertChecker (F : Type) [Field F] [DecidableEq F] (m n : Nat) :
    ProgramChecker (Matrix (Fin m) (Fin n) F) (RankCertificate F m n) (Fin n → Bool) where
  dist := unifDist (Fin n → Bool)
  queryBound _ := 1
  tree A v :=
    (OracleTree.singleQuery A).map fun cert =>
      decide (cert.L * A * cert.R = (1 : Matrix (Fin cert.r) (Fin cert.r) F)) &&
        decide (cert.U.mulVec (cert.V.mulVec (boolVec F v)) = A.mulVec (boolVec F v))
  tree_bounded A _ := (OracleTree.boundedBy_singleQuery A).map _

/-- **Freivalds Matrix-Rank Certificate Checker (`bk95_rank_factor_checker`):**
For every matrix `A` and untrusted certificate-producing program `P`:
1. If `P A` is a valid rank certificate (`U * V = A` and `L * A * R = 1`), the checker accepts
   with probability `1`.
2. If `(P A).r ≠ A.rank`, the checker accepts with probability at most `1 / 2`! -/
theorem bk95_rank_factor_checker (F : Type) [Field F] [DecidableEq F] (m n : Nat) :
    (∀ (P : Matrix (Fin m) (Fin n) F → RankCertificate F m n) (A : Matrix (Fin m) (Fin n) F),
      (P A).U * (P A).V = A → (P A).L * A * (P A).R = 1 →
      (freivaldsRankCertChecker F m n).acceptProb P A = 1) ∧
    (∀ (P : Matrix (Fin m) (Fin n) F → RankCertificate F m n) (A : Matrix (Fin m) (Fin n) F),
      (P A).r ≠ A.rank →
      (freivaldsRankCertChecker F m n).acceptProb P A ≤ 1 / 2) := by
  constructor
  · intro P A hUV hLAR
    refine probEvent_eq_one_of_forall _ _ fun v _ => ?_
    change (decide ((P A).L * A * (P A).R = 1) &&
      decide ((P A).U.mulVec ((P A).V.mulVec (boolVec F v)) = A.mulVec (boolVec F v))) = true
    rw [Matrix.mulVec_mulVec, hUV]
    simp [hLAR]
  · intro P A hne
    by_cases hLAR : (P A).L * A * (P A).R = 1
    · have hUV_ne : (P A).U * (P A).V ≠ A := by
        intro hUV
        exact hne (rankCertificate_sound (P A) hUV hLAR).symm
      have hD : (P A).U * (P A).V - A ≠ 0 := sub_ne_zero.mpr hUV_ne
      have hprob := freivalds_nonzero_matrix_half_bound ((P A).U * (P A).V - A) hD
      have heq : (freivaldsRankCertChecker F m n).acceptProb P A =
          probEvent (unifDist (Fin n → Bool))
            (fun v => decide (((P A).U * (P A).V - A).mulVec (boolVec F v) = 0)) := by
        unfold ProgramChecker.acceptProb ProgramChecker.run freivaldsRankCertChecker
        congr 1
        funext v
        change (decide ((P A).L * A * (P A).R = 1) &&
          decide ((P A).U.mulVec ((P A).V.mulVec (boolVec F v)) = A.mulVec (boolVec F v))) = _
        rw [decide_eq_true hLAR, Bool.true_and, Matrix.mulVec_mulVec, Matrix.sub_mulVec]
        exact decide_eq_decide.mpr sub_eq_zero.symm
      rw [heq]
      exact hprob
    · have hzero : (freivaldsRankCertChecker F m n).acceptProb P A = 0 := by
        refine probEvent_eq_zero_of_forall _ _ fun v _ => ?_
        change (decide ((P A).L * A * (P A).R = 1) &&
          decide ((P A).U.mulVec ((P A).V.mulVec (boolVec F v)) = A.mulVec (boolVec F v))) = false
        rw [decide_eq_false hLAR, Bool.false_and]
      rw [hzero]
      norm_num

end DeterministicCheckers

end PNP.BK95ProgramCheckerCore
