/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BK95ProgramCheckerCore
import PNP.BK95InteractiveCheckAndGraphIsoCore
import PNP.SelfReduciblePSPACE
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flagship Program-Checking Theorems: `GI`, Beigel Closure, `#SAT`/`QBF` IP Checkers, & Sharpness

This module establishes the flagship theorems of Manuel Blum and Sampath Kannan,
*Designing programs that check their work*, *Journal of the ACM* 42(1):269–291 (1995),
`doi:10.1145/200836.200880`, together with concrete non-vacuity and sharpness witnesses:

## Contents

1. **Blum–Kannan `GI` Program Checker Theorem (`Section 1`):**
   - `bk95_gi_has_program_checker`: `coloredGI n` admits an explicit polynomial-query
     (`≤ n * n + k + 1`) probabilistic program checker with perfect completeness (`= 1`) and
     soundness `≤ (1 / 2) ^ k`, faithfully embedding unlabeled `FinGraph n` isomorphism via
     `uncolored`.
2. **Beigel's Reduction-Preservation Theorem (`Section 2`):**
   - Formalizes oracle Turing reductions (`TuringReduction`), mutual Turing equivalence
     (`TuringEquiv`), and query-predicate containment (`OracleTree.AllQueries`).
   - Proves `bk95_beigel_perfect_checker` and `bk95_checkable_closed_under_equiv`: if `f₁ ≡_T f₂`
     with uniform query bounds on the reduction targets, then `f₁` has a `(1, ε)`-program checker
     if and only if `f₂` has a `(1, ε)`-program checker (plus the two-sided `(1 - m * δ, ε)`
     generalization `bk95_beigel_two_sided_checker`).
3. **`IP`–Checker Equivalence & `#SAT` / `QBF` (`PSPACE`) Program Checkers (`Section 3`):**
   - `bk95_ip_with_oracle_prover_iff_checker`: packages the forward `HasOracleProverIP → Checker`
     compilation with the exact `Checker ↔ FunctionalProverIP` equivalence and single-query /
     deterministic converses.
   - Exact `ℚ` Lagrange interpolation on `{0, 1, ..., d}` (`lagrangeInterpNat`) and a unified
     arithmetized sum/product-check `OracleProverIP` engine (`arithFoldIP`) proved complete (`= 1`)
     and sound against arbitrary adaptive provers via univariate root counting.
   - Instantiates `bk95_prover_in_pl_implies_checker` directly to obtain explicit program checkers
     for **`#SAT`** (`bk95_sharpSAT_has_program_checker`, degree `≤ formulaDegree f`, strictly
     polynomial query count `1 + m * (formulaDegree f + 1)`) and **`QBF`**
     (`bk95_qbf_has_program_checker`, directly checking `PNP.SelfReduciblePSPACE.evalQBF`).
4. **Concrete Non-Vacuity & Sharpness Witnesses (`Section 4`):**
   - Concrete `n = 4` `GI` witness (`c4Graph`, `c4Swapped`, `k3PlusK1`) with exact acceptance
     probabilities `1`, `0`, and `(1 / 2) ^ k`.
   - Concrete `2 × 2` and `3 × 3` Freivalds buggy-matrix witnesses over `ℚ`.
   - Three information-theoretic sharpness counterexamples (`zero_query_checker_impossible`,
     `point_avoiding_checker_fooled_by_single_point_bug`, and
     `one_query_fixed_checker_impossible_for_two_targets`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BK95ProgramCheckingTheorem

open scoped BigOperators Polynomial
open PNP.NisanZuckermanExtractorCore
open PNP.BK95ProgramCheckerCore
open PNP.BK95InteractiveCheckAndGraphIsoCore
open PNP.FiniteSearch
open PNP.SelfReduciblePSPACE

/-! ## Section 1: Blum–Kannan (1995) `GI` Program Checker Flagship Theorem -/

section GICheckerTheorem

/-- **Blum–Kannan (1995) `GI` Program Checker Theorem (`bk95_gi_has_program_checker`):**
For every vertex count `n` and security parameter `k`, `coloredGI n` admits an explicit
probabilistic program checker `bk95GraphIsoChecker n k` with:
1. Perfect completeness (`= 1`),
2. Soundness `≤ (1 / 2) ^ k` against EVERY untrusted program `P`,
3. Worst-case query budget `1 + max (n * n) k ≤ n * n + k + 1`,
4. Faithful restriction to unlabeled `FinGraph n` via `uncolored`. -/
theorem bk95_gi_has_program_checker (n k : Nat) :
    IsPerfectProgramChecker (bk95GraphIsoChecker n k) (coloredGI n) ((1 / 2 : ℚ) ^ k) ∧
    (∀ p, (bk95GraphIsoChecker n k).queryBound p ≤ n * n + k + 1) ∧
    (∀ G₁ G₂ : FinGraph n,
      coloredGI n (uncolored G₁, uncolored G₂) = true ↔ IsIso G₁ G₂) := by
  refine ⟨(bk95_graph_iso_program_checker n k).1, fun _ => ?_, fun G₁ G₂ => ?_⟩
  · simp only [bk95GraphIsoChecker]
    omega
  · rw [coloredGI_eq_true_iff, isColoredIso_uncolored_iff]

end GICheckerTheorem

/-! ## Section 2: Beigel's Reduction-Preservation Theorem -/

section BeigelTheorem

/-- Predicate asserting that every query `q` issued anywhere in `OracleTree` `t` satisfies `Q q`. -/
def treeAllQueries {α β γ : Type} (Q : α → Prop) : OracleTree α β γ → Prop
  | .done _ => True
  | .query q cont => Q q ∧ ∀ b : β, treeAllQueries Q (cont b)

/-- Every query in `t.visitedQueries P` satisfies `Q` whenever `treeAllQueries Q t`. -/
theorem treeAllQueries_visited {α β γ : Type} {Q : α → Prop} {t : OracleTree α β γ}
    (ht : treeAllQueries Q t) (P : α → β) :
    ∀ q ∈ t.visitedQueries P, Q q := by
  induction t with
  | done _ => intro _ h; exact absurd h List.not_mem_nil
  | query q cont ih =>
    intro q' hq'
    rcases List.mem_cons.mp hq' with rfl | htail
    · exact ht.1
    · exact ih (P q) (ht.2 (P q)) q' htail

/-- Substitute every query `q` in `t` with `sub q` while simultaneously collecting the exact list
of outer queries `q` visited during execution. -/
def treeSubstCollect {α β γ δ ρ : Type} (sub : α → OracleTree γ δ β) :
    OracleTree α β ρ → OracleTree γ δ (ρ × List α)
  | .done out => .done (out, [])
  | .query q cont =>
    (sub q).bind fun b =>
      (treeSubstCollect sub (cont b)).map fun p => (p.1, q :: p.2)

/-- Exact evaluation identity for `treeSubstCollect`: returns `(t.eval P₂, t.visitedQueries P₂)`
where `P₂ q = (sub q).eval P₁`. -/
theorem eval_treeSubstCollect {α β γ δ ρ : Type} (sub : α → OracleTree γ δ β)
    (P₁ : γ → δ) (t : OracleTree α β ρ) :
    (treeSubstCollect sub t).eval P₁ =
      (t.eval (fun q => (sub q).eval P₁), t.visitedQueries (fun q => (sub q).eval P₁)) := by
  induction t with
  | done _ => rfl
  | query q cont ih =>
    simp only [treeSubstCollect, OracleTree.eval_bind, OracleTree.eval_map,
      OracleTree.eval, OracleTree.visitedQueries]
    rw [ih ((sub q).eval P₁)]

/-- Query budget for `treeSubstCollect` under local budget `qSub` on every queried `q`. -/
theorem boundedBy_treeSubstCollect {α β γ δ ρ : Type} {b₁ qSub : Nat}
    {sub : α → OracleTree γ δ β} {t : OracleTree α β ρ}
    (ht : t.BoundedBy b₁) (hsub : treeAllQueries (fun q => (sub q).BoundedBy qSub) t) :
    (treeSubstCollect sub t).BoundedBy (b₁ * qSub) := by
  induction t generalizing b₁ with
  | done _ => simp [treeSubstCollect, OracleTree.BoundedBy]
  | query q cont ih =>
    cases b₁ with
    | zero => exact False.elim ht
    | succ m =>
      rw [Nat.succ_mul, Nat.add_comm]
      exact hsub.1.bind fun b => (ih b (ht b) (hsub.2 b)).map _

/-- Local-budget variant of `OracleTree.BoundedBy.subst`. -/
theorem boundedBy_subst_of_allQueries {α β γ δ ρ : Type} {b₁ qSub : Nat}
    {sub : α → OracleTree γ δ β} {t : OracleTree α β ρ}
    (ht : t.BoundedBy b₁) (hsub : treeAllQueries (fun q => (sub q).BoundedBy qSub) t) :
    (t.subst sub).BoundedBy (b₁ * qSub) := by
  induction t generalizing b₁ with
  | done _ => simp [OracleTree.subst, OracleTree.BoundedBy]
  | query q cont ih =>
    cases b₁ with
    | zero => exact False.elim ht
    | succ m =>
      rw [Nat.succ_mul, Nat.add_comm]
      exact hsub.1.bind fun b => ih b (ht b) (hsub.2 b)

/-- If `probEvent D E = 1`, then `E x = true` on every point `x` in the support of `D` (`0 < D.p x`). -/
theorem forall_true_of_probEvent_eq_one {α : Type} [Fintype α] {D : Dist α} {E : α → Bool}
    (h : probEvent D E = 1) : ∀ x : α, 0 < D.p x → E x = true := by
  intro x hpos
  by_contra hne
  have hfalse : E x = false := Bool.eq_false_iff.mpr hne
  have hlt : probEvent D E < 1 := by
    rw [← D.sum_one]
    unfold probEvent
    refine Finset.sum_lt_sum (fun y _ => ?_) ⟨x, Finset.mem_univ x, ?_⟩
    · split_ifs
      · exact le_rfl
      · exact D.nonneg y
    · simp [hfalse, hpos]
  linarith

/-- An adaptive oracle Turing reduction `M : α → OracleTree γ δ β` computing `f₁ : α → β` using
oracle access to `f₂ : γ → δ` with worst-case query budget `queryBound x`. -/
structure TuringReduction {α β γ δ : Type} (f₁ : α → β) (f₂ : γ → δ) : Type where
  -- Worst-case number of queries made to `f₂` on input `x : α`.
  queryBound : α → Nat
  -- Adaptive oracle query tree computing `f₁ x` from oracle `f₂`.
  tree : α → OracleTree γ δ β
  -- Proof that `tree x` respects `queryBound x`.
  tree_bounded : ∀ x, (tree x).BoundedBy (queryBound x)
  -- Functional correctness when given the true oracle `f₂`.
  correct : ∀ x, (tree x).eval f₂ = f₁ x

/-- Mutual oracle Turing equivalence `f₁ ≡_T f₂`. -/
structure TuringEquiv {α β γ δ : Type} (f₁ : α → β) (f₂ : γ → δ) : Type where
  -- Reduction computing `f₁` with oracle `f₂`.
  toFun : TuringReduction f₁ f₂
  -- Reduction computing `f₂` with oracle `f₁`.
  invFun : TuringReduction f₂ f₁

/-- Helper that builds an `OracleTree` executing `C₂.tree y r` (with queries answered via `M₂₁`)
for every `y` in the list `ys` and returning their conjunction. -/
def beigelCheckListTree {α β γ δ R : Type} [Fintype R] {f₂ : γ → δ} {f₁ : α → β}
    (M₂₁ : TuringReduction f₂ f₁) (C₂ : ProgramChecker γ δ R) (r : R) :
    List γ → OracleTree α β Bool
  | [] => .done true
  | y :: ys =>
    ((C₂.tree y r).subst M₂₁.tree).bind fun ok =>
      (beigelCheckListTree M₂₁ C₂ r ys).map fun rest => ok && rest

/-- Exact evaluation of `beigelCheckListTree`: accepts iff `C₂.run P₂ y r = true` for all `y ∈ ys`,
where `P₂ y = (M₂₁.tree y).eval P₁`. -/
theorem eval_beigelCheckListTree {α β γ δ R : Type} [Fintype R] {f₂ : γ → δ} {f₁ : α → β}
    (M₂₁ : TuringReduction f₂ f₁) (C₂ : ProgramChecker γ δ R) (r : R)
    (P₁ : α → β) (ys : List γ) :
    (beigelCheckListTree M₂₁ C₂ r ys).eval P₁ =
      ys.all fun y => C₂.run (fun y' => (M₂₁.tree y').eval P₁) y r := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [beigelCheckListTree, OracleTree.eval_bind, OracleTree.eval_map,
      OracleTree.eval_subst, ih, List.all_cons, ProgramChecker.run]

/-- Query budget of `beigelCheckListTree` when every `y ∈ ys` has `C₂` budget `≤ qC₂` and every
query of `C₂.tree y r` has `M₂₁` budget `≤ q₂₁`. -/
theorem boundedBy_beigelCheckListTree {α β γ δ R : Type} [Fintype R] {f₂ : γ → δ} {f₁ : α → β}
    (M₂₁ : TuringReduction f₂ f₁) (C₂ : ProgramChecker γ δ R) (r : R)
    (qC₂ q₂₁ : Nat) (ys : List γ)
    (hC₂ : ∀ y ∈ ys, C₂.queryBound y ≤ qC₂)
    (hM₂₁ : ∀ y ∈ ys, treeAllQueries (fun z => M₂₁.queryBound z ≤ q₂₁) (C₂.tree y r)) :
    (beigelCheckListTree M₂₁ C₂ r ys).BoundedBy (ys.length * (qC₂ * q₂₁)) := by
  induction ys with
  | nil => simp [beigelCheckListTree, OracleTree.BoundedBy]
  | cons y ys ih =>
    simp only [beigelCheckListTree, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm]
    have hyC : (C₂.tree y r).BoundedBy qC₂ :=
      (C₂.tree_bounded y r).mono (hC₂ y (List.mem_cons_self ..))
    have hyM : treeAllQueries (fun z => (M₂₁.tree z).BoundedBy q₂₁) (C₂.tree y r) := by
      have hall := hM₂₁ y (List.mem_cons_self ..)
      have monoQ : ∀ (t : OracleTree γ δ Bool),
          treeAllQueries (fun z => M₂₁.queryBound z ≤ q₂₁) t →
          treeAllQueries (fun z => (M₂₁.tree z).BoundedBy q₂₁) t := by
        intro t
        induction t with
        | done _ => intro _; simp [treeAllQueries]
        | query z cont ih' =>
          intro hq
          exact ⟨(M₂₁.tree_bounded z).mono hq.1, fun b => ih' b (hq.2 b)⟩
      exact monoQ _ hall
    refine (boundedBy_subst_of_allQueries hyC hyM).bind fun _ => ?_
    exact (ih (fun y' hy' => hC₂ y' (List.mem_cons_of_mem _ hy'))
      (fun y' hy' => hM₂₁ y' (List.mem_cons_of_mem _ hy'))).map _

private theorem substCollect_bounded_with_check {α β γ δ R : Type} [DecidableEq β] [Fintype R]
    {f₁ : α → β} {f₂ : γ → δ}
    (M₂₁ : TuringReduction f₂ f₁) (C₂ : ProgramChecker γ δ R) (r : R)
    (q₂₁ qC₂ : Nat) (px : β)
    (t : OracleTree γ δ β) (b₁ : Nat) (ht : t.BoundedBy b₁)
    (hQ : treeAllQueries (fun y =>
      M₂₁.queryBound y ≤ q₂₁ ∧ C₂.queryBound y ≤ qC₂ ∧
      treeAllQueries (fun z => M₂₁.queryBound z ≤ q₂₁) (C₂.tree y r)) t) :
    ((treeSubstCollect M₂₁.tree t).bind fun res =>
      if px == res.1 then beigelCheckListTree M₂₁ C₂ r res.2 else .done false).BoundedBy
      (b₁ * q₂₁ + b₁ * (qC₂ * q₂₁)) := by
  have haux : ∀ (acc : List γ),
      (∀ y ∈ acc, C₂.queryBound y ≤ qC₂) →
      (∀ y ∈ acc, treeAllQueries (fun z => M₂₁.queryBound z ≤ q₂₁) (C₂.tree y r)) →
      ((treeSubstCollect M₂₁.tree t).bind fun res =>
        if px == res.1 then beigelCheckListTree M₂₁ C₂ r (acc.reverse ++ res.2)
        else .done false).BoundedBy
        (b₁ * q₂₁ + (acc.length + b₁) * (qC₂ * q₂₁)) := by
    induction t generalizing b₁ with
    | done out =>
      intro acc haccC haccM
      simp only [treeSubstCollect, OracleTree.bind]
      split_ifs
      · have hbd := boundedBy_beigelCheckListTree M₂₁ C₂ r qC₂ q₂₁ (acc.reverse ++ [])
          (fun y hy => by simpa using haccC y (by simpa using hy))
          (fun y hy => by simpa using haccM y (by simpa using hy))
        have hlen : (acc.reverse ++ []).length = acc.length := by simp
        rw [hlen] at hbd
        refine hbd.mono ?_
        have hle : acc.length ≤ acc.length + b₁ := Nat.le_add_right _ _
        calc acc.length * (qC₂ * q₂₁)
            ≤ (acc.length + b₁) * (qC₂ * q₂₁) := Nat.mul_le_mul_right _ hle
          _ ≤ b₁ * q₂₁ + (acc.length + b₁) * (qC₂ * q₂₁) := Nat.le_add_left _ _
      · simp [OracleTree.BoundedBy]
    | query y cont ih =>
      intro acc haccC haccM
      cases b₁ with
      | zero => exact False.elim ht
      | succ m =>
        simp only [treeSubstCollect]
        have hbind_assoc : ∀ (t₁ : OracleTree α β δ) (k₁ : δ → OracleTree α β (β × List γ))
            (k₂ : β × List γ → OracleTree α β Bool),
            (t₁.bind k₁).bind k₂ = t₁.bind fun b => (k₁ b).bind k₂ := by
          intro t₁
          induction t₁ with
          | done _ => intro _ _; rfl
          | query _ _ ih1 => intro k₁ k₂; simp only [OracleTree.bind]; congr; funext b; exact ih1 b k₁ k₂
        have hmap_bind : ∀ (t₁ : OracleTree α β (β × List γ))
            (f : β × List γ → β × List γ) (k₂ : β × List γ → OracleTree α β Bool),
            (t₁.map f).bind k₂ = t₁.bind fun p => k₂ (f p) := by
          intro t₁
          induction t₁ with
          | done _ => intro _ _; rfl
          | query _ _ ih1 => intro f k₂; simp only [OracleTree.map, OracleTree.bind]; congr; funext b; exact ih1 b f k₂
        rw [hbind_assoc]
        have hbd_y : (M₂₁.tree y).BoundedBy q₂₁ := (M₂₁.tree_bounded y).mono hQ.1.1
        have hrew : (m + 1) * q₂₁ + (acc.length + (m + 1)) * (qC₂ * q₂₁) =
            q₂₁ + (m * q₂₁ + ((y :: acc).length + m) * (qC₂ * q₂₁)) := by
          simp only [List.length_cons]
          ring
        rw [hrew]
        refine hbd_y.bind fun ans => ?_
        rw [hmap_bind]
        have heq_app : ∀ res : β × List γ,
            acc.reverse ++ (y :: res.2) = (y :: acc).reverse ++ res.2 := by
          intro res; simp [List.reverse_cons, List.append_assoc]
        simp_rw [heq_app]
        refine ih ans m (ht ans) (hQ.2 ans) (y :: acc) ?_ ?_
        · intro y' hy'
          rcases List.mem_cons.mp hy' with rfl | hmem
          · exact hQ.1.2.1
          · exact haccC y' hmem
        · intro y' hy'
          rcases List.mem_cons.mp hy' with rfl | hmem
          · exact hQ.1.2.2
          · exact haccM y' hmem
  simpa only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add] using
    haux [] (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)

/-- **Beigel's Compiled Program Checker (`beigelChecker`):**
Given `E : TuringEquiv f₁ f₂`, a program checker `C₂` for `f₂`, and per-input query bounds `q₂₁, qC₂`
bounding the reduction targets of `E.toFun.tree x`, builds a program checker for `f₁` over the
EXACT same randomness space `(R, C₂.dist)`. -/
def beigelChecker {α β γ δ R : Type} [DecidableEq β] [Fintype R]
    {f₁ : α → β} {f₂ : γ → δ}
    (E : TuringEquiv f₁ f₂) (C₂ : ProgramChecker γ δ R)
    (q₂₁ qC₂ : α → Nat)
    (hbound : ∀ x r, treeAllQueries (fun y =>
      E.invFun.queryBound y ≤ q₂₁ x ∧ C₂.queryBound y ≤ qC₂ x ∧
      treeAllQueries (fun z => E.invFun.queryBound z ≤ q₂₁ x) (C₂.tree y r)) (E.toFun.tree x)) :
    ProgramChecker α β R where
  dist := C₂.dist
  queryBound x := 1 + (E.toFun.queryBound x * q₂₁ x + E.toFun.queryBound x * (qC₂ x * q₂₁ x))
  tree x r :=
    (OracleTree.singleQuery x).bind fun px =>
      (treeSubstCollect E.invFun.tree (E.toFun.tree x)).bind fun res =>
        if px == res.1 then beigelCheckListTree E.invFun C₂ r res.2 else .done false
  tree_bounded x r :=
    (OracleTree.boundedBy_singleQuery x).bind fun px =>
      substCollect_bounded_with_check E.invFun C₂ r (q₂₁ x) (qC₂ x) px
        (E.toFun.tree x) (E.toFun.queryBound x) (E.toFun.tree_bounded x) (hbound x r)

/-- Exact run formula for `beigelChecker`. -/
theorem beigelChecker_run {α β γ δ R : Type} [DecidableEq β] [Fintype R]
    {f₁ : α → β} {f₂ : γ → δ}
    (E : TuringEquiv f₁ f₂) (C₂ : ProgramChecker γ δ R)
    (q₂₁ qC₂ : α → Nat) (hbound) (P₁ : α → β) (x : α) (r : R) :
    let P₂ := fun y => (E.invFun.tree y).eval P₁
    (beigelChecker E C₂ q₂₁ qC₂ hbound).run P₁ x r =
      (if P₁ x == (E.toFun.tree x).eval P₂ then
        ((E.toFun.tree x).visitedQueries P₂).all fun y => C₂.run P₂ y r
      else false) := by
  intro P₂
  unfold ProgramChecker.run beigelChecker
  simp only [OracleTree.eval_bind, OracleTree.eval_singleQuery, eval_treeSubstCollect]
  split_ifs
  · exact eval_beigelCheckListTree E.invFun C₂ r P₁ _
  · rfl

/-- **Beigel's Reduction-Preservation Theorem — Perfect Completeness (`bk95_beigel_perfect_checker`):**
If `f₁ ≡_T f₂` via `E` and `C₂` is a `(1, ε)`-program checker for `f₂` (`0 ≤ ε`), then
`beigelChecker E C₂ ...` is a `(1, ε)`-program checker for `f₁`! -/
theorem bk95_beigel_perfect_checker {α β γ δ R : Type} [DecidableEq β] [Fintype R]
    {f₁ : α → β} {f₂ : γ → δ} {ε : ℚ} (hε : 0 ≤ ε)
    (E : TuringEquiv f₁ f₂) {C₂ : ProgramChecker γ δ R}
    (q₂₁ qC₂ : α → Nat) (hbound)
    (hC₂ : IsPerfectProgramChecker C₂ f₂ ε) :
    IsPerfectProgramChecker (beigelChecker E C₂ q₂₁ qC₂ hbound) f₁ ε := by
  constructor
  · intro x
    refine probEvent_eq_one_of_forall _ _ fun r hpos => ?_
    rw [beigelChecker_run]
    have hP₂ : (fun y => (E.invFun.tree y).eval f₁) = f₂ := funext E.invFun.correct
    simp only [hP₂, E.toFun.correct x, beq_self_eq_true, ↓reduceIte, List.all_eq_true]
    intro y _
    exact forall_true_of_probEvent_eq_one (hC₂.1 y) r hpos
  · intro P₁ x hne
    set P₂ : γ → δ := fun y => (E.invFun.tree y).eval P₁
    by_cases hmatch : P₁ x = (E.toFun.tree x).eval P₂
    · have htree_ne : (E.toFun.tree x).eval P₂ ≠ (E.toFun.tree x).eval f₂ := by
        rw [E.toFun.correct x, ← hmatch]
        exact hne
      obtain ⟨y_star, hy_mem, hy_ne⟩ := (E.toFun.tree x).exists_disagreeing_query htree_ne
      calc (beigelChecker E C₂ q₂₁ qC₂ hbound).acceptProb P₁ x
          ≤ C₂.acceptProb P₂ y_star := by
            unfold ProgramChecker.acceptProb
            refine probEvent_mono C₂.dist fun r hr => ?_
            rw [beigelChecker_run] at hr
            have hm' : P₁ x = (E.toFun.tree x).eval (fun y => (E.invFun.tree y).eval P₁) := hmatch
            simp only [hm', beq_self_eq_true, ↓reduceIte, List.all_eq_true] at hr
            exact hr y_star hy_mem
        _ ≤ ε := hC₂.2 P₂ y_star hy_ne
    · have hzero : (beigelChecker E C₂ q₂₁ qC₂ hbound).acceptProb P₁ x = 0 := by
        refine probEvent_eq_zero_of_forall _ _ fun r _ => ?_
        rw [beigelChecker_run]
        have hm' : P₁ x ≠ (E.toFun.tree x).eval (fun y => (E.invFun.tree y).eval P₁) := hmatch
        simp [hm']
      rw [hzero]
      exact hε

/-- **Beigel's Theorem — Two-Sided Completeness (`bk95_beigel_two_sided_checker`):**
If `C₂` has completeness `1 - δ` (`0 ≤ δ`) and soundness `ε` (`0 ≤ ε`), and `E.toFun` makes at
most `m` queries on `x`, then `beigelChecker` achieves completeness `1 - m * δ` on `x` and
exact soundness `ε`! -/
theorem bk95_beigel_two_sided_checker {α β γ δ R : Type} [DecidableEq β] [Fintype R]
    {f₁ : α → β} {f₂ : γ → δ} {δ_err ε : ℚ} (hδ : 0 ≤ δ_err) (hε : 0 ≤ ε)
    (E : TuringEquiv f₁ f₂) {C₂ : ProgramChecker γ δ R}
    (q₂₁ qC₂ : α → Nat) (hbound)
    (hC₂ : IsProgramChecker C₂ f₂ (1 - δ_err) ε) :
    (∀ x : α, 1 - (E.toFun.queryBound x : ℚ) * δ_err ≤
      (beigelChecker E C₂ q₂₁ qC₂ hbound).acceptProb f₁ x) ∧
    HasSoundness (beigelChecker E C₂ q₂₁ qC₂ hbound) f₁ ε := by
  constructor
  · intro x
    have hP₂ : (fun y => (E.invFun.tree y).eval f₁) = f₂ := funext E.invFun.correct
    set ys := (E.toFun.tree x).visitedQueries f₂
    have hfail : 1 - (beigelChecker E C₂ q₂₁ qC₂ hbound).acceptProb f₁ x =
        probEvent C₂.dist (fun r => ys.any fun y => !C₂.run f₂ y r) := by
      unfold ProgramChecker.acceptProb
      rw [← probEvent_compl]
      congr 1
      funext r
      rw [beigelChecker_run]
      simp only [hP₂, E.toFun.correct x, beq_self_eq_true, ↓reduceIte]
      have hnot_all : ∀ l : List γ,
          (!(l.all fun y => C₂.run f₂ y r)) = (l.any fun y => !C₂.run f₂ y r) := by
        intro l
        induction l with
        | nil => rfl
        | cons y l' ih => simp only [List.all_cons, List.any_cons, Bool.not_and, ih]
      exact hnot_all ys
    have hunion := probEvent_list_any_le C₂.dist ys (fun y r => !C₂.run f₂ y r)
    have hterm : ∀ y ∈ ys, probEvent C₂.dist (fun r => !C₂.run f₂ y r) ≤ δ_err := by
      intro y _
      rw [probEvent_compl]
      have hc := hC₂.1 y
      unfold ProgramChecker.acceptProb at hc
      linarith
    have hsum_le_aux : ∀ l : List γ,
        (∀ y ∈ l, probEvent C₂.dist (fun r => !C₂.run f₂ y r) ≤ δ_err) →
        (l.map fun y => probEvent C₂.dist (fun r => !C₂.run f₂ y r)).sum ≤
          (l.length : ℚ) * δ_err := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons y l' ih =>
        intro hl
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        push_cast
        have hy := hl y (List.mem_cons_self ..)
        have hrest := ih (fun y' hy' => hl y' (List.mem_cons_of_mem _ hy'))
        linarith
    have hsum_le := hsum_le_aux ys hterm
    have hlen_le : ys.length ≤ E.toFun.queryBound x :=
      OracleTree.queriesUsed_le_of_boundedBy (E.toFun.tree_bounded x) f₂
    have hlenQ : (ys.length : ℚ) ≤ (E.toFun.queryBound x : ℚ) := by exact_mod_cast hlen_le
    have hmul : (ys.length : ℚ) * δ_err ≤ (E.toFun.queryBound x : ℚ) * δ_err :=
      mul_le_mul_of_nonneg_right hlenQ hδ
    linarith
  · intro P₁ x hne
    set P₂ : γ → δ := fun y => (E.invFun.tree y).eval P₁
    by_cases hmatch : P₁ x = (E.toFun.tree x).eval P₂
    · have htree_ne : (E.toFun.tree x).eval P₂ ≠ (E.toFun.tree x).eval f₂ := by
        rw [E.toFun.correct x, ← hmatch]
        exact hne
      obtain ⟨y_star, hy_mem, hy_ne⟩ := (E.toFun.tree x).exists_disagreeing_query htree_ne
      calc (beigelChecker E C₂ q₂₁ qC₂ hbound).acceptProb P₁ x
          ≤ C₂.acceptProb P₂ y_star := by
            unfold ProgramChecker.acceptProb
            refine probEvent_mono C₂.dist fun r hr => ?_
            rw [beigelChecker_run] at hr
            have hm' : P₁ x = (E.toFun.tree x).eval (fun y => (E.invFun.tree y).eval P₁) := hmatch
            simp only [hm', beq_self_eq_true, ↓reduceIte, List.all_eq_true] at hr
            exact hr y_star hy_mem
        _ ≤ ε := hC₂.2 P₂ y_star hy_ne
    · have hzero : (beigelChecker E C₂ q₂₁ qC₂ hbound).acceptProb P₁ x = 0 := by
        refine probEvent_eq_zero_of_forall _ _ fun r _ => ?_
        rw [beigelChecker_run]
        have hm' : P₁ x ≠ (E.toFun.tree x).eval (fun y => (E.invFun.tree y).eval P₁) := hmatch
        simp [hm']
      rw [hzero]
      exact hε

/-- **Uniform-Budget Beigel Equivalence (`bk95_checkable_closed_under_equiv`):**
For any mutually Turing-equivalent functions `f₁ ≡_T f₂` with uniformly bounded query budgets,
existence of a uniform-budget `(1, ε)`-program checker over `R` is invariant under Turing
equivalence! -/
theorem bk95_checkable_closed_under_equiv {α β γ δ R : Type}
    [DecidableEq β] [DecidableEq δ] [Fintype R]
    {f₁ : α → β} {f₂ : γ → δ} {ε : ℚ} (hε : 0 ≤ ε)
    (E : TuringEquiv f₁ f₂)
    (B₁₂ B₂₁ : Nat)
    (hB₁₂ : ∀ x, E.toFun.queryBound x ≤ B₁₂)
    (hB₂₁ : ∀ y, E.invFun.queryBound y ≤ B₂₁) :
    (∃ (C₁ : ProgramChecker α β R) (Q₁ : Nat),
      (∀ x, C₁.queryBound x ≤ Q₁) ∧ IsPerfectProgramChecker C₁ f₁ ε) ↔
    (∃ (C₂ : ProgramChecker γ δ R) (Q₂ : Nat),
      (∀ y, C₂.queryBound y ≤ Q₂) ∧ IsPerfectProgramChecker C₂ f₂ ε) := by
  have allQ_const : ∀ {X Y Z : Type} {P : X → Prop} (t : OracleTree X Y Z),
      (∀ x, P x) → treeAllQueries P t := by
    intro X Y Z P t hP
    induction t with
    | done _ => simp [treeAllQueries]
    | query x cont ih => exact ⟨hP x, fun b => ih b⟩
  constructor
  · rintro ⟨C₁, Q₁, hQ₁, hC₁⟩
    let E' : TuringEquiv f₂ f₁ := ⟨E.invFun, E.toFun⟩
    refine ⟨beigelChecker E' C₁ (fun _ => B₁₂) (fun _ => Q₁)
      (fun y r => allQ_const _ fun x => ⟨hB₁₂ x, hQ₁ x, allQ_const _ hB₁₂⟩),
      1 + (B₂₁ * B₁₂ + B₂₁ * (Q₁ * B₁₂)), fun y => ?_,
      bk95_beigel_perfect_checker hε E' _ _ _ hC₁⟩
    simp only [beigelChecker, E']
    have h1 : E.invFun.queryBound y * B₁₂ ≤ B₂₁ * B₁₂ := Nat.mul_le_mul_right B₁₂ (hB₂₁ y)
    have h2 : E.invFun.queryBound y * (Q₁ * B₁₂) ≤ B₂₁ * (Q₁ * B₁₂) :=
      Nat.mul_le_mul_right (Q₁ * B₁₂) (hB₂₁ y)
    omega
  · rintro ⟨C₂, Q₂, hQ₂, hC₂⟩
    refine ⟨beigelChecker E C₂ (fun _ => B₂₁) (fun _ => Q₂)
      (fun x r => allQ_const _ fun y => ⟨hB₂₁ y, hQ₂ y, allQ_const _ hB₂₁⟩),
      1 + (B₁₂ * B₂₁ + B₁₂ * (Q₂ * B₂₁)), fun x => ?_,
      bk95_beigel_perfect_checker hε E _ _ _ hC₂⟩
    simp only [beigelChecker]
    have h1 : E.toFun.queryBound x * B₂₁ ≤ B₁₂ * B₂₁ := Nat.mul_le_mul_right B₂₁ (hB₁₂ x)
    have h2 : E.toFun.queryBound x * (Q₂ * B₂₁) ≤ B₁₂ * (Q₂ * B₂₁) :=
      Nat.mul_le_mul_right (Q₂ * B₂₁) (hB₁₂ x)
    omega

end BeigelTheorem

/-! ## Section 3: `IP`–Checker Equivalence & `#SAT` / `QBF` (`PSPACE`) Program Checkers -/

section IPAndPSPACECheckers

/-- **Blum–Kannan (1995) `IP`–Checker Characterization Summary
(`bk95_ip_with_oracle_prover_iff_checker`):**
Combines:
1. Unconditional forward compilation: any `(c, s)`-sound `OracleProverIP` for `L : α → Bool`
   (sound against arbitrary stateful provers) yields a `(c, s)`-program checker for `L`.
2. Exact biconditional with functional-prover interactive proofs (`FunctionalProverIP`).
3. Exact certificate characterization for deterministic `0`-error checkers. -/
theorem bk95_ip_with_oracle_prover_iff_checker {α M R : Type} [Fintype R]
    (L : α → Bool) (c s : ℚ) :
    ((∃ S : OracleProverIP α Bool M R, HasOracleProverIP S L c s) →
      ∃ C : ProgramChecker α Bool R, IsProgramChecker C L c s) ∧
    ((∃ C : ProgramChecker α Bool R, IsProgramChecker C L c s) ↔
      (∃ F : FunctionalProverIP α R, IsFunctionalProverIP F L c s)) ∧
    (∀ C : ProgramChecker α Bool Unit, IsDeterministicChecker C L →
      ∀ x b, L x = b ↔ ∃ P : α → Bool, P x = b ∧ C.run P x () = true) :=
  ⟨fun ⟨S, hS⟩ => ⟨checkerOfOracleProverIP S, bk95_prover_in_pl_implies_checker hS⟩,
   bk95_checker_iff_functional_ip L c s,
   fun _ hdet x b => bk95_deterministic_checker_implies_cert hdet x b⟩

/-! ### Exact `ℚ` Lagrange Interpolation at `0, 1, ..., d` -/

/-- Lagrange basis polynomial on nodes `{0, 1, ..., d} ⊆ ℚ` for index `i : Fin (d + 1)`. -/
noncomputable def lagrangeBasisNat (d : Nat) (i : Fin (d + 1)) : Polynomial ℚ :=
  ∏ j ∈ Finset.univ.erase i,
    Polynomial.C (((i.val : ℚ) - (j.val : ℚ))⁻¹) * (Polynomial.X - Polynomial.C (j.val : ℚ))

/-- Lagrange interpolating polynomial on `{0, 1, ..., d} ⊆ ℚ` matching values `vals : Fin (d + 1) → ℚ`. -/
noncomputable def lagrangeInterpNat (d : Nat) (vals : Fin (d + 1) → ℚ) : Polynomial ℚ :=
  ∑ i : Fin (d + 1), Polynomial.C (vals i) * lagrangeBasisNat d i

/-- Degree of `lagrangeBasisNat d i` is at most `d`. -/
theorem natDegree_lagrangeBasisNat_le (d : Nat) (i : Fin (d + 1)) :
    (lagrangeBasisNat d i).natDegree ≤ d := by
  unfold lagrangeBasisNat
  calc (∏ j ∈ Finset.univ.erase i,
          Polynomial.C (((i.val : ℚ) - (j.val : ℚ))⁻¹) *
            (Polynomial.X - Polynomial.C (j.val : ℚ))).natDegree
      ≤ ∑ j ∈ Finset.univ.erase i,
          (Polynomial.C (((i.val : ℚ) - (j.val : ℚ))⁻¹) *
            (Polynomial.X - Polynomial.C (j.val : ℚ))).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc (Polynomial.C _ * (Polynomial.X - Polynomial.C (j.val : ℚ))).natDegree
            ≤ (Polynomial.C (((i.val : ℚ) - (j.val : ℚ))⁻¹)).natDegree +
                (Polynomial.X - Polynomial.C (j.val : ℚ)).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + 1 := by
              rw [Polynomial.natDegree_C]
              exact Nat.add_le_add_left (Polynomial.natDegree_X_sub_C_le (j.val : ℚ)) 0
          _ = 1 := rfl
    _ = (Finset.univ.erase i).card := by simp
    _ = d := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        omega

/-- Degree of `lagrangeInterpNat d vals` is at most `d`. -/
theorem natDegree_lagrangeInterpNat_le (d : Nat) (vals : Fin (d + 1) → ℚ) :
    (lagrangeInterpNat d vals).natDegree ≤ d := by
  unfold lagrangeInterpNat
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  calc (Polynomial.C (vals i) * lagrangeBasisNat d i).natDegree
      ≤ (Polynomial.C (vals i)).natDegree + (lagrangeBasisNat d i).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 0 + d := by
        rw [Polynomial.natDegree_C]
        exact Nat.add_le_add_left (natDegree_lagrangeBasisNat_le d i) 0
    _ = d := Nat.zero_add d

/-- `lagrangeBasisNat d i` evaluates to `1` at `i` and `0` at every `k ≠ i`. -/
theorem eval_lagrangeBasisNat (d : Nat) (i k : Fin (d + 1)) :
    (lagrangeBasisNat d i).eval (k.val : ℚ) = if k = i then 1 else 0 := by
  unfold lagrangeBasisNat
  rw [Polynomial.eval_prod]
  by_cases hki : k = i
  · subst hki
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun j hj => ?_
    have hji : j ≠ k := Finset.ne_of_mem_erase hj
    have hne : (k.val : ℚ) - (j.val : ℚ) ≠ 0 := by
      intro h0
      have hcast : (k.val : ℚ) = (j.val : ℚ) := sub_eq_zero.mp h0
      have hnat : k.val = j.val := Nat.cast_injective hcast
      exact hji (Fin.ext hnat.symm)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    exact inv_mul_cancel₀ hne
  · simp only [hki, ↓reduceIte]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩) ?_
    simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]

/-- `lagrangeInterpNat d vals` reproduces `vals k` at every node `k : Fin (d + 1)`. -/
theorem eval_lagrangeInterpNat (d : Nat) (vals : Fin (d + 1) → ℚ) (k : Fin (d + 1)) :
    (lagrangeInterpNat d vals).eval (k.val : ℚ) = vals k := by
  unfold lagrangeInterpNat
  rw [Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single k]
  · simp [eval_lagrangeBasisNat]
  · intro i _ hik
    simp [eval_lagrangeBasisNat, Ne.symm hik]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- Uniqueness of polynomial interpolation over `ℚ`: any `p : Polynomial ℚ` of degree `≤ d` is
recovered identically by `lagrangeInterpNat d (fun k => p.eval k)`. -/
theorem lagrangeInterpNat_eq_of_natDegree_le {d : Nat} {p : Polynomial ℚ}
    (hdeg : p.natDegree ≤ d) :
    lagrangeInterpNat d (fun k : Fin (d + 1) => p.eval (k.val : ℚ)) = p := by
  set q := lagrangeInterpNat d (fun k : Fin (d + 1) => p.eval (k.val : ℚ))
  by_contra hne
  have hsub_ne : q - p ≠ 0 := sub_ne_zero.mpr hne
  have hsub_deg : (q - p).natDegree ≤ d :=
    le_trans (Polynomial.natDegree_sub_le q p) (max_le (natDegree_lagrangeInterpNat_le d _) hdeg)
  let pts : Finset ℚ := Finset.univ.image (fun k : Fin (d + 1) => (k.val : ℚ))
  have hcard_pts : pts.card = d + 1 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Fin.ext (Nat.cast_injective hab)
  have hsub_roots : pts ⊆ (q - p).roots.toFinset := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, eval_lagrangeInterpNat, sub_self]
  have hle : d + 1 ≤ d := by
    calc d + 1 = pts.card := hcard_pts.symm
      _ ≤ (q - p).roots.toFinset.card := Finset.card_le_card hsub_roots
      _ ≤ (q - p).roots.card := Multiset.toFinset_card_le _
      _ ≤ (q - p).natDegree := Polynomial.card_roots' _
      _ ≤ d := hsub_deg
  omega

/-- Root-counting bound on `Fin S ⊆ ℚ`: two distinct polynomials of degree `≤ d` agree on at most
`d` points of `{0, 1, ..., S - 1}`. -/
theorem card_agree_fin_le_of_ne {d S : Nat} {p q : Polynomial ℚ}
    (hne : p ≠ q) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    (Finset.univ.filter fun r : Fin S => p.eval (r.val : ℚ) = q.eval (r.val : ℚ)).card ≤ d := by
  have hsub_ne : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hsub_deg : (p - q).natDegree ≤ d := le_trans (Polynomial.natDegree_sub_le p q) (max_le hp hq)
  set A := Finset.univ.filter fun r : Fin S => p.eval (r.val : ℚ) = q.eval (r.val : ℚ)
  have hinj : Function.Injective (fun r : Fin S => (r.val : ℚ)) := fun a b hab =>
    Fin.ext (Nat.cast_injective hab)
  have hsub_roots : A.image (fun r : Fin S => (r.val : ℚ)) ⊆ (p - q).roots.toFinset := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, (Finset.mem_filter.mp hr).2, sub_self]
  calc A.card = (A.image (fun r : Fin S => (r.val : ℚ))).card :=
        (Finset.card_image_of_injective A hinj).symm
    _ ≤ (p - q).roots.toFinset.card := Finset.card_le_card hsub_roots
    _ ≤ (p - q).roots.card := Multiset.toFinset_card_le _
    _ ≤ (p - q).natDegree := Polynomial.card_roots' _
    _ ≤ d := hsub_deg

/-! ### Arithmetization of `Formula n`, `#SAT`, and `QBF` (`SelfReduciblePSPACE.evalQBF`) -/

/-- Exact rational arithmetization of a propositional `Formula n`. -/
def arithFormula {n : Nat} : Formula n → (Fin n → ℚ) → ℚ
  | .var i, a => a i
  | .falsum, _ => 0
  | .conj f g, a => arithFormula f a * arithFormula g a
  | .neg f, a => 1 - arithFormula f a

/-- Syntactic algebraic degree of `Formula n`. -/
def formulaDegree {n : Nat} : Formula n → Nat
  | .var _ => 1
  | .falsum => 0
  | .conj f g => formulaDegree f + formulaDegree g
  | .neg f => formulaDegree f

/-- Embed a Boolean assignment `a : Fin n → Bool` into `{0, 1}^n ⊆ ℚ^n`. -/
def boolAssignToRat {n : Nat} (a : Assignment n) : Fin n → ℚ :=
  fun i => if a i then 1 else 0

/-- `arithFormula f` agrees with `f.eval` on every Boolean assignment `a : Assignment n`. -/
theorem arithFormula_boolAssign {n : Nat} (f : Formula n) (a : Assignment n) :
    arithFormula f (boolAssignToRat a) = if f.eval a then 1 else 0 := by
  induction f with
  | var i => rfl
  | falsum => rfl
  | conj f g ihf ihg =>
    simp only [arithFormula, Formula.eval, ihf, ihg]
    have hmul : ∀ b₁ b₂ : Bool,
        ((if b₁ = true then (1 : ℚ) else 0) * (if b₂ = true then 1 else 0)) =
          if (b₁ && b₂) = true then 1 else 0 := by
      intro b₁ b₂; cases b₁ <;> cases b₂ <;> norm_num
    exact hmul (f.eval a) (g.eval a)
  | neg f ih =>
    simp only [arithFormula, Formula.eval, ih]
    have hneg : ∀ b : Bool,
        (1 - if b = true then (1 : ℚ) else 0) = if (!b) = true then 1 else 0 := by
      intro b; cases b <;> norm_num
    exact hneg (f.eval a)

/-- `arithFormula` commutes with `Formula.restrict`. -/
theorem arithFormula_restrict {n : Nat} (f : Formula (n + 1)) (b : Bool) (a : Fin n → ℚ) :
    arithFormula (f.restrict b) a =
      arithFormula f (Fin.cases (if b then (1 : ℚ) else 0) a) := by
  induction f with
  | var i =>
    refine Fin.cases ?_ (fun j => ?_) i
    · cases b <;> simp [Formula.restrict, arithFormula]
    · simp [Formula.restrict, arithFormula]
  | falsum => rfl
  | conj f g ihf ihg => simp [Formula.restrict, arithFormula, ihf, ihg]
  | neg f ih => simp [Formula.restrict, arithFormula, ih]

/-- Univariate polynomial slice `t ↦ arithFormula f (Fin.cases t a)` of degree `≤ formulaDegree f`. -/
noncomputable def arithFormulaPoly {n : Nat} : Formula (n + 1) → (Fin n → ℚ) → Polynomial ℚ
  | .var i, a => Fin.cases Polynomial.X (fun j => Polynomial.C (a j)) i
  | .falsum, _ => 0
  | .conj f g, a => arithFormulaPoly f a * arithFormulaPoly g a
  | .neg f, a => 1 - arithFormulaPoly f a

/-- Evaluation of `arithFormulaPoly f a` at `t : ℚ` equals `arithFormula f (Fin.cases t a)`. -/
theorem eval_arithFormulaPoly {n : Nat} (f : Formula (n + 1)) (a : Fin n → ℚ) (t : ℚ) :
    (arithFormulaPoly f a).eval t = arithFormula f (Fin.cases t a) := by
  induction f with
  | var i =>
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [arithFormulaPoly, arithFormula]
  | falsum => simp [arithFormulaPoly, arithFormula]
  | conj f g ihf ihg => simp [arithFormulaPoly, arithFormula, ihf, ihg]
  | neg f ih => simp [arithFormulaPoly, arithFormula, ih]

/-- Degree of `arithFormulaPoly f a` is bounded by `formulaDegree f`. -/
theorem natDegree_arithFormulaPoly_le {n : Nat} (f : Formula (n + 1)) (a : Fin n → ℚ) :
    (arithFormulaPoly f a).natDegree ≤ formulaDegree f := by
  induction f with
  | var i =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [arithFormulaPoly, formulaDegree]
    · simp [arithFormulaPoly, formulaDegree]
  | falsum => simp [arithFormulaPoly, formulaDegree]
  | conj f g ihf ihg =>
    calc (arithFormulaPoly f a * arithFormulaPoly g a).natDegree
        ≤ (arithFormulaPoly f a).natDegree + (arithFormulaPoly g a).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ formulaDegree f + formulaDegree g := Nat.add_le_add ihf ihg
  | neg f ih =>
    calc (1 - arithFormulaPoly f a).natDegree
        ≤ max (1 : Polynomial ℚ).natDegree (arithFormulaPoly f a).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ ≤ formulaDegree f := by
          simp only [Polynomial.natDegree_one, Nat.zero_max]
          exact ih

/-- Generalized fold operator kind for arithmetized interactive proofs:
`sum` (`#SAT`: `a + b`), `existsOp` (`∃`: `1 - (1 - a) * (1 - b)`), `forallOp` (`∀`: `a * b`). -/
inductive ArithOp : Type where
  -- `#SAT` additive sum `a + b`.
  | sum : ArithOp
  -- Existential quantifier `1 - (1 - a) * (1 - b)`.
  | existsOp : ArithOp
  -- Universal quantifier `a * b`.
  | forallOp : ArithOp
  deriving DecidableEq, Repr

/-- Evaluate `ArithOp` on two rational values. -/
def ArithOp.eval : ArithOp → ℚ → ℚ → ℚ
  | .sum, a, b => a + b
  | .existsOp, a, b => 1 - (1 - a) * (1 - b)
  | .forallOp, a, b => a * b

/-- Evaluate `ArithOp` on two univariate polynomials over `ℚ`. -/
noncomputable def ArithOp.evalPoly : ArithOp → Polynomial ℚ → Polynomial ℚ → Polynomial ℚ
  | .sum, p, q => p + q
  | .existsOp, p, q => 1 - (1 - p) * (1 - q)
  | .forallOp, p, q => p * q

/-- `ArithOp.evalPoly` commutes with `Polynomial.eval`. -/
theorem ArithOp.eval_evalPoly (op : ArithOp) (p q : Polynomial ℚ) (t : ℚ) :
    (op.evalPoly p q).eval t = op.eval (p.eval t) (q.eval t) := by
  cases op <;> simp [ArithOp.evalPoly, ArithOp.eval]

/-- Degree multiplier of an `ArithOp` (`1` for `sum`, `2` for multiplicative `existsOp`/`forallOp`). -/
def ArithOp.degMul : ArithOp → Nat
  | .sum => 1
  | .existsOp => 2
  | .forallOp => 2

/-- Degree bound for `ArithOp.evalPoly p q`. -/
theorem ArithOp.natDegree_evalPoly_le (op : ArithOp) {d : Nat} {p q : Polynomial ℚ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    (op.evalPoly p q).natDegree ≤ op.degMul * d := by
  cases op with
  | sum =>
    simp only [ArithOp.evalPoly, ArithOp.degMul, Nat.one_mul]
    exact le_trans (Polynomial.natDegree_add_le p q) (max_le hp hq)
  | existsOp =>
    simp only [ArithOp.evalPoly, ArithOp.degMul]
    have h1 : (1 - p).natDegree ≤ d := by
      calc (1 - p).natDegree ≤ max (1 : Polynomial ℚ).natDegree p.natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ ≤ d := by simpa using hp
    have h2 : (1 - q).natDegree ≤ d := by
      calc (1 - q).natDegree ≤ max (1 : Polynomial ℚ).natDegree q.natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ ≤ d := by simpa using hq
    have hm : ((1 - p) * (1 - q)).natDegree ≤ 2 * d := by
      calc ((1 - p) * (1 - q)).natDegree ≤ (1 - p).natDegree + (1 - q).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ d + d := Nat.add_le_add h1 h2
        _ = 2 * d := by omega
    calc (1 - (1 - p) * (1 - q)).natDegree
        ≤ max (1 : Polynomial ℚ).natDegree ((1 - p) * (1 - q)).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ ≤ 2 * d := by simpa using hm
  | forallOp =>
    simp only [ArithOp.evalPoly, ArithOp.degMul]
    calc (p * q).natDegree ≤ p.natDegree + q.natDegree := Polynomial.natDegree_mul_le
      _ ≤ d + d := Nat.add_le_add hp hq
      _ = 2 * d := by omega

/-- Recursive hypercube evaluation of an operator list `ops : List ArithOp` on a function
`g : (Fin ops.length → ℚ) → ℚ`. -/
def foldHypercube : (ops : List ArithOp) → ((Fin ops.length → ℚ) → ℚ) → ℚ
  | [], g => g Fin.elim0
  | op :: ops, g =>
    op.eval (foldHypercube ops fun a => g (Fin.cases 0 a))
      (foldHypercube ops fun a => g (Fin.cases 1 a))

/-- Exact `#SAT` count of `f : Formula n` over `{0, 1}^n` in `ℚ`. -/
def countSAT {n : Nat} (f : Formula n) : ℚ :=
  ((Finset.univ.filter fun a : Assignment n => f.eval a = true).card : ℚ)

/-- `foldHypercube (List.replicate n .sum) (arithFormula f)` equals `countSAT f`. -/
theorem foldHypercube_sum_eq_countSAT :
    ∀ {n : Nat} (f : Formula n),
      foldHypercube (List.replicate n ArithOp.sum)
        (fun a => arithFormula f (a ∘ Fin.cast (List.length_replicate).symm)) = countSAT f
  | 0, f => by
    unfold foldHypercube countSAT
    have huniq : ∀ a : Assignment 0, a = Fin.elim0 := fun a => funext fun i => Fin.elim0 i
    have heval : arithFormula f (Fin.elim0 ∘ Fin.cast (rfl : 0 = 0)) =
        if f.eval Fin.elim0 then 1 else 0 := by
      have hsub : (Fin.elim0 ∘ Fin.cast (rfl : 0 = 0)) =
          boolAssignToRat Fin.elim0 := funext fun i => Fin.elim0 i
      rw [hsub]
      exact arithFormula_boolAssign f Fin.elim0
    change arithFormula f (Fin.elim0 ∘ Fin.cast (rfl : 0 = 0)) = _
    rw [heval]
    cases hf : f.eval Fin.elim0 with
    | false =>
      have hemp : (Finset.univ.filter fun a : Assignment 0 => f.eval a = true) = ∅ := by
        ext a; simp [huniq a, hf]
      rw [hemp]; simp
    | true =>
      have huniv : (Finset.univ.filter fun a : Assignment 0 => f.eval a = true) = Finset.univ := by
        ext a; simp [huniq a, hf]
      rw [huniv]; simp
  | n + 1, f => by
    simp only [List.replicate_succ, foldHypercube, ArithOp.eval]
    have h0 : (fun a : Fin (List.replicate n ArithOp.sum).length → ℚ =>
        arithFormula f ((Fin.cases 0 a) ∘ Fin.cast (List.length_replicate).symm)) =
        (fun a => arithFormula (f.restrict false) (a ∘ Fin.cast (List.length_replicate).symm)) := by
      funext a
      rw [arithFormula_restrict]
      congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    have h1 : (fun a : Fin (List.replicate n ArithOp.sum).length → ℚ =>
        arithFormula f ((Fin.cases 1 a) ∘ Fin.cast (List.length_replicate).symm)) =
        (fun a => arithFormula (f.restrict true) (a ∘ Fin.cast (List.length_replicate).symm)) := by
      funext a
      rw [arithFormula_restrict]
      congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    rw [h0, h1, foldHypercube_sum_eq_countSAT (f.restrict false),
      foldHypercube_sum_eq_countSAT (f.restrict true)]
    unfold countSAT
    set S := Finset.univ.filter fun a : Assignment (n + 1) => f.eval a = true
    set S0 := Finset.univ.filter fun a : Assignment n => (f.restrict false).eval a = true
    set S1 := Finset.univ.filter fun a : Assignment n => (f.restrict true).eval a = true
    have hpart : S.card = S0.card + S1.card := by
      let e : Assignment (n + 1) ≃ Bool × Assignment n :=
        { toFun := fun a => (a 0, fun j => a j.succ)
          invFun := fun p => Fin.cases p.1 p.2
          left_inv := fun a => by funext i; refine Fin.cases rfl (fun _ => rfl) i
          right_inv := fun ⟨b, a⟩ => rfl }
      set T := Finset.univ.filter fun p : Bool × Assignment n => f.eval (Fin.cases p.1 p.2) = true
      have hcard_e : S.card = T.card := by
        refine Finset.card_bij (fun a _ => e a) ?_ ?_ ?_
        · intro a ha
          simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          have heq : Fin.cases (e a).1 (e a).2 = a := e.left_inv a
          rw [heq]; exact ha
        · intro a₁ _ a₂ _ h; exact e.injective h
        · intro p hp
          refine ⟨e.symm p, ?_, e.right_inv p⟩
          simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp
      rw [hcard_e]
      have hsplit : T = (S0.image fun a => (false, a)) ∪ (S1.image fun a => (true, a)) := by
        ext ⟨b, a⟩
        cases b with
        | false =>
          simp only [T, S0, S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, Prod.mk.injEq, Bool.true_eq_false, false_and, and_false, exists_false,
            or_false, true_and, exists_eq_right, Formula.eval_restrict]
          rfl
        | true =>
          simp only [T, S0, S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, Prod.mk.injEq, Bool.false_eq_true, false_and, and_false, exists_false,
            false_or, true_and, exists_eq_right, Formula.eval_restrict]
          rfl
      have hdisj : Disjoint (S0.image fun a => (false, a)) (S1.image fun a => (true, a)) := by
        rw [Finset.disjoint_left]
        intro p hp0 hp1
        obtain ⟨a₀, _, rfl⟩ := Finset.mem_image.mp hp0
        obtain ⟨a₁, _, h⟩ := Finset.mem_image.mp hp1
        cases h
      rw [hsplit, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    change (S0.card : ℚ) + (S1.card : ℚ) = (S.card : ℚ)
    rw [hpart]
    push_cast
    rfl

/-- Map a `QBF` quantifier prefix (`true = ∃`, `false = ∀`) to its `List ArithOp`. -/
def qbfOps : List Bool → List ArithOp
  | [] => []
  | true :: qs => ArithOp.existsOp :: qbfOps qs
  | false :: qs => ArithOp.forallOp :: qbfOps qs

/-- Length of `qbfOps qs` equals `qs.length`. -/
@[simp] theorem qbfOps_length (qs : List Bool) : (qbfOps qs).length = qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih => cases q <;> simp [qbfOps, ih]

/-- `foldHypercube (qbfOps qs) (arithFormula f)` equals `if evalQBF qs f then 1 else 0`! -/
theorem foldHypercube_qbfOps_eq_evalQBF :
    ∀ (qs : List Bool) (f : Formula qs.length),
      foldHypercube (qbfOps qs)
        (fun a => arithFormula f (a ∘ Fin.cast (qbfOps_length qs).symm)) =
        if evalQBF qs f then 1 else 0
  | [], f => by
    change arithFormula f (Fin.elim0 ∘ Fin.cast (rfl : 0 = 0)) = if f.eval Fin.elim0 then 1 else 0
    have hsub : (Fin.elim0 ∘ Fin.cast (rfl : 0 = 0)) = boolAssignToRat Fin.elim0 :=
      funext fun i => Fin.elim0 i
    rw [hsub]
    exact arithFormula_boolAssign f Fin.elim0
  | q :: qs, f => by
    have hlen_succ : (q :: qs).length = (qbfOps qs).length + 1 := by
      simp [qbfOps_length]
    have h0 : (fun a : Fin (qbfOps qs).length → ℚ =>
        arithFormula f ((Fin.cases 0 a) ∘ Fin.cast hlen_succ)) =
        (fun a => arithFormula (f.restrict false) (a ∘ Fin.cast (qbfOps_length qs).symm)) := by
      funext a
      rw [arithFormula_restrict]
      congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    have h1 : (fun a : Fin (qbfOps qs).length → ℚ =>
        arithFormula f ((Fin.cases 1 a) ∘ Fin.cast hlen_succ)) =
        (fun a => arithFormula (f.restrict true) (a ∘ Fin.cast (qbfOps_length qs).symm)) := by
      funext a
      rw [arithFormula_restrict]
      congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    have hor : ∀ b₁ b₂ : Bool,
        1 - (1 - if b₁ = true then (1 : ℚ) else 0) * (1 - if b₂ = true then 1 else 0) =
          if (b₁ || b₂) = true then 1 else 0 := by
      intro b₁ b₂; cases b₁ <;> cases b₂ <;> norm_num
    have hand : ∀ b₁ b₂ : Bool,
        ((if b₁ = true then (1 : ℚ) else 0) * (if b₂ = true then 1 else 0)) =
          if (b₁ && b₂) = true then 1 else 0 := by
      intro b₁ b₂; cases b₁ <;> cases b₂ <;> norm_num
    cases q with
    | true =>
      simp only [qbfOps, foldHypercube, ArithOp.eval, evalQBF]
      rw [h0, h1, foldHypercube_qbfOps_eq_evalQBF qs (f.restrict false),
        foldHypercube_qbfOps_eq_evalQBF qs (f.restrict true)]
      exact hor _ _
    | false =>
      simp only [qbfOps, foldHypercube, ArithOp.eval, evalQBF]
      rw [h0, h1, foldHypercube_qbfOps_eq_evalQBF qs (f.restrict false),
        foldHypercube_qbfOps_eq_evalQBF qs (f.restrict true)]
      exact hand _ _

/-- Cumulative degree multiplier for an operator list `ops`. -/
def opsDegMul : List ArithOp → Nat
  | [] => 1
  | op :: ops => op.degMul * opsDegMul ops

/-- `opsDegMul (List.replicate m .sum) = 1`: `#SAT` sum-check NEVER inflates polynomial degree! -/
@[simp] theorem opsDegMul_replicate_sum (m : Nat) :
    opsDegMul (List.replicate m ArithOp.sum) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, opsDegMul, ArithOp.degMul, ih]

/-- `opsDegMul (qbfOps qs) = 2 ^ qs.length`. -/
@[simp] theorem opsDegMul_qbfOps (qs : List Bool) :
    opsDegMul (qbfOps qs) = 2 ^ qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases q <;> simp [qbfOps, opsDegMul, ArithOp.degMul, ih, pow_succ, mul_comm]

/-- A partial arithmetized-fold query instance `(ops, f, vals)`: evaluates `foldHypercube ops`
over the remaining `ops.length` variables of `f` after fixing the first `vals.length` variables to
the rational numbers in `vals`. -/
structure ArithFoldInstance : Type where
  -- Remaining fold operators (one per unfixed variable).
  ops : List ArithOp
  -- Fixed prefix of rational variable assignments (in order `x_0, ..., x_{k-1}`).
  vals : List ℚ
  -- Propositional formula over `vals.length + ops.length` variables.
  formula : Formula (vals.length + ops.length)

/-- Concatenate a `List ℚ` prefix and a `Fin m → ℚ` suffix into `Fin (vals.length + m) → ℚ`. -/
def listAppendVec (vals : List ℚ) {m : Nat} (a : Fin m → ℚ) : Fin (vals.length + m) → ℚ :=
  fun i =>
    if h : i.val < vals.length then vals[i.val]'h
    else a ⟨i.val - vals.length, by omega⟩

/-- Exact ground-truth value of an `ArithFoldInstance`. -/
def arithFoldTruth (inst : ArithFoldInstance) : ℚ :=
  foldHypercube inst.ops fun a => arithFormula inst.formula (listAppendVec inst.vals a)

/-- Transport a `Formula m` along an index equality `h : m = n`. -/
def castFormula {m n : Nat} (h : m = n) (f : Formula m) : Formula n := h ▸ f

/-- `castFormula` preserves `formulaDegree`. -/
@[simp] theorem formulaDegree_castFormula {m n : Nat} (h : m = n) (f : Formula m) :
    formulaDegree (castFormula h f) = formulaDegree f := by
  subst h; rfl

/-- `castFormula` commutes with `arithFormula`. -/
theorem arithFormula_castFormula {m n : Nat} (h : m = n) (f : Formula m) (a : Fin n → ℚ) :
    arithFormula (castFormula h f) a = arithFormula f (fun i => a (Fin.cast h i)) := by
  subst h; rfl

/-- Helper stepping one variable of `ArithFoldInstance` from `ops = op :: ops'` into `vals ++ [t]`. -/
def ArithFoldInstance.step (inst : ArithFoldInstance) (op : ArithOp) (ops' : List ArithOp)
    (hops : inst.ops = op :: ops') (t : ℚ) : ArithFoldInstance where
  ops := ops'
  vals := inst.vals ++ [t]
  formula :=
    castFormula (by rw [hops]; simp; omega :
      inst.vals.length + inst.ops.length = (inst.vals ++ [t]).length + ops'.length) inst.formula

/-- `arithFoldTruth` unfolds recursively along `ArithFoldInstance.step`. -/
theorem arithFoldTruth_step (inst : ArithFoldInstance) (op : ArithOp) (ops' : List ArithOp)
    (hops : inst.ops = op :: ops') :
    arithFoldTruth inst =
      op.eval (arithFoldTruth (inst.step op ops' hops 0))
        (arithFoldTruth (inst.step op ops' hops 1)) := by
  rcases inst with ⟨ops, vals, f⟩
  dsimp only at hops
  subst hops
  have hbranch : ∀ t : ℚ,
      (foldHypercube ops' fun a => arithFormula f (listAppendVec vals (Fin.cases t a))) =
        arithFoldTruth (ArithFoldInstance.step ⟨op :: ops', vals, f⟩ op ops' rfl t) := by
    intro t
    unfold arithFoldTruth ArithFoldInstance.step
    congr 1
    funext a
    rw [arithFormula_castFormula]
    congr 1
    funext i
    let vs := vals ++ [t]
    have hvs_len : vs.length = vals.length + 1 := by simp [vs]
    have hi_lt : i.val < vals.length + (ops'.length + 1) := by
      have hlt0 := i.isLt
      simp only [List.length_cons] at hlt0
      exact hlt0
    change listAppendVec vals (Fin.cases t a) i = listAppendVec vs a (Fin.cast _ i)
    simp only [listAppendVec, Fin.val_cast]
    by_cases hlt : i.val < vals.length
    · have hlt' : i.val < vs.length := by omega
      have hget : vs[i.val]'hlt' = vals[i.val]'hlt := List.getElem_append_left hlt
      simp only [hlt, hlt', ↓reduceDIte, hget]
    · by_cases heq : i.val = vals.length
      · have hlt' : i.val < vs.length := by omega
        have hsub0 : i.val - vals.length = 0 := by omega
        have hget : vs[i.val]'hlt' = t := by
          simp only [vs]
          rw [List.getElem_append_right (by omega)]
          simp [hsub0]
        have hfin0 : (⟨i.val - vals.length, by omega⟩ : Fin (ops'.length + 1)) = 0 := Fin.ext hsub0
        simp only [hlt, hlt', ↓reduceDIte, hfin0, Fin.cases_zero, hget]
      · have hgt : ¬(i.val < vs.length) := by omega
        have hfin : (⟨i.val - vals.length, by omega⟩ : Fin (ops'.length + 1)) =
            Fin.succ ⟨i.val - vs.length, by omega⟩ := by
          apply Fin.ext; simp [hvs_len]; omega
        simp only [hlt, hgt, ↓reduceDIte, hfin, Fin.cases_succ]
  change op.eval (foldHypercube ops' fun a => arithFormula f (listAppendVec vals (Fin.cases 0 a)))
    (foldHypercube ops' fun a => arithFormula f (listAppendVec vals (Fin.cases 1 a))) = _
  rw [hbranch 0, hbranch 1]

/-- Univariate honest round polynomial for `inst` when `inst.ops = op :: ops'`:
evaluates at `t : ℚ` to `arithFoldTruth (inst.step op ops' hops t)` and has degree
`≤ opsDegMul ops' * formulaDegree inst.formula`. -/
noncomputable def foldHypercubePoly :
    (ops : List ArithOp) → ((Fin ops.length → ℚ) → Polynomial ℚ) → Polynomial ℚ
  | [], g => g Fin.elim0
  | op :: ops, g =>
    op.evalPoly (foldHypercubePoly ops fun a => g (Fin.cases 0 a))
      (foldHypercubePoly ops fun a => g (Fin.cases 1 a))

/-- Evaluation of `foldHypercubePoly` at `t` equals `foldHypercube` of pointwise evaluations. -/
theorem eval_foldHypercubePoly (ops : List ArithOp)
    (g : (Fin ops.length → ℚ) → Polynomial ℚ) (t : ℚ) :
    (foldHypercubePoly ops g).eval t = foldHypercube ops fun a => (g a).eval t := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    simp only [foldHypercubePoly, foldHypercube, ArithOp.eval_evalPoly, ih]

/-- Degree of `foldHypercubePoly ops g` is bounded by `opsDegMul ops * d`. -/
theorem natDegree_foldHypercubePoly_le (ops : List ArithOp) {d : Nat}
    (g : (Fin ops.length → ℚ) → Polynomial ℚ) (hg : ∀ a, (g a).natDegree ≤ d) :
    (foldHypercubePoly ops g).natDegree ≤ opsDegMul ops * d := by
  induction ops with
  | nil =>
    simp only [foldHypercubePoly, opsDegMul, Nat.one_mul]
    exact hg Fin.elim0
  | cons op ops ih =>
    simp only [foldHypercubePoly, opsDegMul, mul_assoc]
    exact op.natDegree_evalPoly_le (ih _ fun a => hg _) (ih _ fun a => hg _)

/-- Univariate polynomial `t ↦ arithFormula f (listAppendVec vals (Fin.cases t a))` for a single
variable at position `vals.length`. -/
noncomputable def arithFormulaAtPos (vals : List ℚ) {m : Nat} :
    Formula (vals.length + (m + 1)) → (Fin m → ℚ) → Polynomial ℚ
  | .var i, a =>
    if h : i.val < vals.length then Polynomial.C (vals[i.val]'h)
    else if h2 : i.val = vals.length then Polynomial.X
    else Polynomial.C (a ⟨i.val - vals.length - 1, by have := i.isLt; omega⟩)
  | .falsum, _ => 0
  | .conj f g, a => arithFormulaAtPos vals f a * arithFormulaAtPos vals g a
  | .neg f, a => 1 - arithFormulaAtPos vals f a

/-- Evaluation of `arithFormulaAtPos` at `t : ℚ`. -/
theorem eval_arithFormulaAtPos (vals : List ℚ) {m : Nat}
    (f : Formula (vals.length + (m + 1))) (a : Fin m → ℚ) (t : ℚ) :
    (arithFormulaAtPos vals f a).eval t =
      arithFormula f (listAppendVec vals (Fin.cases t a)) := by
  induction f with
  | var i =>
    simp only [arithFormulaAtPos, arithFormula, listAppendVec]
    by_cases h1 : i.val < vals.length
    · simp [h1]
    · by_cases h2 : i.val = vals.length
      · have h0 : (⟨i.val - vals.length, by have := i.isLt; omega⟩ : Fin (m + 1)) = 0 :=
          Fin.ext (by simp [h2])
        simp [h1, h2, h0]
      · have hs : (⟨i.val - vals.length, by have := i.isLt; omega⟩ : Fin (m + 1)) =
            Fin.succ ⟨i.val - vals.length - 1, by have := i.isLt; omega⟩ := Fin.ext (by simp; omega)
        simp [h1, h2, hs]
  | falsum => simp [arithFormulaAtPos, arithFormula]
  | conj f g ihf ihg => simp [arithFormulaAtPos, arithFormula, ihf, ihg]
  | neg f ih => simp [arithFormulaAtPos, arithFormula, ih]

/-- Degree of `arithFormulaAtPos vals f a` is at most `formulaDegree f`. -/
theorem natDegree_arithFormulaAtPos_le (vals : List ℚ) {m : Nat}
    (f : Formula (vals.length + (m + 1))) (a : Fin m → ℚ) :
    (arithFormulaAtPos vals f a).natDegree ≤ formulaDegree f := by
  induction f with
  | var i =>
    simp only [arithFormulaAtPos, formulaDegree]
    split_ifs <;> simp
  | falsum => simp [arithFormulaAtPos, formulaDegree]
  | conj f g ihf ihg =>
    calc (arithFormulaAtPos vals f a * arithFormulaAtPos vals g a).natDegree
        ≤ (arithFormulaAtPos vals f a).natDegree + (arithFormulaAtPos vals g a).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ formulaDegree f + formulaDegree g := Nat.add_le_add ihf ihg
  | neg f ih =>
    calc (1 - arithFormulaAtPos vals f a).natDegree
        ≤ max (1 : Polynomial ℚ).natDegree (arithFormulaAtPos vals f a).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ ≤ formulaDegree f := by simpa using ih

/-- Honest round univariate polynomial `honestRoundPoly inst op ops' hops` for the next variable of
`inst : ArithFoldInstance`. -/
noncomputable def honestRoundPoly (inst : ArithFoldInstance) (op : ArithOp) (ops' : List ArithOp)
    (hops : inst.ops = op :: ops') : Polynomial ℚ :=
  foldHypercubePoly ops' fun a =>
    arithFormulaAtPos inst.vals
      (castFormula (by rw [hops]; simp :
        inst.vals.length + inst.ops.length = inst.vals.length + (ops'.length + 1)) inst.formula) a

/-- Exact evaluation of `honestRoundPoly` at every `t : ℚ`. -/
theorem eval_honestRoundPoly (inst : ArithFoldInstance) (op : ArithOp) (ops' : List ArithOp)
    (hops : inst.ops = op :: ops') (t : ℚ) :
    (honestRoundPoly inst op ops' hops).eval t =
      arithFoldTruth (inst.step op ops' hops t) := by
  rcases inst with ⟨ops, vals, f⟩
  dsimp only at hops
  subst hops
  unfold honestRoundPoly arithFoldTruth ArithFoldInstance.step
  rw [eval_foldHypercubePoly]
  congr 1
  funext a
  rw [eval_arithFormulaAtPos, arithFormula_castFormula, arithFormula_castFormula]
  congr 1
  funext i
  let vs := vals ++ [t]
  have hvs_len : vs.length = vals.length + 1 := by simp [vs]
  have hi_lt : i.val < vals.length + (ops'.length + 1) := by
    have hlt0 := i.isLt
    simp only [List.length_cons] at hlt0
    exact hlt0
  change listAppendVec vals (Fin.cases t a) (Fin.cast _ i) = listAppendVec vs a (Fin.cast _ i)
  simp only [listAppendVec, Fin.val_cast]
  by_cases h1 : i.val < vals.length
  · have h1' : i.val < vs.length := by omega
    have hget : vs[i.val]'h1' = vals[i.val]'h1 := List.getElem_append_left h1
    simp only [h1, h1', ↓reduceDIte, hget]
  · by_cases h2 : i.val = vals.length
    · have h1' : i.val < vs.length := by omega
      have hget : vs[i.val]'h1' = t := by
        simp only [vs]
        rw [List.getElem_append_right (by omega)]
        simp [show i.val - vals.length = 0 by omega]
      have h0 : (⟨i.val - vals.length, by omega⟩ : Fin (ops'.length + 1)) = 0 :=
        Fin.ext (by simp [h2])
      simp only [h1, h1', ↓reduceDIte, h0, Fin.cases_zero, hget]
    · have h1' : ¬(i.val < vs.length) := by omega
      have hs : (⟨i.val - vals.length, by omega⟩ : Fin (ops'.length + 1)) =
          Fin.succ ⟨i.val - vs.length, by omega⟩ :=
        Fin.ext (by simp [hvs_len]; omega)
      simp only [h1, h1', ↓reduceDIte, hs, Fin.cases_succ]

/-- Degree bound for `honestRoundPoly`: `≤ opsDegMul ops' * formulaDegree inst.formula`. -/
theorem natDegree_honestRoundPoly_le (inst : ArithFoldInstance) (op : ArithOp) (ops' : List ArithOp)
    (hops : inst.ops = op :: ops') :
    (honestRoundPoly inst op ops' hops).natDegree ≤
      opsDegMul ops' * formulaDegree inst.formula := by
  rcases inst with ⟨ops, vals, f⟩
  dsimp only at hops
  subst hops
  unfold honestRoundPoly
  refine natDegree_foldHypercubePoly_le ops' _ fun a => ?_
  have h := natDegree_arithFormulaAtPos_le vals
    (castFormula (by simp : vals.length + (op :: ops').length = vals.length + (ops'.length + 1)) f) a
  rw [formulaDegree_castFormula] at h
  exact h

/-- Round degree bound `roundDegBound inst := opsDegMul inst.ops * formulaDegree inst.formula`. -/
def roundDegBound (inst : ArithFoldInstance) : Nat :=
  opsDegMul inst.ops * formulaDegree inst.formula

/-- `opsDegMul ops' * formulaDegree inst.formula ≤ roundDegBound inst`. -/
theorem deg_step_le_roundDegBound (inst : ArithFoldInstance) (op : ArithOp) (ops' : List ArithOp)
    (hops : inst.ops = op :: ops') :
    opsDegMul ops' * formulaDegree inst.formula ≤ roundDegBound inst := by
  rcases inst with ⟨ops, vals, f⟩
  dsimp only at hops
  subst hops
  unfold roundDegBound
  simp only [opsDegMul]
  have h1 : 1 ≤ op.degMul := by cases op <;> decide
  calc opsDegMul ops' * formulaDegree f
      = 1 * (opsDegMul ops' * formulaDegree f) := (Nat.one_mul _).symm
    _ ≤ op.degMul * (opsDegMul ops' * formulaDegree f) := Nat.mul_le_mul_right _ h1
    _ = op.degMul * opsDegMul ops' * formulaDegree f := (Nat.mul_assoc _ _ _).symm

/-- Stepping an `ArithFoldInstance` never increases `roundDegBound`. -/
theorem roundDegBound_step_le (inst : ArithFoldInstance) (op : ArithOp) (ops' : List ArithOp)
    (hops : inst.ops = op :: ops') (t : ℚ) :
    roundDegBound (inst.step op ops' hops t) ≤ roundDegBound inst := by
  unfold roundDegBound ArithFoldInstance.step
  rw [formulaDegree_castFormula]
  exact deg_step_le_roundDegBound inst op ops' hops

/-- Fixed-dimension, fixed-degree-bound arithmetized-fold interactive proof system on instances with
`m` remaining variables, per-round degree bound `D`, and challenge grid size `S > 0`.
Uses an explicit `OracleProverIP` where the honest prover reconstructs each round polynomial via
`D + 1` oracle queries and `lagrangeInterpNat`. -/
structure BoundedArithInstance (m D : Nat) : Type where
  -- Underlying arithmetized fold instance.
  inst : ArithFoldInstance
  -- Exact number of remaining variables equals `m`.
  len_eq : inst.ops.length = m
  -- Every round's polynomial degree is bounded by `D`.
  deg_le : roundDegBound inst ≤ D

/-- Challenge-response message alphabet for the arithmetized fold interactive proof:
either a verifier challenge `t : ℚ` or a prover univariate polynomial `p : Polynomial ℚ`. -/
inductive SumCheckMsg : Type where
  -- Verifier challenge scalar `t : ℚ`.
  | chal (t : ℚ) : SumCheckMsg
  -- Prover univariate polynomial `p : Polynomial ℚ`.
  | poly (p : Polynomial ℚ) : SumCheckMsg

/-- Extract the list of verifier challenges from an alternating transcript `[chal r₀, poly p₀, ...]`. -/
def extractChallenges : List SumCheckMsg → List ℚ
  | [] => []
  | .chal t :: rest => t :: extractChallenges rest
  | .poly _ :: rest => extractChallenges rest

/-- Extract the list of prover polynomials from an alternating transcript. -/
def extractPolys : List SumCheckMsg → List (Polynomial ℚ)
  | [] => []
  | .poly p :: rest => p :: extractPolys rest
  | .chal _ :: rest => extractPolys rest

/-- Verify a transcript of prover polynomials `ps` and verifier challenges `rs` against an
`ArithFoldInstance`, degree bound `D`, and claimed value `claim`. -/
noncomputable def verifyFoldTranscript (D : Nat) :
    (inst : ArithFoldInstance) → ℚ → List (Polynomial ℚ) → List ℚ → Bool
  | ⟨[], vals, f⟩, claim, [], _ =>
    decide (arithFormula f (listAppendVec vals Fin.elim0) = claim)
  | ⟨op :: ops', vals, f⟩, claim, p :: ps, r :: rs =>
    decide (p.natDegree ≤ D ∧ op.eval (p.eval 0) (p.eval 1) = claim) &&
      verifyFoldTranscript D (ArithFoldInstance.step ⟨op :: ops', vals, f⟩ op ops' rfl r)
        (p.eval r) ps rs
  | _, _, _, _ => false

/-- Oracle tree querying `P` at `D + 1` integer nodes `0, 1, ..., D` to interpolate the round
polynomial via `lagrangeInterpNat`. -/
noncomputable def queryPolyTree {α : Type} (D : Nat) (mkQuery : Fin (D + 1) → α) :
    OracleTree α ℚ (Polynomial ℚ) :=
  let rec go : (k : Nat) → (k ≤ D + 1) → (Fin k → ℚ) → OracleTree α ℚ (Polynomial ℚ)
    | k, hk, acc =>
      if hlt : k < D + 1 then
        .query (mkQuery ⟨k, hlt⟩) fun v =>
          go (k + 1) hlt (fun j => if hj : j.val < k then acc ⟨j.val, hj⟩ else v)
      else
        have heq : k = D + 1 := by omega
        .done (lagrangeInterpNat D (fun i => acc (heq.symm ▸ i)))
  termination_by k => D + 1 - k
  go 0 (Nat.zero_le _) Fin.elim0

private theorem queryPolyTree_go_eval {α : Type} (D : Nat) (mkQuery : Fin (D + 1) → α)
    (P : α → ℚ) :
    ∀ (rem k : Nat), rem = D + 1 - k → ∀ (hk : k ≤ D + 1) (acc : Fin k → ℚ),
      (∀ j : Fin k, acc j = P (mkQuery ⟨j.val, by omega⟩)) →
      (queryPolyTree.go D mkQuery k hk acc).eval P =
        lagrangeInterpNat D (fun i => P (mkQuery i))
  | 0, k, hrem, hk, acc, hacc => by
    have hnot : ¬(k < D + 1) := by omega
    unfold queryPolyTree.go
    simp only [hnot, ↓reduceDIte, OracleTree.eval]
    congr 1
    funext i
    rw [hacc]
    congr 2
    have heq : k = D + 1 := by omega
    subst heq
    rfl
  | rem + 1, k, hrem, hk, acc, hacc => by
    have hlt : k < D + 1 := by omega
    unfold queryPolyTree.go
    simp only [hlt, ↓reduceDIte, OracleTree.eval]
    refine queryPolyTree_go_eval D mkQuery P rem (k + 1) (by omega) hlt _ fun j => ?_
    by_cases hj : j.val < k
    · simp only [hj, ↓reduceDIte]
      exact hacc ⟨j.val, hj⟩
    · have hjk : j.val = k := by omega
      simp only [hj, ↓reduceDIte]
      congr 2
      exact Fin.ext hjk.symm

private theorem queryPolyTree_go_bounded {α : Type} (D : Nat) (mkQuery : Fin (D + 1) → α) :
    ∀ (rem k : Nat), rem = D + 1 - k → ∀ (hk : k ≤ D + 1) (acc : Fin k → ℚ),
      (queryPolyTree.go D mkQuery k hk acc).BoundedBy rem
  | 0, k, hrem, hk, acc => by
    have hnot : ¬(k < D + 1) := by omega
    unfold queryPolyTree.go
    simp only [hnot, ↓reduceDIte, OracleTree.BoundedBy]
  | rem + 1, k, hrem, hk, acc => by
    have hlt : k < D + 1 := by omega
    unfold queryPolyTree.go
    simp only [hlt, ↓reduceDIte, OracleTree.BoundedBy]
    intro v
    exact queryPolyTree_go_bounded D mkQuery rem (k + 1) (by omega) hlt _

/-- `queryPolyTree` evaluates to `lagrangeInterpNat D (fun i => P (mkQuery i))`. -/
theorem eval_queryPolyTree {α : Type} (D : Nat) (mkQuery : Fin (D + 1) → α) (P : α → ℚ) :
    (queryPolyTree D mkQuery).eval P = lagrangeInterpNat D (fun i => P (mkQuery i)) :=
  queryPolyTree_go_eval D mkQuery P (D + 1) 0 (by omega) (Nat.zero_le _) Fin.elim0
    (fun j => Fin.elim0 j)

/-- `queryPolyTree D mkQuery` makes at most `D + 1` oracle queries. -/
theorem boundedBy_queryPolyTree {α : Type} (D : Nat) (mkQuery : Fin (D + 1) → α) :
    (queryPolyTree D mkQuery).BoundedBy (D + 1) :=
  queryPolyTree_go_bounded D mkQuery (D + 1) 0 (by omega) (Nat.zero_le _) Fin.elim0

/-- Step an `ArithFoldInstance` through a list of rational challenges `rs` (consuming one operator
per challenge as long as `inst.ops` is nonempty). -/
def ArithFoldInstance.stepMany : ArithFoldInstance → List ℚ → ArithFoldInstance
  | inst, [] => inst
  | inst, r :: rs =>
    match hops : inst.ops with
    | [] => inst
    | op :: ops' => (inst.step op ops' hops r).stepMany rs

/-- Construct the `m`-round `OracleProverIP` for `arithFoldTruth` on `ArithFoldInstance` with
per-round degree cap `D` and challenge grid `Fin S` (`S ≥ 1`). -/
noncomputable def arithFoldIP (m D S : Nat) [NeZero S] :
    OracleProverIP ArithFoldInstance ℚ SumCheckMsg (Fin m → Fin S) where
  V := {
    dist := unifDist (Fin m → Fin S)
    rounds := fun p => p.1.ops.length
    challenge := fun _ r hist =>
      let idx := (extractPolys hist).length
      if h : idx < m then SumCheckMsg.chal ((r ⟨idx, h⟩).val : ℚ)
      else SumCheckMsg.chal 0
    decideFinal := fun p r hist =>
      if p.1.ops.length = m then
        verifyFoldTranscript D p.1 p.2 (extractPolys hist)
          ((List.finRange m).map fun i => ((r i).val : ℚ))
      else false
  }
  roundsBound inst := inst.ops.length
  rounds_le _ _ := le_rfl
  proverTree inst _ hist :=
    let cur := inst.stepMany (extractChallenges hist).dropLast
    match hops : cur.ops with
    | [] => .done (SumCheckMsg.poly 0)
    | op :: ops' =>
      (queryPolyTree D fun k => cur.step op ops' hops (k.val : ℚ)).map SumCheckMsg.poly
  proverQueryBound _ := D + 1
  proverTree_bounded inst _ hist := by
    dsimp only
    split
    · simp [OracleTree.BoundedBy]
    · exact (boundedBy_queryPolyTree D _).map _

/-- Run an adaptive polynomial prover strategy `Pr : List ℚ → Polynomial ℚ` over the remaining `k`
challenges drawn from `r : Fin m → Fin S` starting from prefix `pref`. -/
def runFoldPolys {m S : Nat} (Pr : List ℚ → Polynomial ℚ) (r : Fin m → Fin S) :
    (k : Nat) → (k ≤ m) → List ℚ → List (Polynomial ℚ)
  | 0, _, _ => []
  | k + 1, hk, pref =>
    let p := Pr pref
    let idx : Fin m := ⟨m - (k + 1), by omega⟩
    p :: runFoldPolys Pr r k (by omega) (pref ++ [((r idx).val : ℚ)])

/-- Exact sequence of honest round polynomials emitted along rational challenge list `rs`. -/
noncomputable def honestFoldPolys : (inst : ArithFoldInstance) → List ℚ → List (Polynomial ℚ)
  | _, [] => []
  | inst, r :: rs' =>
    match hops : inst.ops with
    | [] => []
    | op :: ops' =>
      honestRoundPoly inst op ops' hops :: honestFoldPolys (inst.step op ops' hops r) rs'

/-- Exact soundness induction for `verifyFoldTranscript`: for any `m` remaining variables,
any false claim `claim ≠ arithFoldTruth inst`, and ANY adaptive prover strategy
`Pr : List ℚ → Polynomial ℚ` (taking previous challenges `rs` and emitting the next polynomial),
the fraction of random challenge vectors `r : Fin m → Fin S` accepted by `verifyFoldTranscript`
is at most `(m * D : ℚ) / S`! -/
theorem verifyFoldTranscript_sound_prob {D S : Nat} [NeZero S] :
    ∀ {m : Nat} (inst : ArithFoldInstance), inst.ops.length = m →
      roundDegBound inst ≤ D → ∀ (claim : ℚ), claim ≠ arithFoldTruth inst →
      ∀ (Pr : List ℚ → Polynomial ℚ),
      probEvent (unifDist (Fin m → Fin S)) (fun r =>
        verifyFoldTranscript D inst claim (runFoldPolys Pr r m le_rfl [])
          ((List.finRange m).map fun i => ((r i).val : ℚ))) ≤
      ((m * D : Nat) : ℚ) / (S : ℚ)
  | 0, inst, hlen, _, claim, hne, Pr => by
    rcases inst with ⟨ops, vals, f⟩
    cases ops with
    | nil =>
      simp only [Nat.zero_mul, Nat.cast_zero, zero_div]
      refine le_of_eq (probEvent_eq_zero_of_forall _ _ fun r _ => ?_)
      simp only [List.finRange_zero, List.map_nil, runFoldPolys, verifyFoldTranscript,
        decide_eq_false_iff_not]
      intro heq
      exact hne heq.symm
    | cons _ _ => simp at hlen
  | m + 1, inst, hlen, hdeg, claim, hne, Pr => by
    rcases inst with ⟨ops, vals, f⟩
    cases ops with
    | nil => simp at hlen
    | cons op ops' =>
      have hlen' : ops'.length = m := Nat.succ.inj hlen
      set inst0 : ArithFoldInstance := ⟨op :: ops', vals, f⟩
      set p0 : Polynomial ℚ := Pr []
      set hPoly : Polynomial ℚ := honestRoundPoly inst0 op ops' rfl
      have hhdeg : hPoly.natDegree ≤ D :=
        le_trans (natDegree_honestRoundPoly_le inst0 op ops' rfl)
          (le_trans (deg_step_le_roundDegBound inst0 op ops' rfl) hdeg)
      have hhval : op.eval (hPoly.eval 0) (hPoly.eval 1) = arithFoldTruth inst0 := by
        rw [eval_honestRoundPoly, eval_honestRoundPoly]
        exact (arithFoldTruth_step inst0 op ops' rfl).symm
      by_cases hcheck : p0.natDegree ≤ D ∧ op.eval (p0.eval 0) (p0.eval 1) = claim
      · have hp_ne : p0 ≠ hPoly := by
          intro heq
          rw [heq, hhval] at hcheck
          exact hne hcheck.2.symm
        let e : (Fin (m + 1) → Fin S) ≃ Fin S × (Fin m → Fin S) :=
          { toFun := fun r => (r 0, fun j => r j.succ)
            invFun := fun p => Fin.cases p.1 p.2
            left_inv := fun r => by funext i; refine Fin.cases rfl (fun _ => rfl) i
            right_inv := fun ⟨r0, rs⟩ => rfl }
        have hSpos : (0 : ℚ) < (S : ℚ) := by
          have : 0 < S := NeZero.pos S
          exact_mod_cast this
        let bad0 : Finset (Fin S) :=
          Finset.univ.filter fun r0 : Fin S =>
            p0.eval (r0.val : ℚ) = hPoly.eval (r0.val : ℚ)
        have hbad0_card : bad0.card ≤ D := card_agree_fin_le_of_ne hp_ne hcheck.1 hhdeg
        have hstep_deg : ∀ r0 : Fin S,
            roundDegBound (inst0.step op ops' rfl (r0.val : ℚ)) ≤ D :=
          fun r0 => le_trans (roundDegBound_step_le inst0 op ops' rfl (r0.val : ℚ)) hdeg
        -- Split probability over `r 0 ∈ Fin S` and tail `r' : Fin m → Fin S`.
        have hsplit : probEvent (unifDist (Fin (m + 1) → Fin S)) (fun r =>
            verifyFoldTranscript D inst0 claim (runFoldPolys Pr r (m + 1) le_rfl [])
              ((List.finRange (m + 1)).map fun i => ((r i).val : ℚ))) =
            (1 / (S : ℚ)) * ∑ r0 : Fin S,
              probEvent (unifDist (Fin m → Fin S)) (fun rs =>
                verifyFoldTranscript D (inst0.step op ops' rfl (r0.val : ℚ))
                  (p0.eval (r0.val : ℚ))
                  (runFoldPolys (fun pref => Pr ([(r0.val : ℚ)] ++ pref)) rs m le_rfl [])
                  ((List.finRange m).map fun j => ((rs j).val : ℚ))) := by
          unfold probEvent unifDist
          rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r0 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun rs _ => ?_
          have hcard : (Fintype.card (Fin (m + 1) → Fin S) : ℚ) =
              (S : ℚ) * (Fintype.card (Fin m → Fin S) : ℚ) := by
            simp only [Fintype.card_fun, Fintype.card_fin, pow_succ', Nat.cast_mul]
          have heq_ev :
              verifyFoldTranscript D inst0 claim (runFoldPolys Pr (e.symm (r0, rs)) (m + 1) le_rfl [])
                ((List.finRange (m + 1)).map fun i => ((e.symm (r0, rs) i).val : ℚ)) =
              verifyFoldTranscript D (inst0.step op ops' rfl (r0.val : ℚ))
                (p0.eval (r0.val : ℚ))
                (runFoldPolys (fun pref => Pr ([(r0.val : ℚ)] ++ pref)) rs m le_rfl [])
                ((List.finRange m).map fun j => ((rs j).val : ℚ)) := by
            have hfin_succ : (List.finRange (m + 1)).map (fun i => ((e.symm (r0, rs) i).val : ℚ)) =
                ((r0.val : ℚ) :: (List.finRange m).map fun j => ((rs j).val : ℚ)) := by
              rw [List.finRange_succ, List.map_cons, List.map_map]
              congr 1
            have hrun_eq : ∀ (k : Nat) (hk : k ≤ m) (pref : List ℚ),
                runFoldPolys Pr (e.symm (r0, rs)) k (Nat.le_succ_of_le hk) ([(r0.val : ℚ)] ++ pref) =
                runFoldPolys (fun p => Pr ([(r0.val : ℚ)] ++ p)) rs k hk pref := by
              intro k
              induction k with
              | zero => intro _ _; rfl
              | succ k' ihk =>
                intro hk pref
                dsimp only [runFoldPolys]
                congr 1
                have hidx : e.symm (r0, rs) ⟨(m + 1) - (k' + 1), by omega⟩ =
                    rs ⟨m - (k' + 1), by omega⟩ := by
                  have hsub : (⟨(m + 1) - (k' + 1), by omega⟩ : Fin (m + 1)) =
                      Fin.succ ⟨m - (k' + 1), by omega⟩ := Fin.ext (by simp; omega)
                  rw [hsub]; rfl
                rw [hidx, List.append_assoc]
                exact ihk (by omega) (pref ++ [((rs ⟨m - (k' + 1), by omega⟩).val : ℚ)])
            rw [hfin_succ]
            have h0eq : (⟨(m + 1) - (m + 1), by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp)
            have hr0_eq : (([] : List ℚ) ++
                [((e.symm (r0, rs) ⟨(m + 1) - (m + 1), by omega⟩).val : ℚ)]) =
                [(r0.val : ℚ)] ++ [] := by
              rw [h0eq]; rfl
            have hstep_run : runFoldPolys Pr (e.symm (r0, rs)) (m + 1) le_rfl [] =
                p0 :: runFoldPolys (fun pref => Pr ([(r0.val : ℚ)] ++ pref)) rs m le_rfl [] := by
              dsimp only [runFoldPolys, p0]
              rw [hr0_eq, hrun_eq m le_rfl []]
            rw [hstep_run]
            change (decide (p0.natDegree ≤ D ∧ op.eval (p0.eval 0) (p0.eval 1) = claim) &&
              verifyFoldTranscript D (inst0.step op ops' rfl (r0.val : ℚ)) (p0.eval (r0.val : ℚ))
                (runFoldPolys (fun pref => Pr ([(r0.val : ℚ)] ++ pref)) rs m le_rfl [])
                ((List.finRange m).map fun j => ((rs j).val : ℚ))) = _
            rw [decide_eq_true hcheck, Bool.true_and]
          dsimp only
          simp only [heq_ev, hcard]
          split_ifs
          · rw [mul_inv]; ring
          · ring
        rw [hsplit]
        have hterm_le : ∀ r0 : Fin S,
            probEvent (unifDist (Fin m → Fin S)) (fun rs =>
              verifyFoldTranscript D (inst0.step op ops' rfl (r0.val : ℚ))
                (p0.eval (r0.val : ℚ))
                (runFoldPolys (fun pref => Pr ([(r0.val : ℚ)] ++ pref)) rs m le_rfl [])
                ((List.finRange m).map fun j => ((rs j).val : ℚ))) ≤
            if r0 ∈ bad0 then 1 else ((m * D : Nat) : ℚ) / (S : ℚ) := by
          intro r0
          by_cases hr0 : r0 ∈ bad0
          · simp only [hr0, ↓reduceIte]
            exact probEvent_le_one _ _
          · simp only [hr0, ↓reduceIte]
            have hne' : p0.eval (r0.val : ℚ) ≠ arithFoldTruth (inst0.step op ops' rfl (r0.val : ℚ)) := by
              rw [← eval_honestRoundPoly inst0 op ops' rfl (r0.val : ℚ)]
              intro heq
              exact hr0 (Finset.mem_filter.mpr ⟨Finset.mem_univ r0, heq⟩)
            exact verifyFoldTranscript_sound_prob (inst0.step op ops' rfl (r0.val : ℚ))
              hlen' (hstep_deg r0) (p0.eval (r0.val : ℚ)) hne'
              (fun pref => Pr ([(r0.val : ℚ)] ++ pref))
        have hsum_le : ∑ r0 : Fin S,
            (if r0 ∈ bad0 then (1 : ℚ) else ((m * D : Nat) : ℚ) / (S : ℚ)) ≤
            (D : ℚ) + (S : ℚ) * (((m * D : Nat) : ℚ) / (S : ℚ)) := by
          have h1 : ∑ r0 : Fin S,
              (if r0 ∈ bad0 then (1 : ℚ) else ((m * D : Nat) : ℚ) / (S : ℚ)) ≤
              ∑ r0 : Fin S, ((if r0 ∈ bad0 then (1 : ℚ) else 0) +
                ((m * D : Nat) : ℚ) / (S : ℚ)) := by
            refine Finset.sum_le_sum fun r0 _ => ?_
            split_ifs
            · have : (0 : ℚ) ≤ ((m * D : Nat) : ℚ) / (S : ℚ) := by positivity
              linarith
            · simp
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul] at h1
          have hbad_sum : (∑ r0 : Fin S, if r0 ∈ bad0 then (1 : ℚ) else 0) = (bad0.card : ℚ) := by
            rw [← Finset.sum_filter]
            have hfilt : (Finset.univ.filter fun r0 : Fin S => r0 ∈ bad0) = bad0 := by
              ext x; simp
            rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hbad_sum] at h1
          have hbadQ : (bad0.card : ℚ) ≤ (D : ℚ) := by exact_mod_cast hbad0_card
          linarith
        have hcomb : (1 / (S : ℚ)) * ∑ r0 : Fin S,
            probEvent (unifDist (Fin m → Fin S)) (fun rs =>
              verifyFoldTranscript D (inst0.step op ops' rfl (r0.val : ℚ))
                (p0.eval (r0.val : ℚ))
                (runFoldPolys (fun pref => Pr ([(r0.val : ℚ)] ++ pref)) rs m le_rfl [])
                ((List.finRange m).map fun j => ((rs j).val : ℚ))) ≤
            (1 / (S : ℚ)) * ((D : ℚ) + (S : ℚ) * (((m * D : Nat) : ℚ) / (S : ℚ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact le_trans (Finset.sum_le_sum fun r0 _ => hterm_le r0) hsum_le
        have hsimp : (1 / (S : ℚ)) * ((D : ℚ) + (S : ℚ) * (((m * D : Nat) : ℚ) / (S : ℚ))) =
            (((m + 1) * D : Nat) : ℚ) / (S : ℚ) := by
          push_cast
          field_simp [ne_of_gt hSpos]
          ring
        linarith
      · have hzero : probEvent (unifDist (Fin (m + 1) → Fin S)) (fun r =>
            verifyFoldTranscript D inst0 claim (runFoldPolys Pr r (m + 1) le_rfl [])
              ((List.finRange (m + 1)).map fun i => ((r i).val : ℚ))) = 0 := by
          refine probEvent_eq_zero_of_forall _ _ fun r _ => ?_
          rw [List.finRange_succ, List.map_cons]
          change (decide (p0.natDegree ≤ D ∧ op.eval (p0.eval 0) (p0.eval 1) = claim) &&
            verifyFoldTranscript D (inst0.step op ops' rfl ((r 0).val : ℚ))
              (p0.eval ((r 0).val : ℚ))
              (runFoldPolys Pr r m (Nat.le_succ m) ([] ++ [((r ⟨(m + 1) - (m + 1), by omega⟩).val : ℚ)]))
              (List.map (fun i => ((r i).val : ℚ)) (List.map Fin.succ (List.finRange m)))) = false
          rw [decide_eq_false hcheck, Bool.false_and]
        rw [hzero]
        positivity

/-- Exact completeness of `verifyFoldTranscript` when the prover sends `honestRoundPoly` at every
step (which is identically what `queryPolyTree D` computes from the true oracle `arithFoldTruth`). -/
theorem verifyFoldTranscript_honest_complete {D : Nat} :
    ∀ (inst : ArithFoldInstance), roundDegBound inst ≤ D →
      ∀ (rs : List ℚ), rs.length = inst.ops.length →
      verifyFoldTranscript D inst (arithFoldTruth inst) (honestFoldPolys inst rs) rs = true := by
  intro inst hdeg rs hlen
  induction rs generalizing inst with
  | nil =>
    rcases inst with ⟨ops, vals, f⟩
    cases ops with
    | nil => simp [honestFoldPolys, verifyFoldTranscript, arithFoldTruth, foldHypercube]
    | cons _ _ => simp at hlen
  | cons r rs ih =>
    rcases inst with ⟨ops, vals, f⟩
    cases ops with
    | nil => simp at hlen
    | cons op ops' =>
      set inst0 : ArithFoldInstance := ⟨op :: ops', vals, f⟩
      have hhdeg : (honestRoundPoly inst0 op ops' rfl).natDegree ≤ D :=
        le_trans (natDegree_honestRoundPoly_le inst0 op ops' rfl)
          (le_trans (deg_step_le_roundDegBound inst0 op ops' rfl) hdeg)
      have hhval : op.eval ((honestRoundPoly inst0 op ops' rfl).eval 0)
          ((honestRoundPoly inst0 op ops' rfl).eval 1) = arithFoldTruth inst0 := by
        rw [eval_honestRoundPoly, eval_honestRoundPoly]
        exact (arithFoldTruth_step inst0 op ops' rfl).symm
      have hstep_deg : roundDegBound (inst0.step op ops' rfl r) ≤ D :=
        le_trans (roundDegBound_step_le inst0 op ops' rfl r) hdeg
      have hhp : honestFoldPolys inst0 (r :: rs) =
          honestRoundPoly inst0 op ops' rfl :: honestFoldPolys (inst0.step op ops' rfl r) rs := rfl
      rw [hhp]
      change (decide ((honestRoundPoly inst0 op ops' rfl).natDegree ≤ D ∧
        op.eval ((honestRoundPoly inst0 op ops' rfl).eval 0)
          ((honestRoundPoly inst0 op ops' rfl).eval 1) = arithFoldTruth inst0) &&
        verifyFoldTranscript D (inst0.step op ops' rfl r)
          ((honestRoundPoly inst0 op ops' rfl).eval r)
          (honestFoldPolys (inst0.step op ops' rfl r) rs) rs) = true
      rw [decide_eq_true ⟨hhdeg, hhval⟩, Bool.true_and, eval_honestRoundPoly]
      exact ih (inst0.step op ops' rfl r) hstep_deg (Nat.succ.inj hlen)

/-- Direct `ProgramChecker` for `arithFoldTruth` on `m`-variable, degree-`≤ D` arithmetized fold
instances (`#SAT` and `QBF`) over grid `Fin S` (`S ≥ 1`):
queries `claim := P inst` once, then runs `m` rounds of `queryPolyTree D` (`D + 1` oracle queries
per round) against challenges `r : Fin m → Fin S` and verifies the transcript via
`verifyFoldTranscript D`. -/
noncomputable def arithFoldCheckerTree (D : Nat) :
    (inst : ArithFoldInstance) → List ℚ → OracleTree ArithFoldInstance ℚ (List (Polynomial ℚ))
  | _, [] => .done []
  | inst, r :: rs =>
    match hops : inst.ops with
    | [] => .done []
    | op :: ops' =>
      (queryPolyTree D fun k => inst.step op ops' hops (k.val : ℚ)).bind fun p =>
        (arithFoldCheckerTree D (inst.step op ops' hops r) rs).map (p :: ·)

/-- `arithFoldCheckerTree D inst rs` makes at most `rs.length * (D + 1)` oracle queries. -/
theorem boundedBy_arithFoldCheckerTree (D : Nat) (inst : ArithFoldInstance) (rs : List ℚ) :
    (arithFoldCheckerTree D inst rs).BoundedBy (rs.length * (D + 1)) := by
  induction rs generalizing inst with
  | nil => simp [arithFoldCheckerTree, OracleTree.BoundedBy]
  | cons r rs ih =>
    simp only [arithFoldCheckerTree, List.length_cons, Nat.succ_mul]
    split
    · simp [OracleTree.BoundedBy]
    · rw [Nat.add_comm]
      exact (boundedBy_queryPolyTree D _).bind fun _ => (ih _).map _

/-- Explicit `ProgramChecker` for `arithFoldTruth` on `m`-variable degree-`≤ D` instances
(`1 + m * (D + 1)` queries!). -/
noncomputable def arithFoldProgramChecker (m D S : Nat) [NeZero S] :
    ProgramChecker ArithFoldInstance ℚ (Fin m → Fin S) where
  dist := unifDist (Fin m → Fin S)
  queryBound _ := 1 + m * (D + 1)
  tree inst r :=
    (OracleTree.singleQuery inst).bind fun claim =>
      (arithFoldCheckerTree D inst ((List.finRange m).map fun i => ((r i).val : ℚ))).map fun ps =>
        verifyFoldTranscript D inst claim ps ((List.finRange m).map fun i => ((r i).val : ℚ))
  tree_bounded inst r := by
    refine (OracleTree.boundedBy_singleQuery inst).bind fun _ => ?_
    have hbd := boundedBy_arithFoldCheckerTree D inst
      ((List.finRange m).map fun i => ((r i).val : ℚ))
    simp only [List.length_map, List.length_finRange] at hbd
    exact hbd.map _

/-- **Unified `#SAT` / `QBF` Program Checker Theorem (`bk95_arithFold_program_checker`):**
For EVERY `m, D, S` (`S ≥ 1`):
1. **Perfect Completeness (`= 1`):** On every instance `inst` with `inst.ops.length = m` and
   `roundDegBound inst ≤ D`, `arithFoldProgramChecker m D S` accepts `arithFoldTruth` with
   probability `1`!
2. **Soundness (`≤ m * D / S`):** For EVERY untrusted program `P` and every such `inst` with
   `P inst ≠ arithFoldTruth inst`, `arithFoldProgramChecker m D S` accepts with probability at
   most `(m * D : ℚ) / S`! (In particular, `≤ 1 / 3` whenever `3 * m * D ≤ S`!) -/
theorem bk95_arithFold_program_checker (m D S : Nat) [NeZero S] :
    (∀ inst : ArithFoldInstance, inst.ops.length = m → roundDegBound inst ≤ D →
      (arithFoldProgramChecker m D S).acceptProb arithFoldTruth inst = 1) ∧
    (∀ (P : ArithFoldInstance → ℚ) (inst : ArithFoldInstance),
      inst.ops.length = m → roundDegBound inst ≤ D → P inst ≠ arithFoldTruth inst →
      (arithFoldProgramChecker m D S).acceptProb P inst ≤ ((m * D : Nat) : ℚ) / (S : ℚ)) := by
  constructor
  · intro inst hlen hdeg
    refine probEvent_eq_one_of_forall _ _ fun r _ => ?_
    unfold ProgramChecker.run arithFoldProgramChecker
    simp only [OracleTree.eval_bind, OracleTree.eval_singleQuery, OracleTree.eval_map]
    have hhonest : ∀ (inst' : ArithFoldInstance) (hdeg' : roundDegBound inst' ≤ D) (rs : List ℚ),
        (arithFoldCheckerTree D inst' rs).eval arithFoldTruth =
          honestFoldPolys inst' rs := by
      intro inst' hdeg' rs
      induction rs generalizing inst' with
      | nil => rfl
      | cons r0 rs' ih =>
        unfold arithFoldCheckerTree honestFoldPolys
        split
        · rfl
        · next op ops' hops =>
          simp only [OracleTree.eval_bind, OracleTree.eval_map, eval_queryPolyTree]
          have hpoly_eq : lagrangeInterpNat D
              (fun k : Fin (D + 1) => arithFoldTruth (inst'.step op ops' hops (k.val : ℚ))) =
              honestRoundPoly inst' op ops' hops := by
            have hfun : (fun k : Fin (D + 1) =>
                arithFoldTruth (inst'.step op ops' hops (k.val : ℚ))) =
                (fun k : Fin (D + 1) =>
                  (honestRoundPoly inst' op ops' hops).eval (k.val : ℚ)) := by
              funext k; exact (eval_honestRoundPoly inst' op ops' hops (k.val : ℚ)).symm
            rw [hfun]
            exact lagrangeInterpNat_eq_of_natDegree_le
              (le_trans (natDegree_honestRoundPoly_le inst' op ops' hops)
                (le_trans (deg_step_le_roundDegBound inst' op ops' hops) hdeg'))
          have hstep_deg : roundDegBound (inst'.step op ops' hops r0) ≤ D :=
            le_trans (roundDegBound_step_le inst' op ops' hops r0) hdeg'
          rw [hpoly_eq, ih _ hstep_deg]
    rw [hhonest inst hdeg]
    exact verifyFoldTranscript_honest_complete inst hdeg _ (by simp [hlen])
  · intro P inst hlen hdeg hne
    let Pr : List ℚ → Polynomial ℚ := fun pref =>
      let cur := inst.stepMany pref
      match hops : cur.ops with
      | [] => 0
      | op :: ops' =>
        lagrangeInterpNat D fun k => P (cur.step op ops' hops (k.val : ℚ))
    have heq_prob : (arithFoldProgramChecker m D S).acceptProb P inst =
        probEvent (unifDist (Fin m → Fin S)) (fun r =>
          verifyFoldTranscript D inst (P inst)
            (runFoldPolys Pr r m le_rfl [])
            ((List.finRange m).map fun i => ((r i).val : ℚ))) := by
      unfold ProgramChecker.acceptProb ProgramChecker.run arithFoldProgramChecker
      congr 1
      funext r
      simp only [OracleTree.eval_bind, OracleTree.eval_singleQuery, OracleTree.eval_map]
      have htree_eq : ∀ (k : Nat) (hk : k ≤ m) (pref : List ℚ)
          (hpref : pref.length = m - k),
          (arithFoldCheckerTree D (inst.stepMany pref)
            ((List.finRange k).map fun j => ((r ⟨(m - k) + j.val, by omega⟩).val : ℚ))).eval P =
            runFoldPolys Pr r k hk pref := by
        intro k
        induction k with
        | zero => intro _ _ _; rfl
        | succ k' ihk =>
          intro hk pref hpref
          have hfin_eq : (List.finRange (k' + 1)).map
              (fun j => ((r ⟨(m - (k' + 1)) + j.val, by omega⟩).val : ℚ)) =
              ((r ⟨m - (k' + 1), by omega⟩).val : ℚ) ::
                (List.finRange k').map
                  (fun j => ((r ⟨(m - k') + j.val, by omega⟩).val : ℚ)) := by
            rw [List.finRange_succ, List.map_cons, List.map_map]
            refine congrArg₂ List.cons rfl ?_
            refine List.map_congr_left fun j _ => ?_
            dsimp only [Function.comp_def]
            congr 3
            exact Fin.ext (by simp; omega)
          rw [hfin_eq]
          have hstep_cons_nil : ∀ (i0 : ArithFoldInstance) (x : ℚ) (xs : List ℚ),
              i0.ops = [] → i0.stepMany (x :: xs) = i0 := by
            intro i0 x xs h0
            conv_lhs => unfold ArithFoldInstance.stepMany
            split
            · rfl
            · next _ _ h1 => rw [h0] at h1; cases h1
          have hstep_cons_cons : ∀ (i0 : ArithFoldInstance) (op : ArithOp) (ops' : List ArithOp)
              (h : i0.ops = op :: ops') (x : ℚ) (xs : List ℚ),
              i0.stepMany (x :: xs) = (i0.step op ops' h x).stepMany xs := by
            intro i0 op ops' h x xs
            conv_lhs => unfold ArithFoldInstance.stepMany
            split
            · next h0 => rw [h0] at h; cases h
            · next op2 ops2 h2 =>
              rcases List.cons.inj (h2.symm.trans h) with ⟨rfl, rfl⟩
              rfl
          have hlen_cur : (inst.stepMany pref).ops.length = k' + 1 := by
            have hstep_len : ∀ (i0 : ArithFoldInstance) (xs : List ℚ),
                (i0.stepMany xs).ops.length = i0.ops.length - xs.length := by
              intro i0 xs
              induction xs generalizing i0 with
              | nil => simp [ArithFoldInstance.stepMany]
              | cons x xs' ihx =>
                cases hops0 : i0.ops with
                | nil => rw [hstep_cons_nil i0 x xs' hops0, hops0]; simp
                | cons op ops' =>
                  rw [hstep_cons_cons i0 op ops' hops0 x xs', ihx]
                  simp [ArithFoldInstance.step, hops0]
            rw [hstep_len, hlen, hpref]; omega
          unfold arithFoldCheckerTree runFoldPolys
          split
          · next hops => rw [hops] at hlen_cur; simp at hlen_cur
          · next op ops' hops =>
            simp only [OracleTree.eval_bind, OracleTree.eval_map, eval_queryPolyTree]
            have hpr : Pr pref =
                lagrangeInterpNat D fun k => P ((inst.stepMany pref).step op ops' hops (k.val : ℚ)) := by
              dsimp only [Pr]
              split
              · next h0 => rw [h0] at hops; cases hops
              · next op2 ops2 h2 =>
                rcases List.cons.inj (h2.symm.trans hops) with ⟨rfl, rfl⟩
                rfl
            rw [← hpr]
            congr 1
            have hstep_app : ∀ (i0 : ArithFoldInstance) (xs : List ℚ) (x : ℚ),
                i0.stepMany (xs ++ [x]) = (i0.stepMany xs).stepMany [x] := by
              intro i0 xs x
              induction xs generalizing i0 with
              | nil => rfl
              | cons y ys ihy =>
                simp only [List.cons_append]
                cases hops0 : i0.ops with
                | nil =>
                  rw [hstep_cons_nil i0 y (ys ++ [x]) hops0,
                    hstep_cons_nil i0 y ys hops0, hstep_cons_nil i0 x [] hops0]
                | cons op2 ops2 =>
                  rw [hstep_cons_cons i0 op2 ops2 hops0 y (ys ++ [x]),
                    hstep_cons_cons i0 op2 ops2 hops0 y ys]
                  exact ihy _
            have hcur_next : (inst.stepMany pref).step op ops' hops
                ((r ⟨m - (k' + 1), by omega⟩).val : ℚ) =
                inst.stepMany (pref ++ [((r ⟨m - (k' + 1), by omega⟩).val : ℚ)]) := by
              rw [hstep_app, hstep_cons_cons (inst.stepMany pref) op ops' hops]
              rfl
            rw [hcur_next]
            exact ihk (by omega) _ (by simp [hpref]; omega)
      have h0 := htree_eq m le_rfl [] (by simp)
      have hmap0 : ((List.finRange m).map fun j => ((r ⟨m - m + j.val, by omega⟩).val : ℚ)) =
          ((List.finRange m).map fun i => ((r i).val : ℚ)) := by
        refine List.map_congr_left fun j _ => ?_
        congr 2; exact Fin.ext (by simp)
      simp only [ArithFoldInstance.stepMany, hmap0] at h0
      rw [h0]
    rw [heq_prob]
    exact verifyFoldTranscript_sound_prob inst hlen hdeg (P inst) hne Pr

/-- **Blum–Kannan `#SAT` (`#P`-Complete) Program Checker (`bk95_sharpSAT_has_program_checker`):**
For every `m, D`, `#SAT` (`countSAT f`) on `m`-variable formulas of algebraic degree `≤ D` has an
explicit polynomial-query (`1 + m * (D + 1)` queries!) probabilistic program checker with perfect
completeness (`= 1`) and soundness `≤ 1 / 3` (using grid size `S = 3 * m * D + 1`). -/
theorem bk95_sharpSAT_has_program_checker (m D : Nat) :
    let S := 3 * m * D + 1
    letI : NeZero S := ⟨Nat.succ_ne_zero _⟩
    (∀ (f : Formula m), formulaDegree f ≤ D →
      let inst : ArithFoldInstance :=
        ⟨List.replicate m ArithOp.sum, [],
          castFormula (by simp : m = ([] : List ℚ).length + (List.replicate m ArithOp.sum).length) f⟩
      arithFoldTruth inst = countSAT f ∧
      (arithFoldProgramChecker m D S).queryBound inst = 1 + m * (D + 1) ∧
      (arithFoldProgramChecker m D S).acceptProb arithFoldTruth inst = 1 ∧
      (∀ P : ArithFoldInstance → ℚ, P inst ≠ countSAT f →
        (arithFoldProgramChecker m D S).acceptProb P inst ≤ 1 / 3)) := by
  intro S f hf inst
  have hlen : inst.ops.length = m := List.length_replicate
  have hdeg : roundDegBound inst ≤ D := by
    unfold roundDegBound
    simp only [inst, opsDegMul_replicate_sum, Nat.one_mul, formulaDegree_castFormula]
    exact hf
  have htruth : arithFoldTruth inst = countSAT f := by
    rw [← foldHypercube_sum_eq_countSAT f]
    unfold arithFoldTruth
    congr 1
    funext a
    dsimp only [inst]
    rw [arithFormula_castFormula]
    congr 1
  refine ⟨htruth, rfl, (bk95_arithFold_program_checker m D S).1 inst hlen hdeg, fun P hne => ?_⟩
  have hle := (bk95_arithFold_program_checker m D S).2 P inst hlen hdeg (htruth.symm ▸ hne)
  have hSpos : (0 : ℚ) < (S : ℚ) := by
    have : 0 < S := Nat.succ_pos _
    exact_mod_cast this
  have hthird : ((m * D : Nat) : ℚ) / (S : ℚ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hSpos (by norm_num : (0 : ℚ) < 3)]
    have hnat : 3 * (m * D) ≤ S := by
      dsimp only [S]
      rw [← Nat.mul_assoc]
      exact Nat.le_succ _
    have hq : (3 : ℚ) * ((m * D : Nat) : ℚ) ≤ (S : ℚ) := by exact_mod_cast hnat
    linarith
  exact le_trans hle hthird

/-- **Blum–Kannan `QBF` (`PSPACE`-Complete) Program Checker (`bk95_qbf_has_program_checker`):**
Instantiates the arithmetized fold checker directly on `PNP.SelfReduciblePSPACE.evalQBF`: for every
quantifier prefix `qs` of length `m` and formula `f : Formula m` of algebraic degree `≤ d`, setting
`D = 2 ^ m * d` and `S = 3 * m * D + 1`, `arithFoldProgramChecker m D S` checks `evalQBF qs f`
with perfect completeness (`= 1`) and soundness `≤ 1 / 3`! -/
theorem bk95_qbf_has_program_checker (m d : Nat) :
    let D := 2 ^ m * d
    let S := 3 * m * D + 1
    letI : NeZero S := ⟨Nat.succ_ne_zero _⟩
    (∀ (qs : List Bool), qs.length = m → ∀ (f : Formula qs.length),
      formulaDegree f ≤ d →
      let inst : ArithFoldInstance :=
        ⟨qbfOps qs, [],
          castFormula (by simp [qbfOps_length] : qs.length = ([] : List ℚ).length + (qbfOps qs).length) f⟩
      arithFoldTruth inst = (if evalQBF qs f then 1 else 0) ∧
      (arithFoldProgramChecker m D S).acceptProb arithFoldTruth inst = 1 ∧
      (∀ P : ArithFoldInstance → ℚ, P inst ≠ (if evalQBF qs f then 1 else 0) →
        (arithFoldProgramChecker m D S).acceptProb P inst ≤ 1 / 3)) := by
  intro D S qs hqs f hf inst
  have hlen : inst.ops.length = m := by simp [inst, qbfOps_length, hqs]
  have hdeg : roundDegBound inst ≤ D := by
    unfold roundDegBound
    simp only [inst, opsDegMul_qbfOps, hqs, formulaDegree_castFormula]
    exact Nat.mul_le_mul_left (2 ^ m) hf
  have htruth : arithFoldTruth inst = if evalQBF qs f then 1 else 0 := by
    rw [← foldHypercube_qbfOps_eq_evalQBF qs f]
    unfold arithFoldTruth
    congr 1
    funext a
    dsimp only [inst]
    rw [arithFormula_castFormula]
    congr 1
  refine ⟨htruth, (bk95_arithFold_program_checker m D S).1 inst hlen hdeg, fun P hne => ?_⟩
  have hle := (bk95_arithFold_program_checker m D S).2 P inst hlen hdeg (htruth.symm ▸ hne)
  have hSpos : (0 : ℚ) < (S : ℚ) := by
    have : 0 < S := Nat.succ_pos _
    exact_mod_cast this
  have hthird : ((m * D : Nat) : ℚ) / (S : ℚ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hSpos (by norm_num : (0 : ℚ) < 3)]
    have hnat : 3 * (m * D) ≤ S := by
      dsimp only [S]
      rw [← Nat.mul_assoc]
      exact Nat.le_succ _
    have hq : (3 : ℚ) * ((m * D : Nat) : ℚ) ≤ (S : ℚ) := by exact_mod_cast hnat
    linarith
  exact le_trans hle hthird

end IPAndPSPACECheckers

/-! ## Section 4: Concrete Non-Vacuity & Information-Theoretic Sharpness Witnesses -/

section ConcreteAndSharpness

/-- Concrete 4-cycle graph `C₄` (`0-1-2-3-0`) on `Fin 4`. -/
def c4Graph : FinGraph 4 where
  adj u v :=
    (u == 0 && v == 1) || (u == 1 && v == 0) ||
    (u == 1 && v == 2) || (u == 2 && v == 1) ||
    (u == 2 && v == 3) || (u == 3 && v == 2) ||
    (u == 3 && v == 0) || (u == 0 && v == 3)
  symm u v := by fin_cases u <;> fin_cases v <;> decide
  loopless u := by fin_cases u <;> decide

/-- Concrete relabeled 4-cycle `permuteGraph (Equiv.swap 1 2) c4Graph`. -/
def c4Swapped : FinGraph 4 :=
  permuteGraph (Equiv.swap (1 : Fin 4) 2) c4Graph

/-- Concrete disconnected `K₃ ⊔ K₁` graph on `Fin 4` (triangle on `{0, 1, 2}`, isolated `3`). -/
def k3PlusK1 : FinGraph 4 where
  adj u v := u != v && u != 3 && v != 3
  symm u v := by fin_cases u <;> fin_cases v <;> decide
  loopless u := by fin_cases u <;> decide

/-- `c4Graph` and `c4Swapped` are isomorphic. -/
theorem c4Graph_iso_c4Swapped : IsIso c4Graph c4Swapped :=
  ⟨Equiv.swap 1 2, rfl⟩

/-- `c4Graph` and `k3PlusK1` are NOT isomorphic (vertex `3` in `k3PlusK1` is isolated, whereas
every vertex in `c4Graph` has a neighbor). -/
theorem c4Graph_not_iso_k3PlusK1 : ¬IsIso c4Graph k3PlusK1 := by
  rintro ⟨π, hπ⟩
  have hnbr_all : ∀ w : Fin 4, ∃ v : Fin 4, c4Graph.adj w v = true := by
    intro w
    fin_cases w
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  obtain ⟨v, hv⟩ := hnbr_all (π.symm 3)
  have h1 : (permuteGraph π c4Graph).adj 3 (π v) = true := by
    simp [permuteGraph, hv]
  rw [hπ] at h1
  have h0 : k3PlusK1.adj 3 (π v) = false := by
    simp [k3PlusK1]
  rw [h0] at h1
  cases h1

/-- **Concrete `n = 4` `GI` Program Checker Non-Vacuity Witness (`concrete_gi_c4_witness`):**
Verifies exact acceptance probabilities of `bk95GraphIsoChecker 4 k` on `C₄`, `C₄`-swapped, and
`K₃ ⊔ K₁`:
1. Honest `coloredGI 4` is accepted with probability `1` on both pairs;
2. Lying `false`-program on `(C₄, C₄-swapped)` is accepted with probability EXACTLY `(1 / 2) ^ k`;
3. Lying `true`-program on `(C₄, K₃ ⊔ K₁)` is accepted with probability EXACTLY `0`. -/
theorem concrete_gi_c4_witness (k : Nat) :
    (bk95GraphIsoChecker 4 k).acceptProb (coloredGI 4) (uncolored c4Graph, uncolored c4Swapped) = 1 ∧
    (bk95GraphIsoChecker 4 k).acceptProb (coloredGI 4) (uncolored c4Graph, uncolored k3PlusK1) = 1 ∧
    (bk95GraphIsoChecker 4 k).acceptProb (fun _ => false) (uncolored c4Graph, uncolored c4Swapped) =
      (1 / 2 : ℚ) ^ k ∧
    (bk95GraphIsoChecker 4 k).acceptProb (fun _ => true) (uncolored c4Graph, uncolored k3PlusK1) = 0 := by
  have hgi := bk95_graph_iso_program_checker 4 k
  have hiso : IsColoredIso (uncolored c4Graph) (uncolored c4Swapped) :=
    (isColoredIso_uncolored_iff _ _).mpr c4Graph_iso_c4Swapped
  have hnot : ¬IsColoredIso (uncolored c4Graph) (uncolored k3PlusK1) :=
    fun h => c4Graph_not_iso_k3PlusK1 ((isColoredIso_uncolored_iff _ _).mp h)
  exact ⟨hgi.1.1 _, hgi.1.1 _, hgi.2.2 (fun _ => false) _ _ hiso rfl,
    hgi.2.1 (fun _ => true) _ _ hnot rfl⟩

/-- **Concrete `2 × 2` & `3 × 3` Freivalds Buggy-Matrix Witness (`concrete_freivalds_witness`):**
Exhibits concrete `2 × 2` and `3 × 3` rational matrices with single-entry bugs and proves exact
acceptance probability `1 / 2` on the `2 × 2` bug (`1` for the honest product) and `≤ 1 / 2` on
the `3 × 3` single-entry bug. -/
theorem concrete_freivalds_witness :
    let A2 : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 3, 4]
    let B2 : Matrix (Fin 2) (Fin 2) ℚ := !![2, 0; 1, 2]
    let C2_bug : Matrix (Fin 2) (Fin 2) ℚ := !![4, 5; 10, 8]
    let A3 : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, 1; 0, 1, 1; 1, 1, 0]
    let B3 : Matrix (Fin 3) (Fin 3) ℚ := !![1, 2, 0; 0, 1, 1; 2, 0, 1]
    let C3_bug : Matrix (Fin 3) (Fin 3) ℚ := !![3, 2, 2; 2, 1, 2; 1, 3, 1]
    C2_bug ≠ A2 * B2 ∧
    C3_bug ≠ A3 * B3 ∧
    (freivaldsMatMulChecker ℚ 2).acceptProb (fun p => p.1 * p.2) (A2, B2) = 1 ∧
    (freivaldsMatMulChecker ℚ 2).acceptProb (fun _ => C2_bug) (A2, B2) ≤ 1 / 2 ∧
    (freivaldsMatMulChecker ℚ 3).acceptProb (fun _ => C3_bug) (A3, B3) ≤ 1 / 2 := by
  intro A2 B2 C2_bug A3 B3 C3_bug
  have hne2 : C2_bug ≠ A2 * B2 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    norm_num [A2, B2, C2_bug, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hne3 : C3_bug ≠ A3 * B3 := by
    intro h
    have h02 := congrFun (congrFun h 0) 2
    norm_num [A3, B3, C3_bug, Matrix.mul_apply, Fin.sum_univ_three] at h02
  exact ⟨hne2, hne3,
    (bk95_freivalds_matmul_checker ℚ 2).1 (A2, B2),
    (bk95_freivalds_matmul_checker ℚ 2).2 (fun _ => C2_bug) (A2, B2) hne2,
    (bk95_freivalds_matmul_checker ℚ 3).2 (fun _ => C3_bug) (A3, B3) hne3⟩

/-- **Sharpness Counterexample 1 — `0`-Query Impossibility (`zero_query_checker_impossible`):**
Any checker `C` making `0` queries on input `x₀` produces an identical acceptance probability on
every program `P`, so whenever `β` has a second value `y ≠ f x₀`, NO `0`-query checker can satisfy
`ε < c`. -/
theorem zero_query_checker_impossible {α β R : Type} [Fintype R]
    (C : ProgramChecker α β R) (f : α → β) (x₀ : α) (y : β) (hy : y ≠ f x₀)
    (h0 : C.queryBound x₀ = 0) {c ε : ℚ} (hchk : IsProgramChecker C f c ε) :
    c ≤ ε := by
  have heq : C.acceptProb (fun _ => y) x₀ = C.acceptProb f x₀ := by
    unfold ProgramChecker.acceptProb ProgramChecker.run
    congr 1
    funext r
    have hbd : (C.tree x₀ r).BoundedBy 0 := h0 ▸ C.tree_bounded x₀ r
    cases ht : C.tree x₀ r with
    | done out => rfl
    | query q cont =>
      rw [ht] at hbd
      exact False.elim hbd
  calc c ≤ C.acceptProb f x₀ := hchk.1 x₀
    _ = C.acceptProb (fun _ => y) x₀ := heq.symm
    _ ≤ ε := hchk.2 (fun _ => y) x₀ hy

/-- Adversarial single-point-buggy program differing from `f` SOLELY at input `x₀`. -/
def pointBug {α β : Type} [DecidableEq α] (f : α → β) (x₀ : α) (y₀ : β) : α → β :=
  fun x => if x = x₀ then y₀ else f x

/-- **Sharpness Counterexample 2 — Single-Point-Bug Impossibility
(`point_avoiding_checker_fooled_by_single_point_bug`):**
If a checker `C` on input `x₀` NEVER queries `P` at `x₀` (only querying `y ≠ x₀`), then the
adversarial single-point-buggy program `pointBug f x₀ y₀` (`y₀ ≠ f x₀`) achieves the EXACT SAME
acceptance probability as the honest program `f`, forcing `c ≤ ε`! -/
theorem point_avoiding_checker_fooled_by_single_point_bug {α β R : Type}
    [DecidableEq α] [Fintype R]
    (C : ProgramChecker α β R) (f : α → β) (x₀ : α) (y₀ : β) (hy : y₀ ≠ f x₀)
    (hnever : ∀ r : R, (C.tree x₀ r).NeverQueries x₀)
    {c ε : ℚ} (hchk : IsProgramChecker C f c ε) :
    c ≤ ε := by
  have heq : C.acceptProb (pointBug f x₀ y₀) x₀ = C.acceptProb f x₀ := by
    unfold ProgramChecker.acceptProb ProgramChecker.run
    congr 1
    funext r
    exact (C.tree x₀ r).eval_eq_of_neverQueries (hnever r) (fun q hq => by simp [pointBug, hq])
  have hne : pointBug f x₀ y₀ x₀ ≠ f x₀ := by simp [pointBug, hy]
  calc c ≤ C.acceptProb f x₀ := hchk.1 x₀
    _ = C.acceptProb (pointBug f x₀ y₀) x₀ := heq.symm
    _ ≤ ε := hchk.2 (pointBug f x₀ y₀) x₀ hne

/-- **Sharpness Counterexample 3 — Single Fixed Checker Cannot Check Two Disagreeing Targets
(`one_query_fixed_checker_impossible_for_two_targets`):**
Any fixed checker `C` that is simultaneously a `(c, ε)`-checker for two functions `f₁, f₂` that
disagree at `x₀` (`f₁ x₀ ≠ f₂ x₀`) must have `c ≤ ε` (showing a checker is necessarily tailored to
the target specification `f` — it cannot certify an unknown function `f` from `P` alone without
recomputing or structurally checking `f`). -/
theorem one_query_fixed_checker_impossible_for_two_targets {α β R : Type} [Fintype R]
    (C : ProgramChecker α β R) (f₁ f₂ : α → β) (x₀ : α) (hne : f₁ x₀ ≠ f₂ x₀)
    {c ε : ℚ} (h1 : IsProgramChecker C f₁ c ε) (h2 : IsProgramChecker C f₂ c ε) :
    c ≤ ε :=
  le_trans (h1.1 x₀) (h2.2 f₁ x₀ hne)

end ConcreteAndSharpness

end PNP.BK95ProgramCheckingTheorem
