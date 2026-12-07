/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DAGResolutionWidthSize

/-!
# QBF Resolution Proof Complexity, Soundness, and Strategy Extraction (`PNP.QBFProofComplexityCore`)

This module formalizes prenex conjunctive normal form Quantified Boolean Formulas (`PCNF`),
their game-theoretic truth and countermodel-strategy semantics, the three canonical resolution-based
QBF refutation calculi, unconditional soundness, exact propositional embedding, and polynomial
universal-strategy extraction (`760/766` declarations `Classical.choice`-free `[propext, Quot.sound]`,
including `qres_sound`, `qures_sound`, and all strategy-extraction theorems):

1. **Prenex CNF QBFs (`PCNF`) and Skolem–Herbrand Game Duality:**
   - Quantifier prefixes `Prefix := List (Quant × Nat)` with explicit variable-level order `levelOf`
     and quantifier lookup `quantOf`, matrix literals/clauses (`QLit`, `QClause`), and recursive QBF
     evaluation `evalPCNF : PCNF → Bool`.
   - Causal universal countermodel strategies `UnivStrategy Φ` (where each universal variable `u`
     depends strictly on existential variables preceding `u` in `Φ.qprefix`) and dual existential
     witnessing strategies `ExistStrategy Φ`.
   - Constructive, computable game-duality equivalences:
     `evalPCNF_eq_false_iff_exists_strategy` (`evalPCNF Φ = false ↔ ∃ S : UnivStrategy Φ, S.falsifies`)
     and `evalPCNF_eq_true_iff_exists_existStrategy`.

2. **Canonical QBF Resolution Proof Systems (`Q-Res`, `QU-Res`, `∀Exp+Res`), Soundness, and
   Exact Propositional Embedding:**
   - `QResProof Φ` (Kleine Büning–Karpinski–Flögel 1995): non-tautological matrix axioms,
     resolution strictly on existential pivots, and universal reduction (`∀-Red`) eliminating
     universal literals right-most of all existential literals in a clause.
   - `QUResProof Φ` (Van Gelder 2012): extends `Q-Res` with resolution on universal pivots
     (`qres_simulates_in_qures` with identical step count).
   - `ForallExpResProof Φ` (Janota–Marques-Silva 2015): instantiates matrix clauses under
     universal assignments, annotates existential variables with preceding universal values
     `x^{α|_{<x}}`, and refutes the resulting propositional formula via `DAGResProof` (along with
     tree-like `TreeForallExpResProof Φ` over `TreeResTree`).
   - Unconditional soundness (`qres_sound`, `qures_sound`, `forallExpRes_sound`,
     `treeForallExpRes_sound`) and exact propositional equivalence on purely existential PCNFs
     (`propositional_embedding_qres_qures_forallExpRes`).

3. **Constructive Decision-List & Decision-Tree `∀`-Strategy Extraction:**
   - Balabanov–Jiang / Beyersdorff–Chew–Janota active-core decision-list extraction from arbitrary
     `Q-Res` refutations (`extractQResStrategy`, `qres_extracts_winning_strategy`) and explicit
     linear-size `DecisionList` extraction for outer existential blocks (`extractQResDecisionList`,
     `qres_extracts_poly_strategy`, compiled to constant-depth `AC⁰` circuits in
     `PNP.QBFStrategyAndSeparations`).
   - Decision-tree (`StrategyDT`) and active-instantiation cover extraction from `Tree-∀Exp+Res`
     and `∀Exp+Res` (`extractActiveInstantiations`, `forallExpRes_active_instantiations_valid`,
     `forallExpRes_extracts_dt_strategy`).
-/

namespace PNP.QBFProofComplexityCore

open PNP.OracleCircuit
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word Clause CNF
open PNP.DAGResolutionWidthSize

/-! ## Section 1: Prenex CNF QBFs (`PCNF`), Level Order, and Skolem–Herbrand Strategy Duality -/

/-- Quantifier kind in a prenex QBF prefix: existential (`∃`) or universal (`∀`). -/
inductive Quant where
  | exist
  | univ
  deriving DecidableEq, Repr

/-- Quantifier prefix represented as an ordered list of `(quantifier, variable_id)` pairs
from outermost (leftmost, level `0`) to innermost (rightmost). -/
abbrev Prefix := List (Quant × Nat)

/-- Ordered list of variable identifiers bound in quantifier prefix `P`. -/
abbrev prefixVars (P : Prefix) : List Nat :=
  P.map Prod.snd

private theorem mem_prefixVars_append {P₁ P₂ : Prefix} {v : Nat}
    (h : v ∈ prefixVars (P₁ ++ P₂)) : v ∈ prefixVars P₁ ∨ v ∈ prefixVars P₂ :=
  List.mem_append.mp (by simpa only [prefixVars, List.map_append] using h)

/-- Look up the quantifier binding variable `v` in prefix `P` (`none` if unbound). -/
def quantOf : Prefix → Nat → Option Quant
  | [], _ => none
  | (q, w) :: rest, v => if v = w then some q else quantOf rest v

/-- Zero-based position (quantifier level) of variable `v` in prefix `P` (`P.length` if unbound). -/
def levelOf : Prefix → Nat → Nat
  | [], _ => 0
  | (_, w) :: rest, v => if v = w then 0 else 1 + levelOf rest v

/-- Boolean test whether `v` is bound existentially in `P`. -/
def isExistVar (P : Prefix) (v : Nat) : Bool :=
  quantOf P v == some .exist

/-- Boolean test whether `v` is bound universally in `P`. -/
def isUnivVar (P : Prefix) (v : Nat) : Bool :=
  quantOf P v == some .univ

/-- Variable `v` has a quantifier in `P` iff `v ∈ prefixVars P`. -/
theorem quantOf_isSome_iff_mem_vars {P : Prefix} {v : Nat} :
    (quantOf P v).isSome = true ↔ v ∈ prefixVars P := by
  induction P with
  | nil => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | cons hd rest ih =>
      rcases hd with ⟨q, w⟩
      simp only [quantOf, prefixVars, List.map_cons]
      by_cases hvw : v = w
      · subst hvw
        simp only [↓reduceIte, Option.isSome_some, List.mem_cons, true_or]
      · simp only [prefixVars] at ih
        simp only [hvw, ↓reduceIte, List.mem_cons, ih, false_or]

/-- Variable `v` has `quantOf P v = none` iff `v ∉ prefixVars P`. -/
theorem quantOf_eq_none_iff_not_mem {P : Prefix} {v : Nat} :
    quantOf P v = none ↔ v ∉ prefixVars P := by
  cases hq : quantOf P v with
  | none =>
      refine ⟨fun _ hm => ?_, fun _ => rfl⟩
      have hs := quantOf_isSome_iff_mem_vars.mpr hm
      rw [hq] at hs; cases hs
  | some q =>
      refine ⟨(fun h => by cases h), fun hnm => False.elim (hnm ?_)⟩
      exact quantOf_isSome_iff_mem_vars.mp (by rw [hq]; rfl)

/-- If `quantOf P v = some q`, then `v ∈ prefixVars P`. -/
theorem mem_vars_of_quantOf_eq_some {P : Prefix} {v : Nat} {q : Quant}
    (h : quantOf P v = some q) : v ∈ prefixVars P :=
  quantOf_isSome_iff_mem_vars.mp (by rw [h]; rfl)

/-- Variable `v` has `levelOf P v < P.length` iff `v ∈ prefixVars P`. -/
theorem levelOf_lt_length_iff_mem_vars {P : Prefix} {v : Nat} :
    levelOf P v < P.length ↔ v ∈ prefixVars P := by
  induction P with
  | nil =>
      simp only [levelOf, List.length_nil, prefixVars, List.map_nil]
      exact ⟨fun h => False.elim (Nat.not_lt_zero _ h), (fun h => by cases h)⟩
  | cons hd rest ih =>
      rcases hd with ⟨q, w⟩
      simp only [levelOf, List.length_cons, prefixVars, List.map_cons]
      by_cases hvw : v = w
      · subst hvw
        simp only [↓reduceIte, List.mem_cons, true_or]
        exact ⟨fun _ => trivial, fun _ => Nat.zero_lt_succ _⟩
      · simp only [prefixVars] at ih
        simp only [hvw, ↓reduceIte, List.mem_cons, false_or]
        exact ⟨fun h => ih.mp (by omega), fun hm => by have := ih.mpr hm; omega⟩

/-- If `v ∉ prefixVars P`, then `levelOf P v = P.length`. -/
theorem levelOf_eq_length_of_not_mem {P : Prefix} {v : Nat} (h : v ∉ prefixVars P) :
    levelOf P v = P.length := by
  induction P with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨q, w⟩
      simp only [prefixVars, List.map_cons] at h
      have hvw : v ≠ w := fun heq => h (heq ▸ List.mem_cons_self)
      have hrest : v ∉ prefixVars rest := fun hm => h (List.mem_cons_of_mem _ hm)
      simp only [levelOf, List.length_cons, hvw, ↓reduceIte, ih hrest]
      omega

/-- In a duplicate-free prefix `P`, `levelOf P` is injective on `prefixVars P`. -/
theorem levelOf_inj_of_nodup {P : Prefix} (hnd : (prefixVars P).Nodup) {u v : Nat}
    (hu : u ∈ prefixVars P) (hv : v ∈ prefixVars P) (heq : levelOf P u = levelOf P v) : u = v := by
  induction P with
  | nil => cases hu
  | cons hd rest ih =>
      rcases hd with ⟨q, w⟩
      simp only [prefixVars, List.map_cons] at hnd hu hv
      obtain ⟨_hw_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [levelOf] at heq
      by_cases huw : u = w
      · by_cases hvw : v = w
        · exact huw.trans hvw.symm
        · simp only [huw, hvw, ↓reduceIte] at heq
          omega
      · by_cases hvw : v = w
        · simp only [huw, hvw, ↓reduceIte] at heq
          omega
        · simp only [huw, hvw, ↓reduceIte] at heq
          have hu' : u ∈ prefixVars rest := (List.mem_cons.mp hu).resolve_left huw
          have hv' : v ∈ prefixVars rest := (List.mem_cons.mp hv).resolve_left hvw
          exact ih hrest_nd hu' hv' (by omega)

/-- Appending a suffix does not change `quantOf` for variables already in `prefixVars P₁`. -/
theorem quantOf_append_left {P₁ P₂ : Prefix} {v : Nat} (hv : v ∈ prefixVars P₁) :
    quantOf (P₁ ++ P₂) v = quantOf P₁ v := by
  induction P₁ with
  | nil => cases hv
  | cons hd rest ih =>
      rcases hd with ⟨q, w⟩
      dsimp only [List.cons_append, quantOf]
      by_cases hvw : v = w
      · simp only [hvw, ↓reduceIte]
      · simp only [hvw, ↓reduceIte]
        exact ih ((List.mem_cons.mp hv).resolve_left hvw)

/-- Appending `P₁` on the left when `v ∉ prefixVars P₁` forwards `quantOf (P₁ ++ P₂) v` to `quantOf P₂ v`. -/
theorem quantOf_append_right {P₁ P₂ : Prefix} {v : Nat} (hv : v ∉ prefixVars P₁) :
    quantOf (P₁ ++ P₂) v = quantOf P₂ v := by
  induction P₁ with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨q, w⟩
      have hvw : v ≠ w := fun heq => hv (heq ▸ List.mem_cons_self)
      have hrest : v ∉ prefixVars rest := fun hm => hv (List.mem_cons_of_mem _ hm)
      simp only [List.cons_append, quantOf, hvw, ↓reduceIte, ih hrest]

/-- Appending a suffix preserves `levelOf` for variables in `prefixVars P₁`. -/
theorem levelOf_append_left {P₁ P₂ : Prefix} {v : Nat} (hv : v ∈ prefixVars P₁) :
    levelOf (P₁ ++ P₂) v = levelOf P₁ v := by
  induction P₁ with
  | nil => cases hv
  | cons hd rest ih =>
      rcases hd with ⟨q, w⟩
      dsimp only [List.cons_append, levelOf]
      by_cases hvw : v = w
      · simp only [hvw, ↓reduceIte]
      · simp only [hvw, ↓reduceIte, ih ((List.mem_cons.mp hv).resolve_left hvw)]

/-- Appending `P₁` on the left when `v ∉ prefixVars P₁` shifts `levelOf` by `P₁.length`. -/
theorem levelOf_append_right {P₁ P₂ : Prefix} {v : Nat} (hv : v ∉ prefixVars P₁) :
    levelOf (P₁ ++ P₂) v = P₁.length + levelOf P₂ v := by
  induction P₁ with
  | nil => simp only [List.nil_append, List.length_nil, Nat.zero_add]
  | cons hd rest ih =>
      rcases hd with ⟨q, w⟩
      have hvw : v ≠ w := fun heq => hv (heq ▸ List.mem_cons_self)
      have hrest : v ∉ prefixVars rest := fun hm => hv (List.mem_cons_of_mem _ hm)
      simp only [List.cons_append, levelOf, hvw, ↓reduceIte, List.length_cons, ih hrest]
      omega

/-- Quantified Boolean literal over `Nat`-indexed variables (`sign = true` is positive, `false` negated). -/
structure QLit where
  var : Nat
  sign : Bool
  deriving DecidableEq, Repr

/-- Clause in a QBF matrix represented as a list (disjunction) of `QLit`s. -/
abbrev QClause := List QLit

/-- Test whether clause `c` contains complementary literals `v` and `¬v` on some variable. -/
def isTautology (c : QClause) : Bool :=
  c.any fun l => decide (({ var := l.var, sign := !l.sign } : QLit) ∈ c)

/-- Test whether clause `c` is non-tautological (free of complementary literal pairs). -/
def isNonTaut (c : QClause) : Bool :=
  !isTautology c

/-- In a non-tautological clause `c`, a variable `v` cannot appear with both polarities. -/
theorem nonTaut_no_complementary {c : QClause} (hnt : isNonTaut c = true)
    {v : Nat} {s : Bool} (hmem : ({ var := v, sign := s } : QLit) ∈ c) :
    ({ var := v, sign := !s } : QLit) ∉ c := by
  intro hcomp
  have ht : isTautology c = true :=
    List.any_eq_true.mpr ⟨⟨v, s⟩, hmem, decide_eq_true hcomp⟩
  dsimp only [isNonTaut] at hnt
  rw [ht] at hnt
  cases hnt

/-- Every subclause of a non-tautological clause is non-tautological. -/
theorem isNonTaut_of_subset {c₁ c₂ : QClause} (hsub : ∀ l ∈ c₁, l ∈ c₂)
    (hnt : isNonTaut c₂ = true) : isNonTaut c₁ = true := by
  cases h1 : isNonTaut c₁ with
  | true => rfl
  | false =>
      have ht1 : isTautology c₁ = true := by
        dsimp only [isNonTaut] at h1
        cases ht : isTautology c₁
        · rw [ht] at h1; cases h1
        · rfl
      obtain ⟨l, hl, hcomp⟩ := List.any_eq_true.mp ht1
      exact False.elim (nonTaut_no_complementary hnt (hsub l hl) (hsub _ (of_decide_eq_true hcomp)))

/-- Closed prenex CNF Quantified Boolean Formula: duplicate-free prefix `qprefix` binding all
variables appearing in `matrix`. -/
structure PCNF where
  qprefix : Prefix
  matrix : List QClause
  wf_prefix : (qprefix.map Prod.snd).Nodup
  wf_matrix : ∀ c ∈ matrix, ∀ l ∈ c, l.var ∈ qprefix.map Prod.snd

/-- Total Boolean assignment on `Nat` variable identifiers. -/
abbrev QAssign := Nat → Bool

/-- Update assignment `a` at variable `v` to Boolean value `b`. -/
def updateAssign (a : QAssign) (v : Nat) (b : Bool) : QAssign :=
  fun w => if w = v then b else a w

/-- Reading `v` from `updateAssign a v b` returns `b`. -/
@[simp] theorem updateAssign_self (a : QAssign) (v : Nat) (b : Bool) :
    updateAssign a v b v = b := by
  simp only [updateAssign, ↓reduceIte]

/-- Reading `w ≠ v` from `updateAssign a v b` returns `a w`. -/
@[simp] theorem updateAssign_ne (a : QAssign) {w v : Nat} (hne : w ≠ v) (b : Bool) :
    updateAssign a v b w = a w := by
  simp only [updateAssign, hne, ↓reduceIte]

/-- Evaluate a `QLit` under assignment `a`. -/
def QLit.eval (l : QLit) (a : QAssign) : Bool :=
  a l.var == l.sign

/-- Evaluate a `QClause` (disjunction) under assignment `a`. -/
def QClause.eval (c : QClause) (a : QAssign) : Bool :=
  c.any fun l => l.eval a

/-- Evaluate a list of clauses (conjunction) under assignment `a`. -/
def evalMatrix (matrix : List QClause) (a : QAssign) : Bool :=
  matrix.all fun c => c.eval a

/-- `QClause.eval c a = true` iff some literal in `c` evaluates to `true`. -/
theorem QClause.eval_eq_true_iff (c : QClause) (a : QAssign) :
    QClause.eval c a = true ↔ ∃ l ∈ c, l.eval a = true := by
  simp only [QClause.eval, List.any_eq_true]

/-- `QClause.eval c a = false` iff every literal in `c` evaluates to `false`. -/
theorem QClause.eval_eq_false_iff (c : QClause) (a : QAssign) :
    QClause.eval c a = false ↔ ∀ l ∈ c, l.eval a = false := by
  simp only [QClause.eval, List.any_eq_false, Bool.not_eq_true]

/-- `evalMatrix matrix a = true` iff every clause in `matrix` evaluates to `true`. -/
theorem evalMatrix_eq_true_iff (matrix : List QClause) (a : QAssign) :
    evalMatrix matrix a = true ↔ ∀ c ∈ matrix, QClause.eval c a = true := by
  simp only [evalMatrix, List.all_eq_true]

private theorem list_all_eq_false_iff {α : Type} {l : List α} {p : α → Bool} :
    l.all p = false ↔ ∃ x ∈ l, p x = false := by
  induction l with
  | nil => simp only [List.all_nil, Bool.true_eq_false, List.not_mem_nil, false_and, exists_false]
  | cons a ls ih =>
      simp only [List.all_cons, Bool.and_eq_false_iff, ih, List.mem_cons]
      exact ⟨fun h => h.elim (fun ha => ⟨a, Or.inl rfl, ha⟩) (fun ⟨x, hx, hpx⟩ => ⟨x, Or.inr hx, hpx⟩),
        fun ⟨x, hx, hpx⟩ => hx.elim (fun heq => Or.inl (heq ▸ hpx)) (fun hm => Or.inr ⟨x, hm, hpx⟩)⟩

/-- `evalMatrix matrix a = false` iff some clause in `matrix` evaluates to `false`. -/
theorem evalMatrix_eq_false_iff (matrix : List QClause) (a : QAssign) :
    evalMatrix matrix a = false ↔ ∃ c ∈ matrix, QClause.eval c a = false :=
  list_all_eq_false_iff

/-- Clause evaluation depends only on variables occurring in the clause. -/
theorem QClause.eval_congr {c : QClause} {a₁ a₂ : QAssign}
    (h : ∀ l ∈ c, a₁ l.var = a₂ l.var) : QClause.eval c a₁ = QClause.eval c a₂ := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      dsimp only [QClause.eval, List.any_cons, QLit.eval]
      rw [h l List.mem_cons_self]
      exact congrArg (fun b => (a₂ l.var == l.sign) || b)
        (ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))

/-- Matrix evaluation depends only on variables occurring in the matrix. -/
theorem evalMatrix_congr {matrix : List QClause} {a₁ a₂ : QAssign}
    (h : ∀ c ∈ matrix, ∀ l ∈ c, a₁ l.var = a₂ l.var) :
    evalMatrix matrix a₁ = evalMatrix matrix a₂ := by
  induction matrix with
  | nil => rfl
  | cons c cs ih =>
      dsimp only [evalMatrix, List.all_cons]
      rw [QClause.eval_congr (h c List.mem_cons_self)]
      exact congrArg (fun b => QClause.eval c a₂ && b)
        (ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))

/-- Recursive quantifier-prefix truth evaluator from an outer partial assignment `a`. -/
def evalPrefixAux : Prefix → List QClause → QAssign → Bool
  | [], matrix, a => evalMatrix matrix a
  | (.exist, v) :: rest, matrix, a =>
      evalPrefixAux rest matrix (updateAssign a v false) ||
      evalPrefixAux rest matrix (updateAssign a v true)
  | (.univ, v) :: rest, matrix, a =>
      evalPrefixAux rest matrix (updateAssign a v false) &&
      evalPrefixAux rest matrix (updateAssign a v true)

/-- Exact truth value of a closed prenex CNF QBF `Φ`. -/
def evalPCNF (Φ : PCNF) : Bool :=
  evalPrefixAux Φ.qprefix Φ.matrix (fun _ => false)

/-- `evalPrefixAux P matrix` depends only on variables occurring in `matrix` that are not bound in `P`. -/
theorem evalPrefixAux_congr (P : Prefix) (matrix : List QClause) {a₁ a₂ : QAssign}
    (h : ∀ c ∈ matrix, ∀ l ∈ c, l.var ∉ prefixVars P → a₁ l.var = a₂ l.var) :
    evalPrefixAux P matrix a₁ = evalPrefixAux P matrix a₂ := by
  induction P generalizing a₁ a₂ with
  | nil =>
      exact evalMatrix_congr fun c hc l hl => h c hc l hl (fun hm => by cases hm)
  | cons hd rest ih =>
      rcases hd with ⟨q, v⟩
      have hstep : ∀ b : Bool,
          evalPrefixAux rest matrix (updateAssign a₁ v b) =
          evalPrefixAux rest matrix (updateAssign a₂ v b) := fun b =>
        ih fun c hc l hl hnin => by
          by_cases hlv : l.var = v
          · subst hlv; simp only [updateAssign_self]
          · simp only [updateAssign_ne _ hlv]
            exact h c hc l hl fun hm => (List.mem_cons.mp hm).elim hlv hnin
      cases q <;> simp only [evalPrefixAux, hstep]

/-! ### Universal Countermodel Strategies and Existential Winning Strategies -/

/-- Two assignments agree on all existential variables strictly preceding `u` in prefix `P`. -/
def AgreeBeforeExist (P : Prefix) (u : Nat) (a₁ a₂ : QAssign) : Prop :=
  ∀ x : Nat, quantOf P x = some .exist → levelOf P x < levelOf P u → a₁ x = a₂ x

/-- Universal countermodel strategy for `Φ`: assigns a Boolean response `resp u e` to each
universal variable `u`, depending strictly on existential variables preceding `u` in `Φ.qprefix`. -/
structure UnivStrategy (Φ : PCNF) where
  resp : Nat → QAssign → Bool
  respects_prefix : ∀ u : Nat, quantOf Φ.qprefix u = some .univ →
    ∀ a₁ a₂ : QAssign, AgreeBeforeExist Φ.qprefix u a₁ a₂ → resp u a₁ = resp u a₂

/-- Combined play assignment produced when existential plays `e` and universal plays `S`. -/
def UnivStrategy.playAssign {Φ : PCNF} (S : UnivStrategy Φ) (e : QAssign) : QAssign :=
  fun v => if quantOf Φ.qprefix v == some .univ then S.resp v e else e v

/-- Strategy `S` is a winning countermodel strategy (falsifies `Φ`) iff every existential
assignment `e` falsifies `Φ.matrix` under `S.playAssign e`. -/
def UnivStrategy.falsifies {Φ : PCNF} (S : UnivStrategy Φ) : Prop :=
  ∀ e : QAssign, evalMatrix Φ.matrix (S.playAssign e) = false

/-- Two assignments agree on all universal variables strictly preceding `x` in prefix `P`. -/
def AgreeBeforeUniv (P : Prefix) (x : Nat) (a₁ a₂ : QAssign) : Prop :=
  ∀ u : Nat, quantOf P u = some .univ → levelOf P u < levelOf P x → a₁ u = a₂ u

/-- Existential winning (Skolem) strategy for `Φ`: assigns a Boolean response `resp x α` to each
existential variable `x`, depending strictly on universal variables preceding `x` in `Φ.qprefix`. -/
structure ExistStrategy (Φ : PCNF) where
  resp : Nat → QAssign → Bool
  respects_prefix : ∀ x : Nat, quantOf Φ.qprefix x = some .exist →
    ∀ a₁ a₂ : QAssign, AgreeBeforeUniv Φ.qprefix x a₁ a₂ → resp x a₁ = resp x a₂

/-- Combined play assignment produced when universal plays `α` and existential plays `E`. -/
def ExistStrategy.playAssign {Φ : PCNF} (E : ExistStrategy Φ) (α : QAssign) : QAssign :=
  fun v => if quantOf Φ.qprefix v == some .exist then E.resp v α else α v

/-- Strategy `E` is a winning existential strategy (satisfies `Φ`) iff every universal
assignment `α` satisfies `Φ.matrix` under `E.playAssign α`. -/
def ExistStrategy.satisfies {Φ : PCNF} (E : ExistStrategy Φ) : Prop :=
  ∀ α : QAssign, evalMatrix Φ.matrix (E.playAssign α) = true

/-- Computable game-tree response lookup for player `qGoal` (`Quant.univ` targets `false`;
`Quant.exist` targets `true`) along suffix `P`. -/
def canonicalPlayerRespAux (qGoal : Quant) : Prefix → List QClause → QAssign → Nat → QAssign → Bool
  | [], _, _, _, _ => false
  | (q, w) :: rest, matrix, cur, targetV, opp =>
      if q == qGoal then
        let b := if evalPrefixAux rest matrix (updateAssign cur w false) == (qGoal == .exist) then false else true
        if targetV = w then b
        else canonicalPlayerRespAux qGoal rest matrix (updateAssign cur w b) targetV opp
      else
        canonicalPlayerRespAux qGoal rest matrix (updateAssign cur w (opp w)) targetV opp

/-- Computable game-tree response lookup for universal variable `targetU` along suffix `P`. -/
abbrev canonicalUnivRespAux := canonicalPlayerRespAux .univ

/-- Computable game-tree response lookup for existential variable `targetX` along suffix `P`. -/
abbrev canonicalExistRespAux := canonicalPlayerRespAux .exist

private def Quant.opp : Quant → Quant
  | .exist => .univ
  | .univ => .exist

private theorem canonicalPlayerRespAux_congr (qGoal : Quant) (P : Prefix) (matrix : List QClause)
    (hnd : (prefixVars P).Nodup) {cur₁ cur₂ : QAssign}
    (hcur : ∀ c ∈ matrix, ∀ l ∈ c, l.var ∉ prefixVars P → cur₁ l.var = cur₂ l.var)
    {targetV : Nat} (htv : quantOf P targetV = some qGoal) {opp₁ opp₂ : QAssign}
    (hopp : ∀ w : Nat, quantOf P w = some qGoal.opp → levelOf P w < levelOf P targetV → opp₁ w = opp₂ w) :
    canonicalPlayerRespAux qGoal P matrix cur₁ targetV opp₁ =
      canonicalPlayerRespAux qGoal P matrix cur₂ targetV opp₂ := by
  induction P generalizing cur₁ cur₂ with
  | nil => cases htv
  | cons hd rest ih =>
      obtain ⟨hw_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      rcases hd with ⟨q, w⟩
      have hupd_cur : ∀ b₁ b₂ : Bool, b₁ = b₂ → ∀ c ∈ matrix, ∀ l ∈ c, l.var ∉ prefixVars rest →
          updateAssign cur₁ w b₁ l.var = updateAssign cur₂ w b₂ l.var := by
        intro b₁ b₂ hb c hc l hl hnin
        by_cases hlw : l.var = w
        · subst hlw; simp only [updateAssign_self, hb]
        · simp only [updateAssign_ne _ hlw]; exact hcur c hc l hl fun hm => (List.mem_cons.mp hm).elim hlw hnin
      dsimp only [canonicalPlayerRespAux]
      by_cases hqg : q = qGoal
      · subst hqg; simp only [beq_self_eq_true, ↓reduceIte]
        rw [evalPrefixAux_congr rest matrix (hupd_cur false false rfl)]
        by_cases htv_eq : targetV = w
        · simp only [htv_eq, ↓reduceIte]
        · simp only [htv_eq, ↓reduceIte]
          apply ih hrest_nd (hupd_cur _ _ rfl) (by simpa only [quantOf, htv_eq, ↓reduceIte] using htv)
          intro z hz hlt
          have hzw : z ≠ w := fun heq => hw_nin (heq ▸ mem_vars_of_quantOf_eq_some hz)
          exact hopp z (by simp only [quantOf, hzw, ↓reduceIte]; exact hz)
            (by simp only [levelOf, hzw, htv_eq, ↓reduceIte]; omega)
      · have hq_opp : q = qGoal.opp := by cases q <;> cases qGoal <;> first | rfl | exact False.elim (hqg rfl)
        simp only [beq_false_of_ne hqg, Bool.false_eq_true, ↓reduceIte]
        have htv_ne : targetV ≠ w := fun heq => by
          subst heq; simp only [quantOf, ↓reduceIte, Option.some.injEq] at htv; exact hqg htv
        have hopp_w : opp₁ w = opp₂ w := hopp w (by simp only [quantOf, ↓reduceIte, hq_opp])
          (by simp only [levelOf, ↓reduceIte, htv_ne]; omega)
        apply ih hrest_nd (hupd_cur _ _ hopp_w) (by simpa only [quantOf, htv_ne, ↓reduceIte] using htv)
        intro z hz hlt
        have hzw : z ≠ w := fun heq => hw_nin (heq ▸ mem_vars_of_quantOf_eq_some hz)
        exact hopp z (by simp only [quantOf, hzw, ↓reduceIte]; exact hz)
          (by simp only [levelOf, hzw, htv_ne, ↓reduceIte]; omega)

/-- Canonical computable universal countermodel strategy extracted from `evalPrefixAux`. -/
def canonicalUnivStrategy (Φ : PCNF) : UnivStrategy Φ where
  resp u e := canonicalUnivRespAux Φ.qprefix Φ.matrix (fun _ => false) u e
  respects_prefix _u hu _a₁ _a₂ he :=
    canonicalPlayerRespAux_congr .univ Φ.qprefix Φ.matrix Φ.wf_prefix (fun _ _ _ _ _ => rfl) hu he

/-- Canonical computable existential Skolem strategy extracted when `evalPCNF Φ = true`. -/
def canonicalExistStrategy (Φ : PCNF) : ExistStrategy Φ where
  resp x α := canonicalExistRespAux Φ.qprefix Φ.matrix (fun _ => false) x α
  respects_prefix _x hx _α₁ _α₂ hα :=
    canonicalPlayerRespAux_congr .exist Φ.qprefix Φ.matrix Φ.wf_prefix (fun _ _ _ _ _ => rfl) hx hα

private theorem canonicalPlayer_wins_aux (qGoal : Quant) (P₁ P₂ : Prefix) (matrix : List QClause)
    (hnd : (prefixVars (P₁ ++ P₂)).Nodup) (hwf : ∀ c ∈ matrix, ∀ l ∈ c, l.var ∈ prefixVars (P₁ ++ P₂))
    (cur opp : QAssign)
    (hcur_opp : ∀ v ∈ prefixVars P₁, quantOf (P₁ ++ P₂) v = some qGoal.opp → cur v = opp v)
    (hcur_goal : ∀ v ∈ prefixVars P₁, quantOf (P₁ ++ P₂) v = some qGoal →
      cur v = canonicalPlayerRespAux qGoal (P₁ ++ P₂) matrix (fun _ => false) v opp)
    (hcur_trace : ∀ v ∈ prefixVars P₂, quantOf (P₁ ++ P₂) v = some qGoal →
      canonicalPlayerRespAux qGoal P₂ matrix cur v opp =
        canonicalPlayerRespAux qGoal (P₁ ++ P₂) matrix (fun _ => false) v opp)
    (heval : evalPrefixAux P₂ matrix cur = (qGoal == .exist)) :
    evalMatrix matrix (fun v =>
      if quantOf (P₁ ++ P₂) v == some qGoal then
        canonicalPlayerRespAux qGoal (P₁ ++ P₂) matrix (fun _ => false) v opp
      else opp v) = (qGoal == .exist) := by
  induction P₂ generalizing P₁ cur with
  | nil =>
      simp only [List.append_nil] at hnd hwf hcur_opp hcur_goal ⊢
      dsimp only [evalPrefixAux] at heval
      rw [evalMatrix_congr fun c hc l hl => by
        have hmem := hwf c hc l hl
        rcases hq : quantOf P₁ l.var with _ | q
        · exact False.elim ((quantOf_eq_none_iff_not_mem.mp hq) hmem)
        · by_cases hqg : q = qGoal
          · subst hqg; simp only [beq_self_eq_true, ↓reduceIte]; exact (hcur_goal l.var hmem hq).symm
          · have hqo : q = qGoal.opp := by cases q <;> cases qGoal <;> first | rfl | exact False.elim (hqg rfl)
            have hne : (some q == some qGoal) = false := beq_false_of_ne (fun h => hqg (Option.some.inj h))
            rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]; exact (hcur_opp l.var hmem (hqo ▸ hq)).symm]
      exact heval
  | cons hd rest ih =>
      have hsplit : P₁ ++ hd :: rest = (P₁ ++ [hd]) ++ rest := by simp only [List.append_assoc, List.singleton_append]
      have hnd_split : (prefixVars P₁ ++ prefixVars (hd :: rest)).Nodup := by
        simpa only [prefixVars, List.map_append] using hnd
      have hw_not_P₁ : hd.2 ∉ prefixVars P₁ := fun hm =>
        (List.nodup_append.mp hnd_split).2.2 hd.2 hm hd.2 List.mem_cons_self rfl
      have hw_not_rest : hd.2 ∉ prefixVars rest :=
        (List.nodup_cons.mp (List.nodup_append.mp hnd_split).2.1).1
      rcases hd with ⟨q, w⟩
      dsimp only at hw_not_P₁ hw_not_rest
      by_cases hqg : q = qGoal
      · subst hqg
        let b := if evalPrefixAux rest matrix (updateAssign cur w false) == (q == Quant.exist) then false else true
        have hbranch : evalPrefixAux rest matrix (updateAssign cur w b) = (q == Quant.exist) := by
          cases q
          · dsimp only [evalPrefixAux, b] at heval ⊢
            cases hf0 : evalPrefixAux rest matrix (updateAssign cur w false)
            · rw [hf0, Bool.false_or] at heval; exact heval
            · exact hf0
          · dsimp only [evalPrefixAux, b] at heval ⊢
            cases hf0 : evalPrefixAux rest matrix (updateAssign cur w false)
            · exact hf0
            · rw [hf0, Bool.true_and] at heval; exact heval
        have hself : canonicalPlayerRespAux q (P₁ ++ (q, w) :: rest) matrix (fun _ => false) w opp = b := by
          have hq_w : quantOf (P₁ ++ (q, w) :: rest) w = some q := by
            rw [quantOf_append_right hw_not_P₁]; simp only [quantOf, ↓reduceIte]
          have ht := hcur_trace w List.mem_cons_self hq_w
          dsimp only [canonicalPlayerRespAux] at ht
          simpa only [beq_self_eq_true, ↓reduceIte] using ht.symm
        rw [hsplit] at hnd hwf ⊢
        refine ih (P₁ ++ [(q, w)]) hnd hwf (updateAssign cur w b) ?_ ?_ ?_ hbranch
        · intro v hv hqv
          rcases mem_prefixVars_append hv with hv1 | hv2
          · rw [updateAssign_ne _ (fun (h : v = w) => hw_not_P₁ (h ▸ hv1))]
            exact hcur_opp v hv1 (by rwa [hsplit] at *)
          · have hv_eq : v = w := by simpa only [prefixVars, List.map_singleton, List.mem_singleton] using hv2
            subst hv_eq; rw [← hsplit, quantOf_append_right hw_not_P₁] at hqv
            simp only [quantOf, ↓reduceIte, Option.some.injEq] at hqv; cases q <;> cases hqv
        · intro v hv hqv
          rcases mem_prefixVars_append hv with hv1 | hv2
          · rw [updateAssign_ne _ (fun (h : v = w) => hw_not_P₁ (h ▸ hv1)), ← hsplit]
            exact hcur_goal v hv1 (by rwa [hsplit])
          · have hv_eq : v = w := by simpa only [prefixVars, List.map_singleton, List.mem_singleton] using hv2
            subst hv_eq; rw [updateAssign_self, ← hsplit, hself]
        · intro v hv hqv
          have hvw : v ≠ w := fun h => hw_not_rest (h ▸ hv)
          rw [← hsplit] at hqv ⊢
          have ht := hcur_trace v (List.mem_cons_of_mem _ hv) hqv
          dsimp only [canonicalPlayerRespAux] at ht
          simpa only [beq_self_eq_true, hvw, ↓reduceIte] using ht
      · have hq_opp : q = qGoal.opp := by cases q <;> cases qGoal <;> first | rfl | exact False.elim (hqg rfl)
        have hbranch : evalPrefixAux rest matrix (updateAssign cur w (opp w)) = (qGoal == .exist) := by
          subst hq_opp
          cases qGoal <;> dsimp only [Quant.opp, evalPrefixAux] at heval ⊢
          · obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp heval; cases opp w <;> assumption
          · obtain ⟨h0, h1⟩ := Bool.or_eq_false_iff.mp heval; cases opp w <;> assumption
        rw [hsplit] at hnd hwf ⊢
        refine ih (P₁ ++ [(q, w)]) hnd hwf (updateAssign cur w (opp w)) ?_ ?_ ?_ hbranch
        · intro v hv hqv
          rcases mem_prefixVars_append hv with hv1 | hv2
          · rw [updateAssign_ne _ (fun (h : v = w) => hw_not_P₁ (h ▸ hv1))]
            exact hcur_opp v hv1 (by rwa [hsplit] at *)
          · have hv_eq : v = w := by simpa only [prefixVars, List.map_singleton, List.mem_singleton] using hv2
            subst hv_eq; exact updateAssign_self _ _ _
        · intro v hv hqv
          rcases mem_prefixVars_append hv with hv1 | hv2
          · rw [updateAssign_ne _ (fun (h : v = w) => hw_not_P₁ (h ▸ hv1)), ← hsplit]
            exact hcur_goal v hv1 (by rwa [hsplit])
          · have hv_eq : v = w := by simpa only [prefixVars, List.map_singleton, List.mem_singleton] using hv2
            subst hv_eq; rw [← hsplit, quantOf_append_right hw_not_P₁] at hqv
            simp only [quantOf, ↓reduceIte, Option.some.injEq] at hqv; exact False.elim (hqg hqv)
        · intro v hv hqv
          rw [← hsplit] at hqv ⊢
          have ht := hcur_trace v (List.mem_cons_of_mem _ hv) hqv
          dsimp only [canonicalPlayerRespAux] at ht
          simpa only [beq_false_of_ne hqg, Bool.false_eq_true, ↓reduceIte] using ht

private theorem strategy_wins_imp_eval_aux (qGoal : Quant) {Φ : PCNF} (resp : Nat → QAssign → Bool)
    (hcong : ∀ v : Nat, quantOf Φ.qprefix v = some qGoal → ∀ a₁ a₂ : QAssign,
      (∀ z : Nat, quantOf Φ.qprefix z = some qGoal.opp → levelOf Φ.qprefix z < levelOf Φ.qprefix v → a₁ z = a₂ z) →
      resp v a₁ = resp v a₂)
    (hwins : ∀ opp : QAssign, evalMatrix Φ.matrix
      (fun v => if quantOf Φ.qprefix v == some qGoal then resp v opp else opp v) = (qGoal == .exist))
    (P₁ P₂ : Prefix) (heqP : Φ.qprefix = P₁ ++ P₂) (cur : QAssign)
    (hcur : ∀ v ∈ prefixVars P₁, quantOf Φ.qprefix v = some qGoal → cur v = resp v cur) :
    evalPrefixAux P₂ Φ.matrix cur = (qGoal == .exist) := by
  induction P₂ generalizing P₁ cur with
  | nil =>
      rw [List.append_nil] at heqP; dsimp only [evalPrefixAux]
      have heq : evalMatrix Φ.matrix cur = evalMatrix Φ.matrix
          (fun v => if quantOf Φ.qprefix v == some qGoal then resp v cur else cur v) :=
        evalMatrix_congr fun c hc l hl => by
          have hmem : l.var ∈ prefixVars P₁ := heqP ▸ Φ.wf_matrix c hc l hl
          cases hq : quantOf Φ.qprefix l.var with
          | none => exact False.elim ((quantOf_eq_none_iff_not_mem.mp (heqP ▸ hq)) hmem)
          | some q =>
              by_cases hqg : q = qGoal
              · subst hqg
                simp only [beq_self_eq_true, ↓reduceIte]; exact hcur l.var hmem hq
              · simp only [beq_false_of_ne (fun h => hqg (Option.some.inj h)), Bool.false_eq_true, ↓reduceIte]
      rw [heq, hwins cur]
  | cons hd rest ih =>
      have hnd : (prefixVars P₁ ++ prefixVars (hd :: rest)).Nodup := by
        have h1 := Φ.wf_prefix; rw [heqP] at h1; simpa only [prefixVars, List.map_append] using h1
      have hw_not_P₁ : hd.2 ∉ prefixVars P₁ := fun hm =>
        (List.nodup_append.mp hnd).2.2 hd.2 hm hd.2 List.mem_cons_self rfl
      have heqP' : Φ.qprefix = (P₁ ++ [hd]) ++ rest := by rw [heqP, List.append_assoc, List.singleton_append]
      rcases hd with ⟨q, w⟩; dsimp only at hw_not_P₁
      by_cases hqg : q = qGoal
      · subst hqg
        let b := resp w cur
        have hqw : quantOf Φ.qprefix w = some q := by
          rw [heqP, quantOf_append_right hw_not_P₁]; simp only [quantOf, ↓reduceIte]
        have hag : ∀ v, ∀ z, quantOf Φ.qprefix z = some q.opp →
            levelOf Φ.qprefix z < levelOf Φ.qprefix v → cur z = updateAssign cur w b z := fun _ z hz _ =>
          (updateAssign_ne _ (fun (h : z = w) => by rw [h, hqw] at hz; cases q <;> cases hz) b).symm
        have hbr : evalPrefixAux rest Φ.matrix (updateAssign cur w b) = (q == .exist) := by
          apply ih (P₁ ++ [(q, w)]) heqP' (updateAssign cur w b)
          intro v hv hqv
          rcases mem_prefixVars_append hv with hv1 | hv2
          · rw [updateAssign_ne _ (fun (h : v = w) => hw_not_P₁ (h ▸ hv1)), hcur v hv1 hqv]
            exact hcong v hqv cur _ (hag v)
          · have hv_eq : v = w := by simpa only [prefixVars, List.map_singleton, List.mem_singleton] using hv2
            subst hv_eq; rw [updateAssign_self]; exact hcong v hqv cur _ (hag v)
        cases q <;> cases hb : b <;> rw [hb] at hbr <;> dsimp only [evalPrefixAux] <;> rw [hbr]
        · exact Bool.true_or _
        · exact Bool.or_true _
        · exact Bool.false_and _
        · exact Bool.and_false _
      · have hq_opp : q = qGoal.opp := by cases q <;> cases qGoal <;> first | rfl | exact False.elim (hqg rfl)
        have hbr : ∀ b : Bool, evalPrefixAux rest Φ.matrix (updateAssign cur w b) = (qGoal == .exist) := fun b => by
          apply ih (P₁ ++ [(q, w)]) heqP' (updateAssign cur w b)
          intro v hv hqv
          rcases mem_prefixVars_append hv with hv1 | hv2
          · rw [updateAssign_ne _ (fun (h : v = w) => hw_not_P₁ (h ▸ hv1)), hcur v hv1 hqv]
            refine hcong v hqv cur _ fun z _ hlt => (updateAssign_ne _ (fun (h : z = w) => ?_) b).symm
            subst h; rw [heqP] at hlt
            have hlv : levelOf (P₁ ++ (q, z) :: rest) v < P₁.length := by
              rw [levelOf_append_left hv1]; exact levelOf_lt_length_iff_mem_vars.mpr hv1
            have hlz : levelOf (P₁ ++ (q, z) :: rest) z = P₁.length := by
              rw [levelOf_append_right hw_not_P₁]; simp only [levelOf, ↓reduceIte, Nat.add_zero]
            omega
          · have hv_eq : v = w := by simpa only [prefixVars, List.map_singleton, List.mem_singleton] using hv2
            subst hv_eq; rw [heqP, quantOf_append_right hw_not_P₁] at hqv
            simp only [quantOf, ↓reduceIte, Option.some.injEq] at hqv; exact False.elim (hqg hqv)
        subst hq_opp; cases qGoal <;> dsimp only [Quant.opp, evalPrefixAux] <;> rw [hbr false, hbr true] <;> rfl

/-- **Skolem–Herbrand Universal Countermodel Duality (`[propext, Quot.sound]`):**
A closed PCNF `Φ` evaluates to `false` iff it admits a causal universal countermodel strategy
`S : UnivStrategy Φ` with `S.falsifies`. -/
theorem evalPCNF_eq_false_iff_exists_strategy (Φ : PCNF) :
    evalPCNF Φ = false ↔ ∃ S : UnivStrategy Φ, S.falsifies :=
  ⟨fun hf => ⟨canonicalUnivStrategy Φ, fun e =>
      canonicalPlayer_wins_aux .univ [] Φ.qprefix Φ.matrix
        (by simpa only [List.nil_append] using Φ.wf_prefix)
        (by simpa only [List.nil_append] using Φ.wf_matrix)
        (fun _ => false) e (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ _ => rfl) hf⟩,
   fun ⟨S, hS⟩ => strategy_wins_imp_eval_aux .univ S.resp S.respects_prefix hS [] Φ.qprefix
      (List.nil_append _).symm (fun _ => false) (fun _ h => by cases h)⟩

/-- **Skolem Winning-Strategy Duality (`[propext, Quot.sound]`):**
A closed PCNF `Φ` evaluates to `true` iff it admits a causal existential winning strategy
`E : ExistStrategy Φ` with `E.satisfies`. -/
theorem evalPCNF_eq_true_iff_exists_existStrategy (Φ : PCNF) :
    evalPCNF Φ = true ↔ ∃ E : ExistStrategy Φ, E.satisfies :=
  ⟨fun ht => ⟨canonicalExistStrategy Φ, fun α =>
      canonicalPlayer_wins_aux .exist [] Φ.qprefix Φ.matrix
        (by simpa only [List.nil_append] using Φ.wf_prefix)
        (by simpa only [List.nil_append] using Φ.wf_matrix)
        (fun _ => false) α (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ _ => rfl) ht⟩,
   fun ⟨E, hE⟩ => strategy_wins_imp_eval_aux .exist E.resp E.respects_prefix hE [] Φ.qprefix
      (List.nil_append _).symm (fun _ => false) (fun _ h => by cases h)⟩

/-! ## Section 2: `Q-Res`, `QU-Res`, `∀Exp+Res`, Unconditional Soundness, & Propositional Embedding -/

/-- Inference step in `Q-Res` or `QU-Res`: non-tautological matrix axiom, universal reduction
(`∀-Red`), or resolution on a pivot variable. -/
inductive QBFResStep where
  | axiomClause (c : QClause)
  | univRed (u : Nat) (idx : Nat) (c : QClause)
  | resolve (pivot : Nat) (iL iR : Nat) (c : QClause)
  deriving DecidableEq, Repr

/-- Extract the clause derived by a `QBFResStep`. -/
def QBFResStep.clause : QBFResStep → QClause
  | .axiomClause c => c
  | .univRed _ _ c => c
  | .resolve _ _ _ c => c

/-- Check validity of a `QBFResStep` (`allowUnivPivot = false` gives `Q-Res`; `true` gives `QU-Res`). -/
def QBFResStep.isValid (allowUnivPivot : Bool) (Φ : PCNF) (prev : List QClause) :
    QBFResStep → Bool
  | .axiomClause c =>
      decide (c ∈ Φ.matrix) && isNonTaut c
  | .univRed u idx c =>
      match prev[idx]? with
      | none => false
      | some c₀ =>
          (quantOf Φ.qprefix u == some .univ) &&
          c₀.all (fun l => !(quantOf Φ.qprefix l.var == some .exist) ||
            decide (levelOf Φ.qprefix l.var < levelOf Φ.qprefix u)) &&
          c₀.all (fun l => decide (l.var = u) || decide (l ∈ c)) &&
          c.all (fun l => decide (l ∈ c₀) && decide (l.var ≠ u)) &&
          isNonTaut c
  | .resolve pivot iL iR c =>
      let pivotOk :=
        if allowUnivPivot then decide (pivot ∈ (prefixVars Φ.qprefix))
        else quantOf Φ.qprefix pivot == some .exist
      match prev[iL]?, prev[iR]? with
      | some cL, some cR =>
          pivotOk &&
          decide (({ var := pivot, sign := true } : QLit) ∈ cL) &&
          decide (({ var := pivot, sign := false } : QLit) ∈ cR) &&
          cL.all (fun l => decide (l = ⟨pivot, true⟩) || decide (l ∈ c)) &&
          cR.all (fun l => decide (l = ⟨pivot, false⟩) || decide (l ∈ c)) &&
          c.all (fun l =>
            (decide (l ∈ cL) && decide (l ≠ ⟨pivot, true⟩)) ||
            (decide (l ∈ cR) && decide (l ≠ ⟨pivot, false⟩))) &&
          isNonTaut c
      | _, _ => false

/-- Sequentially validate a list of `QBFResStep`s, accumulating derived clauses in `prev`. -/
def qbfStepsValid (allowUnivPivot : Bool) (Φ : PCNF) : List QClause → List QBFResStep → Bool
  | _, [] => true
  | prev, s :: ss => s.isValid allowUnivPivot Φ prev && qbfStepsValid allowUnivPivot Φ (prev ++ [s.clause]) ss

/-- **Kleine Büning–Karpinski–Flögel (1995) Q-Resolution (`Q-Res`) Refutation:**
Resolves strictly on existential pivots (`allowUnivPivot = false`) with universal reduction (`∀-Red`). -/
structure QResProof (Φ : PCNF) where
  steps : List QBFResStep
  valid : qbfStepsValid false Φ [] steps = true
  nonempty : steps ≠ []
  last_nil : (steps.getLast nonempty).clause = []

/-- Proof size (number of steps/clauses) of a `QResProof`. -/
def QResProof.size {Φ : PCNF} (π : QResProof Φ) : Nat :=
  π.steps.length

/-- Every `QResProof` has size at least `1`. -/
theorem QResProof.one_le_size {Φ : PCNF} (π : QResProof Φ) : 1 ≤ π.size :=
  List.length_pos_of_ne_nil π.nonempty

/-- **Van Gelder (2012) QU-Resolution (`QU-Res`) Refutation:**
Allows resolution on both existential and universal pivots (`allowUnivPivot = true`) plus `∀-Red`. -/
structure QUResProof (Φ : PCNF) where
  steps : List QBFResStep
  valid : qbfStepsValid true Φ [] steps = true
  nonempty : steps ≠ []
  last_nil : (steps.getLast nonempty).clause = []

/-- Proof size (number of steps/clauses) of a `QUResProof`. -/
def QUResProof.size {Φ : PCNF} (π : QUResProof Φ) : Nat :=
  π.steps.length

/-- Every `QUResProof` has size at least `1`. -/
theorem QUResProof.one_le_size {Φ : PCNF} (π : QUResProof Φ) : 1 ≤ π.size :=
  List.length_pos_of_ne_nil π.nonempty

private theorem qresStep_imp_quresStep {Φ : PCNF} {prev : List QClause} {s : QBFResStep}
    (hv : s.isValid false Φ prev = true) : s.isValid true Φ prev = true := by
  cases s with
  | axiomClause _ => exact hv
  | univRed _ _ _ => exact hv
  | resolve pivot iL iR c =>
      simp only [QBFResStep.isValid] at hv ⊢
      rcases hL : prev[iL]? with _ | cL <;> rw [hL] at hv
      · cases hv
      · rcases hR : prev[iR]? with _ | cR <;> rw [hR] at hv
        · cases hv
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hv
          obtain ⟨⟨⟨⟨⟨⟨hpiv, hmL⟩, hmR⟩, hsL⟩, hsR⟩, hcsub⟩, hnt⟩ := hv
          have hmem : pivot ∈ prefixVars Φ.qprefix := mem_vars_of_quantOf_eq_some hpiv
          simp only [prefixVars] at hmem
          simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true hmem, hmL, hmR, hsL, hsR, hcsub, hnt, and_self]

private theorem qbfStepsValid_false_imp_true {Φ : PCNF} {steps : List QBFResStep} :
    ∀ {prev : List QClause}, qbfStepsValid false Φ prev steps = true →
      qbfStepsValid true Φ prev steps = true := by
  induction steps with
  | nil => intro _ _; rfl
  | cons s ss ih =>
      intro prev hv
      simp only [qbfStepsValid, Bool.and_eq_true] at hv ⊢
      exact ⟨qresStep_imp_quresStep hv.1, ih hv.2⟩

/-- Embed any `QResProof Φ` directly into `QUResProof Φ` with identical step sequence. -/
def QResProof.toQURes {Φ : PCNF} (π : QResProof Φ) : QUResProof Φ where
  steps := π.steps
  valid := qbfStepsValid_false_imp_true π.valid
  nonempty := π.nonempty
  last_nil := π.last_nil

/-- Embedding `Q-Res` into `QU-Res` preserves proof size identically (`Q-Res ≤_p QU-Res`). -/
@[simp] theorem qres_simulates_in_qures {Φ : PCNF} (π : QResProof Φ) :
    π.toQURes.size = π.size := rfl

private theorem qbfStep_preserves_invariants {allow : Bool} {Φ : PCNF} {prev : List QClause}
    {s : QBFResStep}
    (hprev_wf : ∀ d ∈ prev, isNonTaut d = true ∧ ∀ l ∈ d, l.var ∈ (prefixVars Φ.qprefix))
    (hv : s.isValid allow Φ prev = true) :
    isNonTaut s.clause = true ∧ ∀ l ∈ s.clause, l.var ∈ (prefixVars Φ.qprefix) := by
  cases s with
  | axiomClause c =>
      dsimp only [QBFResStep.isValid, QBFResStep.clause] at hv ⊢
      obtain ⟨hmem, hnt⟩ := Bool.and_eq_true_iff.mp hv
      exact ⟨hnt, Φ.wf_matrix c (of_decide_eq_true hmem)⟩
  | univRed u idx c =>
      dsimp only [QBFResStep.isValid, QBFResStep.clause] at hv ⊢
      rcases hget : prev[idx]? with _ | c₀
      · rw [hget] at hv; cases hv
      · rw [hget] at hv
        simp only [Bool.and_eq_true, List.all_eq_true] at hv
        obtain ⟨⟨⟨⟨_, _⟩, _⟩, hcsub⟩, hnt⟩ := hv
        have hc₀_wf := hprev_wf c₀ (List.mem_of_getElem? hget)
        exact ⟨hnt, fun l hl => hc₀_wf.2 l (of_decide_eq_true (hcsub l hl).1)⟩
  | resolve pivot iL iR c =>
      dsimp only [QBFResStep.isValid, QBFResStep.clause] at hv ⊢
      rcases hL : prev[iL]? with _ | cL
      · rw [hL] at hv; cases hv
      · rcases hR : prev[iR]? with _ | cR
        · rw [hL, hR] at hv; cases hv
        · rw [hL, hR] at hv
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hv
          obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hcsub⟩, hnt⟩ := hv
          have hL_wf := hprev_wf cL (List.mem_of_getElem? hL)
          have hR_wf := hprev_wf cR (List.mem_of_getElem? hR)
          refine ⟨hnt, fun l hl => ?_⟩
          rcases hcsub l hl with h1 | h2
          · exact hL_wf.2 l (of_decide_eq_true h1.1)
          · exact hR_wf.2 l (of_decide_eq_true h2.1)

private theorem qbfStep_sound_existStrategy {allow : Bool} {Φ : PCNF} (E : ExistStrategy Φ)
    (hE : E.satisfies) {prev : List QClause} {s : QBFResStep}
    (hprev_wf : ∀ d ∈ prev, isNonTaut d = true ∧ ∀ l ∈ d, l.var ∈ (prefixVars Φ.qprefix))
    (hprev_sat : ∀ d ∈ prev, ∀ α : QAssign, QClause.eval d (E.playAssign α) = true)
    (hv : s.isValid allow Φ prev = true) :
    ∀ α : QAssign, QClause.eval s.clause (E.playAssign α) = true := by
  intro α
  cases s with
  | axiomClause c =>
      dsimp only [QBFResStep.isValid, QBFResStep.clause] at hv ⊢
      obtain ⟨hmem, _⟩ := Bool.and_eq_true_iff.mp hv
      exact (evalMatrix_eq_true_iff Φ.matrix _).mp (hE α) c (of_decide_eq_true hmem)
  | univRed u idx c =>
      dsimp only [QBFResStep.isValid, QBFResStep.clause] at hv ⊢
      rcases hget : prev[idx]? with _ | c₀
      · rw [hget] at hv; cases hv
      · rw [hget] at hv
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
          Bool.not_eq_true'] at hv
        obtain ⟨⟨⟨⟨hu_univ, hlev⟩, hc₀_sub⟩, _⟩, _⟩ := hv
        have hc₀_mem := List.mem_of_getElem? hget
        have hc₀_nt : isNonTaut c₀ = true := (hprev_wf c₀ hc₀_mem).1
        let bBad : Bool := if decide (({ var := u, sign := true } : QLit) ∈ c₀) then false else true
        let α' : QAssign := updateAssign α u bBad
        have hsat' := hprev_sat c₀ hc₀_mem α'
        obtain ⟨l, hl_c₀, hl_ev⟩ := (QClause.eval_eq_true_iff c₀ _).mp hsat'
        have hlu_ne : l.var ≠ u := by
          intro heq
          rcases l with ⟨lv, ls⟩
          dsimp only at heq; cases heq
          have hplay_u : E.playAssign α' u = bBad := by
            dsimp only [ExistStrategy.playAssign]
            rw [hu_univ]
            simp only [show (some Quant.univ == some Quant.exist) = false from rfl,
              Bool.false_eq_true, ↓reduceIte, α', updateAssign_self]
          dsimp only [QLit.eval] at hl_ev
          rw [hplay_u] at hl_ev
          by_cases hpos : ({ var := u, sign := true } : QLit) ∈ c₀
          · have hb : bBad = false := by simp only [bBad, decide_eq_true hpos, ↓reduceIte]
            rw [hb] at hl_ev
            cases ls with
            | true => cases hl_ev
            | false => exact nonTaut_no_complementary hc₀_nt hpos hl_c₀
          · have hb : bBad = true := by simp only [bBad, decide_eq_false hpos, Bool.false_eq_true, ↓reduceIte]
            rw [hb] at hl_ev
            cases ls with
            | false => cases hl_ev
            | true => exact hpos hl_c₀
        have hl_c : l ∈ c := by
          rcases hc₀_sub l hl_c₀ with heq | hm
          · exact False.elim (hlu_ne (of_decide_eq_true heq))
          · exact of_decide_eq_true hm
        have hplay_eq : E.playAssign α' l.var = E.playAssign α l.var := by
          dsimp only [ExistStrategy.playAssign]
          cases hq : quantOf Φ.qprefix l.var with
          | none =>
              simp only [show (none == some Quant.exist) = false from rfl, Bool.false_eq_true, ↓reduceIte]
              exact updateAssign_ne α hlu_ne bBad
          | some q =>
              cases q with
              | univ =>
                  simp only [show (some Quant.univ == some Quant.exist) = false from rfl,
                    Bool.false_eq_true, ↓reduceIte]
                  exact updateAssign_ne α hlu_ne bBad
              | exist =>
                  simp only [beq_self_eq_true, ↓reduceIte]
                  have hlt : levelOf Φ.qprefix l.var < levelOf Φ.qprefix u := by
                    rcases hlev l hl_c₀ with hnot | hok
                    · rw [hq] at hnot; cases hnot
                    · exact of_decide_eq_true hok
                  apply E.respects_prefix l.var hq α' α
                  intro w _ hw_lt
                  have hwu : w ≠ u := fun heq => by rw [heq] at hw_lt; omega
                  exact updateAssign_ne α hwu bBad
        refine (QClause.eval_eq_true_iff c _).mpr ⟨l, hl_c, ?_⟩
        dsimp only [QLit.eval] at hl_ev ⊢
        rwa [← hplay_eq]
  | resolve pivot iL iR c =>
      dsimp only [QBFResStep.isValid, QBFResStep.clause] at hv ⊢
      rcases hL : prev[iL]? with _ | cL
      · rw [hL] at hv; cases hv
      · rcases hR : prev[iR]? with _ | cR
        · rw [hL, hR] at hv; cases hv
        · rw [hL, hR] at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hv
          obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hsL⟩, hsR⟩, _⟩, _⟩ := hv
          let a := E.playAssign α
          cases hpiv : a pivot with
          | false =>
              obtain ⟨l, hl, hev⟩ := (QClause.eval_eq_true_iff cL a).mp
                (hprev_sat cL (List.mem_of_getElem? hL) α)
              rcases hsL l hl with rfl | hinc
              · simp only [QLit.eval, hpiv] at hev; cases hev
              · exact (QClause.eval_eq_true_iff c a).mpr ⟨l, hinc, hev⟩
          | true =>
              obtain ⟨l, hl, hev⟩ := (QClause.eval_eq_true_iff cR a).mp
                (hprev_sat cR (List.mem_of_getElem? hR) α)
              rcases hsR l hl with rfl | hinc
              · simp only [QLit.eval, hpiv] at hev; cases hev
              · exact (QClause.eval_eq_true_iff c a).mpr ⟨l, hinc, hev⟩

private theorem qbfStepsValid_sound_existStrategy {allow : Bool} {Φ : PCNF} (E : ExistStrategy Φ)
    (hE : E.satisfies) {steps : List QBFResStep} :
    ∀ {prev : List QClause},
      (∀ d ∈ prev, isNonTaut d = true ∧ ∀ l ∈ d, l.var ∈ (prefixVars Φ.qprefix)) →
      (∀ d ∈ prev, ∀ α : QAssign, QClause.eval d (E.playAssign α) = true) →
      qbfStepsValid allow Φ prev steps = true →
      ∀ s ∈ steps, ∀ α : QAssign, QClause.eval s.clause (E.playAssign α) = true := by
  induction steps with
  | nil => intro _ _ _ _ _ hs; cases hs
  | cons s ss ih =>
      intro prev hwf hsat hv s' hs' α
      simp only [qbfStepsValid, Bool.and_eq_true] at hv
      have hs_wf := qbfStep_preserves_invariants hwf hv.1
      have hs_sat := qbfStep_sound_existStrategy E hE hwf hsat hv.1
      rcases List.mem_cons.mp hs' with rfl | hmem
      · exact hs_sat α
      · apply ih (prev := prev ++ [s.clause])
        · intro d hd
          rcases List.mem_append.mp hd with h1 | h2
          · exact hwf d h1
          · obtain rfl := List.mem_singleton.mp h2; exact hs_wf
        · intro d hd β
          rcases List.mem_append.mp hd with h1 | h2
          · exact hsat d h1 β
          · obtain rfl := List.mem_singleton.mp h2; exact hs_sat β
        · exact hv.2
        · exact hmem

/-- **Unconditional Soundness of `QU-Res` (`[propext, Quot.sound]`):**
Every valid `QUResProof Φ` certifies `evalPCNF Φ = false`. -/
theorem qures_sound {Φ : PCNF} (π : QUResProof Φ) : evalPCNF Φ = false := by
  cases hev : evalPCNF Φ with
  | false => rfl
  | true =>
      obtain ⟨E, hE⟩ := (evalPCNF_eq_true_iff_exists_existStrategy Φ).mp hev
      have hlast := qbfStepsValid_sound_existStrategy E hE
        (fun _ h => by cases h) (fun _ h => by cases h) π.valid
        (π.steps.getLast π.nonempty) (List.getLast_mem π.nonempty) (fun _ => false)
      rw [π.last_nil] at hlast
      cases hlast

/-- **Unconditional Soundness of `Q-Res` (`[propext, Quot.sound]`):**
Every valid `QResProof Φ` certifies `evalPCNF Φ = false`. -/
theorem qres_sound {Φ : PCNF} (π : QResProof Φ) : evalPCNF Φ = false :=
  qures_sound π.toQURes

/-! ### Janota–Marques-Silva (2015) `∀Exp+Res` and Tree-Like `Tree-∀Exp+Res` -/

/-- Annotated existential variable `x^{α|_{<x}}` in `∀Exp+Res`: pairs an existential variable `var`
with the `(u, b)` values of universal variables preceding `var` in `Φ.qprefix`. -/
structure AnnVar where
  var : Nat
  annot : List (Nat × Bool)
  deriving DecidableEq, Repr

/-- Look up the Boolean value assigned to universal variable `u` in finite map `uMap` (`false` if absent). -/
def lookupUAssign (uMap : List (Nat × Bool)) (u : Nat) : Bool :=
  match uMap.find? (fun p => p.1 == u) with
  | some (_, b) => b
  | none => false

/-- Ordered list of universal variables in `P` strictly preceding `x` (`levelOf P u < levelOf P x`). -/
def precUnivVars (P : Prefix) (x : Nat) : List Nat :=
  (P.filter fun p => (p.1 == .univ) && decide (levelOf P p.2 < levelOf P x)).map Prod.snd

/-- Construct the canonical `AnnVar` `x^{α|_{<x}}` for existential variable `x` under `uMap`. -/
def annotOf (P : Prefix) (x : Nat) (uMap : List (Nat × Bool)) : AnnVar :=
  { var := x, annot := (precUnivVars P x).map fun u => (u, lookupUAssign uMap u) }

/-- Check that every universal literal in `c` evaluates to `false` under `uMap` (so `c^{[uMap]} ≠ ⊤`). -/
def univLitsFalsified (P : Prefix) (c : QClause) (uMap : List (Nat × Bool)) : Bool :=
  c.all fun l =>
    if quantOf P l.var == some .univ then !(lookupUAssign uMap l.var == l.sign)
    else true

/-- Find the first index of `av : AnnVar` inside `annVars : List AnnVar`. -/
def indexOfAnnVar? : (annVars : List AnnVar) → AnnVar → Option (Fin annVars.length)
  | [], _ => none
  | w :: ws, av =>
      if w = av then some ⟨0, Nat.zero_lt_succ _⟩
      else (indexOfAnnVar? ws av).map fun idx => ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩

/-- Whenever `indexOfAnnVar? annVars av = some idx`, `annVars[idx.val] = av`. -/
theorem indexOfAnnVar?_getElem {annVars : List AnnVar} {av : AnnVar} {idx : Fin annVars.length}
    (h : indexOfAnnVar? annVars av = some idx) : annVars[idx.val] = av := by
  induction annVars with
  | nil => cases h
  | cons w ws ih =>
      dsimp only [indexOfAnnVar?] at h
      by_cases hwa : w = av
      · simp only [hwa, ↓reduceIte, Option.some.injEq] at h
        subst h; exact hwa
      · simp only [hwa, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨idx', hidx', rfl⟩ := h
        exact ih hidx'

/-- Translate the existential literals of `c` under `uMap` into a propositional `Clause annVars.length`. -/
def expandExistLits (P : Prefix) (annVars : List AnnVar) (c : QClause)
    (uMap : List (Nat × Bool)) : Option (PigeonholeTreeResolution.Clause annVars.length) :=
  match c with
  | [] => some []
  | l :: ls =>
      if quantOf P l.var == some .exist then
        match indexOfAnnVar? annVars (annotOf P l.var uMap), expandExistLits P annVars ls uMap with
        | some idx, some rest => some (⟨idx, l.sign⟩ :: rest)
        | _, _ => none
      else
        expandExistLits P annVars ls uMap

/-- Validate and expand a single `(c, uMap)` instantiation into a propositional axiom clause. -/
def expandAxiom (Φ : PCNF) (annVars : List AnnVar)
    (inst : QClause × List (Nat × Bool)) :
    Option (PigeonholeTreeResolution.Clause annVars.length) :=
  if decide (inst.1 ∈ Φ.matrix) && univLitsFalsified Φ.qprefix inst.1 inst.2 then
    expandExistLits Φ.qprefix annVars inst.1 inst.2
  else none

/-- Expanded propositional CNF over `annVars.length` variables generated by `instantiations`. -/
def expandedCNF (Φ : PCNF) (annVars : List AnnVar)
    (instantiations : List (QClause × List (Nat × Bool))) :
    PigeonholeTreeResolution.CNF annVars.length :=
  instantiations.filterMap (expandAxiom Φ annVars)

/-- **Janota–Marques-Silva (2015) `∀Exp+Res` Refutation:**
Instantiates matrix clauses under partial/total universal assignments `instantiations` and refutes
the expanded propositional formula via a general `DAGResProof`. -/
structure ForallExpResProof (Φ : PCNF) where
  annVars : List AnnVar
  instantiations : List (QClause × List (Nat × Bool))
  dagProof : DAGResProof (expandedCNF Φ annVars instantiations)

/-- Proof size (`π.dagProof.size`) of a `ForallExpResProof`. -/
def ForallExpResProof.size {Φ : PCNF} (π : ForallExpResProof Φ) : Nat :=
  π.dagProof.size

/-- Every `ForallExpResProof` has size at least `1`. -/
theorem ForallExpResProof.one_le_size {Φ : PCNF} (π : ForallExpResProof Φ) : 1 ≤ π.size :=
  π.dagProof.one_le_size

/-- **Tree-Like `∀Exp+Res` Refutation (`Tree-∀Exp+Res`):**
Refutes `expandedCNF` via a tree-like propositional `TreeResTree`. -/
structure TreeForallExpResProof (Φ : PCNF) where
  annVars : List AnnVar
  instantiations : List (QClause × List (Nat × Bool))
  tree : TreeResTree annVars.length
  valid : tree.isValid (expandedCNF Φ annVars instantiations) = true
  root_nil : tree.rootClause = []

/-- Node size (`π.tree.size`) of a `TreeForallExpResProof`. -/
def TreeForallExpResProof.size {Φ : PCNF} (π : TreeForallExpResProof Φ) : Nat :=
  π.tree.size

/-- Leaf count (`π.tree.leaves`) of a `TreeForallExpResProof`. -/
def TreeForallExpResProof.leaves {Φ : PCNF} (π : TreeForallExpResProof Φ) : Nat :=
  π.tree.leaves

private theorem lookupUAssign_map_nodup {us : List Nat} (_hnd : us.Nodup) (f : Nat → Bool)
    {u : Nat} (hu : u ∈ us) : lookupUAssign (us.map fun w => (w, f w)) u = f u := by
  clear _hnd
  induction us with
  | nil => cases hu
  | cons w ws ih =>
      dsimp only [List.map, lookupUAssign, List.find?]
      cases hbeq : (w == u) <;> dsimp only
      · rcases List.mem_cons.mp hu with rfl | hws
        · rw [beq_self_eq_true] at hbeq; cases hbeq
        · exact ih hws
      · exact congrArg f (eq_of_beq hbeq)

private theorem nodup_map_filter {α β : Type} {l : List α} (p : α → Bool) (f : α → β)
    (hnd : (l.map f).Nodup) : ((l.filter p).map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a ls ih =>
      obtain ⟨ha_nin, hls_nd⟩ := List.nodup_cons.mp hnd
      cases hpa : p a
      · simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte]; exact ih hls_nd
      · simp only [List.filter_cons, hpa, ↓reduceIte, List.map_cons]
        refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hls_nd⟩
        obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
        exact ha_nin (hfb ▸ List.mem_map_of_mem (List.mem_of_mem_filter hb))

private theorem precUnivVars_nodup (P : Prefix) (hnd : (prefixVars P).Nodup) (x : Nat) :
    (precUnivVars P x).Nodup :=
  nodup_map_filter _ Prod.snd hnd

private theorem mem_precUnivVars_iff {P : Prefix} (hnd : (prefixVars P).Nodup) {x u : Nat} :
    u ∈ precUnivVars P x ↔ quantOf P u = some .univ ∧ levelOf P u < levelOf P x := by
  dsimp only [precUnivVars]
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨q, w⟩, hmem, rfl⟩
    obtain ⟨hp_in, hcond⟩ := List.mem_filter.mp hmem
    obtain ⟨hq_eq, hlt⟩ := Bool.and_eq_true_iff.mp hcond
    have hq_u : q = .univ := eq_of_beq hq_eq
    subst hq_u
    refine ⟨?_, of_decide_eq_true hlt⟩
    -- Since `(Quant.univ, w) ∈ P` and `(prefixVars P).Nodup`, `quantOf P w = some .univ`.
    clear * - hp_in hnd
    induction P with
    | nil => cases hp_in
    | cons hd rest ih =>
        obtain ⟨hw_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
        rcases List.mem_cons.mp hp_in with rfl | hrest
        · simp only [quantOf, ↓reduceIte]
        · have hne : w ≠ hd.2 := fun heq => hw_nin (heq ▸ List.mem_map_of_mem hrest)
          simp only [quantOf, hne, ↓reduceIte]
          exact ih hrest_nd hrest
  · rintro ⟨hqu, hlt⟩
    refine ⟨(.univ, u), List.mem_filter.mpr ⟨?_, Bool.and_eq_true_iff.mpr ⟨rfl, decide_eq_true hlt⟩⟩, rfl⟩
    clear * - hqu
    induction P with
    | nil => cases hqu
    | cons hd rest ih =>
        rcases hd with ⟨q, w⟩
        dsimp only [quantOf] at hqu
        by_cases huw : u = w
        · subst huw; simp only [↓reduceIte, Option.some.injEq] at hqu; subst hqu; exact List.mem_cons_self
        · simp only [huw, ↓reduceIte] at hqu
          exact List.mem_cons_of_mem _ (ih hqu)

private theorem expandExistLits_eval_true {P : Prefix} (_hnd : (prefixVars P).Nodup)
    {annVars : List AnnVar} {c : QClause} {uMap : List (Nat × Bool)}
    {ec : PigeonholeTreeResolution.Clause annVars.length}
    (hexp : expandExistLits P annVars c uMap = some ec)
    {l : QLit} (hl : l ∈ c) (hq : quantOf P l.var = some .exist)
    {σ : Assignment annVars.length}
    (hσ : ∀ (k : Fin annVars.length), annVars[k.val] = annotOf P l.var uMap →
      (σ k == l.sign) = true) :
    PigeonholeTreeResolution.Clause.eval ec σ = true := by
  induction c generalizing ec with
  | nil => cases hl
  | cons hd ls ih =>
      dsimp only [expandExistLits] at hexp
      rcases List.mem_cons.mp hl with rfl | hls
      · simp only [hq, beq_self_eq_true, ↓reduceIte] at hexp
        rcases hidx : indexOfAnnVar? annVars (annotOf P l.var uMap) with _ | idx <;> rw [hidx] at hexp
        · cases hexp
        · rcases hrest : expandExistLits P annVars ls uMap with _ | rest <;> rw [hrest] at hexp
          · cases hexp
          · simp only [Option.some.injEq] at hexp; subst hexp
            simp only [PigeonholeTreeResolution.Clause.eval_cons, PigeonholeTreeResolution.Lit.eval,
              hσ idx (indexOfAnnVar?_getElem hidx), Bool.true_or]
      · cases hq_hd : (quantOf P hd.var == some .exist) <;> rw [hq_hd] at hexp
        · simp only [Bool.false_eq_true, ↓reduceIte] at hexp
          exact ih hexp hls
        · simp only [↓reduceIte] at hexp
          rcases hidx : indexOfAnnVar? annVars (annotOf P hd.var uMap) with _ | idx <;> rw [hidx] at hexp
          · cases hexp
          · rcases hrest : expandExistLits P annVars ls uMap with _ | rest <;> rw [hrest] at hexp
            · cases hexp
            · simp only [Option.some.injEq] at hexp; subst hexp
              simp only [PigeonholeTreeResolution.Clause.eval_cons, ih hrest hls, Bool.or_true]

private theorem expandedCNF_satisfied_by_existStrategy {Φ : PCNF} (E : ExistStrategy Φ)
    (hE : E.satisfies) (annVars : List AnnVar)
    (instantiations : List (QClause × List (Nat × Bool))) :
    let σ : Assignment annVars.length := fun k =>
      E.resp (annVars[k.val]).var (fun u => lookupUAssign (annVars[k.val]).annot u)
    PigeonholeTreeResolution.CNF.eval (expandedCNF Φ annVars instantiations) σ = true := by
  intro σ
  refine (PigeonholeTreeResolution.CNF.eval_eq_true_iff _ σ).mpr fun ec hec => ?_
  dsimp only [expandedCNF] at hec
  obtain ⟨⟨c, uMap⟩, _, hax⟩ := List.mem_filterMap.mp hec
  dsimp only [expandAxiom] at hax
  cases hcond : (decide (c ∈ Φ.matrix) && univLitsFalsified Φ.qprefix c uMap)
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hax; cases hax
  · simp only [hcond, ↓reduceIte] at hax
    obtain ⟨hc_mem, huniv_f⟩ := Bool.and_eq_true_iff.mp hcond
    have hc_in : c ∈ Φ.matrix := of_decide_eq_true hc_mem
    let α : QAssign := fun u => lookupUAssign uMap u
    have hsat := (evalMatrix_eq_true_iff Φ.matrix _).mp (hE α) c hc_in
    obtain ⟨l, hl_c, hl_ev⟩ := (QClause.eval_eq_true_iff c _).mp hsat
    have hl_in : l.var ∈ (prefixVars Φ.qprefix) := Φ.wf_matrix c hc_in l hl_c
    rcases hq : quantOf Φ.qprefix l.var with _ | (_ | _)
    · exact False.elim ((quantOf_eq_none_iff_not_mem.mp hq) hl_in)
    · refine expandExistLits_eval_true Φ.wf_prefix hax hl_c hq fun k hk => ?_
      have hresp_eq : σ k = E.resp l.var α := by
        dsimp only [σ]
        rw [hk]
        dsimp only [annotOf]
        apply E.respects_prefix l.var hq
        intro u hu hlt
        have hu_mem : u ∈ precUnivVars Φ.qprefix l.var :=
          (mem_precUnivVars_iff Φ.wf_prefix).mpr ⟨hu, hlt⟩
        exact lookupUAssign_map_nodup (precUnivVars_nodup Φ.qprefix Φ.wf_prefix l.var) α hu_mem
      have hplay_eq : E.playAssign α l.var = E.resp l.var α := by
        dsimp only [ExistStrategy.playAssign]
        simp only [hq, beq_self_eq_true, ↓reduceIte]
      dsimp only [QLit.eval] at hl_ev
      rwa [hresp_eq, ← hplay_eq]
    · exfalso
      have huf := List.all_eq_true.mp huniv_f l hl_c
      simp only [hq, beq_self_eq_true, ↓reduceIte, Bool.not_eq_true'] at huf
      have hplay_u : E.playAssign α l.var = lookupUAssign uMap l.var := by
        dsimp only [ExistStrategy.playAssign, α]
        simp only [hq, show (some Quant.univ == some Quant.exist) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      dsimp only [QLit.eval] at hl_ev
      rw [hplay_u, huf] at hl_ev
      cases hl_ev

private theorem dagRes_sound_cf {m : Nat} {cnf : PigeonholeTreeResolution.CNF m}
    (π : DAGResProof cnf) (σ : Assignment m) : PigeonholeTreeResolution.CNF.eval cnf σ = false := by
  cases hsat : PigeonholeTreeResolution.CNF.eval cnf σ with
  | false => rfl
  | true =>
      have hall : ∀ (ss : List (DAGResStep m)) (prev : List (PigeonholeTreeResolution.Clause m)),
          (∀ d ∈ prev, PigeonholeTreeResolution.Clause.eval d σ = true) →
          dagStepsValid cnf prev ss = true →
          ∀ d ∈ prev ++ ss.map DAGResStep.clause, PigeonholeTreeResolution.Clause.eval d σ = true := by
        intro ss
        induction ss with
        | nil => intro prev hp _; simpa only [List.map_nil, List.append_nil] using hp
        | cons s ss ih =>
            intro prev hp hv
            simp only [dagStepsValid, Bool.and_eq_true] at hv
            have hs_sat : PigeonholeTreeResolution.Clause.eval s.clause σ = true := by
              have hs := hv.1
              cases s with
              | axiomClause ec =>
                  exact (PigeonholeTreeResolution.CNF.eval_eq_true_iff cnf σ).mp hsat ec (of_decide_eq_true hs)
              | weaken idx ec =>
                  dsimp only [DAGResStep.isValid, DAGResStep.clause] at hs ⊢
                  rcases hget : prev[idx]? with _ | c₀ <;> rw [hget] at hs
                  · cases hs
                  · obtain ⟨lt, hlt, hev⟩ := (PigeonholeTreeResolution.Clause.eval_eq_true_iff c₀ σ).mp
                      (hp c₀ (List.mem_of_getElem? hget))
                    exact (PigeonholeTreeResolution.Clause.eval_eq_true_iff ec σ).mpr
                      ⟨lt, of_decide_eq_true (List.all_eq_true.mp hs lt hlt), hev⟩
              | resolve v iL iR ec =>
                  dsimp only [DAGResStep.isValid, DAGResStep.clause] at hs ⊢
                  rcases hL : prev[iL]? with _ | cL <;> rw [hL] at hs
                  · cases hs
                  · rcases hR : prev[iR]? with _ | cR <;> rw [hR] at hs
                    · cases hs
                    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hs
                      obtain ⟨⟨_, hsL⟩, hsR⟩ := hs
                      cases hvσ : σ v
                      · obtain ⟨lt, hlt, hev⟩ := (PigeonholeTreeResolution.Clause.eval_eq_true_iff cL σ).mp
                          (hp cL (List.mem_of_getElem? hL))
                        rcases hsL lt hlt with rfl | hinc
                        · simp only [PigeonholeTreeResolution.Lit.eval, hvσ] at hev; cases hev
                        · exact (PigeonholeTreeResolution.Clause.eval_eq_true_iff ec σ).mpr ⟨lt, hinc, hev⟩
                      · obtain ⟨lt, hlt, hev⟩ := (PigeonholeTreeResolution.Clause.eval_eq_true_iff cR σ).mp
                          (hp cR (List.mem_of_getElem? hR))
                        rcases hsR lt hlt with rfl | hinc
                        · simp only [PigeonholeTreeResolution.Lit.eval, hvσ] at hev; cases hev
                        · exact (PigeonholeTreeResolution.Clause.eval_eq_true_iff ec σ).mpr ⟨lt, hinc, hev⟩
            have hprev' : ∀ d ∈ prev ++ [s.clause], PigeonholeTreeResolution.Clause.eval d σ = true := by
              intro d hd
              rcases List.mem_append.mp hd with h1 | h2
              · exact hp d h1
              · obtain rfl := List.mem_singleton.mp h2; exact hs_sat
            have hrec := ih (prev ++ [s.clause]) hprev' hv.2
            simpa only [List.map_cons, List.append_assoc, List.singleton_append] using hrec
      have hlast_mem : (π.steps.getLast π.nonempty).clause ∈ ([] : List _) ++ π.steps.map DAGResStep.clause :=
        List.mem_map_of_mem (List.getLast_mem π.nonempty)
      have hnil_sat := hall π.steps [] (fun _ h => by cases h) π.valid _ hlast_mem
      rw [π.last_nil, PigeonholeTreeResolution.Clause.eval_nil] at hnil_sat
      cases hnil_sat

/-- **Unconditional Soundness of `∀Exp+Res`:**
Every valid `ForallExpResProof Φ` certifies `evalPCNF Φ = false`. -/
theorem forallExpRes_sound {Φ : PCNF} (π : ForallExpResProof Φ) : evalPCNF Φ = false := by
  cases hev : evalPCNF Φ with
  | false => rfl
  | true =>
      obtain ⟨E, hE⟩ := (evalPCNF_eq_true_iff_exists_existStrategy Φ).mp hev
      let σ : Assignment π.annVars.length := fun k =>
        E.resp (π.annVars[k.val]).var (fun u => lookupUAssign (π.annVars[k.val]).annot u)
      have hsat : PigeonholeTreeResolution.CNF.eval (expandedCNF Φ π.annVars π.instantiations) σ = true :=
        expandedCNF_satisfied_by_existStrategy E hE π.annVars π.instantiations
      have hunsat := dagRes_sound_cf π.dagProof σ
      rw [hsat] at hunsat
      cases hunsat

/-- View a `TreeForallExpResProof Φ` as a propositional `TreeResProof` over `expandedCNF`. -/
def TreeForallExpResProof.toTreeResProof {Φ : PCNF} (π : TreeForallExpResProof Φ) :
    TreeResProof (expandedCNF Φ π.annVars π.instantiations) where
  tree := π.tree
  valid := π.valid
  root_nil := π.root_nil

/-- Embed any `TreeForallExpResProof Φ` into `ForallExpResProof Φ` preserving exact size. -/
def TreeForallExpResProof.toForallExpRes {Φ : PCNF} (π : TreeForallExpResProof Φ) :
    ForallExpResProof Φ where
  annVars := π.annVars
  instantiations := π.instantiations
  dagProof := treeResToDAGRes π.toTreeResProof

/-- **Unconditional Soundness of `Tree-∀Exp+Res`:**
Every valid `TreeForallExpResProof Φ` certifies `evalPCNF Φ = false`. -/
theorem treeForallExpRes_sound {Φ : PCNF} (π : TreeForallExpResProof Φ) : evalPCNF Φ = false :=
  forallExpRes_sound π.toForallExpRes

/-- Linearizing `Tree-∀Exp+Res` into `∀Exp+Res` preserves proof size identically. -/
@[simp] theorem treeForallExpRes_embeds_in_forallExpRes {Φ : PCNF} (π : TreeForallExpResProof Φ) :
    π.toForallExpRes.size = π.size :=
  treeResToDAGSteps_length π.tree

/-! ### Exact Propositional Embedding (`Q-Res`, `QU-Res`, `∀Exp+Res` ↔ `DAGResProof`) -/

private theorem nodup_range_nat (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
      rw [List.range_succ]
      refine List.nodup_append.mpr ⟨ih, List.nodup_singleton n, fun a ha b hb heq => ?_⟩
      rw [List.mem_singleton] at hb
      subst hb; subst heq
      exact Nat.lt_irrefl a (List.mem_range.mp ha)

/-- Purely existential quantifier prefix `∃ 0, ∃ 1, ..., ∃ (n - 1)` for `n` propositional variables. -/
def embedExistentialPrefix (n : Nat) : Prefix :=
  (List.range n).map fun i => (Quant.exist, i)

/-- Translate a propositional `Lit n` to `QLit`. -/
def litToQLit {n : Nat} (l : PigeonholeTreeResolution.Lit n) : QLit :=
  { var := l.var.val, sign := l.sign }

/-- Translate a propositional `Clause n` to `QClause`. -/
def clauseToQClause {n : Nat} (c : PigeonholeTreeResolution.Clause n) : QClause :=
  c.map litToQLit

/-- Bound variable list of `embedExistentialPrefix n` equals `List.range n`. -/
@[simp] theorem prefixVars_embedExistentialPrefix (n : Nat) :
    prefixVars (embedExistentialPrefix n) = List.range n := by
  simp only [prefixVars, embedExistentialPrefix, List.map_map]
  exact List.map_id'' (fun _ => rfl) (List.range n)

/-- Embed any propositional `CNF n` as a purely existential closed `PCNF`. -/
def embedExistentialCNF {n : Nat} (cnf : PigeonholeTreeResolution.CNF n) : PCNF where
  qprefix := embedExistentialPrefix n
  matrix := cnf.map clauseToQClause
  wf_prefix := by
    change (prefixVars (embedExistentialPrefix n)).Nodup
    rw [prefixVars_embedExistentialPrefix]
    exact nodup_range_nat n
  wf_matrix := by
    intro qc hqc l hl
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hqc
    obtain ⟨lt, _, rfl⟩ := List.mem_map.mp hl
    change lt.var.val ∈ prefixVars (embedExistentialPrefix n)
    rw [prefixVars_embedExistentialPrefix]
    exact List.mem_range.mpr lt.var.isLt

/-- Every variable `v < n` has `quantOf (embedExistentialPrefix n) v = some .exist`, and `v ≥ n` has `none`. -/
theorem quantOf_embedExistentialPrefix (n v : Nat) :
    quantOf (embedExistentialPrefix n) v = if v < n then some .exist else none := by
  induction n with
  | zero =>
      simp only [embedExistentialPrefix, List.range_zero, List.map_nil, quantOf, Nat.not_lt_zero, ↓reduceIte]
  | succ n ih =>
      have hsplit : embedExistentialPrefix (n + 1) = embedExistentialPrefix n ++ [(Quant.exist, n)] := by
        simp only [embedExistentialPrefix, List.range_succ, List.map_append, List.map_singleton]
      rw [hsplit]
      by_cases hvn : v < n
      · have hmem : v ∈ prefixVars (embedExistentialPrefix n) := by
          rw [prefixVars_embedExistentialPrefix]; exact List.mem_range.mpr hvn
        rw [quantOf_append_left hmem, ih]
        have hlt1 : v < n + 1 := by omega
        simp only [hvn, hlt1, ↓reduceIte]
      · have hnin : v ∉ prefixVars (embedExistentialPrefix n) := by
          rw [prefixVars_embedExistentialPrefix]; intro hm; exact hvn (List.mem_range.mp hm)
        rw [quantOf_append_right hnin]
        dsimp only [quantOf]
        by_cases hveq : v = n
        · subst hveq; simp only [↓reduceIte, Nat.lt_succ_self]
        · have hnlt1 : ¬(v < n + 1) := by omega
          simp only [hveq, hnlt1, ↓reduceIte]

/-- No variable is bound universally in `embedExistentialPrefix n`. -/
theorem quantOf_embedExistentialPrefix_ne_univ (n v : Nat) :
    quantOf (embedExistentialPrefix n) v ≠ some .univ := by
  rw [quantOf_embedExistentialPrefix]
  if h : v < n then simp only [h, ↓reduceIte]; intro hc; cases hc
  else simp only [h, ↓reduceIte]; intro hc; cases hc

private theorem clauseToQClause_eval {n : Nat} (c : PigeonholeTreeResolution.Clause n) (e : QAssign) :
    QClause.eval (clauseToQClause c) e = PigeonholeTreeResolution.Clause.eval c (fun i => e i.val) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [clauseToQClause, List.map_cons, QClause.eval, List.any_cons,
        PigeonholeTreeResolution.Clause.eval_cons]
      rw [← ih]
      rfl

private theorem evalMatrix_embedExistential {n : Nat} (cnf : PigeonholeTreeResolution.CNF n) (e : QAssign) :
    evalMatrix (cnf.map clauseToQClause) e = PigeonholeTreeResolution.CNF.eval cnf (fun i => e i.val) := by
  induction cnf with
  | nil => rfl
  | cons c cs ih =>
      show (QClause.eval (clauseToQClause c) e && evalMatrix (cs.map clauseToQClause) e) =
        (PigeonholeTreeResolution.Clause.eval c (fun i => e i.val) &&
         PigeonholeTreeResolution.CNF.eval cs (fun i => e i.val))
      rw [clauseToQClause_eval, ih]

/-- Evaluating `embedExistentialCNF cnf` yields `false` iff `cnf` is propositionally unsatisfiable. -/
theorem evalPCNF_embedExistentialCNF {n : Nat} (cnf : PigeonholeTreeResolution.CNF n) :
    evalPCNF (embedExistentialCNF cnf) = false ↔ cnf.Unsatisfiable := by
  rw [evalPCNF_eq_false_iff_exists_strategy]
  have hplay : ∀ (S : UnivStrategy (embedExistentialCNF cnf)) (e : QAssign),
      S.playAssign e = e := by
    intro S e; funext v
    dsimp only [UnivStrategy.playAssign, embedExistentialCNF]
    have hne : (quantOf (embedExistentialPrefix n) v == some .univ) = false :=
      beq_false_of_ne (quantOf_embedExistentialPrefix_ne_univ n v)
    rw [hne]; rfl
  constructor
  · rintro ⟨S, hS⟩ a
    let e : QAssign := fun v => if h : v < n then a ⟨v, h⟩ else false
    have hf := hS e
    rw [hplay] at hf
    dsimp only [embedExistentialCNF] at hf
    rw [evalMatrix_embedExistential] at hf
    have ha : (fun i : Fin n => e i.val) = a := by
      funext i; dsimp only [e]; simp only [i.isLt, ↓reduceDIte, Fin.eta]
    rwa [ha] at hf
  · intro hunsat
    refine ⟨{ resp := fun _ _ => false, respects_prefix := fun _ _ _ _ _ => rfl }, fun e => ?_⟩
    rw [hplay]
    dsimp only [embedExistentialCNF]
    rw [evalMatrix_embedExistential]
    exact hunsat (fun i => e i.val)

/-- On purely existential PCNFs, every `QU-Res` refutation is already a valid `Q-Res` refutation of identical size. -/
def quresToQResExistential {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    (π : QUResProof (embedExistentialCNF cnf)) : QResProof (embedExistentialCNF cnf) where
  steps := π.steps
  valid := by
    suffices h : ∀ (ss : List QBFResStep) (prev : List QClause),
        qbfStepsValid true (embedExistentialCNF cnf) prev ss = true →
        qbfStepsValid false (embedExistentialCNF cnf) prev ss = true from
      h π.steps [] π.valid
    intro ss
    induction ss with
    | nil => intro _ _; rfl
    | cons s ss ih =>
        intro prev hv
        simp only [qbfStepsValid, Bool.and_eq_true] at hv ⊢
        refine ⟨?_, ih _ hv.2⟩
        have hstep := hv.1
        cases s with
        | axiomClause _ => exact hstep
        | univRed _ _ _ => exact hstep
        | resolve pivot iL iR c =>
            simp only [QBFResStep.isValid] at hstep ⊢
            rcases hL : prev[iL]? with _ | cL <;> rw [hL] at hstep
            · cases hstep
            · rcases hR : prev[iR]? with _ | cR <;> rw [hR] at hstep
              · cases hstep
              · simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hstep
                obtain ⟨⟨⟨⟨⟨⟨hmem, hmL⟩, hmR⟩, hsL⟩, hsR⟩, hcsub⟩, hnt⟩ := hstep
                have hlt : pivot < n := by
                  dsimp only [embedExistentialCNF] at hmem
                  rw [prefixVars_embedExistentialPrefix] at hmem
                  exact List.mem_range.mp hmem
                have hq : (quantOf (embedExistentialCNF cnf).qprefix pivot == some .exist) = true := by
                  dsimp only [embedExistentialCNF]
                  rw [quantOf_embedExistentialPrefix]; simp only [hlt, ↓reduceIte, beq_self_eq_true]
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, hq,
                  decide_eq_true hmL, decide_eq_true hmR, hsL, hsR, hcsub, hnt, and_self]
  nonempty := π.nonempty
  last_nil := π.last_nil

private theorem list_filter_eq_nil_of_false {α : Type} {l : List α} {p : α → Bool}
    (h : ∀ a ∈ l, p a = false) : l.filter p = [] := by
  induction l with
  | nil => rfl
  | cons a ls ih =>
      simp only [List.filter_cons, h a List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
      exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

private theorem precUnivVars_embedExistentialPrefix (n x : Nat) :
    precUnivVars (embedExistentialPrefix n) x = [] := by
  dsimp only [precUnivVars]
  rw [list_filter_eq_nil_of_false]
  · rfl
  · intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    rfl

private theorem indexOfAnnVar?_range_nil :
    ∀ (n i : Nat) (hi : i < n),
      indexOfAnnVar? ((List.range n).map fun k => ({ var := k, annot := [] } : AnnVar))
        { var := i, annot := [] } =
        some ⟨i, by rw [List.length_map, List.length_range]; exact hi⟩ := by
  intro n
  suffices hgen : ∀ (xs : List Nat), xs.Nodup → ∀ (pos : Nat) (hpos : pos < xs.length),
      indexOfAnnVar? (xs.map fun k => ({ var := k, annot := [] } : AnnVar))
        { var := xs[pos], annot := [] } =
        some ⟨pos, by rw [List.length_map]; exact hpos⟩ by
    intro i hi
    have h := hgen (List.range n) (nodup_range_nat n) i (by rw [List.length_range]; exact hi)
    simpa only [List.getElem_range] using h
  intro xs hnd
  induction xs with
  | nil => intro _ hpos; exact False.elim (Nat.not_lt_zero _ hpos)
  | cons x xs ih =>
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
      intro pos hpos
      cases pos with
      | zero =>
          simp only [List.getElem_cons_zero]
          dsimp only [List.map, indexOfAnnVar?]
          simp only [↓reduceIte]
      | succ pos' =>
          have hpos' : pos' < xs.length := Nat.lt_of_succ_lt_succ hpos
          have hne : ({ var := x, annot := [] } : AnnVar) ≠ { var := xs[pos'], annot := [] } := by
            intro heq
            have hxeq : x = xs[pos'] := congrArg AnnVar.var heq
            exact hx_nin (hxeq ▸ List.getElem_mem hpos')
          simp only [List.getElem_cons_succ]
          dsimp only [List.map, indexOfAnnVar?]
          simp only [hne, ↓reduceIte, ih hxs_nd pos' hpos', Option.map_some]

private def castClauseLen {m₁ m₂ : Nat} (h : m₁ = m₂)
    (c : PigeonholeTreeResolution.Clause m₁) : PigeonholeTreeResolution.Clause m₂ :=
  h ▸ c

private theorem castClauseLen_cons {m₁ m₂ : Nat} (h : m₁ = m₂)
    (v : Fin m₁) (s : Bool) (ls : PigeonholeTreeResolution.Clause m₁) :
    ({ var := ⟨v.val, h ▸ v.isLt⟩, sign := s } : PigeonholeTreeResolution.Lit m₂) ::
      castClauseLen h ls =
    castClauseLen h (⟨v, s⟩ :: ls) := by
  subst h; rfl

private def liftDAGProofByLen {m₁ m₂ : Nat} {cnf₁ : PigeonholeTreeResolution.CNF m₁}
    {cnf₂ : PigeonholeTreeResolution.CNF m₂} (hlen : m₂ = m₁)
    (hmem : ∀ c ∈ cnf₁, castClauseLen hlen.symm c ∈ cnf₂)
    (π : DAGResProof cnf₁) : DAGResProof cnf₂ := by
  subst hlen
  have hvalid_sub : ∀ (ss : List (DAGResStep m₂)) (prev : List (PigeonholeTreeResolution.Clause m₂)),
      dagStepsValid cnf₁ prev ss = true → dagStepsValid cnf₂ prev ss = true := by
    intro ss
    induction ss with
    | nil => intro _ _; rfl
    | cons s ss ih =>
        intro prev hv
        simp only [dagStepsValid, Bool.and_eq_true] at hv ⊢
        refine ⟨?_, ih _ hv.2⟩
        cases s with
        | axiomClause d =>
            dsimp only [DAGResStep.isValid] at hv ⊢
            exact decide_eq_true (hmem d (of_decide_eq_true hv.1))
        | weaken _ _ => exact hv.1
        | resolve _ _ _ _ => exact hv.1
  exact {
    steps := π.steps
    valid := hvalid_sub π.steps [] π.valid
    nonempty := π.nonempty
    last_nil := π.last_nil
  }

@[simp] private theorem liftDAGProofByLen_size {m₁ m₂ : Nat} {cnf₁ : PigeonholeTreeResolution.CNF m₁}
    {cnf₂ : PigeonholeTreeResolution.CNF m₂} (hlen : m₂ = m₁)
    (hmem : ∀ c ∈ cnf₁, castClauseLen hlen.symm c ∈ cnf₂)
    (π : DAGResProof cnf₁) : (liftDAGProofByLen hlen hmem π).size = π.size := by
  subst hlen; rfl

/-- Embed any propositional `DAGResProof cnf` directly into `ForallExpResProof (embedExistentialCNF cnf)`
with identical proof size. -/
def dagResToForallExpResExistential {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    (π : DAGResProof cnf) : ForallExpResProof (embedExistentialCNF cnf) :=
  let annVars : List AnnVar := (List.range n).map fun k => { var := k, annot := [] }
  let insts : List (QClause × List (Nat × Bool)) :=
    (cnf.map clauseToQClause).map fun qc => (qc, [])
  have hlen : annVars.length = n := by simp only [annVars, List.length_map, List.length_range]
  have hexp_clause : ∀ c : PigeonholeTreeResolution.Clause n,
      expandExistLits (embedExistentialPrefix n) annVars (clauseToQClause c) [] =
        some (castClauseLen hlen.symm c) := by
    intro c
    induction c with
    | nil =>
        have hnil : ∀ {m₁ m₂ : Nat} (heq : m₁ = m₂),
            (castClauseLen heq [] : PigeonholeTreeResolution.Clause m₂) = [] := by
          intro m₁ m₂ heq; subst heq; rfl
        simp only [clauseToQClause, List.map_nil, expandExistLits, hnil]
    | cons l ls ih =>
        have hq : (quantOf (embedExistentialPrefix n) l.var.val == some .exist) = true := by
          rw [quantOf_embedExistentialPrefix]; simp only [l.var.isLt, ↓reduceIte, beq_self_eq_true]
        have hann : annotOf (embedExistentialPrefix n) l.var.val [] = { var := l.var.val, annot := [] } := by
          simp only [annotOf, precUnivVars_embedExistentialPrefix, List.map_nil]
        change expandExistLits (embedExistentialPrefix n) annVars (litToQLit l :: clauseToQClause ls) [] =
          some (castClauseLen hlen.symm (l :: ls))
        dsimp only [expandExistLits, litToQLit]
        rw [hq]
        simp only [↓reduceIte, hann]
        rw [indexOfAnnVar?_range_nil n l.var.val l.var.isLt, ih]
        exact congrArg some (castClauseLen_cons hlen.symm l.var l.sign ls)
  have hexp_mem : ∀ c ∈ cnf, castClauseLen hlen.symm c ∈ expandedCNF (embedExistentialCNF cnf) annVars insts := by
    intro c hc
    dsimp only [expandedCNF, insts]
    refine List.mem_filterMap.mpr ⟨(clauseToQClause c, []), ?_, ?_⟩
    · exact List.mem_map.mpr ⟨clauseToQClause c, List.mem_map_of_mem hc, rfl⟩
    · dsimp only [expandAxiom, embedExistentialCNF]
      have hcm : decide (clauseToQClause c ∈ cnf.map clauseToQClause) = true :=
        decide_eq_true (List.mem_map_of_mem hc)
      have huf : univLitsFalsified (embedExistentialPrefix n) (clauseToQClause c) [] = true := by
        dsimp only [univLitsFalsified]
        refine List.all_eq_true.mpr fun ql _ => ?_
        have hne : (quantOf (embedExistentialPrefix n) ql.var == some .univ) = false :=
          beq_false_of_ne (quantOf_embedExistentialPrefix_ne_univ n ql.var)
        rw [hne]; rfl
      rw [hcm, huf, Bool.and_self]
      simp only [↓reduceIte, hexp_clause c]
  {
    annVars := annVars
    instantiations := insts
    dagProof := liftDAGProofByLen hlen hexp_mem π
  }

/-- `dagResToForallExpResExistential` preserves proof size identically. -/
@[simp] theorem dagResToForallExpResExistential_size {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    (π : DAGResProof cnf) : (dagResToForallExpResExistential π).size = π.size := by
  dsimp only [ForallExpResProof.size, dagResToForallExpResExistential]
  exact liftDAGProofByLen_size _ _ π

/-- Translate any `QResProof (embedExistentialCNF cnf)` into a propositional `DAGResProof cnf` of size `≤ π.size`. -/
theorem qres_to_dagRes_existential {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    (π : QResProof (embedExistentialCNF cnf)) :
    ∃ dπ : DAGResProof cnf, dπ.size ≤ π.size := by
  cases n with
  | zero =>
      have hunsat : cnf.Unsatisfiable := (evalPCNF_embedExistentialCNF cnf).mp (qres_sound π)
      have hev := hunsat Fin.elim0
      obtain ⟨c, hc_in, _⟩ := list_all_eq_false_iff.mp hev
      have hcnil : c = [] := by
        cases c with
        | nil => rfl
        | cons l _ => exact Fin.elim0 l.var
      subst hcnil
      refine ⟨{
        steps := [.axiomClause []]
        valid := by simp only [dagStepsValid, DAGResStep.isValid, decide_eq_true hc_in, Bool.and_self]
        nonempty := List.cons_ne_nil _ _
        last_nil := rfl
      }, π.one_le_size⟩
  | succ m =>
      let toLit : QLit → PigeonholeTreeResolution.Lit (m + 1) :=
        fun ql => ⟨⟨min ql.var m, by omega⟩, ql.sign⟩
      let toClause : QClause → PigeonholeTreeResolution.Clause (m + 1) := fun qc => qc.map toLit
      let toStep : QBFResStep → DAGResStep (m + 1)
        | .axiomClause qc => .axiomClause (toClause qc)
        | .univRed _ idx qc => .weaken idx (toClause qc)
        | .resolve piv iL iR qc => .resolve ⟨min piv m, by omega⟩ iL iR (toClause qc)
      have hround : ∀ c : PigeonholeTreeResolution.Clause (m + 1), toClause (clauseToQClause c) = c := by
        intro c
        induction c with
        | nil => rfl
        | cons lt ls ih =>
            change toLit (litToQLit lt) :: toClause (clauseToQClause ls) = lt :: ls
            rw [ih]
            dsimp only [litToQLit, toLit]
            have hmin : min lt.var.val m = lt.var.val := Nat.min_eq_left (Nat.le_of_lt_succ lt.var.isLt)
            rcases lt with ⟨⟨v, hv⟩, s⟩
            dsimp only at hmin
            simp only [hmin]
      have hvalid : ∀ (ss : List QBFResStep) (prev : List QClause),
          qbfStepsValid false (embedExistentialCNF cnf) prev ss = true →
          dagStepsValid cnf (prev.map toClause) (ss.map toStep) = true := by
        intro ss
        induction ss with
        | nil => intro _ _; rfl
        | cons s ss ih =>
            intro prev hv
            simp only [qbfStepsValid, Bool.and_eq_true] at hv
            have hstep_ok : (toStep s).isValid cnf (prev.map toClause) = true := by
              have hs := hv.1
              cases s with
              | axiomClause qc =>
                  dsimp only [QBFResStep.isValid, embedExistentialCNF] at hs
                  obtain ⟨hmem, _⟩ := Bool.and_eq_true_iff.mp hs
                  obtain ⟨c, hc_in, rfl⟩ := List.mem_map.mp (of_decide_eq_true hmem)
                  dsimp only [toStep, DAGResStep.isValid]
                  rw [hround c]
                  exact decide_eq_true hc_in
              | univRed u idx qc =>
                  dsimp only [QBFResStep.isValid, embedExistentialCNF] at hs
                  rcases hget : prev[idx]? with _ | c₀ <;> rw [hget] at hs
                  · cases hs
                  · have hne : (quantOf (embedExistentialPrefix (m + 1)) u == some .univ) = false :=
                      beq_false_of_ne (quantOf_embedExistentialPrefix_ne_univ (m + 1) u)
                    rw [hne] at hs; cases hs
              | resolve piv iL iR qc =>
                  simp only [QBFResStep.isValid, embedExistentialCNF] at hs
                  rcases hL : prev[iL]? with _ | cL <;> rw [hL] at hs
                  · cases hs
                  · rcases hR : prev[iR]? with _ | cR <;> rw [hR] at hs
                    · cases hs
                    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
                        decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hs
                      obtain ⟨⟨⟨⟨⟨⟨_, hmL⟩, hmR⟩, hsL⟩, hsR⟩, _⟩, _⟩ := hs
                      dsimp only [toStep, DAGResStep.isValid]
                      simp only [List.getElem?_map, hL, hR, Option.map_some, Bool.and_eq_true,
                        decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
                      refine ⟨⟨⟨List.mem_map_of_mem hmL, List.mem_map_of_mem hmR⟩, ?_⟩, ?_⟩
                      · intro lt hlt
                        obtain ⟨ql, hql, rfl⟩ := List.mem_map.mp hlt
                        rcases hsL ql hql with rfl | hinc
                        · exact Or.inl rfl
                        · exact Or.inr (List.mem_map_of_mem hinc)
                      · intro lt hlt
                        obtain ⟨ql, hql, rfl⟩ := List.mem_map.mp hlt
                        rcases hsR ql hql with rfl | hinc
                        · exact Or.inl rfl
                        · exact Or.inr (List.mem_map_of_mem hinc)
            have hcl : (toStep s).clause = toClause s.clause := by cases s <;> rfl
            simp only [List.map_cons, dagStepsValid, Bool.and_eq_true]
            refine ⟨hstep_ok, ?_⟩
            have hrec := ih (prev ++ [s.clause]) hv.2
            rwa [List.map_append, List.map_singleton, ← hcl] at hrec
      have hne : π.steps.map toStep ≠ [] := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
      refine ⟨{
        steps := π.steps.map toStep
        valid := hvalid π.steps [] π.valid
        nonempty := hne
        last_nil := by
          rw [List.getLast_map]
          have hcl : (toStep (π.steps.getLast π.nonempty)).clause =
              toClause (π.steps.getLast π.nonempty).clause := by
            cases π.steps.getLast π.nonempty <;> rfl
          rw [hcl, π.last_nil]; rfl
      }, by simp only [DAGResProof.size, QResProof.size, List.length_map]; exact Nat.le_refl _⟩

/-- Translate any `ForallExpResProof (embedExistentialCNF cnf)` into a `DAGResProof cnf` of size `≤ π.size`. -/
theorem forallExpRes_to_dagRes_existential {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    (π : ForallExpResProof (embedExistentialCNF cnf)) :
    ∃ dπ : DAGResProof cnf, dπ.size ≤ π.size := by
  cases n with
  | zero =>
      have hunsat : cnf.Unsatisfiable := (evalPCNF_embedExistentialCNF cnf).mp (forallExpRes_sound π)
      have hev := hunsat Fin.elim0
      obtain ⟨c, hc_in, _⟩ := list_all_eq_false_iff.mp hev
      have hcnil : c = [] := by
        cases c with
        | nil => rfl
        | cons l _ => exact Fin.elim0 l.var
      subst hcnil
      refine ⟨{
        steps := [.axiomClause []]
        valid := by simp only [dagStepsValid, DAGResStep.isValid, decide_eq_true hc_in, Bool.and_self]
        nonempty := List.cons_ne_nil _ _
        last_nil := rfl
      }, π.one_le_size⟩
  | succ m =>
      let mapVar : Fin π.annVars.length → Fin (m + 1) :=
        fun k => ⟨min (π.annVars[k.val]).var m, by omega⟩
      let mapLit : PigeonholeTreeResolution.Lit π.annVars.length → PigeonholeTreeResolution.Lit (m + 1) :=
        fun lt => ⟨mapVar lt.var, lt.sign⟩
      let mapCl : PigeonholeTreeResolution.Clause π.annVars.length → PigeonholeTreeResolution.Clause (m + 1) :=
        fun ec => ec.map mapLit
      let mapStep : DAGResStep π.annVars.length → DAGResStep (m + 1)
        | .axiomClause ec => .axiomClause (mapCl ec)
        | .weaken idx ec => .weaken idx (mapCl ec)
        | .resolve v iL iR ec => .resolve (mapVar v) iL iR (mapCl ec)
      have hexp_round : ∀ (c : PigeonholeTreeResolution.Clause (m + 1)) (uMap : List (Nat × Bool))
          (ec : PigeonholeTreeResolution.Clause π.annVars.length),
          expandExistLits (embedExistentialPrefix (m + 1)) π.annVars (clauseToQClause c) uMap = some ec →
          mapCl ec = c := by
        intro c uMap
        induction c with
        | nil =>
            intro ec hexp
            simp only [clauseToQClause, List.map_nil, expandExistLits, Option.some.injEq] at hexp
            subst hexp; rfl
        | cons lt ls ih =>
            intro ec hexp
            change expandExistLits (embedExistentialPrefix (m + 1)) π.annVars
              (litToQLit lt :: clauseToQClause ls) uMap = some ec at hexp
            dsimp only [expandExistLits, litToQLit] at hexp
            have hq : (quantOf (embedExistentialPrefix (m + 1)) lt.var.val == some .exist) = true := by
              rw [quantOf_embedExistentialPrefix]; simp only [lt.var.isLt, ↓reduceIte, beq_self_eq_true]
            rw [hq] at hexp
            simp only [↓reduceIte] at hexp
            rcases hidx : indexOfAnnVar? π.annVars
                (annotOf (embedExistentialPrefix (m + 1)) lt.var.val uMap) with _ | idx <;>
              rw [hidx] at hexp
            · cases hexp
            · rcases hrest : expandExistLits (embedExistentialPrefix (m + 1))
                  π.annVars (clauseToQClause ls) uMap with _ | rest <;>
                rw [hrest] at hexp
              · cases hexp
              · simp only [Option.some.injEq] at hexp; subst hexp
                change mapLit ⟨idx, lt.sign⟩ :: mapCl rest = lt :: ls
                rw [ih rest hrest]
                dsimp only [mapLit, mapVar]
                have hav := indexOfAnnVar?_getElem hidx
                have hv_eq : (π.annVars[idx.val]).var = lt.var.val := congrArg AnnVar.var hav
                have hmin : min (π.annVars[idx.val]).var m = lt.var.val := by
                  rw [hv_eq]; exact Nat.min_eq_left (Nat.le_of_lt_succ lt.var.isLt)
                rcases lt with ⟨⟨v, hv⟩, s⟩
                dsimp only at hmin
                simp only [hmin]
      have hvalid : ∀ (ss : List (DAGResStep π.annVars.length))
          (prev : List (PigeonholeTreeResolution.Clause π.annVars.length)),
          dagStepsValid (expandedCNF (embedExistentialCNF cnf) π.annVars π.instantiations) prev ss = true →
          dagStepsValid cnf (prev.map mapCl) (ss.map mapStep) = true := by
        intro ss
        induction ss with
        | nil => intro _ _; rfl
        | cons s ss ih =>
            intro prev hv
            simp only [dagStepsValid, Bool.and_eq_true] at hv
            have hstep_ok : (mapStep s).isValid cnf (prev.map mapCl) = true := by
              have hs := hv.1
              cases s with
              | axiomClause ec =>
                  dsimp only [DAGResStep.isValid] at hs
                  have hec := of_decide_eq_true hs
                  obtain ⟨⟨qc, uMap⟩, _, hax⟩ := List.mem_filterMap.mp hec
                  dsimp only [expandAxiom, embedExistentialCNF] at hax
                  cases hcond : (decide (qc ∈ cnf.map clauseToQClause) &&
                      univLitsFalsified (embedExistentialPrefix (m + 1)) qc uMap)
                  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hax; cases hax
                  · simp only [hcond, ↓reduceIte] at hax
                    obtain ⟨hcm, _⟩ := Bool.and_eq_true_iff.mp hcond
                    obtain ⟨c, hc_in, rfl⟩ := List.mem_map.mp (of_decide_eq_true hcm)
                    dsimp only [mapStep, DAGResStep.isValid]
                    rw [hexp_round c uMap ec hax]
                    exact decide_eq_true hc_in
              | weaken idx ec =>
                  dsimp only [DAGResStep.isValid] at hs
                  rcases hget : prev[idx]? with _ | c₀ <;> rw [hget] at hs
                  · cases hs
                  · dsimp only [mapStep, DAGResStep.isValid]
                    simp only [List.getElem?_map, hget, Option.map_some]
                    refine List.all_eq_true.mpr fun lt' hlt' => ?_
                    obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hlt'
                    have hin : lt ∈ ec := of_decide_eq_true (List.all_eq_true.mp hs lt hlt)
                    exact decide_eq_true (List.mem_map_of_mem hin)
              | resolve v iL iR ec =>
                  dsimp only [DAGResStep.isValid] at hs
                  rcases hL : prev[iL]? with _ | cL <;> rw [hL] at hs
                  · cases hs
                  · rcases hR : prev[iR]? with _ | cR <;> rw [hR] at hs
                    · cases hs
                    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hs
                      obtain ⟨⟨⟨hmL, hmR⟩, hsL⟩, hsR⟩ := hs
                      dsimp only [mapStep, DAGResStep.isValid]
                      simp only [List.getElem?_map, hL, hR, Option.map_some, Bool.and_eq_true,
                        decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
                      refine ⟨⟨⟨List.mem_map_of_mem hmL, List.mem_map_of_mem hmR⟩, ?_⟩, ?_⟩
                      · intro lt' hlt'
                        obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hlt'
                        rcases hsL lt hlt with rfl | hinc
                        · exact Or.inl rfl
                        · exact Or.inr (List.mem_map_of_mem hinc)
                      · intro lt' hlt'
                        obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hlt'
                        rcases hsR lt hlt with rfl | hinc
                        · exact Or.inl rfl
                        · exact Or.inr (List.mem_map_of_mem hinc)
            have hcl : (mapStep s).clause = mapCl s.clause := by cases s <;> rfl
            simp only [List.map_cons, dagStepsValid, Bool.and_eq_true]
            refine ⟨hstep_ok, ?_⟩
            have hrec := ih (prev ++ [s.clause]) hv.2
            rwa [List.map_append, List.map_singleton, ← hcl] at hrec
      have hne : π.dagProof.steps.map mapStep ≠ [] :=
        fun h => π.dagProof.nonempty (List.map_eq_nil_iff.mp h)
      refine ⟨{
        steps := π.dagProof.steps.map mapStep
        valid := hvalid π.dagProof.steps [] π.dagProof.valid
        nonempty := hne
        last_nil := by
          rw [List.getLast_map]
          have hcl : (mapStep (π.dagProof.steps.getLast π.dagProof.nonempty)).clause =
              mapCl (π.dagProof.steps.getLast π.dagProof.nonempty).clause := by
            cases π.dagProof.steps.getLast π.dagProof.nonempty <;> rfl
          rw [hcl, π.dagProof.last_nil]; rfl
      }, by simp only [DAGResProof.size, ForallExpResProof.size, List.length_map]; exact Nat.le_refl _⟩

private theorem qbfStepsValid_append {allow : Bool} {Φ : PCNF} {s₁ s₂ : List QBFResStep} :
    ∀ {prev : List QClause},
      qbfStepsValid allow Φ prev (s₁ ++ s₂) =
        (qbfStepsValid allow Φ prev s₁ && qbfStepsValid allow Φ (prev ++ s₁.map QBFResStep.clause) s₂) := by
  induction s₁ with
  | nil => intro prev; simp only [List.nil_append, qbfStepsValid, List.map_nil, List.append_nil, Bool.true_and]
  | cons s ss ih =>
      intro prev
      simp only [List.cons_append, List.nil_append, qbfStepsValid, List.map_cons, ih, List.append_assoc,
        Bool.and_assoc]

private theorem qbfStepsValid_take {allow : Bool} {Φ : PCNF} {ss : List QBFResStep} (k : Nat) :
    ∀ {prev : List QClause}, qbfStepsValid allow Φ prev ss = true →
      qbfStepsValid allow Φ prev (ss.take k) = true := by
  intro prev hv
  have hsplit : ss = ss.take k ++ ss.drop k := (List.take_append_drop k ss).symm
  rw [hsplit, qbfStepsValid_append] at hv
  exact (Bool.and_eq_true_iff.mp hv).1

private abbrev CleanEntry (n : Nat) :=
  PigeonholeTreeResolution.Clause n × Option (Nat × QClause)

private def stepCleanDAG {n : Nat}
    (st : List QBFResStep × List (CleanEntry n))
    (s : DAGResStep n) : List QBFResStep × List (CleanEntry n) :=
  let emitted := st.1
  let table := st.2
  match s with
  | .axiomClause c =>
      let qc := clauseToQClause c
      if isTautology qc then
        (emitted, table ++ [(c, none)])
      else
        (emitted ++ [.axiomClause qc], table ++ [(c, some (emitted.length, qc))])
  | .weaken idx c =>
      match table[idx]? with
      | some (_, opt) => (emitted, table ++ [(c, opt)])
      | none => (emitted, table ++ [(c, none)])
  | .resolve v iL iR c =>
      match table[iL]?, table[iR]? with
      | some (cL, optL), some (cR, optR) =>
          match optL, optR with
          | none, _ =>
              if decide (({ var := v, sign := false } : PigeonholeTreeResolution.Lit n) ∈ cL) then
                (emitted, table ++ [(c, optR)])
              else
                (emitted, table ++ [(c, none)])
          | _, none =>
              if decide (({ var := v, sign := true } : PigeonholeTreeResolution.Lit n) ∈ cR) then
                (emitted, table ++ [(c, optL)])
              else
                (emitted, table ++ [(c, none)])
          | some (jL, dL), some (jR, dR) =>
              if !decide (({ var := v.val, sign := true } : QLit) ∈ dL) then
                (emitted, table ++ [(c, some (jL, dL))])
              else if !decide (({ var := v.val, sign := false } : QLit) ∈ dR) then
                (emitted, table ++ [(c, some (jR, dR))])
              else
                let res := dL.filter (fun l => decide (l ≠ ⟨v.val, true⟩)) ++
                           dR.filter (fun l => decide (l ≠ ⟨v.val, false⟩))
                if isTautology res then
                  (emitted, table ++ [(c, none)])
                else
                  (emitted ++ [.resolve v.val jL jR res],
                    table ++ [(c, some (emitted.length, res))])
      | _, _ => (emitted, table ++ [(c, none)])

private theorem isTautology_mono {c₁ c₂ : QClause} (hsub : ∀ l ∈ c₁, l ∈ c₂)
    (ht : isTautology c₁ = true) : isTautology c₂ = true := by
  obtain ⟨l, hl, hcomp⟩ := List.any_eq_true.mp ht
  exact List.any_eq_true.mpr ⟨l, hsub l hl, decide_eq_true (hsub _ (of_decide_eq_true hcomp))⟩

private def cleanEntryInv {n : Nat} (emitted : List QBFResStep) (ent : CleanEntry n) : Prop :=
  match ent.2 with
  | none => isTautology (clauseToQClause ent.1) = true
  | some (j, d) =>
      ∃ hj : j < emitted.length, (emitted[j]'hj).clause = d ∧
      isNonTaut d = true ∧ (∀ l ∈ d, l ∈ clauseToQClause ent.1)

private theorem cleanEntryInv_mono {n : Nat} {em₁ em₂ : List QBFResStep} {ent : CleanEntry n}
    (hent : cleanEntryInv em₁ ent) : cleanEntryInv (em₁ ++ em₂) ent := by
  rcases ent with ⟨c, _ | ⟨j, d⟩⟩
  · exact hent
  · obtain ⟨hj, hcl, hnt, hsub⟩ := hent
    refine ⟨by rw [List.length_append]; omega, ?_, hnt, hsub⟩
    rw [List.getElem_append_left hj]; exact hcl

private theorem cleanEntryInv_sub {n : Nat} {em : List QBFResStep}
    {c₁ c₂ : PigeonholeTreeResolution.Clause n} {opt : Option (Nat × QClause)}
    (hsub : ∀ lt ∈ c₁, lt ∈ c₂) (hent : cleanEntryInv em (c₁, opt)) :
    cleanEntryInv em (c₂, opt) := by
  have hqsub : ∀ l ∈ clauseToQClause c₁, l ∈ clauseToQClause c₂ := by
    intro l hl; obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hl
    exact List.mem_map_of_mem (hsub lt hlt)
  cases opt with
  | none => exact isTautology_mono hqsub hent
  | some _ =>
      obtain ⟨hj, hcl, hnt, hdsub⟩ := hent
      exact ⟨hj, hcl, hnt, fun l hl => hqsub l (hdsub l hl)⟩

private theorem taut_parent_not_opp_imp_taut {n : Nat} {v : Fin n} {b : Bool}
    {cP c : PigeonholeTreeResolution.Clause n}
    (htP : isTautology (clauseToQClause cP) = true)
    (hsP : ∀ lt ∈ cP, lt = ⟨v, b⟩ ∨ lt ∈ c)
    (hnopp : ({ var := v, sign := !b } : PigeonholeTreeResolution.Lit n) ∉ cP) :
    isTautology (clauseToQClause c) = true := by
  obtain ⟨ql, hql1, hql2_b⟩ := List.any_eq_true.mp htP
  obtain ⟨lt1, hlt1, rfl⟩ := List.mem_map.mp hql1
  obtain ⟨lt2, hlt2, heq2⟩ := List.mem_map.mp (of_decide_eq_true hql2_b)
  have hvar_ne : lt1.var ≠ v := by
    intro hv_eq
    rcases lt1 with ⟨lv1, s1⟩; rcases lt2 with ⟨lv2, s2⟩
    dsimp only [litToQLit] at hv_eq heq2
    cases hv_eq
    have hv2 : lv2 = v := Fin.ext (congrArg QLit.var heq2)
    cases hv2
    have hs2 : s2 = !s1 := (congrArg QLit.sign heq2)
    cases hs2
    by_cases hsb : s1 = !b
    · subst hsb; exact hnopp hlt1
    · have hsb2 : (!s1) = !b := by cases s1 <;> cases b <;> first | rfl | exact False.elim (hsb rfl)
      rw [hsb2] at hlt2; exact hnopp hlt2
  have h1_c : lt1 ∈ c := (hsP lt1 hlt1).resolve_left
    (fun h => hvar_ne (congrArg PigeonholeTreeResolution.Lit.var h))
  have h2_c : lt2 ∈ c := (hsP lt2 hlt2).resolve_left (fun h => by
    have hveq : lt2.var = lt1.var := Fin.ext (congrArg QLit.var heq2)
    exact hvar_ne (hveq.symm.trans (congrArg PigeonholeTreeResolution.Lit.var h)))
  refine List.any_eq_true.mpr ⟨litToQLit lt1, List.mem_map_of_mem h1_c, decide_eq_true ?_⟩
  rw [← heq2]; exact List.mem_map_of_mem h2_c

private theorem stepCleanDAG_resolve_both {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    (em : List QBFResStep) (tbl : List (CleanEntry n))
    (prev : List (PigeonholeTreeResolution.Clause n))
    (v : Fin n) (cL cR c : PigeonholeTreeResolution.Clause n)
    (jL : Nat) (dL : QClause) (jR : Nat) (dR : QClause)
    (hem_v : qbfStepsValid false (embedExistentialCNF cnf) [] em = true)
    (hfst : tbl.map Prod.fst = prev)
    (hlen : em.length ≤ tbl.length)
    (hall : ∀ ent ∈ tbl, cleanEntryInv em ent)
    (hsL : ∀ lt ∈ cL, lt = ⟨v, true⟩ ∨ lt ∈ c)
    (hsR : ∀ lt ∈ cR, lt = ⟨v, false⟩ ∨ lt ∈ c)
    (hinvL : cleanEntryInv em (cL, some (jL, dL)))
    (hinvR : cleanEntryInv em (cR, some (jR, dR))) :
    let st' :=
      if !decide (({ var := v.val, sign := true } : QLit) ∈ dL) then
        (em, tbl ++ [(c, some (jL, dL))])
      else if !decide (({ var := v.val, sign := false } : QLit) ∈ dR) then
        (em, tbl ++ [(c, some (jR, dR))])
      else
        let res := dL.filter (fun l => decide (l ≠ ⟨v.val, true⟩)) ++
                   dR.filter (fun l => decide (l ≠ ⟨v.val, false⟩))
        if isTautology res then
          (em, tbl ++ [(c, none)])
        else
          (em ++ [.resolve v.val jL jR res], tbl ++ [(c, some (em.length, res))])
    qbfStepsValid false (embedExistentialCNF cnf) [] st'.1 = true ∧
    st'.2.map Prod.fst = prev ++ [c] ∧
    st'.1.length ≤ st'.2.length ∧
    (∀ ent ∈ st'.2, cleanEntryInv st'.1 ent) := by
  obtain ⟨hjL, hclL, hntL, hsub_dL⟩ := hinvL
  obtain ⟨hjR, hclR, hntR, hsub_dR⟩ := hinvR
  have hql_subL : ∀ ql ∈ dL, ql ≠ ⟨v.val, true⟩ → ql ∈ clauseToQClause c := by
    intro ql hql hne
    obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp (hsub_dL ql hql)
    exact List.mem_map_of_mem ((hsL lt hlt).resolve_left fun h => hne (by subst h; rfl))
  have hql_subR : ∀ ql ∈ dR, ql ≠ ⟨v.val, false⟩ → ql ∈ clauseToQClause c := by
    intro ql hql hne
    obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp (hsub_dR ql hql)
    exact List.mem_map_of_mem ((hsR lt hlt).resolve_left fun h => hne (by subst h; rfl))
  cases hbL : decide (({ var := v.val, sign := true } : QLit) ∈ dL) with
  | false =>
      have hmL : ({ var := v.val, sign := true } : QLit) ∉ dL := of_decide_eq_false hbL
      simp only [Bool.not_false, ↓reduceIte]
      refine ⟨hem_v, by rw [List.map_append, hfst]; rfl,
        by rw [List.length_append, List.length_singleton]; omega, fun ent hent => ?_⟩
      rcases List.mem_append.mp hent with h1 | h2
      · exact hall ent h1
      · obtain rfl := List.mem_singleton.mp h2
        exact ⟨hjL, hclL, hntL, fun ql hql => hql_subL ql hql fun heq => hmL (heq ▸ hql)⟩
  | true =>
      have hmL : ({ var := v.val, sign := true } : QLit) ∈ dL := of_decide_eq_true hbL
      cases hbR : decide (({ var := v.val, sign := false } : QLit) ∈ dR) with
      | false =>
          have hmR : ({ var := v.val, sign := false } : QLit) ∉ dR := of_decide_eq_false hbR
          simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          refine ⟨hem_v, by rw [List.map_append, hfst]; rfl,
            by rw [List.length_append, List.length_singleton]; omega, fun ent hent => ?_⟩
          rcases List.mem_append.mp hent with h1 | h2
          · exact hall ent h1
          · obtain rfl := List.mem_singleton.mp h2
            exact ⟨hjR, hclR, hntR, fun ql hql => hql_subR ql hql fun heq => hmR (heq ▸ hql)⟩
      | true =>
          have hmR : ({ var := v.val, sign := false } : QLit) ∈ dR := of_decide_eq_true hbR
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          let res := dL.filter (fun l => decide (l ≠ ⟨v.val, true⟩)) ++
                     dR.filter (fun l => decide (l ≠ ⟨v.val, false⟩))
          have hres_sub : ∀ ql ∈ res, ql ∈ clauseToQClause c := by
            intro ql hql
            rcases List.mem_append.mp hql with h1 | h2
            · obtain ⟨hm, hne⟩ := List.mem_filter.mp h1
              exact hql_subL ql hm (of_decide_eq_true hne)
            · obtain ⟨hm, hne⟩ := List.mem_filter.mp h2
              exact hql_subR ql hm (of_decide_eq_true hne)
          cases ht_res : isTautology res with
          | true =>
              simp only [↓reduceIte]
              refine ⟨hem_v, by rw [List.map_append, hfst]; rfl,
                by rw [List.length_append, List.length_singleton]; omega, fun ent hent => ?_⟩
              rcases List.mem_append.mp hent with h1 | h2
              · exact hall ent h1
              · obtain rfl := List.mem_singleton.mp h2
                exact isTautology_mono hres_sub ht_res
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hnt_res : isNonTaut res = true := by simp only [isNonTaut, ht_res, Bool.not_false]
              have hres_v : qbfStepsValid false (embedExistentialCNF cnf) []
                  (em ++ [.resolve v.val jL jR res]) = true := by
                rw [qbfStepsValid_append, hem_v, Bool.true_and, List.nil_append]
                dsimp only [qbfStepsValid]
                rw [Bool.and_true]
                simp only [QBFResStep.isValid, embedExistentialCNF, Bool.false_eq_true, ↓reduceIte]
                let emCl := em.map QBFResStep.clause
                have hget_emL : emCl[jL]? = some dL := by
                  dsimp only [emCl]; rw [List.getElem?_map, List.getElem?_eq_getElem hjL]; exact congrArg some hclL
                have hget_emR : emCl[jR]? = some dR := by
                  dsimp only [emCl]; rw [List.getElem?_map, List.getElem?_eq_getElem hjR]; exact congrArg some hclR
                change (match emCl[jL]?, emCl[jR]? with | some cL, some cR => _ | _, _ => false) = true
                rw [hget_emL, hget_emR]
                have hqpiv : (quantOf (embedExistentialPrefix n) v.val == some .exist) = true := by
                  rw [quantOf_embedExistentialPrefix]; simp only [v.isLt, ↓reduceIte, beq_self_eq_true]
                simp only [Bool.and_eq_true, hqpiv, decide_eq_true hmL, decide_eq_true hmR,
                  List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, hnt_res, and_true, true_and]
                refine ⟨⟨?_, ?_⟩, ?_⟩
                · intro ql hql
                  by_cases hq : ql = ⟨v.val, true⟩
                  · exact Or.inl hq
                  · exact Or.inr (List.mem_append_left _ (List.mem_filter.mpr ⟨hql, decide_eq_true hq⟩))
                · intro ql hql
                  by_cases hq : ql = ⟨v.val, false⟩
                  · exact Or.inl hq
                  · exact Or.inr (List.mem_append_right _ (List.mem_filter.mpr ⟨hql, decide_eq_true hq⟩))
                · intro ql hql
                  rcases List.mem_append.mp hql with h1 | h2
                  · obtain ⟨hm, hne⟩ := List.mem_filter.mp h1
                    exact Or.inl ⟨hm, of_decide_eq_true hne⟩
                  · obtain ⟨hm, hne⟩ := List.mem_filter.mp h2
                    exact Or.inr ⟨hm, of_decide_eq_true hne⟩
              refine ⟨hres_v, by rw [List.map_append, hfst]; rfl,
                by simp only [List.length_append, List.length_singleton]; omega, fun ent hent => ?_⟩
              rcases List.mem_append.mp hent with h1 | h2
              · exact cleanEntryInv_mono (hall ent h1)
              · obtain rfl := List.mem_singleton.mp h2
                refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_, hnt_res, hres_sub⟩
                simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton,
                  QBFResStep.clause]

private theorem stepCleanDAG_inv {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    (em : List QBFResStep) (tbl : List (CleanEntry n))
    (prev : List (PigeonholeTreeResolution.Clause n)) (s : DAGResStep n)
    (hem_v : qbfStepsValid false (embedExistentialCNF cnf) [] em = true)
    (hfst : tbl.map Prod.fst = prev)
    (hlen : em.length ≤ tbl.length)
    (hall : ∀ ent ∈ tbl, cleanEntryInv em ent)
    (hsv : s.isValid cnf prev = true) :
    let st' := stepCleanDAG (em, tbl) s
    qbfStepsValid false (embedExistentialCNF cnf) [] st'.1 = true ∧
    st'.2.map Prod.fst = prev ++ [s.clause] ∧
    st'.1.length ≤ st'.2.length ∧
    (∀ ent ∈ st'.2, cleanEntryInv st'.1 ent) := by
  have hget_tbl : ∀ {idx : Nat} {c₀ : PigeonholeTreeResolution.Clause n},
      prev[idx]? = some c₀ → ∃ opt, tbl[idx]? = some (c₀, opt) ∧ cleanEntryInv em (c₀, opt) := by
    intro idx c₀ hp
    rw [← hfst, List.getElem?_map] at hp
    rcases hti : tbl[idx]? with _ | ⟨c', opt⟩ <;> rw [hti] at hp
    · cases hp
    · simp only [Option.map_some, Option.some.injEq] at hp; subst hp
      exact ⟨opt, rfl, hall _ (List.mem_of_getElem? hti)⟩
  cases s with
  | axiomClause c =>
      dsimp only [stepCleanDAG, DAGResStep.clause]
      have hc_in : c ∈ cnf := of_decide_eq_true hsv
      cases ht : isTautology (clauseToQClause c) with
      | true =>
          simp only [↓reduceIte]
          refine ⟨hem_v, by rw [List.map_append, hfst]; rfl,
            by rw [List.length_append, List.length_singleton]; omega, fun ent hent => ?_⟩
          rcases List.mem_append.mp hent with h1 | h2
          · exact hall ent h1
          · obtain rfl := List.mem_singleton.mp h2; exact ht
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hnt : isNonTaut (clauseToQClause c) = true := by simp only [isNonTaut, ht, Bool.not_false]
          have hax_v : qbfStepsValid false (embedExistentialCNF cnf) []
              (em ++ [.axiomClause (clauseToQClause c)]) = true := by
            rw [qbfStepsValid_append, hem_v, Bool.true_and]
            have hmem_map : decide (clauseToQClause c ∈ cnf.map clauseToQClause) = true :=
              decide_eq_true (List.mem_map_of_mem hc_in)
            dsimp only [qbfStepsValid, QBFResStep.isValid, embedExistentialCNF]
            rw [Bool.and_true, hmem_map, hnt, Bool.and_self]
          refine ⟨hax_v, by rw [List.map_append, hfst]; rfl,
            by simp only [List.length_append, List.length_singleton]; omega, fun ent hent => ?_⟩
          rcases List.mem_append.mp hent with h1 | h2
          · exact cleanEntryInv_mono (hall ent h1)
          · obtain rfl := List.mem_singleton.mp h2
            refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_, hnt, fun _ h => h⟩
            simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton,
              QBFResStep.clause]
  | weaken idx c =>
      dsimp only [stepCleanDAG, DAGResStep.clause]
      dsimp only [DAGResStep.isValid] at hsv
      rcases hp : prev[idx]? with _ | c₀ <;> rw [hp] at hsv
      · cases hsv
      · obtain ⟨opt, hti, hinv₀⟩ := hget_tbl hp
        rw [hti]
        dsimp only
        have hsub : ∀ lt ∈ c₀, lt ∈ c := fun lt hlt =>
          of_decide_eq_true (List.all_eq_true.mp hsv lt hlt)
        refine ⟨hem_v, by rw [List.map_append, hfst]; rfl,
          by rw [List.length_append, List.length_singleton]; omega, fun ent hent => ?_⟩
        rcases List.mem_append.mp hent with h1 | h2
        · exact hall ent h1
        · obtain rfl := List.mem_singleton.mp h2; exact cleanEntryInv_sub hsub hinv₀
  | resolve v iL iR c =>
      dsimp only [stepCleanDAG, DAGResStep.clause]
      dsimp only [DAGResStep.isValid] at hsv
      rcases hpL : prev[iL]? with _ | cL <;> rw [hpL] at hsv
      · cases hsv
      · rcases hpR : prev[iR]? with _ | cR <;> rw [hpR] at hsv
        · cases hsv
        · obtain ⟨optL, htL, hinvL⟩ := hget_tbl hpL
          obtain ⟨optR, htR, hinvR⟩ := hget_tbl hpR
          rw [htL, htR]
          dsimp only
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hsv
          obtain ⟨⟨⟨_, _⟩, hsL⟩, hsR⟩ := hsv
          rcases optL with _ | ⟨jL, dL⟩
          · by_cases hvf : ({ var := v, sign := false } : PigeonholeTreeResolution.Lit n) ∈ cL
            · simp only [decide_eq_true hvf, ↓reduceIte]
              have hvf_c : ({ var := v, sign := false } : PigeonholeTreeResolution.Lit n) ∈ c :=
                (hsL _ hvf).resolve_left (by intro h; cases h)
              have hsubR : ∀ lt ∈ cR, lt ∈ c := fun lt hlt => (hsR lt hlt).elim (fun heq => heq ▸ hvf_c) id
              refine ⟨hem_v, by rw [List.map_append, hfst]; rfl,
                by rw [List.length_append, List.length_singleton]; omega, fun ent hent => ?_⟩
              rcases List.mem_append.mp hent with h1 | h2
              · exact hall ent h1
              · obtain rfl := List.mem_singleton.mp h2; exact cleanEntryInv_sub hsubR hinvR
            · simp only [decide_eq_false hvf, Bool.false_eq_true, ↓reduceIte]
              refine ⟨hem_v, by rw [List.map_append, hfst]; rfl,
                by rw [List.length_append, List.length_singleton]; omega, fun ent hent => ?_⟩
              rcases List.mem_append.mp hent with h1 | h2
              · exact hall ent h1
              · obtain rfl := List.mem_singleton.mp h2
                exact taut_parent_not_opp_imp_taut (b := true) hinvL hsL hvf
          · rcases optR with _ | ⟨jR, dR⟩
            · by_cases hvt : ({ var := v, sign := true } : PigeonholeTreeResolution.Lit n) ∈ cR
              · simp only [decide_eq_true hvt, ↓reduceIte]
                have hvt_c : ({ var := v, sign := true } : PigeonholeTreeResolution.Lit n) ∈ c :=
                  (hsR _ hvt).resolve_left (by intro h; cases h)
                have hsubL : ∀ lt ∈ cL, lt ∈ c := fun lt hlt => (hsL lt hlt).elim (fun heq => heq ▸ hvt_c) id
                refine ⟨hem_v, by rw [List.map_append, hfst]; rfl,
                  by rw [List.length_append, List.length_singleton]; omega, fun ent hent => ?_⟩
                rcases List.mem_append.mp hent with h1 | h2
                · exact hall ent h1
                · obtain rfl := List.mem_singleton.mp h2; exact cleanEntryInv_sub hsubL hinvL
              · simp only [decide_eq_false hvt, Bool.false_eq_true, ↓reduceIte]
                refine ⟨hem_v, by rw [List.map_append, hfst]; rfl,
                  by rw [List.length_append, List.length_singleton]; omega, fun ent hent => ?_⟩
                rcases List.mem_append.mp hent with h1 | h2
                · exact hall ent h1
                · obtain rfl := List.mem_singleton.mp h2
                  exact taut_parent_not_opp_imp_taut (b := false) hinvR hsR hvt
            · exact stepCleanDAG_resolve_both em tbl prev v cL cR c jL dL jR dR
                hem_v hfst hlen hall hsL hsR hinvL hinvR

/-- Eliminate tautological clauses and weakenings to translate any propositional `DAGResProof cnf`
into a valid `QResProof (embedExistentialCNF cnf)` of size `≤ π.size`. -/
theorem dagRes_to_qres_existential {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    (π : DAGResProof cnf) :
    ∃ qπ : QResProof (embedExistentialCNF cnf), qπ.size ≤ π.size := by
  have hfold : ∀ (ss : List (DAGResStep n)) (em : List QBFResStep) (tbl : List (CleanEntry n))
      (prev : List (PigeonholeTreeResolution.Clause n)),
      qbfStepsValid false (embedExistentialCNF cnf) [] em = true →
      tbl.map Prod.fst = prev →
      em.length ≤ tbl.length →
      (∀ ent ∈ tbl, cleanEntryInv em ent) →
      dagStepsValid cnf prev ss = true →
      let fin := ss.foldl stepCleanDAG (em, tbl)
      qbfStepsValid false (embedExistentialCNF cnf) [] fin.1 = true ∧
      fin.2.map Prod.fst = prev ++ ss.map DAGResStep.clause ∧
      fin.1.length ≤ fin.2.length ∧
      (∀ ent ∈ fin.2, cleanEntryInv fin.1 ent) := by
    intro ss
    induction ss with
    | nil =>
        intro em tbl prev hv hfst hlen hall _
        simp only [List.foldl_nil, List.map_nil, List.append_nil]
        exact ⟨hv, hfst, hlen, hall⟩
    | cons s ss ih =>
        intro em tbl prev hv hfst hlen hall hdsv
        simp only [dagStepsValid, Bool.and_eq_true] at hdsv
        obtain ⟨hv', hfst', hlen', hall'⟩ := stepCleanDAG_inv em tbl prev s hv hfst hlen hall hdsv.1
        have hrec := ih _ _ (prev ++ [s.clause]) hv' hfst' hlen' hall' hdsv.2
        simpa only [List.foldl_cons, List.map_cons, List.append_assoc, List.singleton_append] using hrec
  set fin := π.steps.foldl stepCleanDAG ([], [])
  obtain ⟨hfin_v, hfin_fst, hfin_len, hfin_all⟩ :=
    hfold π.steps [] [] [] rfl rfl (Nat.le_refl 0) (fun _ h => by cases h) π.valid
  rw [List.nil_append] at hfin_fst
  have htbl_ne : fin.2 ≠ [] := fun h => by
    rw [h, List.map_nil] at hfin_fst
    exact π.nonempty (List.map_eq_nil_iff.mp hfin_fst.symm)
  have htbl_len : fin.2.length = π.size := by
    have hm := congrArg List.length hfin_fst
    rwa [List.length_map, List.length_map] at hm
  let lastEnt := fin.2.getLast htbl_ne
  have hlast_fst : lastEnt.1 = [] := by
    have hmap_ne : fin.2.map Prod.fst ≠ [] := fun h => htbl_ne (List.map_eq_nil_iff.mp h)
    have hsteps_ne : π.steps.map DAGResStep.clause ≠ [] := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
    have hmap_last : (fin.2.map Prod.fst).getLast hmap_ne = lastEnt.1 := List.getLast_map hmap_ne
    have h2 : (π.steps.map DAGResStep.clause).getLast hsteps_ne =
        (π.steps.getLast π.nonempty).clause := List.getLast_map hsteps_ne
    have hcongr : ∀ {l₁ l₂ : List (PigeonholeTreeResolution.Clause n)} (heq : l₁ = l₂) (h1 : l₁ ≠ []),
        l₁.getLast h1 = l₂.getLast (heq ▸ h1) := by intro l₁ l₂ heq _; subst heq; rfl
    rw [← hmap_last, hcongr hfin_fst hmap_ne, h2, π.last_nil]
  have hlast_inv := hfin_all lastEnt (List.getLast_mem htbl_ne)
  rcases hopt : lastEnt.2 with _ | ⟨jLast, dLast⟩
  · dsimp only [cleanEntryInv] at hlast_inv
    rw [hopt, hlast_fst] at hlast_inv
    cases hlast_inv
  · dsimp only [cleanEntryInv] at hlast_inv
    rw [hopt, hlast_fst] at hlast_inv
    obtain ⟨hjL, hclL, _, hsub_nil⟩ := hlast_inv
    have hd_nil : dLast = [] := by
      cases dLast with
      | nil => rfl
      | cons l _ => cases hsub_nil l List.mem_cons_self
    subst hd_nil
    have hj1_le : jLast + 1 ≤ fin.1.length := Nat.succ_le_of_lt hjL
    have hfin_le : fin.1.length ≤ fin.2.length := hfin_len
    let qSteps := fin.1.take (jLast + 1)
    have hq_len : qSteps.length = jLast + 1 := List.length_take_of_le hj1_le
    have hq_ne : qSteps ≠ [] := fun h => by rw [h, List.length_nil] at hq_len; omega
    refine ⟨{
      steps := qSteps
      valid := qbfStepsValid_take (jLast + 1) hfin_v
      nonempty := hq_ne
      last_nil := by
        rw [List.getLast_eq_getElem hq_ne]
        have hidx : qSteps.length - 1 = jLast := by omega
        have hget : qSteps[qSteps.length - 1]'(by omega) = fin.1[jLast]'hjL := by
          simp only [qSteps, List.getElem_take, hidx]
        rw [hget, hclL]
    }, by dsimp only [QResProof.size]; omega⟩

/-- **Exact Propositional Embedding (`[propext, Quot.sound]`):**
On any purely existential `PCNF` (`embedExistentialCNF cnf`), `Q-Res`, `QU-Res`, and `∀Exp+Res`
coincide with general propositional `DAGResProof` with no size blowup (`≤` in every direction). -/
theorem propositional_embedding_qres_qures_forallExpRes {n : Nat}
    (cnf : PigeonholeTreeResolution.CNF n) :
    (evalPCNF (embedExistentialCNF cnf) = false ↔ cnf.Unsatisfiable) ∧
    (∀ π : DAGResProof cnf,
      (∃ qπ : QResProof (embedExistentialCNF cnf), qπ.size ≤ π.size) ∧
      (∃ uπ : QUResProof (embedExistentialCNF cnf), uπ.size ≤ π.size) ∧
      (∃ eπ : ForallExpResProof (embedExistentialCNF cnf), eπ.size = π.size)) ∧
    (∀ qπ : QResProof (embedExistentialCNF cnf), ∃ dπ : DAGResProof cnf, dπ.size ≤ qπ.size) ∧
    (∀ uπ : QUResProof (embedExistentialCNF cnf),
      (quresToQResExistential uπ).size = uπ.size ∧ ∃ dπ : DAGResProof cnf, dπ.size ≤ uπ.size) ∧
    (∀ eπ : ForallExpResProof (embedExistentialCNF cnf), ∃ dπ : DAGResProof cnf, dπ.size ≤ eπ.size) := by
  refine ⟨evalPCNF_embedExistentialCNF cnf, fun π => ?_, fun qπ => qres_to_dagRes_existential qπ,
    fun uπ => ⟨rfl, qres_to_dagRes_existential (quresToQResExistential uπ)⟩,
    fun eπ => forallExpRes_to_dagRes_existential eπ⟩
  obtain ⟨qπ, hq⟩ := dagRes_to_qres_existential π
  exact ⟨⟨qπ, hq⟩, ⟨qπ.toQURes, hq⟩, ⟨dagResToForallExpResExistential π, dagResToForallExpResExistential_size π⟩⟩

/-! ## Section 3: Theorem 1 — Constructive Polynomial-Circuit & `AC⁰` `∀`-Strategy Extraction -/

private theorem exists_min_true : ∀ (p : Nat → Bool) (k : Nat), p k = true →
    ∃ m ≤ k, p m = true ∧ ∀ j < m, p j = false
  | _, 0, h0 => ⟨0, Nat.le_refl 0, h0, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | p, k + 1, hk1 => by
      cases hp0 : p 0 with
      | true => exact ⟨0, Nat.zero_le _, hp0, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
      | false =>
          obtain ⟨m, hm_le, hpm, hmin⟩ := exists_min_true (fun i => p (i + 1)) k hk1
          refine ⟨m + 1, Nat.succ_le_succ hm_le, hpm, fun j hj => ?_⟩
          cases j with
          | zero => exact hp0
          | succ j' => exact hmin j' (Nat.lt_of_succ_lt_succ hj)

/-- Compute the level-ordered active core subclause `D_k ⊆ C_k` for one `Q-Res` step:
at `.univRed u₀ idx _`, strips all universal literals of level `≥ levelOf P u₀` so every
remaining variable in `D_k` strictly precedes `u₀` in `P`. -/
def stepActiveCore (P : Prefix) (cores : List QClause) : QBFResStep → QClause
  | .axiomClause c => c
  | .univRed u₀ idx _ =>
      (cores.getD idx []).filter fun l =>
        !(quantOf P l.var == some .univ && decide (levelOf P u₀ ≤ levelOf P l.var))
  | .resolve pivot iL iR _ =>
      let dL := cores.getD iL []
      let dR := cores.getD iR []
      if !decide (({ var := pivot, sign := true } : QLit) ∈ dL) then dL
      else if !decide (({ var := pivot, sign := false } : QLit) ∈ dR) then dR
      else
        dL.filter (fun l => decide (l ≠ ⟨pivot, true⟩)) ++
        dR.filter (fun l => decide (l ≠ ⟨pivot, false⟩))

/-- Accumulate the sequence of active core clauses `D_0, ..., D_{S-1}` across a `Q-Res` proof. -/
def buildActiveCores (P : Prefix) (steps : List QBFResStep) : List QClause :=
  steps.foldl (fun cores s => cores ++ [stepActiveCore P cores s]) []

/-- Test whether step `k` fires in the Balabanov–Jiang decision list for universal variable `u`. -/
def matchUnivRedRule (P : Prefix) (cores : List QClause) (steps : List QBFResStep)
    (u : Nat) (cur : QAssign) (k : Nat) : Option Bool :=
  match steps[k]? with
  | some (.univRed u₀ idx _) =>
      let dIdx := cores.getD idx []
      let dK := cores.getD k []
      if decide (levelOf P u₀ ≤ levelOf P u) &&
         (decide (({ var := u, sign := true } : QLit) ∈ dIdx) ||
          decide (({ var := u, sign := false } : QLit) ∈ dIdx)) &&
         !QClause.eval dK cur then
        some (if decide (({ var := u, sign := true } : QLit) ∈ dIdx) then false else true)
      else none
  | _ => none

/-- Evaluate universal variable `u`'s extracted decision list over `k = 0 .. S - 1`. -/
def evalQResUnivDecision (P : Prefix) (cores : List QClause) (steps : List QBFResStep)
    (u : Nat) (cur : QAssign) : Bool :=
  match (List.range steps.length).findSome? (matchUnivRedRule P cores steps u cur) with
  | some b => b
  | none => false

/-- Causal prefix runner evaluating `evalQResUnivDecision` from outermost to innermost variable. -/
def runQResStrategyAux (PFull : Prefix) (cores : List QClause) (steps : List QBFResStep) :
    Prefix → QAssign → Nat → QAssign → Bool
  | [], _, _, _ => false
  | (.exist, x) :: rest, cur, targetU, e =>
      runQResStrategyAux PFull cores steps rest (updateAssign cur x (e x)) targetU e
  | (.univ, v) :: rest, cur, targetU, e =>
      let b := evalQResUnivDecision PFull cores steps v cur
      if targetU = v then b
      else runQResStrategyAux PFull cores steps rest (updateAssign cur v b) targetU e

private theorem runQResStrategyAux_congr (PFull : Prefix) (cores : List QClause)
    (steps : List QBFResStep) (P : Prefix) (hnd : (prefixVars P).Nodup)
    (cur : QAssign) {targetU : Nat} (hu : quantOf P targetU = some .univ)
    {e₁ e₂ : QAssign} (he : AgreeBeforeExist P targetU e₁ e₂) :
    runQResStrategyAux PFull cores steps P cur targetU e₁ =
      runQResStrategyAux PFull cores steps P cur targetU e₂ := by
  induction P generalizing cur with
  | nil => cases hu
  | cons hd rest ih =>
      obtain ⟨hw_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      rcases hd with ⟨(_ | _), w⟩
      · have htu_ne : targetU ≠ w := fun heq => by
          subst heq; simp only [quantOf, ↓reduceIte] at hu; cases hu
        have hu_rest : quantOf rest targetU = some .univ := by
          simpa only [quantOf, htu_ne, ↓reduceIte] using hu
        have he_w : e₁ w = e₂ w := by
          apply he w (by simp only [quantOf, ↓reduceIte])
          simp only [levelOf, ↓reduceIte, htu_ne]
          omega
        dsimp only [runQResStrategyAux]
        rw [he_w]
        apply ih hrest_nd (updateAssign cur w (e₂ w)) hu_rest
        intro x hx hlt
        have hxw : x ≠ w := fun heq => hw_nin (heq ▸ mem_vars_of_quantOf_eq_some hx)
        apply he x (by simp only [quantOf, hxw, ↓reduceIte]; exact hx)
        simp only [levelOf, hxw, htu_ne, ↓reduceIte]
        omega
      · dsimp only [runQResStrategyAux]
        by_cases htu_eq : targetU = w
        · simp only [htu_eq, ↓reduceIte]
        · simp only [htu_eq, ↓reduceIte]
          have hu_rest : quantOf rest targetU = some .univ := by
            simpa only [quantOf, htu_eq, ↓reduceIte] using hu
          apply ih hrest_nd _ hu_rest
          intro x hx hlt
          have hxw : x ≠ w := fun heq => hw_nin (heq ▸ mem_vars_of_quantOf_eq_some hx)
          apply he x (by simp only [quantOf, hxw, ↓reduceIte]; exact hx)
          simp only [levelOf, hxw, htu_eq, ↓reduceIte]
          omega

/-- **Balabanov–Jiang / Beyersdorff–Chew–Janota `Q-Res` Strategy Extractor:**
Constructively extracts a causal `UnivStrategy Φ` from any `QResProof Φ`. -/
def extractQResStrategy {Φ : PCNF} (π : QResProof Φ) : UnivStrategy Φ where
  resp u e :=
    let cores := buildActiveCores Φ.qprefix π.steps
    runQResStrategyAux Φ.qprefix cores π.steps Φ.qprefix (fun _ => false) u e
  respects_prefix _u hu _a₁ _a₂ he :=
    runQResStrategyAux_congr Φ.qprefix (buildActiveCores Φ.qprefix π.steps) π.steps
      Φ.qprefix Φ.wf_prefix (fun _ => false) hu he

private theorem findSome?_range'_first {f : Nat → Option Bool} {b : Bool} :
    ∀ (s len m : Nat), s ≤ m → m < s + len →
      (∀ j, s ≤ j → j < m → f j = none) → f m = some b →
      (List.range' s len).findSome? f = some b
  | _, 0, _, _, hlt, _, _ => False.elim (by omega)
  | s, len + 1, m, hs, hlt, hnone, hsome => by
      dsimp only [List.range', List.findSome?]
      by_cases hsm : s = m
      · subst hsm; rw [hsome]
      · rw [hnone s (Nat.le_refl s) (by omega)]
        exact findSome?_range'_first (s + 1) len m (by omega) (by omega)
          (fun j hj1 hj2 => hnone j (by omega) hj2) hsome

private theorem findSome?_range_first {f : Nat → Option Bool} {n m : Nat} {b : Bool}
    (hm : m < n) (hnone : ∀ j < m, f j = none) (hsome : f m = some b) :
    (List.range n).findSome? f = some b := by
  rw [List.range_eq_range']
  exact findSome?_range'_first 0 n m (Nat.zero_le m) (by omega) (fun j _ hj => hnone j hj) hsome

private theorem getD_append_left_of_lt {α : Type} (l₁ l₂ : List α) {k : Nat} (d : α)
    (hk : k < l₁.length) : (l₁ ++ l₂).getD k d = l₁.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private theorem getD_append_singleton_self {α : Type} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem getD_take_of_lt {α : Type} (l : List α) {k m : Nat} (d : α) (hk : k < m) :
    (l.take m).getD k d = l.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]

private def activeCoreEntryInv (Φ : PCNF) (steps : List QBFResStep) (cores : List QClause) : Prop :=
  cores.length = steps.length ∧
  ∀ (k : Nat) (hk : k < steps.length),
    let cK := (steps[k]'hk).clause
    let dK := cores.getD k []
    isNonTaut cK = true ∧
    (∀ l ∈ cK, l.var ∈ prefixVars Φ.qprefix) ∧
    (∀ l ∈ dK, l ∈ cK) ∧
    dK = stepActiveCore Φ.qprefix (cores.take k) (steps[k]'hk) ∧
    (∀ u₀ idx qc, steps[k]'hk = .univRed u₀ idx qc →
      idx < k ∧ quantOf Φ.qprefix u₀ = some .univ ∧
      ∀ l ∈ dK, levelOf Φ.qprefix l.var < levelOf Φ.qprefix u₀)

private theorem buildActiveCores_inv {Φ : PCNF} {steps : List QBFResStep}
    (hv : qbfStepsValid false Φ [] steps = true) :
    activeCoreEntryInv Φ steps (buildActiveCores Φ.qprefix steps) := by
  suffices hfold : ∀ (ss : List QBFResStep) (accSteps : List QBFResStep) (cores : List QClause),
      qbfStepsValid false Φ (accSteps.map QBFResStep.clause) ss = true →
      activeCoreEntryInv Φ accSteps cores →
      activeCoreEntryInv Φ (accSteps ++ ss)
        (ss.foldl (fun cs s => cs ++ [stepActiveCore Φ.qprefix cs s]) cores) by
    simpa only [buildActiveCores, List.nil_append] using
      hfold steps [] [] hv ⟨rfl, fun _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
  intro ss
  induction ss with
  | nil =>
      intro accSteps cores _ hinv
      simpa only [List.append_nil, List.foldl_nil] using hinv
  | cons s ss ih =>
      intro accSteps cores hss ⟨hlen, hk_inv⟩
      simp only [qbfStepsValid, Bool.and_eq_true] at hss
      let dNew := stepActiveCore Φ.qprefix cores s
      let prevCl := accSteps.map QBFResStep.clause
      have hprev_wf : ∀ d ∈ prevCl, isNonTaut d = true ∧ ∀ l ∈ d, l.var ∈ prefixVars Φ.qprefix := by
        intro d hd
        obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hd
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hst
        exact ⟨(hk_inv idx hidx).1, (hk_inv idx hidx).2.1⟩
      have hs_wf := qbfStep_preserves_invariants hprev_wf hss.1
      have hprev_eq : ∀ {idx : Nat} {c₀ : QClause}, prevCl[idx]? = some c₀ →
          ∃ hidx : idx < accSteps.length, (accSteps[idx]'hidx).clause = c₀ := by
        intro idx c₀ hg
        obtain ⟨hlt, hval⟩ := List.getElem?_eq_some_iff.mp hg
        have hidx : idx < accSteps.length := by dsimp only [prevCl] at hlt; rwa [List.length_map] at hlt
        exact ⟨hidx, by simpa only [prevCl, List.getElem_map] using hval⟩
      have hdNew_sub : ∀ l ∈ dNew, l ∈ s.clause := by
        have hsv : s.isValid false Φ prevCl = true := hss.1
        cases s with
        | axiomClause _ => intro _ h; exact h
        | univRed u₀ idx qc =>
            dsimp only [QBFResStep.isValid, QBFResStep.clause, dNew, stepActiveCore] at hsv ⊢
            rcases hget : prevCl[idx]? with _ | c₀ <;> rw [hget] at hsv
            · cases hsv
            · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at hsv
              obtain ⟨⟨⟨⟨hu_u, _⟩, hc₀_sub⟩, _⟩, _⟩ := hsv
              obtain ⟨hidx, hc₀_eq⟩ := hprev_eq hget
              intro l hl
              obtain ⟨hl_in, hl_keep⟩ := List.mem_filter.mp hl
              have hl_c₀ : l ∈ c₀ := hc₀_eq ▸ (hk_inv idx hidx).2.2.1 l hl_in
              have hl_ne_u : l.var ≠ u₀ := fun heq => by
                rw [heq, hu_u] at hl_keep
                simp only [beq_self_eq_true, Nat.le_refl, decide_true, Bool.and_self,
                  Bool.not_true, Bool.false_eq_true] at hl_keep
              exact (hc₀_sub l hl_c₀).elim (fun h => False.elim (hl_ne_u (of_decide_eq_true h))) of_decide_eq_true
        | resolve piv iL iR qc =>
            dsimp only [QBFResStep.isValid, QBFResStep.clause, dNew, stepActiveCore] at hsv ⊢
            rcases hL : prevCl[iL]? with _ | cL <;> rw [hL] at hsv
            · cases hsv
            · rcases hR : prevCl[iR]? with _ | cR <;> rw [hR] at hsv
              · cases hsv
              · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                  decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hsv
                obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hsL⟩, hsR⟩, _⟩, _⟩ := hsv
                obtain ⟨hiL, hcL_eq⟩ := hprev_eq hL
                obtain ⟨hiR, hcR_eq⟩ := hprev_eq hR
                cases hbL : decide (({ var := piv, sign := true } : QLit) ∈ cores.getD iL [])
                · simp only [Bool.not_false, ↓reduceIte]
                  intro l hl
                  exact (hsL l (hcL_eq ▸ (hk_inv iL hiL).2.2.1 l hl)).resolve_left
                    fun heq => of_decide_eq_false hbL (heq ▸ hl)
                · cases hbR : decide (({ var := piv, sign := false } : QLit) ∈ cores.getD iR [])
                  · simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
                    intro l hl
                    exact (hsR l (hcR_eq ▸ (hk_inv iR hiR).2.2.1 l hl)).resolve_left
                      fun heq => of_decide_eq_false hbR (heq ▸ hl)
                  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    intro l hl
                    rcases List.mem_append.mp hl with h1 | h2
                    · obtain ⟨hm, hne⟩ := List.mem_filter.mp h1
                      exact (hsL l (hcL_eq ▸ (hk_inv iL hiL).2.2.1 l hm)).resolve_left (of_decide_eq_true hne)
                    · obtain ⟨hm, hne⟩ := List.mem_filter.mp h2
                      exact (hsR l (hcR_eq ▸ (hk_inv iR hiR).2.2.1 l hm)).resolve_left (of_decide_eq_true hne)
      have hinv' : activeCoreEntryInv Φ (accSteps ++ [s]) (cores ++ [dNew]) := by
        refine ⟨by simp only [List.length_append, List.length_singleton]; omega, fun k hk => ?_⟩
        simp only [List.length_append, List.length_singleton] at hk
        by_cases hlt : k < accSteps.length
        · have hk_c : k < cores.length := by omega
          simp only [List.getElem_append_left hlt, getD_append_left_of_lt _ _ _ hk_c,
            List.take_append_of_le_length (Nat.le_of_lt hk_c)]
          exact hk_inv k hlt
        · have hkeq : k = accSteps.length := by omega
          subst hkeq
          simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
          rw [← hlen, getD_append_singleton_self, List.take_append_of_le_length (Nat.le_refl _),
            List.take_of_length_le (Nat.le_refl _)]
          refine ⟨hs_wf.1, hs_wf.2, hdNew_sub, rfl, fun u₀ idx qc heq => ?_⟩
          subst heq
          have hsv : (QBFResStep.univRed u₀ idx qc).isValid false Φ prevCl = true := hss.1
          dsimp only [QBFResStep.isValid] at hsv
          rcases hget : prevCl[idx]? with _ | c₀ <;> rw [hget] at hsv
          · cases hsv
          · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
              Bool.not_eq_true'] at hsv
            obtain ⟨⟨⟨⟨hu_u, hlev_ex⟩, _⟩, _⟩, _⟩ := hsv
            obtain ⟨hidx, hc₀_eq⟩ := hprev_eq hget
            refine ⟨by omega, hu_u, fun l hl => ?_⟩
            obtain ⟨hl_in, hl_keep⟩ := List.mem_filter.mp hl
            have hl_c₀ : l ∈ c₀ := hc₀_eq ▸ (hk_inv idx hidx).2.2.1 l hl_in
            have hl_memP : l.var ∈ prefixVars Φ.qprefix := (hk_inv idx hidx).2.1 l (hc₀_eq.symm ▸ hl_c₀)
            rcases hql : quantOf Φ.qprefix l.var with _ | (_ | _)
            · exact False.elim ((quantOf_eq_none_iff_not_mem.mp hql) hl_memP)
            · rcases hlev_ex l hl_c₀ with hnot | hok
              · rw [hql] at hnot; cases hnot
              · exact of_decide_eq_true hok
            · rw [hql] at hl_keep
              simp only [beq_self_eq_true, Bool.true_and, Bool.not_eq_true',
                decide_eq_false_iff_not] at hl_keep
              omega
      have hrec := ih (accSteps ++ [s]) (cores ++ [dNew])
        (by simpa only [prevCl, List.map_append, List.map_singleton] using hss.2) hinv'
      simpa only [List.append_assoc, List.singleton_append, List.foldl_cons] using hrec

private theorem findSome?_congr_mem {α β : Type} {l : List α} {f g : α → Option β}
    (hfg : ∀ x ∈ l, f x = g x) : l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons a ls ih =>
      dsimp only [List.findSome?]
      rw [hfg a List.mem_cons_self]
      cases g a with
      | some _ => rfl
      | none => exact ih (fun x hx => hfg x (List.mem_cons_of_mem _ hx))

private theorem runQResStrategyAux_eq_evalDecision {Φ : PCNF} (π : QResProof Φ) (e : QAssign) :
    let cores := buildActiveCores Φ.qprefix π.steps
    let a := (extractQResStrategy π).playAssign e
    ∀ {u : Nat}, quantOf Φ.qprefix u = some .univ →
      a u = evalQResUnivDecision Φ.qprefix cores π.steps u a := by
  intro cores a
  have hinv := buildActiveCores_inv π.valid
  suffices haux : ∀ (P₁ P₂ : Prefix) (heq : Φ.qprefix = P₁ ++ P₂) (cur : QAssign)
      (hcur : ∀ w ∈ prefixVars P₁, cur w = a w)
      (htrace : ∀ v ∈ prefixVars P₂, quantOf Φ.qprefix v = some .univ →
        runQResStrategyAux Φ.qprefix cores π.steps P₂ cur v e = (extractQResStrategy π).resp v e),
      ∀ v ∈ prefixVars P₂, quantOf Φ.qprefix v = some .univ →
        a v = evalQResUnivDecision Φ.qprefix cores π.steps v a by
    intro u hu
    exact haux [] Φ.qprefix rfl (fun _ => false) (fun _ h => by cases h)
      (fun _ _ _ => rfl) u (mem_vars_of_quantOf_eq_some hu) hu
  intro P₁ P₂
  induction P₂ generalizing P₁ with
  | nil => intro _ _ _ _ _ hv; cases hv
  | cons hd rest ih =>
      intro heq cur hcur htrace
      have hnd_split : (prefixVars P₁ ++ prefixVars (hd :: rest)).Nodup := by
        have hnd := Φ.wf_prefix; rw [heq] at hnd
        simpa only [prefixVars, List.map_append] using hnd
      have hw_not_P₁ : hd.2 ∉ prefixVars P₁ := fun hm =>
        (List.nodup_append.mp hnd_split).2.2 hd.2 hm hd.2 List.mem_cons_self rfl
      have hw_not_rest : hd.2 ∉ prefixVars rest :=
        (List.nodup_cons.mp (List.nodup_append.mp hnd_split).2.1).1
      have hsplit : P₁ ++ hd :: rest = (P₁ ++ [hd]) ++ rest := by
        simp only [List.append_assoc, List.singleton_append]
      rcases hd with ⟨(_ | _), w⟩
      · dsimp only at hw_not_P₁ hw_not_rest
        have hqw : quantOf Φ.qprefix w = some .exist := by
          rw [heq, quantOf_append_right hw_not_P₁]; simp only [quantOf, ↓reduceIte]
        have haw : a w = e w := by
          dsimp only [a, UnivStrategy.playAssign]; rw [hqw]; rfl
        have hcur' : ∀ z ∈ prefixVars (P₁ ++ [(Quant.exist, w)]), updateAssign cur w (e w) z = a z := by
          intro z hz
          rcases mem_prefixVars_append hz with hz1 | hz2
          · rw [updateAssign_ne _ (fun (h : z = w) => hw_not_P₁ (h ▸ hz1))]; exact hcur z hz1
          · have hzw : z = w := by simpa only [prefixVars, List.map_singleton, List.mem_singleton] using hz2
            subst hzw; rw [updateAssign_self, haw]
        intro v hv hqv
        have hvw : v ≠ w := fun h => by rw [h, hqw] at hqv; cases hqv
        exact ih (P₁ ++ [(Quant.exist, w)]) (heq.trans hsplit) (updateAssign cur w (e w)) hcur'
          (fun u hu hqu => htrace u (List.mem_cons_of_mem _ hu) hqu)
          v ((List.mem_cons.mp hv).resolve_left hvw) hqv
      · dsimp only at hw_not_P₁ hw_not_rest
        have hqw : quantOf Φ.qprefix w = some .univ := by
          rw [heq, quantOf_append_right hw_not_P₁]; simp only [quantOf, ↓reduceIte]
        let b := evalQResUnivDecision Φ.qprefix cores π.steps w cur
        have haw : a w = b := by
          dsimp only [a, UnivStrategy.playAssign]
          rw [hqw]; simp only [beq_self_eq_true, ↓reduceIte]
          have ht := htrace w List.mem_cons_self hqw
          dsimp only [runQResStrategyAux] at ht
          simpa only [↓reduceIte] using ht.symm
        have hb_eq : b = evalQResUnivDecision Φ.qprefix cores π.steps w a := by
          dsimp only [b, evalQResUnivDecision]
          have hfind : (List.range π.steps.length).findSome? (matchUnivRedRule Φ.qprefix cores π.steps w cur) =
              (List.range π.steps.length).findSome? (matchUnivRedRule Φ.qprefix cores π.steps w a) := by
            refine findSome?_congr_mem (l := List.range π.steps.length) fun k hk => ?_
            have hk_lt : k < π.steps.length := List.mem_range.mp hk
            dsimp only [matchUnivRedRule]
            rw [List.getElem?_eq_getElem hk_lt]
            cases hsk : π.steps[k]'hk_lt with
            | axiomClause _ => rfl
            | resolve _ _ _ _ => rfl
            | univRed u₀ idx qc =>
                dsimp only
                by_cases hlev_uw : levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix w
                · have heval_eq : QClause.eval (cores.getD k []) cur = QClause.eval (cores.getD k []) a := by
                    apply QClause.eval_congr
                    intro l hl
                    have hlev_l := ((hinv.2 k hk_lt).2.2.2.2 u₀ idx qc hsk).2.2 l hl
                    have hlt_w : levelOf Φ.qprefix l.var < levelOf Φ.qprefix w :=
                      Nat.lt_of_lt_of_le hlev_l hlev_uw
                    have hlw_P₁ : l.var ∈ prefixVars P₁ := by
                      by_cases hm : l.var ∈ prefixVars P₁
                      · exact hm
                      · have hge : P₁.length ≤ levelOf Φ.qprefix l.var := by
                          rw [heq, levelOf_append_right hm]; omega
                        have hw_len : levelOf Φ.qprefix w = P₁.length := by
                          rw [heq, levelOf_append_right hw_not_P₁]
                          simp only [levelOf, ↓reduceIte, Nat.add_zero]
                        omega
                    exact hcur l.var hlw_P₁
                  rw [heval_eq]
                · simp only [decide_eq_false hlev_uw, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [hfind]
        intro v hv hqv
        by_cases hvw : v = w
        · subst hvw; exact haw.trans hb_eq
        · have hcur' : ∀ z ∈ prefixVars (P₁ ++ [(Quant.univ, w)]), updateAssign cur w b z = a z := by
            intro z hz
            rcases mem_prefixVars_append hz with hz1 | hz2
            · rw [updateAssign_ne _ (fun (h : z = w) => hw_not_P₁ (h ▸ hz1))]; exact hcur z hz1
            · have hzw : z = w := by simpa only [prefixVars, List.map_singleton, List.mem_singleton] using hz2
              subst hzw; rw [updateAssign_self, haw]
          refine ih (P₁ ++ [(Quant.univ, w)]) (heq.trans hsplit) (updateAssign cur w b) hcur' ?_
            v ((List.mem_cons.mp hv).resolve_left hvw) hqv
          intro u hu hqu
          have huw : u ≠ w := fun h => hw_not_rest (h ▸ hu)
          have ht := htrace u (List.mem_cons_of_mem _ hu) hqu
          dsimp only [runQResStrategyAux] at ht
          simpa only [huw, ↓reduceIte] using ht

/-- **Balabanov–Jiang / Beyersdorff–Chew–Janota `Q-Res` Strategy Extraction Correctness (`[propext, Quot.sound]`):**
For every `Q-Res` refutation `π : QResProof Φ`, the constructively extracted strategy
`extractQResStrategy π` is a winning universal countermodel strategy (`(extractQResStrategy π).falsifies`). -/
theorem qres_extracts_winning_strategy {Φ : PCNF} (π : QResProof Φ) :
    (extractQResStrategy π).falsifies := by
  intro e
  let cores := buildActiveCores Φ.qprefix π.steps
  let a := (extractQResStrategy π).playAssign e
  have hinv := buildActiveCores_inv π.valid
  have hdec : ∀ {u : Nat}, quantOf Φ.qprefix u = some .univ →
      a u = evalQResUnivDecision Φ.qprefix cores π.steps u a :=
    runQResStrategyAux_eq_evalDecision π e
  cases hmat : evalMatrix Φ.matrix a with
  | false => rfl
  | true =>
      exfalso
      have hS_pos : 0 < π.steps.length := π.one_le_size
      have hlast_idx : π.steps.length - 1 < π.steps.length := by omega
      have hlast_cl : (π.steps[π.steps.length - 1]'hlast_idx).clause = [] := by
        have hgl := π.last_nil; rwa [List.getLast_eq_getElem π.nonempty] at hgl
      have hlast_core : cores.getD (π.steps.length - 1) [] = [] := by
        have hsub := (hinv.2 _ hlast_idx).2.2.1
        rw [hlast_cl] at hsub
        cases hc : cores.getD (π.steps.length - 1) [] with
        | nil => rfl
        | cons l _ => cases hsub l (hc ▸ List.mem_cons_self)
      let p : Nat → Bool := fun k => !QClause.eval (cores.getD k []) a
      have hp_last : p (π.steps.length - 1) = true := by
        simp only [p, hlast_core, QClause.eval, List.any_nil, Bool.not_false]
      obtain ⟨m, hm_le, hpm, hmin⟩ := exists_min_true p (π.steps.length - 1) hp_last
      have hm_lt : m < π.steps.length := by omega
      have hdM_false : QClause.eval (cores.getD m []) a = false := by
        dsimp only [p] at hpm; simpa only [Bool.not_eq_true'] using hpm
      have hprev_true : ∀ j < m, QClause.eval (cores.getD j []) a = true := by
        intro j hj; have hpj := hmin j hj; dsimp only [p] at hpj; simpa only [Bool.not_eq_false'] using hpj
      have hsplit_steps : π.steps = π.steps.take m ++ (π.steps[m]'hm_lt) :: π.steps.drop (m + 1) := by
        have h1 := (List.take_append_drop m π.steps).symm
        rwa [List.drop_eq_getElem_cons hm_lt] at h1
      let prevCl := (π.steps.take m).map QBFResStep.clause
      have hvalid_m : (π.steps[m]'hm_lt).isValid false Φ prevCl = true := by
        have hv := π.valid
        rw [hsplit_steps, qbfStepsValid_append] at hv
        simp only [List.nil_append, qbfStepsValid, Bool.and_eq_true] at hv
        exact hv.2.1
      have hcore_m : cores.getD m [] = stepActiveCore Φ.qprefix (cores.take m) (π.steps[m]'hm_lt) :=
        (hinv.2 m hm_lt).2.2.2.1
      cases hsm : π.steps[m]'hm_lt with
      | axiomClause qc =>
          rw [hsm] at hvalid_m hcore_m
          dsimp only [QBFResStep.isValid, stepActiveCore] at hvalid_m hcore_m
          obtain ⟨hmem, _⟩ := Bool.and_eq_true_iff.mp hvalid_m
          have htrue := (evalMatrix_eq_true_iff Φ.matrix a).mp hmat qc (of_decide_eq_true hmem)
          rw [hcore_m, htrue] at hdM_false; cases hdM_false
      | resolve piv iL iR qc =>
          rw [hsm] at hvalid_m hcore_m
          dsimp only [QBFResStep.isValid, stepActiveCore] at hvalid_m hcore_m
          rcases hL : prevCl[iL]? with _ | cL <;> rw [hL] at hvalid_m
          · cases hvalid_m
          · rcases hR : prevCl[iR]? with _ | cR <;> rw [hR] at hvalid_m
            · cases hvalid_m
            · have hiL : iL < m := by
                obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hL
                dsimp only [prevCl] at hlt
                rwa [List.length_map, List.length_take_of_le (by omega)] at hlt
              have hiR : iR < m := by
                obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hR
                dsimp only [prevCl] at hlt
                rwa [List.length_map, List.length_take_of_le (by omega)] at hlt
              rw [getD_take_of_lt _ _ hiL, getD_take_of_lt _ _ hiR] at hcore_m
              have hevL := hprev_true iL hiL
              have hevR := hprev_true iR hiR
              cases hbL : decide (({ var := piv, sign := true } : QLit) ∈ cores.getD iL [])
              · simp only [hbL, Bool.not_false, ↓reduceIte] at hcore_m
                rw [hcore_m, hevL] at hdM_false; cases hdM_false
              · cases hbR : decide (({ var := piv, sign := false } : QLit) ∈ cores.getD iR [])
                · simp only [hbL, hbR, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hcore_m
                  rw [hcore_m, hevR] at hdM_false; cases hdM_false
                · simp only [hbL, hbR, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcore_m
                  have hev_res : QClause.eval (cores.getD m []) a = true := by
                    rw [hcore_m]
                    cases hpiv : a piv with
                    | false =>
                        obtain ⟨l, hl, hle⟩ := (QClause.eval_eq_true_iff _ a).mp hevL
                        have hne : l ≠ ⟨piv, true⟩ := fun h => by
                          subst h; simp only [QLit.eval, hpiv] at hle; cases hle
                        exact (QClause.eval_eq_true_iff _ a).mpr
                          ⟨l, List.mem_append_left _ (List.mem_filter.mpr ⟨hl, decide_eq_true hne⟩), hle⟩
                    | true =>
                        obtain ⟨l, hl, hle⟩ := (QClause.eval_eq_true_iff _ a).mp hevR
                        have hne : l ≠ ⟨piv, false⟩ := fun h => by
                          subst h; simp only [QLit.eval, hpiv] at hle; cases hle
                        exact (QClause.eval_eq_true_iff _ a).mpr
                          ⟨l, List.mem_append_right _ (List.mem_filter.mpr ⟨hl, decide_eq_true hne⟩), hle⟩
                  rw [hev_res] at hdM_false; cases hdM_false
      | univRed u₀ idx qc =>
          obtain ⟨hidx_lt, _, _⟩ := (hinv.2 m hm_lt).2.2.2.2 u₀ idx qc hsm
          rw [hsm] at hcore_m
          dsimp only [stepActiveCore] at hcore_m
          rw [getD_take_of_lt _ _ hidx_lt] at hcore_m
          obtain ⟨l, hl_idx, hl_ev⟩ := (QClause.eval_eq_true_iff _ a).mp (hprev_true idx hidx_lt)
          have hl_not_dM : l ∉ cores.getD m [] := fun hm_in => by
            have ht := (QClause.eval_eq_true_iff _ a).mpr ⟨l, hm_in, hl_ev⟩
            rw [ht] at hdM_false; cases hdM_false
          have hfilt_false : (quantOf Φ.qprefix l.var == some .univ &&
              decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l.var)) = true := by
            cases hb : (quantOf Φ.qprefix l.var == some .univ &&
                decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l.var))
            · exfalso; apply hl_not_dM; rw [hcore_m]
              exact List.mem_filter.mpr ⟨hl_idx, by simp only [hb, Bool.not_false]⟩
            · rfl
          obtain ⟨hl_univ_b, hlev_b⟩ := Bool.and_eq_true_iff.mp hfilt_false
          have hl_univ : quantOf Φ.qprefix l.var = some .univ := beq_iff_eq.mp hl_univ_b
          let v := l.var
          let bPick : Bool :=
            if decide (({ var := v, sign := true } : QLit) ∈ cores.getD idx []) then false else true
          have hnone_before : ∀ j < m, matchUnivRedRule Φ.qprefix cores π.steps v a j = none := by
            intro j hj
            dsimp only [matchUnivRedRule]
            rcases hstj : π.steps[j]? with _ | sj
            · rfl
            · cases sj with
              | axiomClause _ => rfl
              | resolve _ _ _ _ => rfl
              | univRed _ _ _ =>
                  dsimp only
                  rw [hprev_true j hj]
                  simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          have hsome_m : matchUnivRedRule Φ.qprefix cores π.steps v a m = some bPick := by
            dsimp only [matchUnivRedRule]
            rw [List.getElem?_eq_getElem hm_lt, hsm]
            dsimp only
            rw [hdM_false]
            have hhas_v : (decide (({ var := v, sign := true } : QLit) ∈ cores.getD idx []) ||
                decide (({ var := v, sign := false } : QLit) ∈ cores.getD idx [])) = true := by
              rcases l with ⟨lv, ls⟩
              dsimp only [v]
              cases ls
              · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true hl_idx))
              · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true hl_idx))
            dsimp only [v] at hhas_v
            dsimp only [v, bPick]
            simp only [hlev_b, hhas_v, Bool.not_false, Bool.and_true, ↓reduceIte]
          have hav : a v = bPick := by
            rw [hdec hl_univ]
            dsimp only [evalQResUnivDecision]
            rw [findSome?_range_first hm_lt hnone_before hsome_m]
          have hdIdx_nt : isNonTaut (cores.getD idx []) = true :=
            isNonTaut_of_subset (hinv.2 idx (by omega)).2.2.1 (hinv.2 idx (by omega)).1
          dsimp only [QLit.eval] at hl_ev
          have hav_sign : a v = l.sign := beq_iff_eq.mp hl_ev
          dsimp only [bPick] at hav
          rcases l with ⟨lv, ls⟩
          dsimp only [v] at hav hav_sign
          cases ls
          · have hnot_pos : ({ var := lv, sign := true } : QLit) ∉ cores.getD idx [] :=
              fun hpos => nonTaut_no_complementary hdIdx_nt hpos hl_idx
            simp only [decide_eq_false hnot_pos, Bool.false_eq_true, ↓reduceIte] at hav
            rw [hav] at hav_sign; cases hav_sign
          · simp only [decide_eq_true hl_idx, ↓reduceIte] at hav
            rw [hav] at hav_sign; cases hav_sign

/-! ### `DecisionList` & `StrategyDT` Extraction (`qres_extracts_poly_strategy`, `forallExpRes_extracts_dt_strategy`) -/

/-- Conjunction-guarded decision list over `n` Boolean inputs: evaluates `(conj, outBit) ∈ rules`
in order, returning `outBit` for the first satisfied conjunction, or `defaultOut` if none match. -/
structure DecisionList (n : Nat) where
  rules : List (List (Fin n × Bool) × Bool)
  defaultOut : Bool
  deriving DecidableEq, Repr

/-- Evaluate conjunction `conj` of `(var, sign)` literals on input word `x`. -/
def evalRuleConj {n : Nat} (conj : List (Fin n × Bool)) (x : OracleCircuit.Word) : Bool :=
  conj.all fun p => OracleCircuit.lookup x p.1.val == p.2

/-- Evaluate `dl : DecisionList n` on input word `x`. -/
def DecisionList.eval {n : Nat} (dl : DecisionList n) (x : OracleCircuit.Word) : Bool :=
  match dl.rules.find? (fun r => evalRuleConj r.1 x) with
  | some (_, outBit) => outBit
  | none => dl.defaultOut

/-- Build the `k`-th decision-list rule extracted for outermost universal variable `zVar` after
`n` outer existential variables `0 .. n - 1`. -/
def mkQResDLRule (n zVar : Nat) (P : Prefix) (cores : List QClause)
    (steps : List QBFResStep) (k : Nat) : Option (List (Fin n × Bool) × Bool) :=
  match steps[k]? with
  | some (.univRed u₀ idx _) =>
      let dIdx := cores.getD idx []
      let dK := cores.getD k []
      if decide (levelOf P u₀ ≤ levelOf P zVar) &&
         (decide (({ var := zVar, sign := true } : QLit) ∈ dIdx) ||
          decide (({ var := zVar, sign := false } : QLit) ∈ dIdx)) then
        some (dK.filterMap (fun l => if h : l.var < n then some (⟨l.var, h⟩, !l.sign) else none),
          if decide (({ var := zVar, sign := true } : QLit) ∈ dIdx) then false else true)
      else none
  | _ => none

/-- Extract an explicit `DecisionList n` of `≤ π.size` rules computing `zVar`'s response in
`extractQResStrategy π` on any prefix starting with `∃ 0 .. n - 1 ∀ zVar`. -/
def extractQResDecisionList (n zVar : Nat) {Φ : PCNF} (π : QResProof Φ) : DecisionList n where
  rules := (List.range π.steps.length).filterMap
    (mkQResDLRule n zVar Φ.qprefix (buildActiveCores Φ.qprefix π.steps) π.steps)
  defaultOut := false

private theorem find?_filterMap_rule {n : Nat} (ks : List Nat)
    (mkR : Nat → Option (List (Fin n × Bool) × Bool)) (x : OracleCircuit.Word) :
    (match (ks.filterMap mkR).find? (fun r => evalRuleConj r.1 x) with
      | some (_, b) => b | none => false) =
    (match ks.findSome? (fun k => match mkR k with
        | some (conj, b) => if evalRuleConj conj x then some b else none
        | none => none) with
      | some b => b | none => false) := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
      dsimp only [List.filterMap, List.findSome?]
      cases hmk : mkR k with
      | none => exact ih
      | some rb =>
          rcases rb with ⟨conj, b⟩
          dsimp only [List.find?]
          cases hc : evalRuleConj conj x
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
          · simp only [↓reduceIte]

private theorem evalRuleConj_filterMap_eq_not_eval {n : Nat} {d : QClause}
    (hd : ∀ l ∈ d, l.var < n) {cur : QAssign} {x : OracleCircuit.Word}
    (hcur : ∀ i < n, cur i = OracleCircuit.lookup x i) :
    evalRuleConj (d.filterMap fun l => if h : l.var < n then some (⟨l.var, h⟩, !l.sign) else none) x =
      !QClause.eval d cur := by
  induction d with
  | nil => rfl
  | cons l ls ih =>
      have hl : l.var < n := hd l List.mem_cons_self
      have hrec := ih (fun l' hl' => hd l' (List.mem_cons_of_mem _ hl'))
      dsimp only [List.filterMap]
      simp only [hl, ↓reduceDIte]
      dsimp only [evalRuleConj, QClause.eval, List.all, List.any, QLit.eval] at hrec ⊢
      rw [hcur l.var hl, hrec]
      cases OracleCircuit.lookup x l.var <;> cases l.sign <;> rfl

/-- **Constructive Linear-Size `DecisionList` Strategy Extraction for `Q-Res` (`[propext, Quot.sound]`):**
From any `π : QResProof Φ` of size `S = π.size`:
1. `extractQResStrategy π` is a winning countermodel strategy (`(extractQResStrategy π).falsifies`), and
2. Whenever `Φ.qprefix = embedExistentialPrefix n ++ (.univ, zVar) :: rest`, `extractQResDecisionList n zVar π`
   has at most `π.size` conjunction rules and agrees identically with `(extractQResStrategy π).resp zVar`
   on every input word `x` and existential assignment `e` matching `x` on `0 .. n - 1`. -/
theorem qres_extracts_poly_strategy {Φ : PCNF} (π : QResProof Φ) :
    (extractQResStrategy π).falsifies ∧
    ∀ (n zVar : Nat) (rest : Prefix),
      Φ.qprefix = embedExistentialPrefix n ++ (.univ, zVar) :: rest →
      (extractQResDecisionList n zVar π).rules.length ≤ π.size ∧
      ∀ (x : OracleCircuit.Word) (e : QAssign),
        (∀ i < n, e i = OracleCircuit.lookup x i) →
        (extractQResStrategy π).resp zVar e = (extractQResDecisionList n zVar π).eval x := by
  refine ⟨qres_extracts_winning_strategy π, fun n zVar rest hpre => ?_⟩
  refine ⟨(List.length_filterMap_le _ _).trans (by simp [QResProof.size]), fun x e hxe => ?_⟩
  let cores := buildActiveCores Φ.qprefix π.steps
  have hinv := buildActiveCores_inv π.valid
  -- Step `runQResStrategyAux` across `embedExistentialPrefix n` to `(.univ, zVar) :: rest`.
  let initCur := (List.range n).foldl (fun c i => updateAssign c i (e i)) (fun _ => false)
  have hwalk : ∀ (m : Nat) (tail : Prefix) (c₀ : QAssign),
      runQResStrategyAux Φ.qprefix cores π.steps (embedExistentialPrefix m ++ tail) c₀ zVar e =
        runQResStrategyAux Φ.qprefix cores π.steps tail
          ((List.range m).foldl (fun c i => updateAssign c i (e i)) c₀) zVar e := by
    intro m; induction m with
    | zero => intro tail c₀; simp [embedExistentialPrefix]
    | succ m ih =>
        intro tail c₀
        have hexp : embedExistentialPrefix (m + 1) ++ tail =
            embedExistentialPrefix m ++ ((.exist, m) :: tail) := by
          simp only [embedExistentialPrefix, List.range_succ, List.map_append, List.map_singleton,
            List.append_assoc, List.singleton_append]
        rw [hexp, ih]
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, runQResStrategyAux]
  have hresp : (extractQResStrategy π).resp zVar e =
      evalQResUnivDecision Φ.qprefix cores π.steps zVar initCur := by
    dsimp only [extractQResStrategy]
    conv => lhs; arg 4; rw [hpre]
    rw [hwalk]
    dsimp only [runQResStrategyAux]
    simp only [↓reduceIte, cores, initCur]
  have hinit_eq : ∀ i < n, initCur i = OracleCircuit.lookup x i := by
    suffices h : ∀ (m : Nat) (c₀ : QAssign) (i : Nat), i < m →
        ((List.range m).foldl (fun c j => updateAssign c j (e j)) c₀) i = e i by
      intro i hi; exact (h n (fun _ => false) i hi).trans (hxe i hi)
    intro m; induction m with
    | zero => intro _ _ hi; exact False.elim (Nat.not_lt_zero _ hi)
    | succ m ih =>
        intro c₀ i hi
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        by_cases him : i = m
        · subst him; exact updateAssign_self _ _ _
        · rw [updateAssign_ne _ him]; exact ih c₀ i (by omega)
  have hz_not_n : zVar ∉ prefixVars (embedExistentialPrefix n) := by
    have hnd := Φ.wf_prefix; rw [hpre] at hnd
    have hnd' : (prefixVars (embedExistentialPrefix n) ++ prefixVars ((.univ, zVar) :: rest)).Nodup := by
      simpa only [prefixVars, List.map_append] using hnd
    exact fun hm => (List.nodup_append.mp hnd').2.2 zVar hm zVar List.mem_cons_self rfl
  have hz_lev : levelOf Φ.qprefix zVar = n := by
    rw [hpre, levelOf_append_right hz_not_n]
    simp only [embedExistentialPrefix, List.length_map, List.length_range, levelOf, ↓reduceIte, Nat.add_zero]
  rw [hresp]
  dsimp only [DecisionList.eval, extractQResDecisionList]
  rw [find?_filterMap_rule]
  dsimp only [evalQResUnivDecision]
  have hfind : (List.range π.steps.length).findSome? (matchUnivRedRule Φ.qprefix cores π.steps zVar initCur) =
      (List.range π.steps.length).findSome? (fun k =>
        match mkQResDLRule n zVar Φ.qprefix cores π.steps k with
        | some (conj, b) => if evalRuleConj conj x then some b else none
        | none => none) := by
    refine findSome?_congr_mem fun k hk => ?_
    have hk_lt : k < π.steps.length := List.mem_range.mp hk
    dsimp only [matchUnivRedRule, mkQResDLRule]
    rw [List.getElem?_eq_getElem hk_lt]
    cases hsk : π.steps[k]'hk_lt with
    | axiomClause _ | resolve _ _ _ _ => rfl
    | univRed u₀ idx qc =>
        dsimp only
        by_cases hcond : (decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix zVar) &&
            (decide (({ var := zVar, sign := true } : QLit) ∈ cores.getD idx []) ||
             decide (({ var := zVar, sign := false } : QLit) ∈ cores.getD idx []))) = true
        · simp only [hcond, Bool.true_and, ↓reduceIte]
          have hlev_uz : levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix zVar :=
            of_decide_eq_true (Bool.and_eq_true_iff.mp hcond).1
          have hd_lt : ∀ l ∈ cores.getD k [], l.var < n := by
            intro l hl
            have hlt_z : levelOf Φ.qprefix l.var < n := by
              have h1 := ((hinv.2 k hk_lt).2.2.2.2 u₀ idx qc hsk).2.2 l hl
              omega
            by_cases hlt : l.var < n
            · exact hlt
            · have hnin : l.var ∉ prefixVars (embedExistentialPrefix n) := by
                rw [prefixVars_embedExistentialPrefix]; intro hm; exact hlt (List.mem_range.mp hm)
              have hge : n ≤ levelOf Φ.qprefix l.var := by
                rw [hpre, levelOf_append_right hnin]
                simp only [embedExistentialPrefix, List.length_map, List.length_range]; omega
              omega
          rw [evalRuleConj_filterMap_eq_not_eval hd_lt hinit_eq]
        · have hcf : (decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix zVar) &&
              (decide (({ var := zVar, sign := true } : QLit) ∈ cores.getD idx []) ||
               decide (({ var := zVar, sign := false } : QLit) ∈ cores.getD idx []))) = false :=
            Bool.eq_false_iff.mpr hcond
          simp only [hcf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [hfind]

/-- Decision tree querying existential variables `xVar : Nat` and returning a universal
assignment table `uMap : List (Nat × Bool)` at each leaf. -/
inductive StrategyDT where
  | leaf (uMap : List (Nat × Bool))
  | branch (xVar : Nat) (onFalse onTrue : StrategyDT)
  deriving DecidableEq, Repr

/-- Number of leaves in a `StrategyDT`. -/
def StrategyDT.leaves : StrategyDT → Nat
  | .leaf _ => 1
  | .branch _ tF tT => tF.leaves + tT.leaves

/-- Follow existential assignment `e` (guarded to existential variables of `P`) to a leaf `uMap`. -/
def StrategyDT.reachLeaf (P : Prefix) : StrategyDT → QAssign → List (Nat × Bool)
  | .leaf uMap, _ => uMap
  | .branch xVar tF tT, e =>
      if (if quantOf P xVar == some .exist then e xVar else false) then
        tT.reachLeaf P e
      else
        tF.reachLeaf P e

/-- Evaluate universal variable `u`'s bit under `dt : StrategyDT` and existential assignment `e`. -/
def StrategyDT.eval (P : Prefix) (dt : StrategyDT) (e : QAssign) (u : Nat) : Bool :=
  lookupUAssign (dt.reachLeaf P e) u

/-- Predicate stating that `Φ` has `Π_2` quantifier structure (`∃ X ∀ U`: every existential
variable in `Φ.qprefix` precedes every universal variable in `Φ.qprefix`). -/
def IsPi2PCNF (Φ : PCNF) : Prop :=
  ∀ x u : Nat, quantOf Φ.qprefix x = some .exist → quantOf Φ.qprefix u = some .univ →
    levelOf Φ.qprefix x < levelOf Φ.qprefix u

/-- Extract a `StrategyDT` directly from the binary resolution tree of a `TreeForallExpResProof Φ`. -/
def extractTreeForallExpDT {Φ : PCNF} (π : TreeForallExpResProof Φ) : StrategyDT :=
  let rec go : TreeResTree π.annVars.length → StrategyDT
    | .leaf ec =>
        .leaf (((π.instantiations.find? fun p => expandAxiom Φ π.annVars p == some ec).map Prod.snd).getD [])
    | .resolve v _ tL tR => .branch (π.annVars[v.val]).var (go tL) (go tR)
  go π.tree

/-- Extract at most `π.size` matrix-clause instantiations `(c, uMap)` supporting every
`.axiomClause` step in `π.dagProof`. -/
def extractActiveInstantiations {Φ : PCNF} (π : ForallExpResProof Φ) :
    List (QClause × List (Nat × Bool)) :=
  π.dagProof.steps.filterMap fun
    | .axiomClause ec => π.instantiations.find? (fun p => expandAxiom Φ π.annVars p == some ec)
    | _ => none

/-- `extractActiveInstantiations π` has length `≤ π.size` and keeps `π.dagProof` valid over
`expandedCNF Φ π.annVars (extractActiveInstantiations π)`. -/
theorem forallExpRes_active_instantiations_valid {Φ : PCNF} (π : ForallExpResProof Φ) :
    (extractActiveInstantiations π).length ≤ π.size ∧
    (∀ p ∈ extractActiveInstantiations π, p ∈ π.instantiations) ∧
    dagStepsValid (expandedCNF Φ π.annVars (extractActiveInstantiations π)) [] π.dagProof.steps = true := by
  refine ⟨List.length_filterMap_le _ _, fun p hp => ?_, ?_⟩
  · obtain ⟨s, _, hs⟩ := List.mem_filterMap.mp hp
    cases s with
    | weaken _ _ | resolve _ _ _ _ => cases hs
    | axiomClause ec => exact List.mem_of_find?_eq_some hs
  · suffices h : ∀ (ss : List (DAGResStep π.annVars.length))
        (prev : List (PigeonholeTreeResolution.Clause π.annVars.length)),
        (∀ s ∈ ss, s ∈ π.dagProof.steps) →
        dagStepsValid (expandedCNF Φ π.annVars π.instantiations) prev ss = true →
        dagStepsValid (expandedCNF Φ π.annVars (extractActiveInstantiations π)) prev ss = true from
      h π.dagProof.steps [] (fun _ hs => hs) π.dagProof.valid
    intro ss; induction ss with
    | nil => intro _ _ _; rfl
    | cons s ss ih =>
        intro prev hmem hv
        simp only [dagStepsValid, Bool.and_eq_true] at hv ⊢
        refine ⟨?_, ih _ (fun s' hs' => hmem s' (List.mem_cons_of_mem _ hs')) hv.2⟩
        cases s with
        | weaken _ _ | resolve _ _ _ _ => exact hv.1
        | axiomClause ec =>
            dsimp only [DAGResStep.isValid] at hv ⊢
            obtain ⟨p₀, hp₀_in, hp₀_eq⟩ := List.mem_filterMap.mp (of_decide_eq_true hv.1)
            have hex : ∃ p ∈ π.instantiations, (expandAxiom Φ π.annVars p == some ec) = true :=
              ⟨p₀, hp₀_in, beq_iff_eq.mpr hp₀_eq⟩
            rcases hf : π.instantiations.find? (fun p => expandAxiom Φ π.annVars p == some ec) with _ | pFound
            · exact False.elim ((List.find?_eq_none.mp hf) p₀ hp₀_in (beq_iff_eq.mpr hp₀_eq))
            · have hpF_act : pFound ∈ extractActiveInstantiations π :=
                List.mem_filterMap.mpr ⟨.axiomClause ec, hmem _ List.mem_cons_self, hf⟩
              have hpF_exp : expandAxiom Φ π.annVars pFound = some ec :=
                beq_iff_eq.mp (List.find?_some (p := fun p => expandAxiom Φ π.annVars p == some ec) hf)
              exact decide_eq_true (List.mem_filterMap.mpr ⟨pFound, hpF_act, hpF_exp⟩)

private theorem expandExistLits_false_imp_qlit_false {Φ : PCNF} {annVars : List AnnVar}
    {c : QClause} {uMap : List (Nat × Bool)} {ec : PigeonholeTreeResolution.Clause annVars.length}
    (hexp : expandExistLits Φ.qprefix annVars c uMap = some ec)
    {e : QAssign}
    (hec_f : PigeonholeTreeResolution.Clause.eval ec (fun k =>
      if quantOf Φ.qprefix (annVars[k.val]).var == some .exist
      then e (annVars[k.val]).var else false) = false) :
    ∀ l ∈ c, quantOf Φ.qprefix l.var = some .exist → l.eval e = false := by
  intro l hl hql
  cases hle : l.eval e with
  | false => rfl
  | true =>
      have htrue : PigeonholeTreeResolution.Clause.eval ec (fun k =>
          if quantOf Φ.qprefix (annVars[k.val]).var == some .exist
          then e (annVars[k.val]).var else false) = true := by
        refine expandExistLits_eval_true Φ.wf_prefix hexp hl hql fun k hk => ?_
        have hvar : (annVars[k.val]).var = l.var := congrArg AnnVar.var hk
        simp only [hvar, hql, beq_self_eq_true, ↓reduceIte]
        exact hle
      rw [htrue] at hec_f; cases hec_f

private theorem clause_false_of_pi2_uMap {Φ : PCNF} {c : QClause} {uMap : List (Nat × Bool)}
    {S : UnivStrategy Φ} {e : QAssign}
    (hc_in : c ∈ Φ.matrix) (huf : univLitsFalsified Φ.qprefix c uMap = true)
    (hex_f : ∀ l ∈ c, quantOf Φ.qprefix l.var = some .exist → l.eval e = false)
    (hresp : ∀ u : Nat, quantOf Φ.qprefix u = some .univ → S.resp u e = lookupUAssign uMap u) :
    evalMatrix Φ.matrix (S.playAssign e) = false := by
  refine (evalMatrix_eq_false_iff Φ.matrix _).mpr ⟨c, hc_in, (QClause.eval_eq_false_iff c _).mpr fun l hl => ?_⟩
  have hl_mem := Φ.wf_matrix c hc_in l hl
  dsimp only [QLit.eval, UnivStrategy.playAssign]
  rcases hql : quantOf Φ.qprefix l.var with _ | (_ | _)
  · exact False.elim ((quantOf_eq_none_iff_not_mem.mp hql) hl_mem)
  · simp only [show (some Quant.exist == some Quant.univ) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    exact hex_f l hl hql
  · simp only [beq_self_eq_true, ↓reduceIte, hresp l.var hql]
    simpa only [hql, beq_self_eq_true, ↓reduceIte, Bool.not_eq_true'] using List.all_eq_true.mp huf l hl

private theorem treeForallExpRes_dt_part {Φ : PCNF} (hPi2 : IsPi2PCNF Φ)
    (π : TreeForallExpResProof Φ) :
    (extractTreeForallExpDT π).leaves = π.leaves ∧
    ∃ S : UnivStrategy Φ, S.falsifies ∧ ∀ u e, S.resp u e = (extractTreeForallExpDT π).eval Φ.qprefix e u := by
  have hleaves : (extractTreeForallExpDT π).leaves = π.leaves := by
    dsimp only [extractTreeForallExpDT, TreeForallExpResProof.leaves]
    induction π.tree with
    | leaf _ => rfl
    | resolve _ _ _ _ ihL ihR =>
        simp only [extractTreeForallExpDT.go, StrategyDT.leaves, TreeResTree.leaves, ihL, ihR]
  let S : UnivStrategy Φ := {
    resp := fun u e => (extractTreeForallExpDT π).eval Φ.qprefix e u
    respects_prefix := fun u hu a₁ a₂ hag => by
      dsimp only [StrategyDT.eval]
      congr 1
      generalize extractTreeForallExpDT π = dt
      induction dt with
      | leaf _ => rfl
      | branch xVar tF tT ihF ihT =>
          dsimp only [StrategyDT.reachLeaf]
          by_cases hqx : quantOf Φ.qprefix xVar = some .exist
          · simp only [hqx, beq_self_eq_true, ↓reduceIte, hag xVar hqx (hPi2 xVar u hqx hu)]
            cases a₂ xVar <;> [exact ihF; exact ihT]
          · simp only [beq_false_of_ne hqx, Bool.false_eq_true, ↓reduceIte]; exact ihF
  }
  refine ⟨hleaves, S, fun e => ?_, fun _ _ => rfl⟩
  let σ : Assignment π.annVars.length := fun k =>
    if quantOf Φ.qprefix (π.annVars[k.val]).var == some .exist then e (π.annVars[k.val]).var else false
  have htree : ∀ (t : TreeResTree π.annVars.length),
      t.isValid (expandedCNF Φ π.annVars π.instantiations) = true →
      PigeonholeTreeResolution.Clause.eval t.rootClause σ = false →
      let uMap := (extractTreeForallExpDT.go π t).reachLeaf Φ.qprefix e
      ∃ c ∈ Φ.matrix, univLitsFalsified Φ.qprefix c uMap = true ∧
        ∀ l ∈ c, quantOf Φ.qprefix l.var = some .exist → l.eval e = false := by
    intro t; induction t with
    | leaf ec =>
        intro hv hfalse
        obtain ⟨p₀, hp₀_in, hp₀_eq⟩ := List.mem_filterMap.mp (of_decide_eq_true hv)
        rcases hf : π.instantiations.find? (fun p => expandAxiom Φ π.annVars p == some ec) with _ | ⟨c, uMap⟩
        · exact False.elim ((List.find?_eq_none.mp hf) p₀ hp₀_in (beq_iff_eq.mpr hp₀_eq))
        · have hexp : expandAxiom Φ π.annVars (c, uMap) = some ec :=
            beq_iff_eq.mp (List.find?_some (p := fun p => expandAxiom Φ π.annVars p == some ec) hf)
          dsimp only [expandAxiom] at hexp
          cases hcond : (decide (c ∈ Φ.matrix) && univLitsFalsified Φ.qprefix c uMap)
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hexp; cases hexp
          · simp only [hcond, ↓reduceIte] at hexp
            obtain ⟨hcm, huf⟩ := Bool.and_eq_true_iff.mp hcond
            dsimp only [extractTreeForallExpDT.go, StrategyDT.reachLeaf]
            rw [hf]; dsimp only [Option.map, Option.getD]
            exact ⟨c, of_decide_eq_true hcm, huf, expandExistLits_false_imp_qlit_false hexp hfalse⟩
    | resolve v c tL tR ihL ihR =>
        intro hv hfalse
        dsimp only [TreeResTree.rootClause] at hfalse
        simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          Bool.or_eq_true] at hv
        obtain ⟨⟨⟨⟨⟨hvL, hvR⟩, _⟩, _⟩, hsL⟩, hsR⟩ := hv
        dsimp only [extractTreeForallExpDT.go, StrategyDT.reachLeaf]
        cases hσv : σ v
        · have hfL : PigeonholeTreeResolution.Clause.eval tL.rootClause σ = false := by
            cases he : PigeonholeTreeResolution.Clause.eval tL.rootClause σ with
            | false => rfl
            | true =>
                obtain ⟨lt, hlt, hlte⟩ := (PigeonholeTreeResolution.Clause.eval_eq_true_iff _ _).mp he
                rcases hsL lt hlt with rfl | hinc
                · simp only [PigeonholeTreeResolution.Lit.eval, hσv] at hlte; cases hlte
                · rw [(PigeonholeTreeResolution.Clause.eval_eq_true_iff c σ).mpr ⟨lt, hinc, hlte⟩] at hfalse
                  cases hfalse
          have hcond_eq : (if quantOf Φ.qprefix (π.annVars[v.val]).var == some .exist
              then e (π.annVars[v.val]).var else false) = false := hσv
          rw [hcond_eq]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ihL hvL hfL
        · have hfR : PigeonholeTreeResolution.Clause.eval tR.rootClause σ = false := by
            cases he : PigeonholeTreeResolution.Clause.eval tR.rootClause σ with
            | false => rfl
            | true =>
                obtain ⟨lt, hlt, hlte⟩ := (PigeonholeTreeResolution.Clause.eval_eq_true_iff _ _).mp he
                rcases hsR lt hlt with rfl | hinc
                · simp only [PigeonholeTreeResolution.Lit.eval, hσv] at hlte; cases hlte
                · rw [(PigeonholeTreeResolution.Clause.eval_eq_true_iff c σ).mpr ⟨lt, hinc, hlte⟩] at hfalse
                  cases hfalse
          have hcond_eq : (if quantOf Φ.qprefix (π.annVars[v.val]).var == some .exist
              then e (π.annVars[v.val]).var else false) = true := hσv
          rw [hcond_eq]; simp only [↓reduceIte]; exact ihR hvR hfR
  obtain ⟨c, hc_in, huf, hex_f⟩ := htree π.tree π.valid (by rw [π.root_nil]; rfl)
  exact clause_false_of_pi2_uMap hc_in huf hex_f (fun _ _ => rfl)

private theorem list_find?_congr_mem {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.find?, h hd List.mem_cons_self]
      cases q hd
      · exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      · rfl

/-- **Decision-Tree & Clause-Cover `∀`-Strategy Extraction for `Tree-∀Exp+Res` & `∀Exp+Res` (`[propext, Quot.sound]`):**
On any `Π_2` formula `Φ` (`IsPi2PCNF Φ`):
1. Any `π : TreeForallExpResProof Φ` constructively yields `dt := extractTreeForallExpDT π` of
   `dt.leaves = π.leaves` leaves and a winning `UnivStrategy Φ` computed directly by `dt.eval Φ.qprefix`;
2. Any general DAG `π : ForallExpResProof Φ` constructively yields a winning `UnivStrategy Φ` selected
   from `extractActiveInstantiations π` (`≤ π.size` clause-guarded rules). -/
theorem forallExpRes_extracts_dt_strategy {Φ : PCNF} (hPi2 : IsPi2PCNF Φ) :
    (∀ π : TreeForallExpResProof Φ,
      (extractTreeForallExpDT π).leaves = π.leaves ∧
      ∃ S : UnivStrategy Φ, S.falsifies ∧ ∀ u e, S.resp u e = (extractTreeForallExpDT π).eval Φ.qprefix e u) ∧
    (∀ π : ForallExpResProof Φ,
      (extractActiveInstantiations π).length ≤ π.size ∧
      ∃ S : UnivStrategy Φ, S.falsifies ∧
        ∀ e : QAssign, ∃ inst ∈ extractActiveInstantiations π,
          ∀ u : Nat, quantOf Φ.qprefix u = some .univ → S.resp u e = lookupUAssign inst.2 u) := by
  refine ⟨treeForallExpRes_dt_part hPi2, fun π => ?_⟩
  obtain ⟨hlen_act, _, hact_valid⟩ := forallExpRes_active_instantiations_valid π
  let act := extractActiveInstantiations π
  let matchInst (e : QAssign) (inst : QClause × List (Nat × Bool)) : Bool :=
    decide (inst.1 ∈ Φ.matrix) && univLitsFalsified Φ.qprefix inst.1 inst.2 &&
    inst.1.all (fun l => if quantOf Φ.qprefix l.var == some .exist then !l.eval e else true)
  let S : UnivStrategy Φ := {
    resp := fun u e =>
      match act.find? (matchInst e) with
      | some (_, uMap) => lookupUAssign uMap u
      | none => false
    respects_prefix := fun u hu a₁ a₂ hag => by
      have hfind : act.find? (matchInst a₁) = act.find? (matchInst a₂) := by
        refine list_find?_congr_mem fun inst _ => ?_
        dsimp only [matchInst]
        congr 1
        induction inst.1 with
        | nil => rfl
        | cons l ls ih =>
            simp only [List.all_cons]
            by_cases hql : quantOf Φ.qprefix l.var = some .exist
            · simp only [hql, beq_self_eq_true, ↓reduceIte, QLit.eval, hag l.var hql (hPi2 l.var u hql hu)]
              exact congrArg _ ih
            · simp only [beq_false_of_ne hql, Bool.false_eq_true, ↓reduceIte, ih]
      rw [hfind]
  }
  have hex_find : ∀ e : QAssign, ∃ inst ∈ act, act.find? (matchInst e) = some inst ∧ matchInst e inst = true := by
    intro e
    let σ : Assignment π.annVars.length := fun k =>
      if quantOf Φ.qprefix (π.annVars[k.val]).var == some .exist then e (π.annVars[k.val]).var else false
    have hdπ : DAGResProof (expandedCNF Φ π.annVars act) :=
      ⟨π.dagProof.steps, hact_valid, π.dagProof.nonempty, π.dagProof.last_nil⟩
    obtain ⟨ec, hec_in, hec_f⟩ := list_all_eq_false_iff.mp (dagRes_sound hdπ σ)
    obtain ⟨inst₀, hinst₀_in, hexp₀⟩ := List.mem_filterMap.mp hec_in
    have hm₀ : matchInst e inst₀ = true := by
      dsimp only [expandAxiom] at hexp₀
      cases hcond : (decide (inst₀.1 ∈ Φ.matrix) && univLitsFalsified Φ.qprefix inst₀.1 inst₀.2)
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hexp₀; cases hexp₀
      · simp only [hcond, ↓reduceIte] at hexp₀
        have hex_f := expandExistLits_false_imp_qlit_false hexp₀ hec_f
        dsimp only [matchInst]
        rw [hcond, Bool.true_and]
        refine List.all_eq_true.mpr fun l hl => ?_
        by_cases hql : quantOf Φ.qprefix l.var = some .exist
        · simp only [hql, beq_self_eq_true, ↓reduceIte, hex_f l hl hql, Bool.not_false]
        · simp only [beq_false_of_ne hql, Bool.false_eq_true, ↓reduceIte]
    rcases hf : act.find? (matchInst e) with _ | instFound
    · exact False.elim ((List.find?_eq_none.mp hf) inst₀ hinst₀_in hm₀)
    · exact ⟨instFound, List.mem_of_find?_eq_some hf, rfl, List.find?_some hf⟩
  refine ⟨hlen_act, S, fun e => ?_, fun e => ?_⟩
  · obtain ⟨⟨c, uMap⟩, _, hf, hm⟩ := hex_find e
    simp only [matchInst, Bool.and_eq_true, List.all_eq_true] at hm
    obtain ⟨⟨hcm, huf⟩, hex_f⟩ := hm
    refine clause_false_of_pi2_uMap (of_decide_eq_true hcm) huf
      (fun l hl hql => by simpa only [hql, beq_self_eq_true, ↓reduceIte, Bool.not_eq_true'] using hex_f l hl)
      fun u _ => ?_
    dsimp only [S]; rw [hf]
  · obtain ⟨inst, hinst_in, hf, _⟩ := hex_find e
    refine ⟨inst, hinst_in, fun u _ => ?_⟩
    dsimp only [S]; rw [hf]

end PNP.QBFProofComplexityCore

