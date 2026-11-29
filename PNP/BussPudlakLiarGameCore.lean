/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PigeonholeTreeResolution

/-!
# Buss–Pudlák (`2001`) & Pudlák (`2000`) Prover–Liar Logical Games: Core Semantics & Lower Bounds

This module formalizes the two-player **Prover–Liar (Prover–Adversary) logical game** over full
propositional formulas following Samuel R. Buss and Pavel Pudlák (*Prover–Liar games, and trees*,
Theoretical Computer Science 259(1–2), 2001, pp. 431–455) together with Pavel Pudlák's asymmetric
weighted Prover–Delayer scoring framework (*Proofs as games*, American Mathematical Monthly 107(6),
2000, pp. 541–550; Pudlák–Impagliazzo 2000). All definitions and theorems in this module are
proved constructively without `Classical.choice` (`[propext, Quot.sound]`).

## Main Components

1. **Propositional Formulas (`Form`), Alternation Depth, Balanced Connectives, & Enumeration:**
   - Propositional syntax `Form` over `{var, bot, neg, and, or, imp}` with AST size `Form.size`,
     binary syntactic height `Form.treeDepth`, unbounded-fan-in alternation depth `Form.altDepth`
     (flattening nested conjunctions and disjunctions to match `AC⁰` depth), variable clamping
     `Form.clampVars`, subformula closure `Form.subformulas`, balanced binary connective trees
     `balancedAnd` / `balancedOr`, CNF encodings, and exact finite enumeration `boundedForms`.

2. **Game State (`LiarState`) and 1-Step Tarski Contradictions (`IsImmediateLie`):**
   - A `LiarState` is a finite partial truth table `τ : List (Form × Bool)` recording Boolean
     truth values claimed by Liar.
   - `IsImmediateLie τ` holds iff `τ` assigns both `true` and `false` to the same formula, assigns
     `(⊥, true)`, or violates any 1-step Tarski connective truth table (`¬`, `∧`, `∨`, `→`) on
     formulas already present in `τ`. Equipped with a verified Boolean checker
     `isImmediateLieBool`, computable `Type`-valued witness extraction `extractLieWitness`,
     monotonicity, valuation soundness, and homomorphic preservation under `clampState`.

3. **Prover Strategies (`ProverTree`, `ProverStrategy`), Liar Survival, & Determinacy:**
   - Explicit Prover decision trees `ProverTree` (`leaves`, `rounds`, `maxFormSize`, `maxAltDepth`,
     `WinsFrom`), indexed strategies `ProverStrategy r τ`, `ProverWinsIn`, and `LiarSurvives`.
   - Finite-query (`ProverWinsInAllowed`, `LiarSurvivesAllowed`) and bounded-depth/size
     (`ProverWinsDepthBounded`, `LiarSurvivesDepthBounded`) specializations with **choice-free
     finite two-player determinacy** (`proverWinsInAllowed_iff_not_liarSurvivesAllowed`,
     `proverWinsDepthBounded_iff_not_liarSurvivesDepthBounded`).

4. **Subformula-Closed Local Consistency & Semantic Completeness:**
   - `EternalClosedConsistent S τ`: locally non-contradictory assignments total on a
     subformula-closed set `S` induce a genuine satisfying Boolean assignment `liarValuation τ`
     (`closed_consistent_implies_satisfiable`).
   - Exact semantic completeness (`unsat_iff_prover_wins_subformula_queries`): `φ` is unsatisfiable
     iff Prover wins the subformula-query game from `[(φ, true)]` in `|subformulas(φ)|` rounds.

5. **Pudlák (`2000`) General Asymmetric Weighted Liar Lower Bound:**
   - `WeightedLiarStrategy` (exact rational asymmetric probability weights `q₀ + q₁ = D`,
     `p₀ + p₁ = 1`, generalizing literal-only DPLL Delayer strategies to arbitrary propositional
     Frege queries) and additive `ScoreLiarStrategy`.
   - **Theorem 1 (`weighted_liar_implies_exp_prover_tree_leaves`):** any winning `ProverTree`
     playing against a potential-`2^W` weighted Liar strategy has at least `2 ^ W` leaves.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BussPudlakLiarGame

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word

/-! ## Section 1: Propositional Formulas (`Form`), Depth, Subformulas, and Semantics -/

/-- Full propositional formulas over `Nat`-indexed variables and connectives
`{var, bot, neg, and, or, imp}` used in the Buss–Pudlák Prover–Liar game. -/
inductive Form where
  | var (v : Nat)
  | bot
  | neg (φ : Form)
  | and (φ ψ : Form)
  | or (φ ψ : Form)
  | imp (φ ψ : Form)
  deriving DecidableEq, Repr, Inhabited

namespace Form

/-- Propositional truth constant `⊤ := ¬⊥`. -/
def top : Form :=
  .neg .bot

/-- Propositional biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def iff (φ ψ : Form) : Form :=
  .and (.imp φ ψ) (.imp ψ φ)

/-- Syntactic AST node count of a propositional formula `φ`. -/
def size : Form → Nat
  | .var _ => 1
  | .bot => 1
  | .neg φ => 1 + φ.size
  | .and φ ψ => 1 + φ.size + ψ.size
  | .or φ ψ => 1 + φ.size + ψ.size
  | .imp φ ψ => 1 + φ.size + ψ.size

/-- Every formula has strictly positive AST size (`1 ≤ φ.size`). -/
theorem size_pos (φ : Form) : 1 ≤ φ.size := by
  cases φ <;> simp only [size] <;> omega

/-- Standard binary syntactic tree height of a formula `φ`. -/
def treeDepth : Form → Nat
  | .var _ | .bot => 0
  | .neg φ => 1 + φ.treeDepth
  | .and φ ψ | .or φ ψ | .imp φ ψ => 1 + max φ.treeDepth ψ.treeDepth

/-- Top-level gate tag distinguishing outer conjunction blocks, outer disjunction blocks, and
other nodes for unbounded-fan-in `AC⁰` alternation depth accounting. -/
inductive TopGate where
  | other
  | andG
  | orG
  deriving DecidableEq, Repr

/-- Compute `(altDepth, topGate)` in one structural pass, flattening nested `∧` blocks and nested
`∨` blocks while treating negations as `0`-depth polarity flips (matching `AC02Formula.depth`). -/
def altDepthInfo : Form → Nat × TopGate
  | .var _ => (0, .other)
  | .bot => (0, .other)
  | .neg φ => ((altDepthInfo φ).1, .other)
  | .and φ ψ =>
      let i₁ := altDepthInfo φ
      let i₂ := altDepthInfo ψ
      let d₁ := if i₁.2 == .andG then i₁.1 else 1 + i₁.1
      let d₂ := if i₂.2 == .andG then i₂.1 else 1 + i₂.1
      (max d₁ d₂, .andG)
  | .or φ ψ =>
      let i₁ := altDepthInfo φ
      let i₂ := altDepthInfo ψ
      let d₁ := if i₁.2 == .orG then i₁.1 else 1 + i₁.1
      let d₂ := if i₂.2 == .orG then i₂.1 else 1 + i₂.1
      (max d₁ d₂, .orG)
  | .imp φ ψ =>
      (1 + max (altDepthInfo φ).1 (altDepthInfo ψ).1, .other)

/-- Unbounded-fan-in `AC⁰` alternation depth of `φ` (variables, constants, and literals have depth
`0`; nested `∧` or nested `∨` chains share a single alternation layer). -/
def altDepth (φ : Form) : Nat :=
  (altDepthInfo φ).1

/-- Variables have alternation depth `0`. -/
@[simp] theorem altDepth_var (v : Nat) : (Form.var v).altDepth = 0 := rfl

/-- Falsum `⊥` has alternation depth `0`. -/
@[simp] theorem altDepth_bot : Form.bot.altDepth = 0 := rfl

/-- Verum `⊤ = ¬⊥` has alternation depth `0`. -/
@[simp] theorem altDepth_top : Form.top.altDepth = 0 := rfl

/-- Negation preserves alternation depth (`(¬φ).altDepth = φ.altDepth`). -/
@[simp] theorem altDepth_neg (φ : Form) : (Form.neg φ).altDepth = φ.altDepth := rfl

/-- Implication adds `1` to the maximum alternation depth of its arguments. -/
@[simp] theorem altDepth_imp (φ ψ : Form) :
    (Form.imp φ ψ).altDepth = 1 + max φ.altDepth ψ.altDepth := rfl

/-- Any formula tagged `.andG` by `altDepthInfo` has positive alternation depth. -/
theorem altDepthInfo_pos_of_andG {φ : Form} (h : (altDepthInfo φ).2 = .andG) :
    1 ≤ (altDepthInfo φ).1 := by
  cases φ with
  | var _ | bot | neg _ | or _ _ | imp _ _ => simp [altDepthInfo] at h
  | and α β =>
      dsimp only [altDepthInfo]
      by_cases h1 : (altDepthInfo α).2 = .andG
      · have ih := altDepthInfo_pos_of_andG h1
        simp only [h1, beq_self_eq_true, ↓reduceIte]
        exact Nat.le_trans ih (Nat.le_max_left _ _)
      · have hbeq : ((altDepthInfo α).2 == .andG) = false := beq_eq_false_iff_ne.mpr h1
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        exact Nat.le_trans (by omega) (Nat.le_max_left _ _)

/-- Any formula tagged `.orG` by `altDepthInfo` has positive alternation depth. -/
theorem altDepthInfo_pos_of_orG {φ : Form} (h : (altDepthInfo φ).2 = .orG) :
    1 ≤ (altDepthInfo φ).1 := by
  cases φ with
  | var _ | bot | neg _ | and _ _ | imp _ _ => simp [altDepthInfo] at h
  | or α β =>
      dsimp only [altDepthInfo]
      by_cases h1 : (altDepthInfo α).2 = .orG
      · have ih := altDepthInfo_pos_of_orG h1
        simp only [h1, beq_self_eq_true, ↓reduceIte]
        exact Nat.le_trans ih (Nat.le_max_left _ _)
      · have hbeq : ((altDepthInfo α).2 == .orG) = false := beq_eq_false_iff_ne.mpr h1
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        exact Nat.le_trans (by omega) (Nat.le_max_left _ _)

/-- Every conjunction `φ ∧ ψ` has positive alternation depth (`1 ≤ (φ ∧ ψ).altDepth`). -/
theorem altDepth_and_pos (φ ψ : Form) : 1 ≤ (Form.and φ ψ).altDepth :=
  altDepthInfo_pos_of_andG rfl

/-- Every disjunction `φ ∨ ψ` has positive alternation depth (`1 ≤ (φ ∨ ψ).altDepth`). -/
theorem altDepth_or_pos (φ ψ : Form) : 1 ≤ (Form.or φ ψ).altDepth :=
  altDepthInfo_pos_of_orG rfl

/-- Alternation depth of `φ ∧ ψ` is at most `1 + max φ.altDepth ψ.altDepth`. -/
theorem altDepth_and_le (φ ψ : Form) :
    (Form.and φ ψ).altDepth ≤ 1 + max φ.altDepth ψ.altDepth := by
  dsimp only [altDepth, altDepthInfo]
  have h1 : (if (altDepthInfo φ).2 == .andG then (altDepthInfo φ).1
      else 1 + (altDepthInfo φ).1) ≤ 1 + (altDepthInfo φ).1 := by
    split <;> omega
  have h2 : (if (altDepthInfo ψ).2 == .andG then (altDepthInfo ψ).1
      else 1 + (altDepthInfo ψ).1) ≤ 1 + (altDepthInfo ψ).1 := by
    split <;> omega
  omega

/-- Left conjunct's alternation depth never exceeds `(φ ∧ ψ).altDepth`. -/
theorem altDepth_left_le_and (φ ψ : Form) : φ.altDepth ≤ (Form.and φ ψ).altDepth := by
  dsimp only [altDepth, altDepthInfo]
  have h1 : (altDepthInfo φ).1 ≤
      (if (altDepthInfo φ).2 == .andG then (altDepthInfo φ).1 else 1 + (altDepthInfo φ).1) := by
    split <;> omega
  exact Nat.le_trans h1 (Nat.le_max_left _ _)

/-- Right conjunct's alternation depth never exceeds `(φ ∧ ψ).altDepth`. -/
theorem altDepth_right_le_and (φ ψ : Form) : ψ.altDepth ≤ (Form.and φ ψ).altDepth := by
  dsimp only [altDepth, altDepthInfo]
  have h2 : (altDepthInfo ψ).1 ≤
      (if (altDepthInfo ψ).2 == .andG then (altDepthInfo ψ).1 else 1 + (altDepthInfo ψ).1) := by
    split <;> omega
  exact Nat.le_trans h2 (Nat.le_max_right _ _)

/-- Alternation depth of `φ ∨ ψ` is at most `1 + max φ.altDepth ψ.altDepth`. -/
theorem altDepth_or_le (φ ψ : Form) :
    (Form.or φ ψ).altDepth ≤ 1 + max φ.altDepth ψ.altDepth := by
  dsimp only [altDepth, altDepthInfo]
  have h1 : (if (altDepthInfo φ).2 == .orG then (altDepthInfo φ).1
      else 1 + (altDepthInfo φ).1) ≤ 1 + (altDepthInfo φ).1 := by
    split <;> omega
  have h2 : (if (altDepthInfo ψ).2 == .orG then (altDepthInfo ψ).1
      else 1 + (altDepthInfo ψ).1) ≤ 1 + (altDepthInfo ψ).1 := by
    split <;> omega
  omega

/-- Left disjunct's alternation depth never exceeds `(φ ∨ ψ).altDepth`. -/
theorem altDepth_left_le_or (φ ψ : Form) : φ.altDepth ≤ (Form.or φ ψ).altDepth := by
  dsimp only [altDepth, altDepthInfo]
  have h1 : (altDepthInfo φ).1 ≤
      (if (altDepthInfo φ).2 == .orG then (altDepthInfo φ).1 else 1 + (altDepthInfo φ).1) := by
    split <;> omega
  exact Nat.le_trans h1 (Nat.le_max_left _ _)

/-- Right disjunct's alternation depth never exceeds `(φ ∨ ψ).altDepth`. -/
theorem altDepth_right_le_or (φ ψ : Form) : ψ.altDepth ≤ (Form.or φ ψ).altDepth := by
  dsimp only [altDepth, altDepthInfo]
  have h2 : (altDepthInfo ψ).1 ≤
      (if (altDepthInfo ψ).2 == .orG then (altDepthInfo ψ).1 else 1 + (altDepthInfo ψ).1) := by
    split <;> omega
  exact Nat.le_trans h2 (Nat.le_max_right _ _)

/-- Standard Tarski Boolean evaluation of `φ : Form` under valuation `α : Nat → Bool`. -/
def eval (α : Nat → Bool) : Form → Bool
  | .var v => α v
  | .bot => false
  | .neg φ => !(φ.eval α)
  | .and φ ψ => φ.eval α && ψ.eval α
  | .or φ ψ => φ.eval α || ψ.eval α
  | .imp φ ψ => !(φ.eval α) || ψ.eval α

/-- `Form.top` evaluates to `true` under every valuation. -/
@[simp] theorem eval_top (α : Nat → Bool) : Form.top.eval α = true := rfl

/-- `Form.iff φ ψ` evaluates to `φ.eval α == ψ.eval α`. -/
@[simp] theorem eval_iff (α : Nat → Bool) (φ ψ : Form) :
    (Form.iff φ ψ).eval α = (φ.eval α == ψ.eval α) := by
  dsimp only [Form.iff, eval]
  cases φ.eval α <;> cases ψ.eval α <;> rfl

/-- Satisfiability of a propositional formula `φ`. -/
def Satisfiable (φ : Form) : Prop :=
  ∃ α : Nat → Bool, φ.eval α = true

/-- Unsatisfiability of a propositional formula `φ`. -/
def Unsatisfiable (φ : Form) : Prop :=
  ∀ α : Nat → Bool, φ.eval α = false

/-- Propositional tautology predicate (`φ` evaluates to `true` under all valuations). -/
def Tautology (φ : Form) : Prop :=
  ∀ α : Nat → Bool, φ.eval α = true

/-- Clamp variable indices `≥ N` to `⊥`, preserving all logical connectives homomorphically. -/
def clampVars (N : Nat) : Form → Form
  | .var v => if v < N then .var v else .bot
  | .bot => .bot
  | .neg φ => .neg (φ.clampVars N)
  | .and φ ψ => .and (φ.clampVars N) (ψ.clampVars N)
  | .or φ ψ => .or (φ.clampVars N) (ψ.clampVars N)
  | .imp φ ψ => .imp (φ.clampVars N) (ψ.clampVars N)

/-- Variable clamping preserves exact AST size (`(φ.clampVars N).size = φ.size`). -/
@[simp] theorem size_clampVars (N : Nat) : ∀ φ : Form, (φ.clampVars N).size = φ.size
  | .var _ => by dsimp only [clampVars]; split <;> rfl
  | .bot => rfl
  | .neg φ => by simp only [clampVars, size, size_clampVars N φ]
  | .and φ ψ => by simp only [clampVars, size, size_clampVars N φ, size_clampVars N ψ]
  | .or φ ψ => by simp only [clampVars, size, size_clampVars N φ, size_clampVars N ψ]
  | .imp φ ψ => by simp only [clampVars, size, size_clampVars N φ, size_clampVars N ψ]

/-- Variable clamping preserves `altDepthInfo` identically. -/
@[simp] theorem altDepthInfo_clampVars (N : Nat) :
    ∀ φ : Form, altDepthInfo (φ.clampVars N) = altDepthInfo φ
  | .var _ => by dsimp only [clampVars]; split <;> rfl
  | .bot => rfl
  | .neg φ => by simp only [clampVars, altDepthInfo, altDepthInfo_clampVars N φ]
  | .and φ ψ => by
      simp only [clampVars, altDepthInfo, altDepthInfo_clampVars N φ, altDepthInfo_clampVars N ψ]
  | .or φ ψ => by
      simp only [clampVars, altDepthInfo, altDepthInfo_clampVars N φ, altDepthInfo_clampVars N ψ]
  | .imp φ ψ => by
      simp only [clampVars, altDepthInfo, altDepthInfo_clampVars N φ, altDepthInfo_clampVars N ψ]

/-- Variable clamping preserves `altDepth` identically. -/
@[simp] theorem altDepth_clampVars (N : Nat) (φ : Form) :
    (φ.clampVars N).altDepth = φ.altDepth := by
  simp only [altDepth, altDepthInfo_clampVars]

/-- Evaluating `φ.clampVars N` under `α` equals evaluating `φ` with variables `≥ N` set to `false`. -/
theorem eval_clampVars (N : Nat) (α : Nat → Bool) :
    ∀ φ : Form, (φ.clampVars N).eval α = φ.eval (fun v => if v < N then α v else false)
  | .var _ => by dsimp only [clampVars, eval]; split <;> rfl
  | .bot => rfl
  | .neg φ => by simp only [clampVars, eval, eval_clampVars N α φ]
  | .and φ ψ => by simp only [clampVars, eval, eval_clampVars N α φ, eval_clampVars N α ψ]
  | .or φ ψ => by simp only [clampVars, eval, eval_clampVars N α φ, eval_clampVars N α ψ]
  | .imp φ ψ => by simp only [clampVars, eval, eval_clampVars N α φ, eval_clampVars N α ψ]

/-- Check that every variable occurring in `φ` has index `< N`. -/
def varsBounded (N : Nat) : Form → Bool
  | .var v => decide (v < N)
  | .bot => true
  | .neg φ => φ.varsBounded N
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.varsBounded N && ψ.varsBounded N

/-- Formulas whose variables are already `< N` are fixed points of `clampVars N`. -/
theorem clampVars_eq_self_of_varsBounded {N : Nat} :
    ∀ {φ : Form}, φ.varsBounded N = true → φ.clampVars N = φ
  | .var _, h => by
      have hv := of_decide_eq_true h
      simp [clampVars, hv]
  | .bot, _ => rfl
  | .neg _, h => congrArg Form.neg (clampVars_eq_self_of_varsBounded h)
  | .and _ _, h => by
      rw [varsBounded, Bool.and_eq_true] at h
      rw [clampVars, clampVars_eq_self_of_varsBounded h.1, clampVars_eq_self_of_varsBounded h.2]
  | .or _ _, h => by
      rw [varsBounded, Bool.and_eq_true] at h
      rw [clampVars, clampVars_eq_self_of_varsBounded h.1, clampVars_eq_self_of_varsBounded h.2]
  | .imp _ _, h => by
      rw [varsBounded, Bool.and_eq_true] at h
      rw [clampVars, clampVars_eq_self_of_varsBounded h.1, clampVars_eq_self_of_varsBounded h.2]

/-- Clamping produces a formula with `varsBounded N = true`. -/
theorem varsBounded_clampVars (N : Nat) : ∀ φ : Form, (φ.clampVars N).varsBounded N = true
  | .var _ => by
      dsimp only [clampVars]
      split
      · rename_i hv; exact decide_eq_true hv
      · rfl
  | .bot => rfl
  | .neg φ => varsBounded_clampVars N φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      simp only [clampVars, varsBounded, varsBounded_clampVars N φ, varsBounded_clampVars N ψ,
        Bool.and_self]

/-- Complete list of syntactic subformulas of `φ` (in pre-order, length `= φ.size`). -/
def subformulas : Form → List Form
  | .var v => [.var v]
  | .bot => [.bot]
  | .neg φ => .neg φ :: φ.subformulas
  | .and φ ψ => .and φ ψ :: (φ.subformulas ++ ψ.subformulas)
  | .or φ ψ => .or φ ψ :: (φ.subformulas ++ ψ.subformulas)
  | .imp φ ψ => .imp φ ψ :: (φ.subformulas ++ ψ.subformulas)

/-- Every formula is the head of its own `subformulas` list (`φ ∈ φ.subformulas`). -/
theorem self_mem_subformulas (φ : Form) : φ ∈ φ.subformulas := by
  cases φ <;> exact List.mem_cons_self

/-- Exact length identity `φ.subformulas.length = φ.size`. -/
@[simp] theorem length_subformulas (φ : Form) : φ.subformulas.length = φ.size := by
  induction φ with
  | var _ | bot => rfl
  | neg φ ih => simp only [subformulas, List.length_cons, size, ih]; omega
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ =>
      simp only [subformulas, List.length_cons, List.length_append, size, ih₁, ih₂]; omega

/-- Predicate asserting that a formula list `S` is closed under immediate syntactic subformulas. -/
def SubformulaClosed (S : List Form) : Prop :=
  (∀ α, Form.neg α ∈ S → α ∈ S) ∧
  (∀ α β, Form.and α β ∈ S → α ∈ S ∧ β ∈ S) ∧
  (∀ α β, Form.or α β ∈ S → α ∈ S ∧ β ∈ S) ∧
  (∀ α β, Form.imp α β ∈ S → α ∈ S ∧ β ∈ S)

private theorem subformulas_trans :
    ∀ (φ ψ : Form), ψ ∈ φ.subformulas → ∀ χ ∈ ψ.subformulas, χ ∈ φ.subformulas
  | .var _, _, hψ, _, hχ => by
      rw [List.mem_singleton.mp hψ] at hχ; exact hχ
  | .bot, _, hψ, _, hχ => by
      rw [List.mem_singleton.mp hψ] at hχ; exact hχ
  | .neg α, ψ, hψ, χ, hχ => by
      rcases List.mem_cons.mp hψ with rfl | hm
      · exact hχ
      · exact List.mem_cons_of_mem _ (subformulas_trans α ψ hm χ hχ)
  | .and α β, ψ, hψ, χ, hχ => by
      rcases List.mem_cons.mp hψ with rfl | hm
      · exact hχ
      · rcases List.mem_append.mp hm with h1 | h2
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ (subformulas_trans α ψ h1 χ hχ))
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ (subformulas_trans β ψ h2 χ hχ))
  | .or α β, ψ, hψ, χ, hχ => by
      rcases List.mem_cons.mp hψ with rfl | hm
      · exact hχ
      · rcases List.mem_append.mp hm with h1 | h2
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ (subformulas_trans α ψ h1 χ hχ))
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ (subformulas_trans β ψ h2 χ hχ))
  | .imp α β, ψ, hψ, χ, hχ => by
      rcases List.mem_cons.mp hψ with rfl | hm
      · exact hχ
      · rcases List.mem_append.mp hm with h1 | h2
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ (subformulas_trans α ψ h1 χ hχ))
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ (subformulas_trans β ψ h2 χ hχ))

/-- `φ.subformulas` is closed under immediate subformulas (`SubformulaClosed φ.subformulas`). -/
theorem subformulaClosed_subformulas (φ : Form) : SubformulaClosed φ.subformulas := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α hmem
    exact subformulas_trans φ (.neg α) hmem α (List.mem_cons_of_mem _ α.self_mem_subformulas)
  · intro α β hmem
    exact ⟨subformulas_trans φ (.and α β) hmem α
        (List.mem_cons_of_mem _ (List.mem_append_left _ α.self_mem_subformulas)),
      subformulas_trans φ (.and α β) hmem β
        (List.mem_cons_of_mem _ (List.mem_append_right _ β.self_mem_subformulas))⟩
  · intro α β hmem
    exact ⟨subformulas_trans φ (.or α β) hmem α
        (List.mem_cons_of_mem _ (List.mem_append_left _ α.self_mem_subformulas)),
      subformulas_trans φ (.or α β) hmem β
        (List.mem_cons_of_mem _ (List.mem_append_right _ β.self_mem_subformulas))⟩
  · intro α β hmem
    exact ⟨subformulas_trans φ (.imp α β) hmem α
        (List.mem_cons_of_mem _ (List.mem_append_left _ α.self_mem_subformulas)),
      subformulas_trans φ (.imp α β) hmem β
        (List.mem_cons_of_mem _ (List.mem_append_right _ β.self_mem_subformulas))⟩

end Form

/-! ### Balanced Binary Connective Trees, CNF Encodings, and Finite Formula Enumeration -/

/-- Sum of `Form.size` across a list of formulas. -/
def formListSize : List Form → Nat
  | [] => 0
  | φ :: φs => φ.size + formListSize φs

/-- `formListSize` distributes additively over list append. -/
@[simp] theorem formListSize_append (xs ys : List Form) :
    formListSize (xs ++ ys) = formListSize xs + formListSize ys := by
  induction xs with
  | nil => simp [formListSize]
  | cons _ xs ih => simp only [List.cons_append, formListSize, ih]; omega

/-- Every member of `xs` has size at most `formListSize xs`. -/
theorem size_le_formListSize {φ : Form} {xs : List Form} (h : φ ∈ xs) :
    φ.size ≤ formListSize xs := by
  induction xs with
  | nil => cases h
  | cons _ _ ih =>
      rcases List.mem_cons.mp h with rfl | hm
      · simp only [formListSize]; omega
      · have := ih hm; simp only [formListSize]; omega

/-- Balanced binary conjunction tree over a list of formulas (`[] ↦ ⊤`, `[φ] ↦ φ`, splitting at
`xs.length / 2` for `|xs| ≥ 2` so tree height is `≤ ⌈log₂ |xs|⌉` and `altDepth` stays flat). -/
def balancedAnd : List Form → Form
  | [] => Form.top
  | [φ] => φ
  | φ :: ψ :: rest =>
      let all := φ :: ψ :: rest
      let mid := all.length / 2
      Form.and (balancedAnd (all.take mid)) (balancedAnd (all.drop mid))
termination_by xs => xs.length
decreasing_by
  · simp only [all, List.length_take, List.length_cons]; omega
  · simp only [all, List.length_drop, List.length_cons]; omega

/-- Balanced binary disjunction tree over a list of formulas (`[] ↦ ⊥`, `[φ] ↦ φ`, splitting at
`xs.length / 2` for `|xs| ≥ 2`). -/
def balancedOr : List Form → Form
  | [] => .bot
  | [φ] => φ
  | φ :: ψ :: rest =>
      let all := φ :: ψ :: rest
      let mid := all.length / 2
      Form.or (balancedOr (all.take mid)) (balancedOr (all.drop mid))
termination_by xs => xs.length
decreasing_by
  · simp only [all, List.length_take, List.length_cons]; omega
  · simp only [all, List.length_drop, List.length_cons]; omega

private theorem take_mid_len_lt (φ ψ : Form) (rest : List Form) :
    ((φ :: ψ :: rest).take ((φ :: ψ :: rest).length / 2)).length < (φ :: ψ :: rest).length := by
  simp only [List.length_take, List.length_cons]; omega

private theorem drop_mid_len_lt (φ ψ : Form) (rest : List Form) :
    ((φ :: ψ :: rest).drop ((φ :: ψ :: rest).length / 2)).length < (φ :: ψ :: rest).length := by
  simp only [List.length_drop, List.length_cons]; omega

private theorem take_mid_ne_nil (φ ψ : Form) (rest : List Form) :
    (φ :: ψ :: rest).take ((φ :: ψ :: rest).length / 2) ≠ [] := by
  have hpos : 0 < ((φ :: ψ :: rest).take ((φ :: ψ :: rest).length / 2)).length := by
    simp only [List.length_take, List.length_cons]; omega
  exact List.ne_nil_of_length_pos hpos

private theorem drop_mid_ne_nil (φ ψ : Form) (rest : List Form) :
    (φ :: ψ :: rest).drop ((φ :: ψ :: rest).length / 2) ≠ [] := by
  have hpos : 0 < ((φ :: ψ :: rest).drop ((φ :: ψ :: rest).length / 2)).length := by
    simp only [List.length_drop, List.length_cons]; omega
  exact List.ne_nil_of_length_pos hpos

/-- `balancedAnd xs` evaluates to `xs.all (Form.eval α)`. -/
@[simp] theorem eval_balancedAnd (α : Nat → Bool) (xs : List Form) :
    (balancedAnd xs).eval α = xs.all (Form.eval α) := by
  match xs with
  | [] => simp [balancedAnd]
  | [φ] => simp [balancedAnd]
  | φ :: ψ :: rest =>
      rw [balancedAnd]
      simp only [Form.eval]
      rw [eval_balancedAnd α ((φ :: ψ :: rest).take ((φ :: ψ :: rest).length / 2)),
        eval_balancedAnd α ((φ :: ψ :: rest).drop ((φ :: ψ :: rest).length / 2)),
        ← List.all_append, List.take_append_drop]
termination_by xs.length
decreasing_by
  · exact take_mid_len_lt φ ψ rest
  · exact drop_mid_len_lt φ ψ rest

/-- `balancedOr xs` evaluates to `xs.any (Form.eval α)`. -/
@[simp] theorem eval_balancedOr (α : Nat → Bool) (xs : List Form) :
    (balancedOr xs).eval α = xs.any (Form.eval α) := by
  match xs with
  | [] => simp [balancedOr, Form.eval]
  | [φ] => simp [balancedOr]
  | φ :: ψ :: rest =>
      rw [balancedOr]
      simp only [Form.eval]
      rw [eval_balancedOr α ((φ :: ψ :: rest).take ((φ :: ψ :: rest).length / 2)),
        eval_balancedOr α ((φ :: ψ :: rest).drop ((φ :: ψ :: rest).length / 2)),
        ← List.any_append, List.take_append_drop]
termination_by xs.length
decreasing_by
  · exact take_mid_len_lt φ ψ rest
  · exact drop_mid_len_lt φ ψ rest

/-- Exact AST size identity `(balancedAnd xs).size + 1 = formListSize xs + xs.length` for `xs ≠ []`. -/
theorem size_balancedAnd_nonempty (xs : List Form) (hne : xs ≠ []) :
    (balancedAnd xs).size + 1 = formListSize xs + xs.length := by
  match xs with
  | [] => exact absurd rfl hne
  | [φ] => rw [balancedAnd]; simp [formListSize]
  | φ :: ψ :: rest =>
      have ihL := size_balancedAnd_nonempty
        ((φ :: ψ :: rest).take ((φ :: ψ :: rest).length / 2)) (take_mid_ne_nil φ ψ rest)
      have ihR := size_balancedAnd_nonempty
        ((φ :: ψ :: rest).drop ((φ :: ψ :: rest).length / 2)) (drop_mid_ne_nil φ ψ rest)
      have hsum : formListSize ((φ :: ψ :: rest).take ((φ :: ψ :: rest).length / 2)) +
          formListSize ((φ :: ψ :: rest).drop ((φ :: ψ :: rest).length / 2)) =
          formListSize (φ :: ψ :: rest) := by
        rw [← formListSize_append, List.take_append_drop]
      have hlen : ((φ :: ψ :: rest).take ((φ :: ψ :: rest).length / 2)).length +
          ((φ :: ψ :: rest).drop ((φ :: ψ :: rest).length / 2)).length =
          (φ :: ψ :: rest).length := by
        rw [← List.length_append, List.take_append_drop]
      rw [balancedAnd]
      simp only [Form.size]
      omega
termination_by xs.length
decreasing_by
  · exact take_mid_len_lt φ ψ rest
  · exact drop_mid_len_lt φ ψ rest

/-- Upper bound `(balancedAnd xs).size ≤ formListSize xs + xs.length + 2` for arbitrary `xs`. -/
theorem size_balancedAnd_le (xs : List Form) :
    (balancedAnd xs).size ≤ formListSize xs + xs.length + 2 := by
  cases xs with
  | nil => rw [balancedAnd]; simp [Form.top, Form.size, formListSize]
  | cons φ rest =>
      have h := size_balancedAnd_nonempty (φ :: rest) (List.cons_ne_nil _ _)
      omega

/-- Exact AST size identity `(balancedOr xs).size + 1 = formListSize xs + xs.length` for `xs ≠ []`. -/
theorem size_balancedOr_nonempty (xs : List Form) (hne : xs ≠ []) :
    (balancedOr xs).size + 1 = formListSize xs + xs.length := by
  match xs with
  | [] => exact absurd rfl hne
  | [φ] => rw [balancedOr]; simp [formListSize]
  | φ :: ψ :: rest =>
      have ihL := size_balancedOr_nonempty
        ((φ :: ψ :: rest).take ((φ :: ψ :: rest).length / 2)) (take_mid_ne_nil φ ψ rest)
      have ihR := size_balancedOr_nonempty
        ((φ :: ψ :: rest).drop ((φ :: ψ :: rest).length / 2)) (drop_mid_ne_nil φ ψ rest)
      have hsum : formListSize ((φ :: ψ :: rest).take ((φ :: ψ :: rest).length / 2)) +
          formListSize ((φ :: ψ :: rest).drop ((φ :: ψ :: rest).length / 2)) =
          formListSize (φ :: ψ :: rest) := by
        rw [← formListSize_append, List.take_append_drop]
      have hlen : ((φ :: ψ :: rest).take ((φ :: ψ :: rest).length / 2)).length +
          ((φ :: ψ :: rest).drop ((φ :: ψ :: rest).length / 2)).length =
          (φ :: ψ :: rest).length := by
        rw [← List.length_append, List.take_append_drop]
      rw [balancedOr]
      simp only [Form.size]
      omega
termination_by xs.length
decreasing_by
  · exact take_mid_len_lt φ ψ rest
  · exact drop_mid_len_lt φ ψ rest

/-- Upper bound `(balancedOr xs).size ≤ formListSize xs + xs.length + 1` for arbitrary `xs`. -/
theorem size_balancedOr_le (xs : List Form) :
    (balancedOr xs).size ≤ formListSize xs + xs.length + 1 := by
  cases xs with
  | nil => rw [balancedOr]; simp [Form.size, formListSize]
  | cons φ rest =>
      have h := size_balancedOr_nonempty (φ :: rest) (List.cons_ne_nil _ _)
      omega

private theorem balancedAnd_depth_aux {d : Nat} (xs : List Form)
    (h : ∀ φ ∈ xs, φ.altDepth ≤ d) :
    (balancedAnd xs).altDepth ≤ d ∨
      ((Form.altDepthInfo (balancedAnd xs)).2 = .andG ∧ (balancedAnd xs).altDepth ≤ 1 + d) := by
  match xs with
  | [] => rw [balancedAnd]; exact Or.inl (Nat.zero_le d)
  | [φ] => rw [balancedAnd]; exact Or.inl (h φ List.mem_cons_self)
  | φ :: ψ :: rest =>
      have hL : ∀ χ ∈ (φ :: ψ :: rest).take ((φ :: ψ :: rest).length / 2), χ.altDepth ≤ d :=
        fun χ hχ => h χ (List.mem_of_mem_take hχ)
      have hR : ∀ χ ∈ (φ :: ψ :: rest).drop ((φ :: ψ :: rest).length / 2), χ.altDepth ≤ d :=
        fun χ hχ => h χ (List.mem_of_mem_drop hχ)
      have ihL := balancedAnd_depth_aux _ hL
      have ihR := balancedAnd_depth_aux _ hR
      rw [balancedAnd]
      refine Or.inr ⟨rfl, ?_⟩
      dsimp only [Form.altDepth, Form.altDepthInfo]
      have hbL : (if (Form.altDepthInfo
          (balancedAnd ((φ :: ψ :: rest).take ((φ :: ψ :: rest).length / 2)))).2 == .andG then
          (Form.altDepthInfo
            (balancedAnd ((φ :: ψ :: rest).take ((φ :: ψ :: rest).length / 2)))).1
        else 1 + (Form.altDepthInfo
          (balancedAnd ((φ :: ψ :: rest).take ((φ :: ψ :: rest).length / 2)))).1) ≤ 1 + d := by
        rcases ihL with hle | ⟨hg, hle⟩
        · dsimp only [Form.altDepth] at hle; split <;> omega
        · dsimp only [Form.altDepth] at hle; simp only [hg, beq_self_eq_true, ↓reduceIte]; exact hle
      have hbR : (if (Form.altDepthInfo
          (balancedAnd ((φ :: ψ :: rest).drop ((φ :: ψ :: rest).length / 2)))).2 == .andG then
          (Form.altDepthInfo
            (balancedAnd ((φ :: ψ :: rest).drop ((φ :: ψ :: rest).length / 2)))).1
        else 1 + (Form.altDepthInfo
          (balancedAnd ((φ :: ψ :: rest).drop ((φ :: ψ :: rest).length / 2)))).1) ≤ 1 + d := by
        rcases ihR with hle | ⟨hg, hle⟩
        · dsimp only [Form.altDepth] at hle; split <;> omega
        · dsimp only [Form.altDepth] at hle; simp only [hg, beq_self_eq_true, ↓reduceIte]; exact hle
      omega
termination_by xs.length
decreasing_by
  · exact take_mid_len_lt φ ψ rest
  · exact drop_mid_len_lt φ ψ rest

/-- `balancedAnd xs` adds at most `1` alternation layer over the maximum `altDepth` of `xs`. -/
theorem altDepth_balancedAnd_le {d : Nat} {xs : List Form}
    (h : ∀ φ ∈ xs, φ.altDepth ≤ d) : (balancedAnd xs).altDepth ≤ 1 + d := by
  rcases balancedAnd_depth_aux xs h with hle | ⟨_, hle⟩
  · omega
  · exact hle

private theorem balancedOr_depth_aux {d : Nat} (xs : List Form)
    (h : ∀ φ ∈ xs, φ.altDepth ≤ d) :
    (balancedOr xs).altDepth ≤ d ∨
      ((Form.altDepthInfo (balancedOr xs)).2 = .orG ∧ (balancedOr xs).altDepth ≤ 1 + d) := by
  match xs with
  | [] => rw [balancedOr]; exact Or.inl (Nat.zero_le d)
  | [φ] => rw [balancedOr]; exact Or.inl (h φ List.mem_cons_self)
  | φ :: ψ :: rest =>
      have hL : ∀ χ ∈ (φ :: ψ :: rest).take ((φ :: ψ :: rest).length / 2), χ.altDepth ≤ d :=
        fun χ hχ => h χ (List.mem_of_mem_take hχ)
      have hR : ∀ χ ∈ (φ :: ψ :: rest).drop ((φ :: ψ :: rest).length / 2), χ.altDepth ≤ d :=
        fun χ hχ => h χ (List.mem_of_mem_drop hχ)
      have ihL := balancedOr_depth_aux _ hL
      have ihR := balancedOr_depth_aux _ hR
      rw [balancedOr]
      refine Or.inr ⟨rfl, ?_⟩
      dsimp only [Form.altDepth, Form.altDepthInfo]
      have hbL : (if (Form.altDepthInfo
          (balancedOr ((φ :: ψ :: rest).take ((φ :: ψ :: rest).length / 2)))).2 == .orG then
          (Form.altDepthInfo
            (balancedOr ((φ :: ψ :: rest).take ((φ :: ψ :: rest).length / 2)))).1
        else 1 + (Form.altDepthInfo
          (balancedOr ((φ :: ψ :: rest).take ((φ :: ψ :: rest).length / 2)))).1) ≤ 1 + d := by
        rcases ihL with hle | ⟨hg, hle⟩
        · dsimp only [Form.altDepth] at hle; split <;> omega
        · dsimp only [Form.altDepth] at hle; simp only [hg, beq_self_eq_true, ↓reduceIte]; exact hle
      have hbR : (if (Form.altDepthInfo
          (balancedOr ((φ :: ψ :: rest).drop ((φ :: ψ :: rest).length / 2)))).2 == .orG then
          (Form.altDepthInfo
            (balancedOr ((φ :: ψ :: rest).drop ((φ :: ψ :: rest).length / 2)))).1
        else 1 + (Form.altDepthInfo
          (balancedOr ((φ :: ψ :: rest).drop ((φ :: ψ :: rest).length / 2)))).1) ≤ 1 + d := by
        rcases ihR with hle | ⟨hg, hle⟩
        · dsimp only [Form.altDepth] at hle; split <;> omega
        · dsimp only [Form.altDepth] at hle; simp only [hg, beq_self_eq_true, ↓reduceIte]; exact hle
      omega
termination_by xs.length
decreasing_by
  · exact take_mid_len_lt φ ψ rest
  · exact drop_mid_len_lt φ ψ rest

/-- `balancedOr xs` adds at most `1` alternation layer over the maximum `altDepth` of `xs`. -/
theorem altDepth_balancedOr_le {d : Nat} {xs : List Form}
    (h : ∀ φ ∈ xs, φ.altDepth ≤ d) : (balancedOr xs).altDepth ≤ 1 + d := by
  rcases balancedOr_depth_aux xs h with hle | ⟨_, hle⟩
  · omega
  · exact hle

/-- `balancedAnd xs` preserves variable bound `N` whenever every `φ ∈ xs` has `varsBounded N`. -/
theorem varsBounded_balancedAnd (N : Nat) (xs : List Form)
    (h : ∀ φ ∈ xs, φ.varsBounded N = true) : (balancedAnd xs).varsBounded N = true := by
  match xs with
  | [] => rw [balancedAnd]; rfl
  | [φ] => rw [balancedAnd]; exact h φ List.mem_cons_self
  | φ :: ψ :: rest =>
      rw [balancedAnd]
      simp only [Form.varsBounded, Bool.and_eq_true]
      exact ⟨varsBounded_balancedAnd N _ (fun χ hχ => h χ (List.mem_of_mem_take hχ)),
        varsBounded_balancedAnd N _ (fun χ hχ => h χ (List.mem_of_mem_drop hχ))⟩
termination_by xs.length
decreasing_by
  · exact take_mid_len_lt φ ψ rest
  · exact drop_mid_len_lt φ ψ rest

/-- `balancedOr xs` preserves variable bound `N` whenever every `φ ∈ xs` has `varsBounded N`. -/
theorem varsBounded_balancedOr (N : Nat) (xs : List Form)
    (h : ∀ φ ∈ xs, φ.varsBounded N = true) : (balancedOr xs).varsBounded N = true := by
  match xs with
  | [] => rw [balancedOr]; rfl
  | [φ] => rw [balancedOr]; exact h φ List.mem_cons_self
  | φ :: ψ :: rest =>
      rw [balancedOr]
      simp only [Form.varsBounded, Bool.and_eq_true]
      exact ⟨varsBounded_balancedOr N _ (fun χ hχ => h χ (List.mem_of_mem_take hχ)),
        varsBounded_balancedOr N _ (fun χ hχ => h χ (List.mem_of_mem_drop hχ))⟩
termination_by xs.length
decreasing_by
  · exact take_mid_len_lt φ ψ rest
  · exact drop_mid_len_lt φ ψ rest

/-- Translate a CNF literal `l : Lit n` into `Form` (`x_v` or `¬x_v`). -/
def litToForm {n : Nat} (l : Lit n) : Form :=
  if l.sign then .var l.var.val else .neg (.var l.var.val)

/-- Translate a clause `c : Clause n` into a balanced disjunction `Form`. -/
def clauseToForm {n : Nat} (c : Clause n) : Form :=
  balancedOr (c.map litToForm)

/-- Translate a CNF `cnf : CNF n` into a balanced conjunction `Form` of its `clauseToForm` clauses. -/
def cnfToForm {n : Nat} (cnf : CNF n) : Form :=
  balancedAnd (cnf.map clauseToForm)

/-- Evaluating `litToForm l` under `α` matches `l.eval (fun i => α i.val)`. -/
@[simp] theorem eval_litToForm {n : Nat} (l : Lit n) (α : Nat → Bool) :
    (litToForm l).eval α = l.eval (fun i => α i.val) := by
  rcases l with ⟨v, (_ | _)⟩ <;> simp [litToForm, Lit.eval, Form.eval]

/-- Evaluating `clauseToForm c` under `α` matches `Clause.eval c (fun i => α i.val)`. -/
@[simp] theorem eval_clauseToForm {n : Nat} (c : Clause n) (α : Nat → Bool) :
    (clauseToForm c).eval α = Clause.eval c (fun i => α i.val) := by
  simp [clauseToForm, Clause.eval, List.any_map, Function.comp_def]

/-- Evaluating `cnfToForm cnf` under `α` matches `CNF.eval cnf (fun i => α i.val)`. -/
@[simp] theorem eval_cnfToForm {n : Nat} (cnf : CNF n) (α : Nat → Bool) :
    (cnfToForm cnf).eval α = CNF.eval cnf (fun i => α i.val) := by
  simp [cnfToForm, CNF.eval, List.all_map, Function.comp_def]

/-- Every translated literal `litToForm l` has alternation depth `0`. -/
@[simp] theorem altDepth_litToForm {n : Nat} (l : Lit n) : (litToForm l).altDepth = 0 := by
  rcases l with ⟨_, (_ | _)⟩ <;> rfl

/-- Every translated literal `litToForm l` has AST size at most `2`. -/
theorem size_litToForm_le {n : Nat} (l : Lit n) : (litToForm l).size ≤ 2 := by
  rcases l with ⟨_, (_ | _)⟩
  · exact Nat.le_refl 2
  · exact Nat.le_succ 1

/-- Every translated literal `litToForm l` has variables `< n`. -/
theorem varsBounded_litToForm {n : Nat} (l : Lit n) : (litToForm l).varsBounded n = true := by
  rcases l with ⟨v, (_ | _)⟩ <;> simp [litToForm, Form.varsBounded, v.isLt]

/-- Every translated clause `clauseToForm c` has alternation depth `≤ 1`. -/
theorem altDepth_clauseToForm_le {n : Nat} (c : Clause n) : (clauseToForm c).altDepth ≤ 1 := by
  have h0 : ∀ φ ∈ c.map litToForm, φ.altDepth ≤ 0 := by
    intro φ hφ
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hφ
    simp
  exact altDepth_balancedOr_le h0

/-- Every translated clause `clauseToForm c` has variables `< n`. -/
theorem varsBounded_clauseToForm {n : Nat} (c : Clause n) :
    (clauseToForm c).varsBounded n = true := by
  refine varsBounded_balancedOr n _ fun φ hφ => ?_
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hφ
  exact varsBounded_litToForm l

/-- `clauseToForm c` has AST size at most `3 * c.length + 1`. -/
theorem size_clauseToForm_le {n : Nat} (c : Clause n) :
    (clauseToForm c).size ≤ 3 * c.length + 1 := by
  have hls : formListSize (c.map litToForm) ≤ 2 * c.length := by
    induction c with
    | nil => simp [formListSize]
    | cons l ls ih =>
        have hl := size_litToForm_le l
        simp only [List.map_cons, formListSize, List.length_cons]
        omega
  have hb := size_balancedOr_le (c.map litToForm)
  simp only [clauseToForm, List.length_map] at hb ⊢
  omega

/-- `CNF.Unsatisfiable cnf` is equivalent to `(cnfToForm cnf).Unsatisfiable`. -/
theorem cnf_unsat_iff_form_unsat {n : Nat} (cnf : CNF n) :
    CNF.Unsatisfiable cnf ↔ (cnfToForm cnf).Unsatisfiable := by
  constructor
  · intro h α
    rw [eval_cnfToForm]
    exact h (fun i => α i.val)
  · intro h a
    have hev := h (fun k => if hk : k < n then a ⟨k, hk⟩ else false)
    rw [eval_cnfToForm] at hev
    have heq : (fun i : Fin n => if hk : i.val < n then a ⟨i.val, hk⟩ else false) = a := by
      funext i
      simp [i.isLt]
    rw [heq] at hev
    exact hev

/-- Enumerate all formulas `φ : Form` with `φ.varsBounded N = true` and `φ.size = s`. -/
def formsOfExactSize (N : Nat) : Nat → List Form
  | 0 => []
  | 1 => .bot :: (List.range N).map Form.var
  | k + 2 =>
      (formsOfExactSize N (k + 1)).map Form.neg ++
        (List.finRange k).flatMap (fun i =>
          (formsOfExactSize N (i.val + 1)).flatMap (fun φ =>
            (formsOfExactSize N (k - i.val)).flatMap (fun ψ =>
              [Form.and φ ψ, Form.or φ ψ, Form.imp φ ψ])))
termination_by s => s
decreasing_by
  · omega
  · have := i.isLt; omega
  · have := i.isLt; omega

/-- Soundness of `formsOfExactSize`: every enumerated formula has `varsBounded N` and `size = s`. -/
theorem mem_formsOfExactSize_sound (N s : Nat) {φ : Form}
    (h : φ ∈ formsOfExactSize N s) : φ.varsBounded N = true ∧ φ.size = s := by
  match s with
  | 0 => simp [formsOfExactSize] at h
  | 1 =>
      simp only [formsOfExactSize, List.mem_cons, List.mem_map, List.mem_range] at h
      rcases h with rfl | ⟨v, hv, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨decide_eq_true hv, rfl⟩
  | k + 2 =>
      rw [formsOfExactSize, List.mem_append] at h
      rcases h with hneg | hbin
      · obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hneg
        obtain ⟨hb, hs⟩ := mem_formsOfExactSize_sound N (k + 1) hα
        exact ⟨hb, by simp only [Form.size, hs]; omega⟩
      · simp only [List.mem_flatMap] at hbin
        obtain ⟨i, _, α, hα, β, hβ, h3⟩ := hbin
        have hi := i.isLt
        obtain ⟨hbα, hsα⟩ := mem_formsOfExactSize_sound N (i.val + 1) hα
        obtain ⟨hbβ, hsβ⟩ := mem_formsOfExactSize_sound N (k - i.val) hβ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
        rcases h3 with rfl | rfl | rfl
        · exact ⟨by simp [Form.varsBounded, hbα, hbβ], by simp only [Form.size, hsα, hsβ]; omega⟩
        · exact ⟨by simp [Form.varsBounded, hbα, hbβ], by simp only [Form.size, hsα, hsβ]; omega⟩
        · exact ⟨by simp [Form.varsBounded, hbα, hbβ], by simp only [Form.size, hsα, hsβ]; omega⟩
termination_by s
decreasing_by
  · omega
  · omega
  · omega

/-- Completeness of `formsOfExactSize`: every `φ` with `varsBounded N = true` appears at `φ.size`. -/
theorem mem_formsOfExactSize_complete (N : Nat) :
    ∀ (φ : Form), φ.varsBounded N = true → φ ∈ formsOfExactSize N φ.size
  | .var v, h => by
      have hv : v < N := of_decide_eq_true h
      simp only [Form.size, formsOfExactSize, List.mem_cons, List.mem_map, List.mem_range]
      exact Or.inr ⟨v, hv, rfl⟩
  | .bot, _ => by
      simp [Form.size, formsOfExactSize]
  | .neg α, h => by
      have ih := mem_formsOfExactSize_complete N α h
      obtain ⟨m, hm⟩ : ∃ m, α.size = m + 1 := ⟨α.size - 1, by have := α.size_pos; omega⟩
      have hsz : (Form.neg α).size = m + 2 := by simp only [Form.size, hm]; omega
      rw [hsz, formsOfExactSize]
      rw [hm] at ih
      exact List.mem_append_left _ (List.mem_map.mpr ⟨α, ih, rfl⟩)
  | .and α β, h => by
      rw [Form.varsBounded, Bool.and_eq_true] at h
      have ihα := mem_formsOfExactSize_complete N α h.1
      have ihβ := mem_formsOfExactSize_complete N β h.2
      have hposα := α.size_pos
      have hposβ := β.size_pos
      let k := α.size + β.size - 1
      have hsz : (Form.and α β).size = k + 2 := by simp only [Form.size]; omega
      let idx : Fin k := ⟨α.size - 1, by omega⟩
      have hi1 : idx.val + 1 = α.size := by dsimp only [idx]; omega
      have hi2 : k - idx.val = β.size := by dsimp only [idx, k]; omega
      rw [hsz, formsOfExactSize]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨idx, List.mem_finRange idx, ?_⟩)
      refine List.mem_flatMap.mpr ⟨α, by rw [hi1]; exact ihα, ?_⟩
      exact List.mem_flatMap.mpr ⟨β, by rw [hi2]; exact ihβ, List.mem_cons_self⟩
  | .or α β, h => by
      rw [Form.varsBounded, Bool.and_eq_true] at h
      have ihα := mem_formsOfExactSize_complete N α h.1
      have ihβ := mem_formsOfExactSize_complete N β h.2
      have hposα := α.size_pos
      have hposβ := β.size_pos
      let k := α.size + β.size - 1
      have hsz : (Form.or α β).size = k + 2 := by simp only [Form.size]; omega
      let idx : Fin k := ⟨α.size - 1, by omega⟩
      have hi1 : idx.val + 1 = α.size := by dsimp only [idx]; omega
      have hi2 : k - idx.val = β.size := by dsimp only [idx, k]; omega
      rw [hsz, formsOfExactSize]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨idx, List.mem_finRange idx, ?_⟩)
      refine List.mem_flatMap.mpr ⟨α, by rw [hi1]; exact ihα, ?_⟩
      exact List.mem_flatMap.mpr ⟨β, by rw [hi2]; exact ihβ,
        List.mem_cons_of_mem _ List.mem_cons_self⟩
  | .imp α β, h => by
      rw [Form.varsBounded, Bool.and_eq_true] at h
      have ihα := mem_formsOfExactSize_complete N α h.1
      have ihβ := mem_formsOfExactSize_complete N β h.2
      have hposα := α.size_pos
      have hposβ := β.size_pos
      let k := α.size + β.size - 1
      have hsz : (Form.imp α β).size = k + 2 := by simp only [Form.size]; omega
      let idx : Fin k := ⟨α.size - 1, by omega⟩
      have hi1 : idx.val + 1 = α.size := by dsimp only [idx]; omega
      have hi2 : k - idx.val = β.size := by dsimp only [idx, k]; omega
      rw [hsz, formsOfExactSize]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨idx, List.mem_finRange idx, ?_⟩)
      refine List.mem_flatMap.mpr ⟨α, by rw [hi1]; exact ihα, ?_⟩
      exact List.mem_flatMap.mpr ⟨β, by rw [hi2]; exact ihβ,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- Finite list of all formulas over variables `< N` of alternation depth `≤ d` and AST size `≤ S`. -/
def boundedForms (N d S : Nat) : List Form :=
  ((List.range (S + 1)).flatMap (formsOfExactSize N)).filter (fun φ => decide (φ.altDepth ≤ d))

/-- Exact characterization of membership in `boundedForms N d S`. -/
theorem mem_boundedForms_iff (N d S : Nat) (φ : Form) :
    φ ∈ boundedForms N d S ↔ φ.varsBounded N = true ∧ φ.size ≤ S ∧ φ.altDepth ≤ d := by
  simp only [boundedForms, List.mem_filter, List.mem_flatMap, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨s, hs, hmem⟩, hd⟩
    obtain ⟨hb, rfl⟩ := mem_formsOfExactSize_sound N s hmem
    exact ⟨hb, by omega, hd⟩
  · rintro ⟨hb, hs, hd⟩
    exact ⟨⟨φ.size, by omega, mem_formsOfExactSize_complete N φ hb⟩, hd⟩

/-! ## Section 2: Game States (`LiarState`) and 1-Step Tarski Contradictions (`IsImmediateLie`) -/

/-- A `LiarState` is a finite list of `(formula, claimedTruthValue)` pairs asserted by Liar. -/
abbrev LiarState := List (Form × Bool)

/-- Initial game state asserting `(φ, true)` for each hypothesis formula `φ ∈ hyps`. -/
def initState (hyps : List Form) : LiarState :=
  hyps.map (fun φ => (φ, true))

/-- Initial game state for refuting a `CNF n` formula: every `clauseToForm c` is asserted `true`. -/
def cnfInitState {n : Nat} (cnf : CNF n) : LiarState :=
  initState (cnf.map clauseToForm)

/-- Immediate 1-step Tarski contradiction (`IsImmediateLie τ`) in the Buss–Pudlák Prover–Liar game:
Liar asserts both truth values for one formula, asserts `(⊥, true)`, or violates a 1-step truth
table on `¬`, `∧`, `∨`, or `→` among formulas already present in `τ`. -/
inductive IsImmediateLie (τ : LiarState) : Prop where
  | clash (ψ : Form) : (ψ, true) ∈ τ → (ψ, false) ∈ τ → IsImmediateLie τ
  | botTrue : (.bot, true) ∈ τ → IsImmediateLie τ
  | negSame (α : Form) (b : Bool) : (.neg α, b) ∈ τ → (α, b) ∈ τ → IsImmediateLie τ
  | andTrueLeft (α β : Form) : (.and α β, true) ∈ τ → (α, false) ∈ τ → IsImmediateLie τ
  | andTrueRight (α β : Form) : (.and α β, true) ∈ τ → (β, false) ∈ τ → IsImmediateLie τ
  | andFalse (α β : Form) :
      (.and α β, false) ∈ τ → (α, true) ∈ τ → (β, true) ∈ τ → IsImmediateLie τ
  | orTrue (α β : Form) :
      (.or α β, true) ∈ τ → (α, false) ∈ τ → (β, false) ∈ τ → IsImmediateLie τ
  | orFalseLeft (α β : Form) : (.or α β, false) ∈ τ → (α, true) ∈ τ → IsImmediateLie τ
  | orFalseRight (α β : Form) : (.or α β, false) ∈ τ → (β, true) ∈ τ → IsImmediateLie τ
  | impTrue (α β : Form) :
      (.imp α β, true) ∈ τ → (α, true) ∈ τ → (β, false) ∈ τ → IsImmediateLie τ
  | impFalseLeft (α β : Form) : (.imp α β, false) ∈ τ → (α, false) ∈ τ → IsImmediateLie τ
  | impFalseRight (α β : Form) : (.imp α β, false) ∈ τ → (β, true) ∈ τ → IsImmediateLie τ

/-- Computable `Type`-valued witness of a 1-step Tarski contradiction in `τ`, enabling choice-free
compilation of winning `ProverTree` leaves into `Type`-valued sequent and Frege derivations. -/
inductive LieWitness (τ : LiarState) : Type where
  | clash (ψ : Form) (ht : (ψ, true) ∈ τ) (hf : (ψ, false) ∈ τ)
  | botTrue (hb : (.bot, true) ∈ τ)
  | negSame (α : Form) (b : Bool) (hn : (.neg α, b) ∈ τ) (ha : (α, b) ∈ τ)
  | andTrueLeft (α β : Form) (hab : (.and α β, true) ∈ τ) (ha : (α, false) ∈ τ)
  | andTrueRight (α β : Form) (hab : (.and α β, true) ∈ τ) (hb : (β, false) ∈ τ)
  | andFalse (α β : Form) (hab : (.and α β, false) ∈ τ) (ha : (α, true) ∈ τ) (hb : (β, true) ∈ τ)
  | orTrue (α β : Form) (hab : (.or α β, true) ∈ τ) (ha : (α, false) ∈ τ) (hb : (β, false) ∈ τ)
  | orFalseLeft (α β : Form) (hab : (.or α β, false) ∈ τ) (ha : (α, true) ∈ τ)
  | orFalseRight (α β : Form) (hab : (.or α β, false) ∈ τ) (hb : (β, true) ∈ τ)
  | impTrue (α β : Form) (hab : (.imp α β, true) ∈ τ) (ha : (α, true) ∈ τ) (hb : (β, false) ∈ τ)
  | impFalseLeft (α β : Form) (hab : (.imp α β, false) ∈ τ) (ha : (α, false) ∈ τ)
  | impFalseRight (α β : Form) (hab : (.imp α β, false) ∈ τ) (hb : (β, true) ∈ τ)

/-- Forgetful projection from `LieWitness τ` to `IsImmediateLie τ`. -/
theorem LieWitness.toIsImmediateLie {τ : LiarState} : LieWitness τ → IsImmediateLie τ
  | .clash ψ ht hf => .clash ψ ht hf
  | .botTrue hb => .botTrue hb
  | .negSame α b hn ha => .negSame α b hn ha
  | .andTrueLeft α β hab ha => .andTrueLeft α β hab ha
  | .andTrueRight α β hab hb => .andTrueRight α β hab hb
  | .andFalse α β hab ha hb => .andFalse α β hab ha hb
  | .orTrue α β hab ha hb => .orTrue α β hab ha hb
  | .orFalseLeft α β hab ha => .orFalseLeft α β hab ha
  | .orFalseRight α β hab hb => .orFalseRight α β hab hb
  | .impTrue α β hab ha hb => .impTrue α β hab ha hb
  | .impFalseLeft α β hab ha => .impFalseLeft α β hab ha
  | .impFalseRight α β hab hb => .impFalseRight α β hab hb

/-- Check whether a single entry `p ∈ τ` is the principal formula of a 1-step lie in `τ`. -/
def findEntryLieWitness (τ : LiarState) (p : Form × Bool) (hp : p ∈ τ) : Option (LieWitness τ) :=
  match p, hp with
  | (ψ, true), hp =>
      if hcl : (ψ, false) ∈ τ then some (.clash ψ hp hcl)
      else match ψ, hp with
        | .bot, hp => some (.botTrue hp)
        | .neg α, hp => if ha : (α, true) ∈ τ then some (.negSame α true hp ha) else none
        | .and α β, hp =>
            if ha : (α, false) ∈ τ then some (.andTrueLeft α β hp ha)
            else if hb : (β, false) ∈ τ then some (.andTrueRight α β hp hb)
            else none
        | .or α β, hp =>
            if ha : (α, false) ∈ τ then
              if hb : (β, false) ∈ τ then some (.orTrue α β hp ha hb) else none
            else none
        | .imp α β, hp =>
            if ha : (α, true) ∈ τ then
              if hb : (β, false) ∈ τ then some (.impTrue α β hp ha hb) else none
            else none
        | .var _, _ => none
  | (ψ, false), hp =>
      if hcl : (ψ, true) ∈ τ then some (.clash ψ hcl hp)
      else match ψ, hp with
        | .neg α, hp => if ha : (α, false) ∈ τ then some (.negSame α false hp ha) else none
        | .and α β, hp =>
            if ha : (α, true) ∈ τ then
              if hb : (β, true) ∈ τ then some (.andFalse α β hp ha hb) else none
            else none
        | .or α β, hp =>
            if ha : (α, true) ∈ τ then some (.orFalseLeft α β hp ha)
            else if hb : (β, true) ∈ τ then some (.orFalseRight α β hp hb)
            else none
        | .imp α β, hp =>
            if ha : (α, false) ∈ τ then some (.impFalseLeft α β hp ha)
            else if hb : (β, true) ∈ τ then some (.impFalseRight α β hp hb)
            else none
        | .var _, _ => none
        | .bot, _ => none

private theorem findEntryLieWitness_ne_none_of_principal (τ : LiarState) :
    ∀ {p : Form × Bool} (hp : p ∈ τ),
      ((p.2 = true ∧ (p.1, false) ∈ τ) ∨
       (p = (.bot, true)) ∨
       (∃ α b, p = (.neg α, b) ∧ (α, b) ∈ τ) ∨
       (∃ α β, p = (.and α β, true) ∧ ((α, false) ∈ τ ∨ (β, false) ∈ τ)) ∨
       (∃ α β, p = (.and α β, false) ∧ (α, true) ∈ τ ∧ (β, true) ∈ τ) ∨
       (∃ α β, p = (.or α β, true) ∧ (α, false) ∈ τ ∧ (β, false) ∈ τ) ∨
       (∃ α β, p = (.or α β, false) ∧ ((α, true) ∈ τ ∨ (β, true) ∈ τ)) ∨
       (∃ α β, p = (.imp α β, true) ∧ (α, true) ∈ τ ∧ (β, false) ∈ τ) ∨
       (∃ α β, p = (.imp α β, false) ∧ ((α, false) ∈ τ ∨ (β, true) ∈ τ))) →
      findEntryLieWitness τ p hp ≠ none := by
  intro p hp hcases hnone
  rcases p with ⟨ψ, (_ | _)⟩
  · -- b = false
    dsimp only [findEntryLieWitness] at hnone
    split_ifs at hnone with hcl
    rcases hcases with ⟨hb, _⟩ | heq | ⟨α, b, heq, ha⟩ | ⟨α, β, heq, _⟩ |
      ⟨α, β, heq, ha, hb⟩ | ⟨α, β, heq, _⟩ | ⟨α, β, heq, hor⟩ | ⟨α, β, heq, _⟩ | ⟨α, β, heq, himp⟩
    · cases hb
    · cases heq
    · injection heq with hψ hb; subst hψ; subst hb
      simp [ha] at hnone
    · cases heq
    · injection heq with hψ _; subst hψ
      simp [ha, hb] at hnone
    · cases heq
    · injection heq with hψ _; subst hψ
      dsimp only at hnone
      rcases hor with ha | hb
      · simp [ha] at hnone
      · by_cases ha' : (α, true) ∈ τ <;> simp [ha', hb] at hnone
    · cases heq
    · injection heq with hψ _; subst hψ
      dsimp only at hnone
      rcases himp with ha | hb
      · simp [ha] at hnone
      · by_cases ha' : (α, false) ∈ τ <;> simp [ha', hb] at hnone
  · -- b = true
    dsimp only [findEntryLieWitness] at hnone
    split_ifs at hnone with hcl
    rcases hcases with ⟨_, hf⟩ | heq | ⟨α, b, heq, ha⟩ | ⟨α, β, heq, hand⟩ |
      ⟨α, β, heq, _⟩ | ⟨α, β, heq, ha, hb⟩ | ⟨α, β, heq, _⟩ | ⟨α, β, heq, ha, hb⟩ | ⟨α, β, heq, _⟩
    · exact hcl hf
    · injection heq with hψ _; subst hψ
      simp at hnone
    · injection heq with hψ hb; subst hψ; subst hb
      simp [ha] at hnone
    · injection heq with hψ _; subst hψ
      dsimp only at hnone
      rcases hand with ha | hb
      · simp [ha] at hnone
      · by_cases ha' : (α, false) ∈ τ <;> simp [ha', hb] at hnone
    · cases heq
    · injection heq with hψ _; subst hψ
      simp [ha, hb] at hnone
    · cases heq
    · injection heq with hψ _; subst hψ
      simp [ha, hb] at hnone
    · cases heq

private def scanLieWitness (τ : LiarState) :
    ∀ (rem : LiarState), (∀ p ∈ rem, p ∈ τ) → Option (LieWitness τ)
  | [], _ => none
  | p :: ps, hsub =>
      match findEntryLieWitness τ p (hsub p List.mem_cons_self) with
      | some w => some w
      | none => scanLieWitness τ ps (fun q hq => hsub q (List.mem_cons_of_mem _ hq))

private theorem scanLieWitness_none_forall (τ : LiarState) :
    ∀ (rem : LiarState) (hsub : ∀ p ∈ rem, p ∈ τ),
      scanLieWitness τ rem hsub = none →
      ∀ q (hmem : q ∈ rem), findEntryLieWitness τ q (hsub q hmem) = none
  | [], _, _, _, hmem => by cases hmem
  | p :: ps, hsub, hnone, q, hmem => by
      dsimp only [scanLieWitness] at hnone
      rcases List.mem_cons.mp hmem with hqp | htail
      · subst hqp
        cases hw : findEntryLieWitness τ q (hsub q List.mem_cons_self) with
        | none => rfl
        | some w => rw [hw] at hnone; cases hnone
      · cases hw : findEntryLieWitness τ p (hsub p List.mem_cons_self) with
        | none =>
            rw [hw] at hnone
            exact scanLieWitness_none_forall τ ps _ hnone q htail
        | some w => rw [hw] at hnone; cases hnone

/-- Search `τ` computably for a `LieWitness τ`, returning `some w` iff `IsImmediateLie τ` holds. -/
def findLieWitness (τ : LiarState) : Option (LieWitness τ) :=
  scanLieWitness τ τ (fun _ hp => hp)

/-- If `findLieWitness τ = none`, then `¬IsImmediateLie τ`. -/
theorem not_isImmediateLie_of_findLieWitness_none {τ : LiarState}
    (hnone : findLieWitness τ = none) : ¬IsImmediateLie τ := by
  have hall := scanLieWitness_none_forall τ τ (fun _ hp => hp) hnone
  intro hlie
  cases hlie with
  | clash ψ ht hf =>
      exact findEntryLieWitness_ne_none_of_principal τ ht (Or.inl ⟨rfl, hf⟩) (hall _ ht)
  | botTrue hb =>
      exact findEntryLieWitness_ne_none_of_principal τ hb (Or.inr (Or.inl rfl)) (hall _ hb)
  | negSame α b hn ha =>
      exact findEntryLieWitness_ne_none_of_principal τ hn
        (Or.inr (Or.inr (Or.inl ⟨α, b, rfl, ha⟩))) (hall _ hn)
  | andTrueLeft α β hab ha =>
      exact findEntryLieWitness_ne_none_of_principal τ hab
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, β, rfl, Or.inl ha⟩)))) (hall _ hab)
  | andTrueRight α β hab hb =>
      exact findEntryLieWitness_ne_none_of_principal τ hab
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, β, rfl, Or.inr hb⟩)))) (hall _ hab)
  | andFalse α β hab ha hb =>
      exact findEntryLieWitness_ne_none_of_principal τ hab
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, β, rfl, ha, hb⟩))))) (hall _ hab)
  | orTrue α β hab ha hb =>
      exact findEntryLieWitness_ne_none_of_principal τ hab
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, β, rfl, ha, hb⟩)))))) (hall _ hab)
  | orFalseLeft α β hab ha =>
      exact findEntryLieWitness_ne_none_of_principal τ hab
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, β, rfl, Or.inl ha⟩)))))))
        (hall _ hab)
  | orFalseRight α β hab hb =>
      exact findEntryLieWitness_ne_none_of_principal τ hab
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, β, rfl, Or.inr hb⟩)))))))
        (hall _ hab)
  | impTrue α β hab ha hb =>
      exact findEntryLieWitness_ne_none_of_principal τ hab
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, β, rfl, ha, hb⟩))))))))
        (hall _ hab)
  | impFalseLeft α β hab ha =>
      exact findEntryLieWitness_ne_none_of_principal τ hab
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨α, β, rfl, Or.inl ha⟩))))))))
        (hall _ hab)
  | impFalseRight α β hab hb =>
      exact findEntryLieWitness_ne_none_of_principal τ hab
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨α, β, rfl, Or.inr hb⟩))))))))
        (hall _ hab)

/-- Computable, `Classical.choice`-free extraction of `LieWitness τ : Type` from `IsImmediateLie τ`. -/
def extractLieWitness (τ : LiarState) (h : IsImmediateLie τ) : LieWitness τ :=
  match hopt : findLieWitness τ with
  | some w => w
  | none => False.elim (not_isImmediateLie_of_findLieWitness_none hopt h)

/-- Executable Boolean checker for `IsImmediateLie τ`. -/
def isImmediateLieBool (τ : LiarState) : Bool :=
  (findLieWitness τ).isSome

/-- Exact reflection `isImmediateLieBool τ = true ↔ IsImmediateLie τ`. -/
theorem isImmediateLieBool_eq_true_iff (τ : LiarState) :
    isImmediateLieBool τ = true ↔ IsImmediateLie τ := by
  dsimp only [isImmediateLieBool]
  cases hopt : findLieWitness τ with
  | some w =>
      simp only [Option.isSome_some, true_iff]
      exact w.toIsImmediateLie
  | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      exact not_isImmediateLie_of_findLieWitness_none hopt

/-- Computable `Decidable` instance for `IsImmediateLie τ`. -/
instance instDecidableIsImmediateLie (τ : LiarState) : Decidable (IsImmediateLie τ) :=
  match hopt : findLieWitness τ with
  | some w => isTrue w.toIsImmediateLie
  | none => isFalse (not_isImmediateLie_of_findLieWitness_none hopt)

/-- Monotonicity of `IsImmediateLie` under subset inclusion of `LiarState` entries. -/
theorem IsImmediateLie.mono {τ τ' : LiarState} (hsub : ∀ p ∈ τ, p ∈ τ')
    (h : IsImmediateLie τ) : IsImmediateLie τ' := by
  cases h with
  | clash ψ ht hf => exact .clash ψ (hsub _ ht) (hsub _ hf)
  | botTrue hb => exact .botTrue (hsub _ hb)
  | negSame α b hn ha => exact .negSame α b (hsub _ hn) (hsub _ ha)
  | andTrueLeft α β hab ha => exact .andTrueLeft α β (hsub _ hab) (hsub _ ha)
  | andTrueRight α β hab hb => exact .andTrueRight α β (hsub _ hab) (hsub _ hb)
  | andFalse α β hab ha hb => exact .andFalse α β (hsub _ hab) (hsub _ ha) (hsub _ hb)
  | orTrue α β hab ha hb => exact .orTrue α β (hsub _ hab) (hsub _ ha) (hsub _ hb)
  | orFalseLeft α β hab ha => exact .orFalseLeft α β (hsub _ hab) (hsub _ ha)
  | orFalseRight α β hab hb => exact .orFalseRight α β (hsub _ hab) (hsub _ hb)
  | impTrue α β hab ha hb => exact .impTrue α β (hsub _ hab) (hsub _ ha) (hsub _ hb)
  | impFalseLeft α β hab ha => exact .impFalseLeft α β (hsub _ hab) (hsub _ ha)
  | impFalseRight α β hab hb => exact .impFalseRight α β (hsub _ hab) (hsub _ hb)

/-- Predicate asserting that Boolean valuation `α` agrees with every claimed pair `(ψ, b) ∈ τ`. -/
def StateConsistentWith (α : Nat → Bool) (τ : LiarState) : Prop :=
  ∀ ψ b, (ψ, b) ∈ τ → ψ.eval α = b

/-- Soundness of `IsImmediateLie`: no state consistent with a valuation `α` can contain a lie. -/
theorem isImmediateLie_not_consistent {α : Nat → Bool} {τ : LiarState}
    (hlie : IsImmediateLie τ) (hcons : StateConsistentWith α τ) : False := by
  cases hlie with
  | clash ψ ht hf =>
      have e1 := hcons ψ true ht
      have e2 := hcons ψ false hf
      rw [e1] at e2; cases e2
  | botTrue hb =>
      have e := hcons .bot true hb
      cases e
  | negSame φ b hn ha =>
      have e1 := hcons (.neg φ) b hn
      have e2 := hcons φ b ha
      simp only [Form.eval, e2] at e1
      cases b <;> cases e1
  | andTrueLeft φ ψ hab ha =>
      have e1 := hcons (.and φ ψ) true hab
      have e2 := hcons φ false ha
      simp [Form.eval, e2] at e1
  | andTrueRight φ ψ hab hb =>
      have e1 := hcons (.and φ ψ) true hab
      have e2 := hcons ψ false hb
      simp [Form.eval, e2] at e1
  | andFalse φ ψ hab ha hb =>
      have e1 := hcons (.and φ ψ) false hab
      have e2 := hcons φ true ha
      have e3 := hcons ψ true hb
      simp [Form.eval, e2, e3] at e1
  | orTrue φ ψ hab ha hb =>
      have e1 := hcons (.or φ ψ) true hab
      have e2 := hcons φ false ha
      have e3 := hcons ψ false hb
      simp [Form.eval, e2, e3] at e1
  | orFalseLeft φ ψ hab ha =>
      have e1 := hcons (.or φ ψ) false hab
      have e2 := hcons φ true ha
      simp [Form.eval, e2] at e1
  | orFalseRight φ ψ hab hb =>
      have e1 := hcons (.or φ ψ) false hab
      have e2 := hcons ψ true hb
      simp [Form.eval, e2] at e1
  | impTrue φ ψ hab ha hb =>
      have e1 := hcons (.imp φ ψ) true hab
      have e2 := hcons φ true ha
      have e3 := hcons ψ false hb
      simp [Form.eval, e2, e3] at e1
  | impFalseLeft φ ψ hab ha =>
      have e1 := hcons (.imp φ ψ) false hab
      have e2 := hcons φ false ha
      simp [Form.eval, e2] at e1
  | impFalseRight φ ψ hab hb =>
      have e1 := hcons (.imp φ ψ) false hab
      have e2 := hcons ψ true hb
      simp [Form.eval, e2] at e1

/-- Clamp all formulas in a `LiarState` to variable indices `< N`. -/
def clampState (N : Nat) (τ : LiarState) : LiarState :=
  τ.map (fun p => (p.1.clampVars N, p.2))

/-- Check that every formula in `τ` uses only variable indices `< N`. -/
def varsBoundedState (N : Nat) (τ : LiarState) : Bool :=
  τ.all (fun p => p.1.varsBounded N)

/-- `cnfInitState cnf` uses only variable indices `< n`. -/
theorem varsBoundedState_cnfInitState {n : Nat} (cnf : CNF n) :
    varsBoundedState n (cnfInitState cnf) = true := by
  simp only [varsBoundedState, cnfInitState, initState, List.all_map, Function.comp_def]
  exact List.all_eq_true.mpr fun c _ => varsBounded_clauseToForm c

/-- States with `varsBoundedState N τ = true` are fixed points of `clampState N`. -/
theorem clampState_eq_self_of_varsBounded {N : Nat} {τ : LiarState}
    (h : varsBoundedState N τ = true) : clampState N τ = τ := by
  induction τ with
  | nil => rfl
  | cons p ps ih =>
      rcases p with ⟨φ, b⟩
      simp only [varsBoundedState, List.all_cons, Bool.and_eq_true] at h
      simp only [clampState, List.map_cons, Form.clampVars_eq_self_of_varsBounded h.1]
      exact congrArg ((φ, b) :: ·) (ih h.2)

/-- Homomorphic preservation of `IsImmediateLie` under variable clamping `clampState N`. -/
theorem IsImmediateLie.clamp (N : Nat) {τ : LiarState}
    (h : IsImmediateLie τ) : IsImmediateLie (clampState N τ) := by
  have hm : ∀ (ψ : Form) (b : Bool), (ψ, b) ∈ τ → (ψ.clampVars N, b) ∈ clampState N τ :=
    fun ψ b hmem => List.mem_map.mpr ⟨(ψ, b), hmem, rfl⟩
  cases h with
  | clash ψ ht hf => exact .clash (ψ.clampVars N) (hm ψ true ht) (hm ψ false hf)
  | botTrue hb => exact .botTrue (hm .bot true hb)
  | negSame α b hn ha => exact .negSame (α.clampVars N) b (hm (.neg α) b hn) (hm α b ha)
  | andTrueLeft α β hab ha =>
      exact .andTrueLeft (α.clampVars N) (β.clampVars N) (hm (.and α β) true hab) (hm α false ha)
  | andTrueRight α β hab hb =>
      exact .andTrueRight (α.clampVars N) (β.clampVars N) (hm (.and α β) true hab) (hm β false hb)
  | andFalse α β hab ha hb =>
      exact .andFalse (α.clampVars N) (β.clampVars N) (hm (.and α β) false hab)
        (hm α true ha) (hm β true hb)
  | orTrue α β hab ha hb =>
      exact .orTrue (α.clampVars N) (β.clampVars N) (hm (.or α β) true hab)
        (hm α false ha) (hm β false hb)
  | orFalseLeft α β hab ha =>
      exact .orFalseLeft (α.clampVars N) (β.clampVars N) (hm (.or α β) false hab) (hm α true ha)
  | orFalseRight α β hab hb =>
      exact .orFalseRight (α.clampVars N) (β.clampVars N) (hm (.or α β) false hab) (hm β true hb)
  | impTrue α β hab ha hb =>
      exact .impTrue (α.clampVars N) (β.clampVars N) (hm (.imp α β) true hab)
        (hm α true ha) (hm β false hb)
  | impFalseLeft α β hab ha =>
      exact .impFalseLeft (α.clampVars N) (β.clampVars N) (hm (.imp α β) false hab) (hm α false ha)
  | impFalseRight α β hab hb =>
      exact .impFalseRight (α.clampVars N) (β.clampVars N) (hm (.imp α β) false hab) (hm β true hb)

/-! ## Section 3: Prover Trees, Strategies, Liar Survival, & Constructive Determinacy -/

/-- Explicit Prover query decision tree (`leaf` stops at an immediate lie; `query θ onFalse onTrue`
queries `θ : Form` and branches on Liar's `false` / `true` response). -/
inductive ProverTree where
  | leaf
  | query (θ : Form) (onFalse : ProverTree) (onTrue : ProverTree)
  deriving DecidableEq, Repr, Inhabited

namespace ProverTree

/-- Number of leaves in a `ProverTree`. -/
def leaves : ProverTree → Nat
  | .leaf => 1
  | .query _ t₀ t₁ => t₀.leaves + t₁.leaves

/-- Worst-case number of Prover query rounds (height of `ProverTree`). -/
def rounds : ProverTree → Nat
  | .leaf => 0
  | .query _ t₀ t₁ => 1 + max t₀.rounds t₁.rounds

/-- Maximum `Form.size` over all formulas queried in `T` (`0` if `T = .leaf`). -/
def maxFormSize : ProverTree → Nat
  | .leaf => 0
  | .query θ t₀ t₁ => max θ.size (max t₀.maxFormSize t₁.maxFormSize)

/-- Maximum `Form.altDepth` over all formulas queried in `T` (`0` if `T = .leaf`). -/
def maxAltDepth : ProverTree → Nat
  | .leaf => 0
  | .query θ t₀ t₁ => max θ.altDepth (max t₀.maxAltDepth t₁.maxAltDepth)

/-- Every `ProverTree` has at least one leaf (`1 ≤ T.leaves`). -/
theorem leaves_pos : ∀ T : ProverTree, 1 ≤ T.leaves
  | .leaf => Nat.le_refl 1
  | .query _ t₀ t₁ => by
      have h₀ := leaves_pos t₀
      simp only [leaves]; omega

/-- A `ProverTree` of height `T.rounds` has at most `2 ^ T.rounds` leaves. -/
theorem leaves_le_two_pow_rounds : ∀ T : ProverTree, T.leaves ≤ 2 ^ T.rounds
  | .leaf => Nat.le_refl 1
  | .query _ t₀ t₁ => by
      have ih₀ := leaves_le_two_pow_rounds t₀
      have ih₁ := leaves_le_two_pow_rounds t₁
      have hm₀ : 2 ^ t₀.rounds ≤ 2 ^ (max t₀.rounds t₁.rounds) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have hm₁ : 2 ^ t₁.rounds ≤ 2 ^ (max t₀.rounds t₁.rounds) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      simp only [leaves, rounds, Nat.add_comm 1, Nat.pow_succ]
      omega

/-- Predicate asserting that every queried formula in `T` satisfies `P`. -/
def AllQueries (P : Form → Prop) : ProverTree → Prop
  | .leaf => True
  | .query θ t₀ t₁ => P θ ∧ t₀.AllQueries P ∧ t₁.AllQueries P

/-- Winning condition: `T.WinsFrom τ` holds iff every path through `T` from `τ` ends at a leaf
satisfying `IsImmediateLie`. -/
def WinsFrom : ProverTree → LiarState → Prop
  | .leaf, τ => IsImmediateLie τ
  | .query θ t₀ t₁, τ => t₀.WinsFrom ((θ, false) :: τ) ∧ t₁.WinsFrom ((θ, true) :: τ)

/-- Monotonicity of `WinsFrom` under state inclusion. -/
theorem WinsFrom.mono {T : ProverTree} {τ τ' : LiarState}
    (hsub : ∀ p ∈ τ, p ∈ τ') (h : T.WinsFrom τ) : T.WinsFrom τ' := by
  induction T generalizing τ τ' with
  | leaf => exact IsImmediateLie.mono hsub h
  | query θ _ _ ih₀ ih₁ =>
      exact ⟨ih₀ (fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hm
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub p hm)) h.1,
        ih₁ (fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hm
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub p hm)) h.2⟩

/-- Apply `Form.clampVars N` to every queried formula in `T`. -/
def clamp (N : Nat) : ProverTree → ProverTree
  | .leaf => .leaf
  | .query θ t₀ t₁ => .query (θ.clampVars N) (t₀.clamp N) (t₁.clamp N)

/-- Clamping preserves `leaves`, `rounds`, `maxFormSize`, and `maxAltDepth`. -/
@[simp] theorem clamp_metrics (N : Nat) :
    ∀ T : ProverTree,
      (T.clamp N).leaves = T.leaves ∧
      (T.clamp N).rounds = T.rounds ∧
      (T.clamp N).maxFormSize = T.maxFormSize ∧
      (T.clamp N).maxAltDepth = T.maxAltDepth
  | .leaf => ⟨rfl, rfl, rfl, rfl⟩
  | .query θ t₀ t₁ => by
      obtain ⟨hl₀, hr₀, hs₀, hd₀⟩ := clamp_metrics N t₀
      obtain ⟨hl₁, hr₁, hs₁, hd₁⟩ := clamp_metrics N t₁
      simp [clamp, leaves, rounds, maxFormSize, maxAltDepth, hl₀, hr₀, hs₀, hd₀, hl₁, hr₁, hs₁, hd₁]

/-- Clamping a winning `ProverTree` from `τ` wins from `clampState N τ`. -/
theorem WinsFrom.clamp (N : Nat) {T : ProverTree} {τ : LiarState}
    (h : T.WinsFrom τ) : (T.clamp N).WinsFrom (clampState N τ) := by
  induction T generalizing τ with
  | leaf => exact IsImmediateLie.clamp N h
  | query _ _ _ ih₀ ih₁ => exact ⟨ih₀ h.1, ih₁ h.2⟩

end ProverTree

/-- Round-indexed, state-indexed winning Prover strategy in `≤ r` rounds from `τ`. -/
inductive ProverStrategy : Nat → LiarState → Type where
  | immediate {r : Nat} {τ : LiarState} (h : IsImmediateLie τ) : ProverStrategy r τ
  | query {r : Nat} {τ : LiarState} (θ : Form)
      (onFalse : ProverStrategy r ((θ, false) :: τ))
      (onTrue : ProverStrategy r ((θ, true) :: τ)) : ProverStrategy (r + 1) τ

/-- Forget the state/round indices of `ProverStrategy r τ` to obtain an explicit `ProverTree`. -/
def ProverStrategy.toTree : {r : Nat} → {τ : LiarState} → ProverStrategy r τ → ProverTree
  | _, _, .immediate _ => .leaf
  | _, _, .query θ s₀ s₁ => .query θ s₀.toTree s₁.toTree

/-- `S.toTree` wins from `τ` and uses at most `r` rounds (hence `≤ 2 ^ r` leaves). -/
theorem ProverStrategy.toTree_spec :
    ∀ {r : Nat} {τ : LiarState} (S : ProverStrategy r τ),
      S.toTree.WinsFrom τ ∧ S.toTree.rounds ≤ r ∧ S.toTree.leaves ≤ 2 ^ r
  | r, _, .immediate h =>
      ⟨h, Nat.zero_le r, Nat.one_le_pow r 2 (by omega)⟩
  | r + 1, _, .query _ s₀ s₁ => by
      obtain ⟨hw₀, hr₀, _⟩ := s₀.toTree_spec
      obtain ⟨hw₁, hr₁, _⟩ := s₁.toTree_spec
      have hr : (ProverStrategy.query _ s₀ s₁).toTree.rounds ≤ r + 1 := by
        simp only [toTree, ProverTree.rounds]; omega
      exact ⟨⟨hw₀, hw₁⟩, hr,
        Nat.le_trans (ProverStrategy.query _ s₀ s₁).toTree.leaves_le_two_pow_rounds
          (Nat.pow_le_pow_right (by omega) hr)⟩

/-- Lift a winning `ProverTree` of `≤ r` rounds into an indexed `ProverStrategy r τ`. -/
def ProverTree.toStrategy :
    ∀ (T : ProverTree) {r : Nat} {τ : LiarState},
      T.rounds ≤ r → T.WinsFrom τ → ProverStrategy r τ
  | .leaf, _, _, _, hw => .immediate hw
  | .query θ t₀ t₁, 0, _, hr, _ => by
      simp only [ProverTree.rounds] at hr; omega
  | .query θ t₀ t₁, r + 1, _, hr, ⟨hw₀, hw₁⟩ =>
      .query θ
        (t₀.toStrategy (by simp only [ProverTree.rounds] at hr; omega) hw₀)
        (t₁.toStrategy (by simp only [ProverTree.rounds] at hr; omega) hw₁)

/-- Prover wins the unrestricted Buss–Pudlák Prover–Liar game in `≤ r` rounds from `τ`. -/
def ProverWinsIn (r : Nat) (τ : LiarState) : Prop :=
  Nonempty (ProverStrategy r τ)

/-- Exact equivalence between `ProverWinsIn r τ` and existence of a winning `ProverTree` of `≤ r` rounds. -/
theorem proverWinsIn_iff_exists_tree (r : Nat) (τ : LiarState) :
    ProverWinsIn r τ ↔ ∃ T : ProverTree, T.rounds ≤ r ∧ T.WinsFrom τ := by
  constructor
  · rintro ⟨S⟩
    obtain ⟨hw, hr, _⟩ := S.toTree_spec
    exact ⟨S.toTree, hr, hw⟩
  · rintro ⟨T, hr, hw⟩
    exact ⟨T.toStrategy hr hw⟩

/-- Soundness of the Prover–Liar game: if `StateConsistentWith α τ`, Prover cannot win in any `r`. -/
theorem not_proverWinsIn_of_consistent {α : Nat → Bool} {r : Nat} {τ : LiarState}
    (hcons : StateConsistentWith α τ) : ¬ProverWinsIn r τ := by
  rintro ⟨S⟩
  induction S with
  | immediate hlie => exact isImmediateLie_not_consistent hlie hcons
  | query θ _ _ ih₀ ih₁ =>
      cases hθ : θ.eval α
      · refine ih₀ fun ψ b hp => ?_
        rcases List.mem_cons.mp hp with heq | hm
        · injection heq with h1 h2; subst h1; subst h2; exact hθ
        · exact hcons ψ b hm
      · refine ih₁ fun ψ b hp => ?_
        rcases List.mem_cons.mp hp with heq | hm
        · injection heq with h1 h2; subst h1; subst h2; exact hθ
        · exact hcons ψ b hm

/-- Liar survives `r` rounds of the unrestricted Prover–Liar game from `τ` against all queries. -/
def LiarSurvives : Nat → LiarState → Prop
  | 0, τ => ¬IsImmediateLie τ
  | r + 1, τ => ¬IsImmediateLie τ ∧
      ∀ θ : Form, LiarSurvives r ((θ, false) :: τ) ∨ LiarSurvives r ((θ, true) :: τ)

/-- Mutual exclusion: Prover winning in `≤ r` rounds and Liar surviving `r` rounds cannot both hold. -/
theorem proverWinsIn_not_liarSurvives {r : Nat} {τ : LiarState}
    (hw : ProverWinsIn r τ) : ¬LiarSurvives r τ := by
  obtain ⟨S⟩ := hw
  induction S with
  | @immediate k σ hlie =>
      cases k with
      | zero => exact fun hnl => hnl hlie
      | succ _ => exact fun ⟨hnl, _⟩ => hnl hlie
  | query θ _ _ ih₀ ih₁ =>
      rintro ⟨_, hstep⟩
      rcases hstep θ with h₀ | h₁
      · exact ih₀ h₀
      · exact ih₁ h₁

/-- Round-indexed Prover strategy restricted to querying formulas from a finite list `Q`. -/
inductive ProverStrategyAllowed (Q : List Form) : Nat → LiarState → Type where
  | immediate {r : Nat} {τ : LiarState} (h : IsImmediateLie τ) : ProverStrategyAllowed Q r τ
  | query {r : Nat} {τ : LiarState} (θ : Form) (hθ : θ ∈ Q)
      (onFalse : ProverStrategyAllowed Q r ((θ, false) :: τ))
      (onTrue : ProverStrategyAllowed Q r ((θ, true) :: τ)) :
      ProverStrategyAllowed Q (r + 1) τ

/-- Forget the query-set witness to obtain an unrestricted `ProverStrategy r τ`. -/
def ProverStrategyAllowed.toUnrestricted {Q : List Form} :
    {r : Nat} → {τ : LiarState} → ProverStrategyAllowed Q r τ → ProverStrategy r τ
  | _, _, .immediate h => .immediate h
  | _, _, .query θ _ s₀ s₁ => .query θ s₀.toUnrestricted s₁.toUnrestricted

/-- Convert `ProverStrategyAllowed Q r τ` to a `ProverTree` whose queries all belong to `Q`. -/
def ProverStrategyAllowed.toTree {Q : List Form} {r : Nat} {τ : LiarState}
    (S : ProverStrategyAllowed Q r τ) : ProverTree :=
  S.toUnrestricted.toTree

/-- `S.toTree` wins from `τ`, uses `≤ r` rounds, and queries only formulas in `Q`. -/
theorem ProverStrategyAllowed.toTree_spec {Q : List Form} :
    ∀ {r : Nat} {τ : LiarState} (S : ProverStrategyAllowed Q r τ),
      S.toTree.WinsFrom τ ∧ S.toTree.rounds ≤ r ∧ S.toTree.AllQueries (· ∈ Q)
  | r, _, .immediate h => ⟨h, Nat.zero_le r, trivial⟩
  | _ + 1, _, .query _ hθ s₀ s₁ => by
      obtain ⟨hw₀, hr₀, hq₀⟩ := s₀.toTree_spec
      obtain ⟨hw₁, hr₁, hq₁⟩ := s₁.toTree_spec
      dsimp only [toTree] at hr₀ hr₁
      exact ⟨⟨hw₀, hw₁⟩, by simp only [toTree, toUnrestricted, ProverStrategy.toTree,
        ProverTree.rounds]; omega, ⟨hθ, hq₀, hq₁⟩⟩

/-- Prover wins in `≤ r` rounds from `τ` using only queries in `Q`. -/
def ProverWinsInAllowed (Q : List Form) (r : Nat) (τ : LiarState) : Prop :=
  Nonempty (ProverStrategyAllowed Q r τ)

/-- Liar survives `r` rounds from `τ` against all Prover queries in `Q`. -/
def LiarSurvivesAllowed (Q : List Form) : Nat → LiarState → Prop
  | 0, τ => ¬IsImmediateLie τ
  | r + 1, τ => ¬IsImmediateLie τ ∧
      ∀ θ ∈ Q, LiarSurvivesAllowed Q r ((θ, false) :: τ) ∨
        LiarSurvivesAllowed Q r ((θ, true) :: τ)

/-- Executable backward-induction game solver for `ProverWinsInAllowed Q r τ`. -/
def proverWinsAllowedBool (Q : List Form) : Nat → LiarState → Bool
  | 0, τ => isImmediateLieBool τ
  | r + 1, τ =>
      isImmediateLieBool τ ||
        Q.any (fun θ =>
          proverWinsAllowedBool Q r ((θ, false) :: τ) &&
            proverWinsAllowedBool Q r ((θ, true) :: τ))

private def findWinningQuery (Q : List Form) (r : Nat) (τ : LiarState) :
    ∀ (rem : List Form), (∀ θ ∈ rem, θ ∈ Q) →
      rem.any (fun θ =>
        proverWinsAllowedBool Q r ((θ, false) :: τ) &&
          proverWinsAllowedBool Q r ((θ, true) :: τ)) = true →
      { θ : Form // θ ∈ Q ∧
        proverWinsAllowedBool Q r ((θ, false) :: τ) = true ∧
        proverWinsAllowedBool Q r ((θ, true) :: τ) = true }
  | [], _, hany => by simp at hany
  | θ :: θs, hsub, hany =>
      if hboth : proverWinsAllowedBool Q r ((θ, false) :: τ) = true ∧
          proverWinsAllowedBool Q r ((θ, true) :: τ) = true then
        ⟨θ, hsub θ List.mem_cons_self, hboth.1, hboth.2⟩
      else
        findWinningQuery Q r τ θs (fun ψ hψ => hsub ψ (List.mem_cons_of_mem _ hψ)) (by
          simp only [List.any_cons, Bool.or_eq_true, Bool.and_eq_true] at hany
          rcases hany with hhd | htl
          · exact absurd hhd hboth
          · exact htl)

/-- Computable extraction of `ProverStrategyAllowed Q r τ` when `proverWinsAllowedBool = true`. -/
def extractProverStrategyAllowed (Q : List Form) :
    (r : Nat) → (τ : LiarState) →
      proverWinsAllowedBool Q r τ = true → ProverStrategyAllowed Q r τ
  | 0, τ, h => .immediate ((isImmediateLieBool_eq_true_iff τ).mp h)
  | r + 1, τ, h =>
      if hlie : isImmediateLieBool τ = true then
        .immediate ((isImmediateLieBool_eq_true_iff τ).mp hlie)
      else by
        have hany : Q.any (fun θ =>
            proverWinsAllowedBool Q r ((θ, false) :: τ) &&
              proverWinsAllowedBool Q r ((θ, true) :: τ)) = true := by
          simp only [proverWinsAllowedBool, Bool.or_eq_true] at h
          exact h.resolve_left hlie
        let ⟨θ, hθ, h₀, h₁⟩ := findWinningQuery Q r τ Q (fun _ hp => hp) hany
        exact .query θ hθ
          (extractProverStrategyAllowed Q r ((θ, false) :: τ) h₀)
          (extractProverStrategyAllowed Q r ((θ, true) :: τ) h₁)

/-- Constructive extraction of `LiarSurvivesAllowed Q r τ` when `proverWinsAllowedBool = false`. -/
theorem liarSurvivesAllowed_of_bool_false (Q : List Form) :
    ∀ (r : Nat) (τ : LiarState),
      proverWinsAllowedBool Q r τ = false → LiarSurvivesAllowed Q r τ
  | 0, τ, h => fun hlie => by
      dsimp only [proverWinsAllowedBool] at h
      have ht := (isImmediateLieBool_eq_true_iff τ).mpr hlie
      rw [h] at ht; cases ht
  | r + 1, τ, h => by
      simp only [proverWinsAllowedBool, Bool.or_eq_false_iff] at h
      obtain ⟨hnl, hany⟩ := h
      refine ⟨(fun hlie => by
        have ht := (isImmediateLieBool_eq_true_iff τ).mpr hlie
        rw [hnl] at ht; cases ht), fun θ hθ => ?_⟩
      have hθf : (proverWinsAllowedBool Q r ((θ, false) :: τ) &&
          proverWinsAllowedBool Q r ((θ, true) :: τ)) = false := by
        cases hb : proverWinsAllowedBool Q r ((θ, false) :: τ) &&
            proverWinsAllowedBool Q r ((θ, true) :: τ)
        · rfl
        · have ht : Q.any (fun ψ =>
              proverWinsAllowedBool Q r ((ψ, false) :: τ) &&
                proverWinsAllowedBool Q r ((ψ, true) :: τ)) = true :=
            List.any_eq_true.mpr ⟨θ, hθ, hb⟩
          rw [hany] at ht; cases ht
      rcases Bool.and_eq_false_iff.mp hθf with h₀ | h₁
      · exact Or.inl (liarSurvivesAllowed_of_bool_false Q r ((θ, false) :: τ) h₀)
      · exact Or.inr (liarSurvivesAllowed_of_bool_false Q r ((θ, true) :: τ) h₁)

/-- Mutual exclusion between `ProverWinsInAllowed` and `LiarSurvivesAllowed`. -/
theorem proverWinsInAllowed_not_liarSurvivesAllowed {Q : List Form} {r : Nat} {τ : LiarState}
    (hw : ProverWinsInAllowed Q r τ) : ¬LiarSurvivesAllowed Q r τ := by
  obtain ⟨S⟩ := hw
  induction S with
  | @immediate k _ hlie =>
      cases k with
      | zero => exact fun hnl => hnl hlie
      | succ _ => exact fun ⟨hnl, _⟩ => hnl hlie
  | query θ hθ _ _ ih₀ ih₁ =>
      rintro ⟨_, hstep⟩
      rcases hstep θ hθ with h₀ | h₁
      · exact ih₀ h₀
      · exact ih₁ h₁

/-- **Constructive Finite Two-Player Determinacy (`[propext, Quot.sound]`):**
Over any finite allowed query list `Q`, Prover wins in `≤ r` rounds iff Liar does NOT survive `r`
rounds (`ProverWinsInAllowed Q r τ ↔ ¬LiarSurvivesAllowed Q r τ`). -/
theorem proverWinsInAllowed_iff_not_liarSurvivesAllowed (Q : List Form) (r : Nat) (τ : LiarState) :
    ProverWinsInAllowed Q r τ ↔ ¬LiarSurvivesAllowed Q r τ := by
  constructor
  · exact proverWinsInAllowed_not_liarSurvivesAllowed
  · intro hns
    cases hb : proverWinsAllowedBool Q r τ with
    | true => exact ⟨extractProverStrategyAllowed Q r τ hb⟩
    | false => exact False.elim (hns (liarSurvivesAllowed_of_bool_false Q r τ hb))

/-- Dual form of constructive finite determinacy (`LiarSurvivesAllowed ↔ ¬ProverWinsInAllowed`). -/
theorem liarSurvivesAllowed_iff_not_proverWinsInAllowed (Q : List Form) (r : Nat) (τ : LiarState) :
    LiarSurvivesAllowed Q r τ ↔ ¬ProverWinsInAllowed Q r τ := by
  constructor
  · intro hs hw; exact proverWinsInAllowed_not_liarSurvivesAllowed hw hs
  · intro hnw
    cases hb : proverWinsAllowedBool Q r τ with
    | false => exact liarSurvivesAllowed_of_bool_false Q r τ hb
    | true => exact False.elim (hnw ⟨extractProverStrategyAllowed Q r τ hb⟩)

/-- Predicate `DepthBoundedQuery d S θ` restricting Prover queries to alternation depth `≤ d`
and AST size `≤ S`. -/
def DepthBoundedQuery (d S : Nat) (θ : Form) : Prop :=
  θ.altDepth ≤ d ∧ θ.size ≤ S

/-- Prover wins the `(d, S)`-restricted Buss–Pudlák game (`DepthBoundedLiarGame d S`) in `≤ r`
rounds from `τ`. -/
def ProverWinsDepthBounded (d S r : Nat) (τ : LiarState) : Prop :=
  ∃ T : ProverTree, T.rounds ≤ r ∧ T.AllQueries (DepthBoundedQuery d S) ∧ T.WinsFrom τ

/-- Liar survives `r` rounds of the `(d, S)`-restricted Buss–Pudlák game from `τ` against all
queries of alternation depth `≤ d` and AST size `≤ S`. -/
def LiarSurvivesDepthBounded (d S : Nat) : Nat → LiarState → Prop
  | 0, τ => ¬IsImmediateLie τ
  | r + 1, τ => ¬IsImmediateLie τ ∧
      ∀ θ : Form, DepthBoundedQuery d S θ →
        LiarSurvivesDepthBounded d S r ((θ, false) :: τ) ∨
          LiarSurvivesDepthBounded d S r ((θ, true) :: τ)

private def treeToStrategyAllowed {Q : List Form} :
    ∀ (T : ProverTree) {r : Nat} {τ : LiarState},
      T.rounds ≤ r → T.AllQueries (· ∈ Q) → T.WinsFrom τ → ProverStrategyAllowed Q r τ
  | .leaf, _, _, _, _, hw => .immediate hw
  | .query _ _ _, 0, _, hr, _, _ => by simp only [ProverTree.rounds] at hr; omega
  | .query θ t₀ t₁, r + 1, _, hr, ⟨hθ, hq₀, hq₁⟩, ⟨hw₀, hw₁⟩ =>
      .query θ hθ
        (treeToStrategyAllowed t₀ (by simp only [ProverTree.rounds] at hr; omega) hq₀ hw₀)
        (treeToStrategyAllowed t₁ (by simp only [ProverTree.rounds] at hr; omega) hq₁ hw₁)

/-- Shadowing `clampState N τ` lifts `LiarSurvivesAllowed (boundedForms N d S)` to full
infinite-variable `LiarSurvivesDepthBounded d S`. -/
theorem liarSurvivesAllowed_clamp_shadow (N d S : Nat) :
    ∀ (r : Nat) (τ : LiarState),
      LiarSurvivesAllowed (boundedForms N d S) r (clampState N τ) →
      LiarSurvivesDepthBounded d S r τ
  | 0, τ, hs => fun hlie => hs (hlie.clamp N)
  | r + 1, τ, ⟨hnl, hstep⟩ =>
      ⟨fun hlie => hnl (hlie.clamp N), fun θ ⟨hd, hsz⟩ => by
        have hmem : θ.clampVars N ∈ boundedForms N d S :=
          (mem_boundedForms_iff N d S (θ.clampVars N)).mpr
            ⟨Form.varsBounded_clampVars N θ, by simpa using hsz, by simpa using hd⟩
        rcases hstep (θ.clampVars N) hmem with h₀ | h₁
        · exact Or.inl (liarSurvivesAllowed_clamp_shadow N d S r ((θ, false) :: τ) h₀)
        · exact Or.inr (liarSurvivesAllowed_clamp_shadow N d S r ((θ, true) :: τ) h₁)⟩

/-- Reduction of `ProverWinsDepthBounded d S r τ` (over all `Nat`-indexed variables) to the finite
query game `ProverWinsInAllowed (boundedForms N d S) r τ` whenever `varsBoundedState N τ = true`. -/
theorem proverWinsDepthBounded_iff_allowed_boundedForms {N d S r : Nat} {τ : LiarState}
    (hb : varsBoundedState N τ = true) :
    ProverWinsDepthBounded d S r τ ↔ ProverWinsInAllowed (boundedForms N d S) r τ := by
  constructor
  · rintro ⟨T, hr, hq, hw⟩
    have hwC : (T.clamp N).WinsFrom τ := by
      have h := hw.clamp N
      rw [clampState_eq_self_of_varsBounded hb] at h
      exact h
    have hrC : (T.clamp N).rounds ≤ r := by rw [(T.clamp_metrics N).2.1]; exact hr
    have hqC : (T.clamp N).AllQueries (· ∈ boundedForms N d S) := by
      clear hw hwC hr hrC hb
      induction T with
      | leaf => trivial
      | query θ t₀ t₁ ih₀ ih₁ =>
          obtain ⟨⟨hd, hs⟩, hq₀, hq₁⟩ := hq
          refine ⟨(mem_boundedForms_iff N d S (θ.clampVars N)).mpr
            ⟨Form.varsBounded_clampVars N θ, by simpa using hs, by simpa using hd⟩,
            ih₀ hq₀, ih₁ hq₁⟩
    exact ⟨treeToStrategyAllowed (T.clamp N) hrC hqC hwC⟩
  · rintro ⟨S_alg⟩
    obtain ⟨hw, hr, hq⟩ := S_alg.toTree_spec
    refine ⟨S_alg.toTree, hr, ?_, hw⟩
    clear hw hr hb
    generalize S_alg.toTree = T at hq
    induction T with
    | leaf => trivial
    | query θ t₀ t₁ ih₀ ih₁ =>
        obtain ⟨hθ, hq₀, hq₁⟩ := hq
        obtain ⟨_, hs, hd⟩ := (mem_boundedForms_iff N d S θ).mp hθ
        exact ⟨⟨hd, hs⟩, ih₀ hq₀, ih₁ hq₁⟩

/-- Mutual exclusion between `ProverWinsDepthBounded` and `LiarSurvivesDepthBounded`. -/
theorem proverWinsDepthBounded_not_liarSurvivesDepthBounded {d S r : Nat} {τ : LiarState}
    (hw : ProverWinsDepthBounded d S r τ) : ¬LiarSurvivesDepthBounded d S r τ := by
  obtain ⟨T, hr, hq, hwin⟩ := hw
  induction T generalizing r τ with
  | leaf =>
      cases r with
      | zero => exact fun hnl => hnl hwin
      | succ _ => exact fun ⟨hnl, _⟩ => hnl hwin
  | query θ t₀ t₁ ih₀ ih₁ =>
      cases r with
      | zero => simp only [ProverTree.rounds] at hr; omega
      | succ r =>
          obtain ⟨hθ, hq₀, hq₁⟩ := hq
          obtain ⟨hw₀, hw₁⟩ := hwin
          rintro ⟨_, hstep⟩
          rcases hstep θ hθ with hs₀ | hs₁
          · exact ih₀ (by simp only [ProverTree.rounds] at hr; omega) hq₀ hw₀ hs₀
          · exact ih₁ (by simp only [ProverTree.rounds] at hr; omega) hq₁ hw₁ hs₁

/-- **Constructive Determinacy of the Depth- & Size-Bounded Prover–Liar Game (`[propext, Quot.sound]`):**
From any initial state `τ` with variables `< N`, Prover wins `DepthBoundedLiarGame d S` in `≤ r`
rounds iff Liar does NOT survive `r` rounds (`ProverWinsDepthBounded ↔ ¬LiarSurvivesDepthBounded`). -/
theorem proverWinsDepthBounded_iff_not_liarSurvivesDepthBounded {N d S r : Nat} {τ : LiarState}
    (hb : varsBoundedState N τ = true) :
    ProverWinsDepthBounded d S r τ ↔ ¬LiarSurvivesDepthBounded d S r τ := by
  constructor
  · exact proverWinsDepthBounded_not_liarSurvivesDepthBounded
  · intro hns
    rw [proverWinsDepthBounded_iff_allowed_boundedForms hb,
      proverWinsInAllowed_iff_not_liarSurvivesAllowed]
    intro hsa
    apply hns
    refine liarSurvivesAllowed_clamp_shadow N d S r τ ?_
    rw [clampState_eq_self_of_varsBounded hb]
    exact hsa

/-! ## Section 4: Subformula-Closed Local Consistency & Semantic Completeness -/

/-- A `LiarState` `τ` is eternally locally consistent on a formula set `S` when `S` is
subformula-closed, `τ` has no 1-step contradiction, and `τ` assigns a truth value to every `ψ ∈ S`. -/
def EternalClosedConsistent (S : List Form) (τ : LiarState) : Prop :=
  Form.SubformulaClosed S ∧ ¬IsImmediateLie τ ∧ ∀ ψ ∈ S, (ψ, true) ∈ τ ∨ (ψ, false) ∈ τ

/-- Canonical Boolean valuation extracted from `τ`: `v ↦ true` iff `(var v, true) ∈ τ`. -/
def liarValuation (τ : LiarState) (v : Nat) : Bool :=
  decide ((Form.var v, true) ∈ τ)

/-- **Truth Lemma for Locally-Consistent Subformula-Closed Liar States:**
Under `EternalClosedConsistent S τ`, every `(ψ, b) ∈ τ` with `ψ ∈ S` evaluates to `b` under
`liarValuation τ`. -/
theorem closed_consistent_truth_lemma {S : List Form} {τ : LiarState}
    (hecc : EternalClosedConsistent S τ) :
    ∀ ψ ∈ S, ∀ b : Bool, (ψ, b) ∈ τ → ψ.eval (liarValuation τ) = b := by
  obtain ⟨⟨hneg, hand, hor, himp⟩, hnl, htot⟩ := hecc
  intro ψ
  induction ψ with
  | var v =>
      intro _ b hb
      cases b with
      | true => exact decide_eq_true hb
      | false =>
          dsimp only [Form.eval, liarValuation]
          exact decide_eq_false fun ht => hnl (.clash (.var v) ht hb)
  | bot =>
      intro _ b hb
      cases b with
      | false => rfl
      | true => exact False.elim (hnl (.botTrue hb))
  | neg α ih =>
      intro hmem b hb
      have hαS := hneg α hmem
      rcases htot α hαS with hαt | hαf
      · have eα := ih hαS true hαt
        cases b with
        | false => simp [Form.eval, eα]
        | true => exact False.elim (hnl (.negSame α true hb hαt))
      · have eα := ih hαS false hαf
        cases b with
        | true => simp [Form.eval, eα]
        | false => exact False.elim (hnl (.negSame α false hb hαf))
  | and α β ihα ihβ =>
      intro hmem b hb
      obtain ⟨hαS, hβS⟩ := hand α β hmem
      rcases htot α hαS with hαt | hαf <;> rcases htot β hβS with hβt | hβf
      · have eα := ihα hαS true hαt
        have eβ := ihβ hβS true hβt
        cases b with
        | true => simp [Form.eval, eα, eβ]
        | false => exact False.elim (hnl (.andFalse α β hb hαt hβt))
      · have eβ := ihβ hβS false hβf
        cases b with
        | false => simp [Form.eval, eβ]
        | true => exact False.elim (hnl (.andTrueRight α β hb hβf))
      · have eα := ihα hαS false hαf
        cases b with
        | false => simp [Form.eval, eα]
        | true => exact False.elim (hnl (.andTrueLeft α β hb hαf))
      · have eα := ihα hαS false hαf
        cases b with
        | false => simp [Form.eval, eα]
        | true => exact False.elim (hnl (.andTrueLeft α β hb hαf))
  | or α β ihα ihβ =>
      intro hmem b hb
      obtain ⟨hαS, hβS⟩ := hor α β hmem
      rcases htot α hαS with hαt | hαf <;> rcases htot β hβS with hβt | hβf
      · have eα := ihα hαS true hαt
        cases b with
        | true => simp [Form.eval, eα]
        | false => exact False.elim (hnl (.orFalseLeft α β hb hαt))
      · have eα := ihα hαS true hαt
        cases b with
        | true => simp [Form.eval, eα]
        | false => exact False.elim (hnl (.orFalseLeft α β hb hαt))
      · have eβ := ihβ hβS true hβt
        cases b with
        | true => simp [Form.eval, eβ]
        | false => exact False.elim (hnl (.orFalseRight α β hb hβt))
      · have eα := ihα hαS false hαf
        have eβ := ihβ hβS false hβf
        cases b with
        | false => simp [Form.eval, eα, eβ]
        | true => exact False.elim (hnl (.orTrue α β hb hαf hβf))
  | imp α β ihα ihβ =>
      intro hmem b hb
      obtain ⟨hαS, hβS⟩ := himp α β hmem
      rcases htot α hαS with hαt | hαf <;> rcases htot β hβS with hβt | hβf
      · have eβ := ihβ hβS true hβt
        cases b with
        | true => simp [Form.eval, eβ]
        | false => exact False.elim (hnl (.impFalseRight α β hb hβt))
      · have eα := ihα hαS true hαt
        have eβ := ihβ hβS false hβf
        cases b with
        | false => simp [Form.eval, eα, eβ]
        | true => exact False.elim (hnl (.impTrue α β hb hαt hβf))
      · have eα := ihα hαS false hαf
        cases b with
        | true => simp [Form.eval, eα]
        | false => exact False.elim (hnl (.impFalseLeft α β hb hαf))
      · have eα := ihα hαS false hαf
        cases b with
        | true => simp [Form.eval, eα]
        | false => exact False.elim (hnl (.impFalseLeft α β hb hαf))

/-- **Subformula-Closed Consistency Implies Satisfiability (`[propext, Quot.sound]`):**
Any `EternalClosedConsistent S τ` state containing `(φ, true)` with `φ ∈ S` satisfies `φ` under
`liarValuation τ`. -/
theorem closed_consistent_implies_satisfiable {S : List Form} {τ : LiarState} {φ : Form}
    (hecc : EternalClosedConsistent S τ) (hφS : φ ∈ S) (hφτ : (φ, true) ∈ τ) :
    φ.Satisfiable :=
  ⟨liarValuation τ, closed_consistent_truth_lemma hecc φ hφS true hφτ⟩

private def querySubformulaList (φ : Form) (hunsat : φ.Unsatisfiable) :
    ∀ (rem : List Form) (τ : LiarState),
      (∀ θ ∈ rem, θ ∈ φ.subformulas) →
      (φ, true) ∈ τ →
      (∀ ψ ∈ φ.subformulas, ψ ∈ rem ∨ (ψ, true) ∈ τ ∨ (ψ, false) ∈ τ) →
      ProverStrategyAllowed φ.subformulas rem.length τ
  | [], τ, _, hφτ, hcov =>
      if hlie : IsImmediateLie τ then
        .immediate hlie
      else
        False.elim (by
          have hecc : EternalClosedConsistent φ.subformulas τ :=
            ⟨φ.subformulaClosed_subformulas, hlie, fun ψ hψ => by
              rcases hcov ψ hψ with hnil | hdone
              · cases hnil
              · exact hdone⟩
          have hsat := closed_consistent_truth_lemma hecc φ φ.self_mem_subformulas true hφτ
          have hf := hunsat (liarValuation τ)
          rw [hsat] at hf; cases hf)
  | θ :: θs, τ, hsub, hφτ, hcov =>
      .query θ (hsub θ List.mem_cons_self)
        (querySubformulaList φ hunsat θs ((θ, false) :: τ)
          (fun χ hχ => hsub χ (List.mem_cons_of_mem _ hχ))
          (List.mem_cons_of_mem _ hφτ)
          (fun ψ hψ => by
            rcases hcov ψ hψ with hmem | hdone
            · rcases List.mem_cons.mp hmem with rfl | htl
              · exact Or.inr (Or.inr List.mem_cons_self)
              · exact Or.inl htl
            · rcases hdone with ht | hf
              · exact Or.inr (Or.inl (List.mem_cons_of_mem _ ht))
              · exact Or.inr (Or.inr (List.mem_cons_of_mem _ hf))))
        (querySubformulaList φ hunsat θs ((θ, true) :: τ)
          (fun χ hχ => hsub χ (List.mem_cons_of_mem _ hχ))
          (List.mem_cons_of_mem _ hφτ)
          (fun ψ hψ => by
            rcases hcov ψ hψ with hmem | hdone
            · rcases List.mem_cons.mp hmem with rfl | htl
              · exact Or.inr (Or.inl List.mem_cons_self)
              · exact Or.inl htl
            · rcases hdone with ht | hf
              · exact Or.inr (Or.inl (List.mem_cons_of_mem _ ht))
              · exact Or.inr (Or.inr (List.mem_cons_of_mem _ hf))))

/-- **Semantic Completeness of the Buss–Pudlák Prover–Liar Game (`[propext, Quot.sound]`):**
A propositional formula `φ` is unsatisfiable if and only if Prover wins the subformula-query game
from `[(φ, true)]` in `φ.subformulas.length` (`= φ.size`) rounds. -/
theorem unsat_iff_prover_wins_subformula_queries (φ : Form) :
    φ.Unsatisfiable ↔ ProverWinsInAllowed φ.subformulas φ.subformulas.length [(φ, true)] := by
  constructor
  · intro hunsat
    exact ⟨querySubformulaList φ hunsat φ.subformulas [(φ, true)]
      (fun _ hp => hp) List.mem_cons_self (fun _ hp => Or.inl hp)⟩
  · rintro ⟨S⟩ α
    cases hev : φ.eval α with
    | false => rfl
    | true =>
        have hcons : StateConsistentWith α [(φ, true)] := by
          intro ψ b hp
          rcases List.mem_singleton.mp hp with ⟨rfl, rfl⟩
          exact hev
        exact False.elim (not_proverWinsIn_of_consistent hcons ⟨S.toUnrestricted⟩)

/-- Corollary: `φ` is unsatisfiable iff Prover wins the unrestricted `φ.size`-round game from `[(φ, true)]`. -/
theorem unsat_iff_prover_wins_unrestricted (φ : Form) :
    φ.Unsatisfiable ↔ ProverWinsIn φ.size [(φ, true)] := by
  constructor
  · intro hunsat
    obtain ⟨S⟩ := (unsat_iff_prover_wins_subformula_queries φ).mp hunsat
    rw [Form.length_subformulas] at S
    exact ⟨S.toUnrestricted⟩
  · intro hw α
    cases hev : φ.eval α with
    | false => rfl
    | true =>
        refine False.elim (not_proverWinsIn_of_consistent (α := α) (fun ψ b hp => ?_) hw)
        rcases List.mem_singleton.mp hp with ⟨rfl, rfl⟩
        exact hev

/-! ## Section 5: Pudlák (`2000`) General Asymmetric Weighted Liar Lower-Bound Theorem -/

/-- **Pudlák (`2000`) / Pudlák–Impagliazzo Asymmetric Weighted Liar Strategy:**
Generalizes literal-only Prover–Delayer games to arbitrary propositional queries satisfying
`Allowed : Form → Prop`. Liar maintains an invariant `Inv s τ` with multiplicative leaf-potential
`pot : State → Nat`:
- whenever `2 ≤ pot s`, `τ` contains no immediate lie (`¬IsImmediateLie τ`);
- on any allowed query `θ`, Liar selects exact non-negative rational weights `p₀ = q₀ / D` and
  `p₁ = q₁ / D` summing to `1` (`0 < D` and `q₀ + q₁ = D`), stepping to `s₀` when `0 < q₀` with
  `q₀ * pot s ≤ D * pot s₀` (earning `-log₂ p₀` points) and to `s₁` when `0 < q₁` with
  `q₁ * pot s ≤ D * pot s₁` (earning `-log₂ p₁` points). -/
structure WeightedLiarStrategy (Allowed : Form → Prop) where
  State : Type
  pot : State → Nat
  Inv : State → LiarState → Prop
  no_lie : ∀ s τ, Inv s τ → 2 ≤ pot s → ¬IsImmediateLie τ
  step : ∀ s τ, Inv s τ → 2 ≤ pot s → ∀ θ : Form, Allowed θ →
    ∃ (D q₀ q₁ : Nat), 0 < D ∧ q₀ + q₁ = D ∧
      (0 < q₀ → ∃ s₀, Inv s₀ ((θ, false) :: τ) ∧ q₀ * pot s ≤ D * pot s₀) ∧
      (0 < q₁ → ∃ s₁, Inv s₁ ((θ, true) :: τ) ∧ q₁ * pot s ≤ D * pot s₁)

/-- Core multiplicative induction: against a `WeightedLiarStrategy`, every winning `ProverTree`
whose queries satisfy `Allowed` has at least `L.pot s` leaves. -/
theorem weighted_liar_potential_le_leaves {Allowed : Form → Prop}
    (L : WeightedLiarStrategy Allowed) :
    ∀ (T : ProverTree) (s : L.State) (τ : LiarState),
      T.AllQueries Allowed → T.WinsFrom τ → L.Inv s τ → L.pot s ≤ T.leaves
  | .leaf, s, τ, _, hlie, hinv => by
      by_cases hge : 2 ≤ L.pot s
      · exact False.elim (L.no_lie s τ hinv hge hlie)
      · simp only [ProverTree.leaves]; omega
  | .query θ t₀ t₁, s, τ, ⟨hθ, hq₀, hq₁⟩, ⟨hw₀, hw₁⟩, hinv => by
      by_cases hge : 2 ≤ L.pot s
      · obtain ⟨D, q₀, q₁, hD, hsum, hs₀, hs₁⟩ := L.step s τ hinv hge θ hθ
        by_cases hpos₀ : 0 < q₀
        · obtain ⟨s₀, hinv₀, hmul₀⟩ := hs₀ hpos₀
          have ih₀ := weighted_liar_potential_le_leaves L t₀ s₀ ((θ, false) :: τ) hq₀ hw₀ hinv₀
          by_cases hpos₁ : 0 < q₁
          · obtain ⟨s₁, hinv₁, hmul₁⟩ := hs₁ hpos₁
            have ih₁ := weighted_liar_potential_le_leaves L t₁ s₁ ((θ, true) :: τ) hq₁ hw₁ hinv₁
            have hb₀ : q₀ * L.pot s ≤ D * t₀.leaves :=
              Nat.le_trans hmul₀ (Nat.mul_le_mul_left D ih₀)
            have hb₁ : q₁ * L.pot s ≤ D * t₁.leaves :=
              Nat.le_trans hmul₁ (Nat.mul_le_mul_left D ih₁)
            have htot : D * L.pot s ≤ D * (t₀.leaves + t₁.leaves) := by
              calc D * L.pot s
                _ = (q₀ + q₁) * L.pot s := by rw [hsum]
                _ = q₀ * L.pot s + q₁ * L.pot s := Nat.add_mul q₀ q₁ (L.pot s)
                _ ≤ D * t₀.leaves + D * t₁.leaves := Nat.add_le_add hb₀ hb₁
                _ = D * (t₀.leaves + t₁.leaves) := (Nat.mul_add D t₀.leaves t₁.leaves).symm
            exact Nat.le_of_mul_le_mul_left htot hD
          · have hq₁z : q₁ = 0 := by omega
            have hq₀D : q₀ = D := by omega
            rw [hq₀D] at hmul₀
            have hle₀ : L.pot s ≤ t₀.leaves :=
              Nat.le_trans (Nat.le_of_mul_le_mul_left hmul₀ hD) ih₀
            simp only [ProverTree.leaves]; omega
        · have hq₀z : q₀ = 0 := by omega
          have hpos₁ : 0 < q₁ := by omega
          have hq₁D : q₁ = D := by omega
          obtain ⟨s₁, hinv₁, hmul₁⟩ := hs₁ hpos₁
          have ih₁ := weighted_liar_potential_le_leaves L t₁ s₁ ((θ, true) :: τ) hq₁ hw₁ hinv₁
          rw [hq₁D] at hmul₁
          have hle₁ : L.pot s ≤ t₁.leaves :=
            Nat.le_trans (Nat.le_of_mul_le_mul_left hmul₁ hD) ih₁
          simp only [ProverTree.leaves]; omega
      · have hpos := t₀.leaves_pos
        simp only [ProverTree.leaves]; omega

/-- **Theorem 1 (General Asymmetric Weighted Liar Exponential Leaf Lower Bound — Pudlák 2000):**
If Liar has a `WeightedLiarStrategy Allowed` starting at `(s₀, τ₀)` with `2 ^ W ≤ L.pot s₀`, then
EVERY winning `ProverTree` from `τ₀` using `Allowed` queries has at least `2 ^ W` leaves
(`100%` choice-free `[propext, Quot.sound]`). -/
theorem weighted_liar_implies_exp_prover_tree_leaves {Allowed : Form → Prop}
    (L : WeightedLiarStrategy Allowed) (W : Nat) (s₀ : L.State) (τ₀ : LiarState)
    (hinv : L.Inv s₀ τ₀) (hpot : 2 ^ W ≤ L.pot s₀)
    (T : ProverTree) (hq : T.AllQueries Allowed) (hwin : T.WinsFrom τ₀) :
    2 ^ W ≤ T.leaves :=
  Nat.le_trans hpot (weighted_liar_potential_le_leaves L T s₀ τ₀ hq hwin hinv)

/-- Additive-score specialization (`ScoreLiarStrategy Allowed W`) where Liar accumulates integer
points `score : State → Nat` up to target `W`: either answering `false` or `true` for free (`0`
point cost), or splitting symmetrically to earn `≥ 1` point on BOTH responses. -/
structure ScoreLiarStrategy (Allowed : Form → Prop) (W : Nat) where
  State : Type
  score : State → Nat
  Inv : State → LiarState → Prop
  no_lie : ∀ s τ, Inv s τ → score s < W → ¬IsImmediateLie τ
  step : ∀ s τ, Inv s τ → score s < W → ∀ θ : Form, Allowed θ →
    (∃ s₀, Inv s₀ ((θ, false) :: τ) ∧ score s₀ ≤ score s) ∨
    (∃ s₁, Inv s₁ ((θ, true) :: τ) ∧ score s₁ ≤ score s) ∨
    (∃ s₀ s₁, Inv s₀ ((θ, false) :: τ) ∧ Inv s₁ ((θ, true) :: τ) ∧
      score s₀ + 1 ≤ W ∧ score s₁ + 1 ≤ W ∧ score s₀ ≤ score s ∧ score s₁ ≤ score s)

/-- Alternative remaining-budget formulation `RemainingBudgetLiarStrategy`: Liar starts at budget
`rem s₀ = W` and loses `0` budget on forced moves or `≤ 1` budget on both branches of a split. -/
structure RemainingBudgetLiarStrategy (Allowed : Form → Prop) where
  State : Type
  rem : State → Nat
  Inv : State → LiarState → Prop
  no_lie : ∀ s τ, Inv s τ → 0 < rem s → ¬IsImmediateLie τ
  step : ∀ s τ, Inv s τ → 0 < rem s → ∀ θ : Form, Allowed θ →
    (∃ s₀, Inv s₀ ((θ, false) :: τ) ∧ rem s ≤ rem s₀) ∨
    (∃ s₁, Inv s₁ ((θ, true) :: τ) ∧ rem s ≤ rem s₁) ∨
    (∃ s₀ s₁, Inv s₀ ((θ, false) :: τ) ∧ Inv s₁ ((θ, true) :: τ) ∧
      rem s ≤ rem s₀ + 1 ∧ rem s ≤ rem s₁ + 1)

/-- Embed any `RemainingBudgetLiarStrategy` into `WeightedLiarStrategy` with `pot s := 2 ^ (rem s)`
(using `(D = 1, q₀ = 1, q₁ = 0)` / `(D = 1, q₀ = 0, q₁ = 1)` on forced moves and `(D = 2, q₀ = 1, q₁ = 1)`
on splits). -/
def RemainingBudgetLiarStrategy.toWeighted {Allowed : Form → Prop}
    (B : RemainingBudgetLiarStrategy Allowed) : WeightedLiarStrategy Allowed where
  State := B.State
  pot s := 2 ^ (B.rem s)
  Inv := B.Inv
  no_lie s τ hinv hge := B.no_lie s τ hinv (by
    cases h : B.rem s with
    | zero => rw [h] at hge; exact False.elim (Nat.not_le_of_gt (by decide : 1 < 2) hge)
    | succ k => exact Nat.succ_pos k)
  step s τ hinv hge θ hθ := by
    have hpos : 0 < B.rem s := by
      cases h : B.rem s with
      | zero => rw [h] at hge; exact False.elim (Nat.not_le_of_gt (by decide : 1 < 2) hge)
      | succ k => exact Nat.succ_pos k
    rcases B.step s τ hinv hpos θ hθ with
      ⟨s₀, hs₀, hr₀⟩ | ⟨s₁, hs₁, hr₁⟩ | ⟨s₀, s₁, hs₀, hs₁, hr₀, hr₁⟩
    · exact ⟨1, 1, 0, Nat.one_pos, rfl,
        fun _ => ⟨s₀, hs₀, by
          rw [Nat.one_mul, Nat.one_mul]
          exact Nat.pow_le_pow_right (by decide) hr₀⟩,
        fun h => False.elim (Nat.lt_irrefl 0 h)⟩
    · exact ⟨1, 0, 1, Nat.one_pos, rfl,
        fun h => False.elim (Nat.lt_irrefl 0 h),
        fun _ => ⟨s₁, hs₁, by
          rw [Nat.one_mul, Nat.one_mul]
          exact Nat.pow_le_pow_right (by decide) hr₁⟩⟩
    · refine ⟨2, 1, 1, by decide, rfl, fun _ => ⟨s₀, hs₀, ?_⟩, fun _ => ⟨s₁, hs₁, ?_⟩⟩
      · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hr₀
        rw [Nat.pow_succ] at hp; omega
      · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hr₁
        rw [Nat.pow_succ] at hp; omega

/-! ### Lifting `DelayerStrategy` (`PigeonholeTreeResolution`) to Depth-`0` Formula Queries -/

/-- Decompose any `altDepth = 0` formula into either a constant `Bool` (when built from `⊥` and `¬`)
or `(varIdx, polarity)` (when built from `var v` and `¬`). -/
def altDepthZeroBase : Form → Sum Bool (Nat × Bool)
  | .bot => .inl false
  | .var v => .inr (v, true)
  | .neg φ =>
      match altDepthZeroBase φ with
      | .inl b => .inl (!b)
      | .inr (v, sgn) => .inr (v, !sgn)
  | .and _ _ | .or _ _ | .imp _ _ => .inl false

/-- Exact evaluation semantics of `altDepthZeroBase` on all formulas of alternation depth `0`. -/
theorem eval_of_altDepth_zero {φ : Form} (hd : φ.altDepth = 0) (α : Nat → Bool) :
    match altDepthZeroBase φ with
    | .inl b => φ.eval α = b
    | .inr (v, sgn) => φ.eval α = (α v == sgn) := by
  induction φ with
  | bot => rfl
  | var v => dsimp only [altDepthZeroBase, Form.eval]; cases α v <;> rfl
  | neg ψ ih =>
      have hd' : ψ.altDepth = 0 := hd
      have hψ := ih hd'
      dsimp only [altDepthZeroBase, Form.eval]
      cases hb : altDepthZeroBase ψ with
      | inl b =>
          rw [hb] at hψ
          dsimp only at hψ ⊢
          rw [hψ]
      | inr vs =>
          rcases vs with ⟨v, sgn⟩
          rw [hb] at hψ
          dsimp only at hψ ⊢
          rw [hψ]
          cases α v <;> cases sgn <;> rfl
  | and α β =>
      exfalso; have := Form.altDepth_and_pos α β; omega
  | or α β =>
      exfalso; have := Form.altDepth_or_pos α β; omega
  | imp α β =>
      exfalso; simp only [Form.altDepth_imp] at hd; omega

/-- Exponential leaf lower bound for any `RemainingBudgetLiarStrategy` starting at budget `W`. -/
theorem RemainingBudgetLiarStrategy.implies_exp_prover_tree_leaves {Allowed : Form → Prop}
    (B : RemainingBudgetLiarStrategy Allowed) (W : Nat) (s₀ : B.State) (τ₀ : LiarState)
    (hinv : B.Inv s₀ τ₀) (hrem : W ≤ B.rem s₀)
    (T : ProverTree) (hq : T.AllQueries Allowed) (hwin : T.WinsFrom τ₀) :
    2 ^ W ≤ T.leaves :=
  weighted_liar_implies_exp_prover_tree_leaves B.toWeighted W s₀ τ₀ hinv
    (Nat.pow_le_pow_right (by decide) hrem) T hq hwin

end PNP.BussPudlakLiarGame
