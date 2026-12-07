/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Cytron91DominanceFrontierSSACore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases

/-!
# Minimal SSA Construction, Semantic Equivalence, Sharpness, and Quadratic Lower Bounds

This module formalizes the imperative CFG language, SSA CFG language, constructive minimal
`φ`-placement and dominator-tree variable renaming (`toSSA`), semantic equivalence, sharpness,
quadratic `φ`-placement lower bound, and kernel-checked `rfl`/`decide` witnesses for
Ron Cytron, Jeanne Ferrante, Barry K. Rosen, Mark N. Wegman, and F. Kenneth Zadeck,
*"Efficiently computing static single assignment form and the control dependence graph"*,
*ACM Transactions on Programming Languages and Systems* **13**(4):451–490 (October 1991),
`doi:10.1145/115372.115320`.

## Main Definitions

- **Imperative CFG Language (`Expr`, `BinOp`, `Term`, `ImpCFG`, `execCFG`):** finite control
  flow graphs with basic blocks of sequential integer assignments (`stmts : V → List (Var × Expr Var)`)
  and `halt` / `jump` / `branch` terminators.
- **SSA CFG Language (`SSAVar`, `PhiNode`, `SSACFG`, `IsSSA`, `SSADominance`, `execSSA`):**
  location-tagged SSA variables (`init v`, `phi b v`, `defn b idx v`), simultaneous entry
  `φ`-nodes, static single assignment uniqueness, strict dominance of all uses and `φ`-arguments,
  and deterministic operational semantics.
- **Constructive Minimal SSA Translation (`phiBlocks`, `inVersion`, `stmtOutVersion`,
  `outVersion`, `renameDFSStack`, `toSSAWith`, `toSSAFin`, `toSSA`):** places `φ`-nodes for `v`
  at `DF⁺(Defs(v)) = J⁺(Defs(v))` and renames all uses along the dominator tree.

## Main Theorems

- **Flagship Theorem 1 (`cytron91_minimal_ssa_construction_theorem`):** for every well-formed
  imperative CFG `P` (`∀ u, ¬ P.toCFG.Edge u P.entry`) and duplicate-free variable list
  `allVars` covering `Var`:
  1. **Static Single Assignment (`toSSAWith_isSSA`):** every `SSAVar` is defined at most once.
  2. **Strict Dominance of Uses (`toSSAWith_dominance`):** every use in statements, terminators,
     and incoming `φ`-arguments is dominated by its unique definition site (strictly earlier
     within the same block).
  3. **Exact Semantic Equivalence (`execSSA_toSSAWith_eq_execCFG`):** for every fuel bound `fuel`
     and initial store `σ₀`, `execSSA` reaches the exact same block as `execCFG` and agrees on
     every source variable `v` via `outVersion P v b_final`.
  4. **DFS Stack Equivalence (`renameDFSStack_head_eq`):** the stack tops of Cytron et al.'s
     dominator-tree DFS renaming algorithm agree identically with `outVersion P v b`.
- **Flagship Theorem 2 — Sharpness, Quadratic Lower Bound & Concrete Witnesses:**
  1. **Missing-`φ` Sharpness (`missing_phi_breaks_diamond`, `missing_phi_breaks_whileLoop`):**
     omitting the `φ`-node at `join ∈ DF⁺(Defs(x))` in a diamond CFG or at `header ∈ DF⁺(Defs(x))`
     in a while-loop CFG makes it impossible for any single reaching `SSAVar` to simultaneously
     satisfy dominance and preserve semantics across inputs.
  2. **`Ω(n²)` Worst-Case `φ`-Placement Lower Bound (`quadratic_phi_placement_lower_bound`) vs.
     Linear Straight-Line Zero-`φ` Bound (`straightLine_zero_phi`):** an explicit out-degree-`≤ 2`
     ladder CFG `ladderImpCFG m` on `2m + 2` blocks with `m` variables inserts at least
     `m * (m + 1) / 2` `φ`-nodes, whereas `straightLineImpCFG m` inserts `0`.
  3. **Kernel-Checked `rfl`/`decide` Witnesses (`diamond_witness_bundle`,
     `whileLoop_witness_bundle`):** verified dominator trees, `DF`, `DF⁺`, `CDG`/`RDFFin`, and
     imperative vs. SSA execution traces on diamond and while-loop programs.

## Prior Art & Attribution

Minimal `φ`-placement via `DF⁺(Defs(v))`, dominator-tree DFS variable renaming, and the
quadratic `Ω(n²)` `φ`-placement lower bound are due to Cytron et al. (1991,
`doi:10.1145/115372.115320`). The connection between SSA and functional programming / CPS is due
to Appel (1998). Prior mechanized SSA verification frameworks include CompCertSSA (Barthe,
Demange, and Pichardie 2014), Vellvm (Zhao et al. 2012), and Isabelle/HOL SSA (Ullrich and
Lohner 2016).
-/

set_option autoImplicit false

namespace PNP.Cytron91MinimalSSASemanticsTheorem

open PNP.Cytron91DominatorTreeCore
open PNP.Cytron91DominatorTreeCore.CFG
open PNP.Cytron91DominanceFrontierSSACore

/-! ## Section 1: Concrete Imperative CFG Language and Operational Semantics -/

/-- Binary arithmetic operations supported in CFG expressions. -/
inductive BinOp where
  -- Integer addition.
  | add
  -- Integer subtraction.
  | sub
  -- Integer multiplication.
  | mul
  deriving DecidableEq, Repr

/-- Evaluates a `BinOp` on two integers. -/
def BinOp.eval : BinOp → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b

/-- Arithmetic expressions parameterized by variable type `α`. -/
inductive Expr (α : Type) where
  -- Integer literal constant.
  | const (n : Int) : Expr α
  -- Variable reference.
  | var (v : α) : Expr α
  -- Binary arithmetic operator applied to two subexpressions.
  | binop (op : BinOp) (lhs rhs : Expr α) : Expr α
  deriving DecidableEq, Repr

/-- Evaluates an expression in an integer store `σ : α → Int`. -/
def Expr.eval {α : Type} (σ : α → Int) : Expr α → Int
  | .const n => n
  | .var v => σ v
  | .binop op e₁ e₂ => op.eval (e₁.eval σ) (e₂.eval σ)

/-- List of all variables occurring in an expression. -/
def Expr.vars {α : Type} : Expr α → List α
  | .const _ => []
  | .var v => [v]
  | .binop _ e₁ e₂ => e₁.vars ++ e₂.vars

/-- Pointwise variable renaming on expressions. -/
def Expr.rename {α β : Type} (f : α → β) : Expr α → Expr β
  | .const n => .const n
  | .var v => .var (f v)
  | .binop op e₁ e₂ => .binop op (e₁.rename f) (e₂.rename f)

/-- Evaluating a renamed expression equals evaluating the original expression in the composed store. -/
theorem Expr.eval_rename {α β : Type} (f : α → β) (τ : β → Int) (e : Expr α) :
    (e.rename f).eval τ = e.eval (fun v => τ (f v)) := by
  induction e with
  | const n => rfl
  | var v => rfl
  | binop op e₁ e₂ ih₁ ih₂ => simp only [Expr.rename, Expr.eval, ih₁, ih₂]

/-- Every variable occurring in `e.rename f` is the image under `f` of some variable in `e`. -/
theorem Expr.mem_vars_rename {α β : Type} {f : α → β} {e : Expr α} {w : β}
    (hw : w ∈ (e.rename f).vars) : ∃ v ∈ e.vars, f v = w := by
  induction e with
  | const _ => simp [Expr.rename, Expr.vars] at hw
  | var v =>
      simp only [Expr.rename, Expr.vars, List.mem_singleton] at hw
      exact ⟨v, List.mem_singleton_self v, hw.symm⟩
  | binop _ e₁ e₂ ih₁ ih₂ =>
      simp only [Expr.rename, Expr.vars, List.mem_append] at hw ⊢
      rcases hw with h1 | h2
      · obtain ⟨v, hv, heq⟩ := ih₁ h1
        exact ⟨v, Or.inl hv, heq⟩
      · obtain ⟨v, hv, heq⟩ := ih₂ h2
        exact ⟨v, Or.inr hv, heq⟩

/-- Basic-block control-flow terminator over vertex type `V` and variable type `α`. -/
inductive Term (V α : Type) where
  -- Halt execution at the end of the current block.
  | halt : Term V α
  -- Unconditional jump to target block `dst`.
  | jump (dst : V) : Term V α
  -- Conditional branch: jump to `tDst` if `cond ≠ 0`, else jump to `fDst`.
  | branch (cond : Expr α) (tDst fDst : V) : Term V α
  deriving DecidableEq, Repr

/-- Outgoing CFG successor list of a terminator. -/
def Term.succs {V α : Type} : Term V α → List V
  | .halt => []
  | .jump dst => [dst]
  | .branch _ tDst fDst => [tDst, fDst]

/-- Variables read by a terminator. -/
def Term.vars {V α : Type} : Term V α → List α
  | .halt => []
  | .jump _ => []
  | .branch cond _ _ => cond.vars

/-- Pointwise variable renaming on terminators. -/
def Term.rename {V α β : Type} (f : α → β) : Term V α → Term V β
  | .halt => .halt
  | .jump dst => .jump dst
  | .branch cond tDst fDst => .branch (cond.rename f) tDst fDst

/-- Renaming preserves the successor list of a terminator identically. -/
@[simp] theorem Term.succs_rename {V α β : Type} (f : α → β) (t : Term V α) :
    (t.rename f).succs = t.succs := by
  cases t <;> rfl

/-- Every variable occurring in `t.rename f` is the image under `f` of some variable in `t`. -/
theorem Term.mem_vars_rename {V α β : Type} {f : α → β} {t : Term V α} {w : β}
    (hw : w ∈ (t.rename f).vars) : ∃ v ∈ t.vars, f v = w := by
  cases t with
  | halt => simp [Term.rename, Term.vars] at hw
  | jump _ => simp [Term.rename, Term.vars] at hw
  | branch cond _ _ => exact Expr.mem_vars_rename hw

/-- Evaluates a terminator to its next block (`none` for `halt`). -/
def Term.eval {V α : Type} (σ : α → Int) : Term V α → Option V
  | .halt => none
  | .jump dst => some dst
  | .branch cond tDst fDst => some (if cond.eval σ ≠ 0 then tDst else fDst)

/-- Evaluating a renamed terminator equals evaluating the original in the composed store. -/
theorem Term.eval_rename {V α β : Type} (f : α → β) (τ : β → Int) (t : Term V α) :
    (t.rename f).eval τ = t.eval (fun v => τ (f v)) := by
  cases t with
  | halt => rfl
  | jump _ => rfl
  | branch cond tDst fDst => simp only [Term.rename, Term.eval, Expr.eval_rename]

/-- Any target returned by `Term.eval` belongs to `Term.succs`. -/
theorem Term.eval_mem_succs {V α : Type} {σ : α → Int} {t : Term V α} {dst : V}
    (h : t.eval σ = some dst) : dst ∈ t.succs := by
  cases t with
  | halt => cases h
  | jump d =>
      simp only [Term.eval, Option.some.injEq] at h
      subst h; simp [Term.succs]
  | branch cond tDst fDst =>
      simp only [Term.eval, Option.some.injEq] at h
      split_ifs at h <;> subst h <;> simp [Term.succs]

/-- A concrete finite **Imperative Control Flow Graph Program (`ImpCFG V Var`)** with basic-block
assignment lists and block terminators. -/
structure ImpCFG (V Var : Type) where
  -- Entry block of the imperative program.
  entry : V
  -- Sequential assignments executed in each basic block.
  stmts : V → List (Var × Expr Var)
  -- Control-flow terminator of each basic block.
  term : V → Term V Var

/-- Underlying directed `CFG V` of an imperative program. -/
def ImpCFG.toCFG {V Var : Type} (P : ImpCFG V Var) : CFG V where
  entry := P.entry
  succ := fun b => (P.term b).succs

/-- Standard Cytron et al. well-formedness predicate for an imperative CFG: the designated entry
block has in-degree `0` (no incoming edges). -/
def ImpCFG.WF {V Var : Type} (P : ImpCFG V Var) : Prop :=
  ∀ u, ¬ P.toCFG.Edge u P.entry

/-- Functional store update `σ[x ↦ val]` using decidable equality. -/
def storeUpdate {α : Type} [DecidableEq α] (σ : α → Int) (x : α) (val : Int) : α → Int :=
  fun y => if y = x then val else σ y

/-- Looking up the updated key returns the new value. -/
@[simp] theorem storeUpdate_self {α : Type} [DecidableEq α] (σ : α → Int) (x : α) (val : Int) :
    storeUpdate σ x val x = val := by
  simp [storeUpdate]

/-- Looking up a different key returns the previous value. -/
@[simp] theorem storeUpdate_ne {α : Type} [DecidableEq α] (σ : α → Int) {x y : α}
    (hne : y ≠ x) (val : Int) :
    storeUpdate σ x val y = σ y := by
  simp [storeUpdate, hne]

/-- Sequential execution of a list of imperative assignments `stmts` on store `σ`. -/
def execStmts {Var : Type} [DecidableEq Var] :
    List (Var × Expr Var) → (Var → Int) → (Var → Int)
  | [], σ => σ
  | (v, e) :: rest, σ => execStmts rest (storeUpdate σ v (e.eval σ))

/-- Fuel-bounded execution loop of an imperative CFG starting *after* executing block `b` with
post-block store `σ`: evaluates `P.term b`, steps to the next block, executes its statements,
and continues for `fuel` transitions. -/
def execCFGLoop {V Var : Type} [DecidableEq Var] (P : ImpCFG V Var) :
    Nat → V → (Var → Int) → V × (Var → Int)
  | 0, b, σ => (b, σ)
  | fuel + 1, b, σ =>
      match (P.term b).eval σ with
      | none => (b, σ)
      | some b' => execCFGLoop P fuel b' (execStmts (P.stmts b') σ)

/-- Full operational semantics `execCFG P fuel σ₀`: runs `P.entry`'s statements on `σ₀` and
then performs up to `fuel` control-flow transitions. -/
def execCFG {V Var : Type} [DecidableEq Var] (P : ImpCFG V Var)
    (fuel : Nat) (σ₀ : Var → Int) : V × (Var → Int) :=
  execCFGLoop P fuel P.entry (execStmts (P.stmts P.entry) σ₀)

/-! ## Section 2: SSA CFG Language, Static Single Assignment, and Dominance -/

/-- Canonical location-tagged **SSA Variable (`SSAVar V Var`)**: every SSA variable encodes its
unique static definition site (entry initialization, block `φ`-node, or block statement index)
together with the original source variable. -/
inductive SSAVar (V Var : Type) where
  -- Initial entry version of source variable `v`, defined at `entry`.
  | init (v : Var) : SSAVar V Var
  -- `φ`-node version of source variable `v`, defined at block entry `b`.
  | phi (b : V) (v : Var) : SSAVar V Var
  -- Statement-definition version of source variable `v`, defined at statement `idx` of block `b`.
  | defn (b : V) (idx : Nat) (v : Var) : SSAVar V Var
  deriving DecidableEq, Repr

/-- Underlying source variable of an `SSAVar`. -/
def SSAVar.varOf {V Var : Type} : SSAVar V Var → Var
  | .init v => v
  | .phi _ v => v
  | .defn _ _ v => v

/-- Defining basic block of an `SSAVar` in a CFG with entry `entry`. -/
def SSAVar.defBlock {V Var : Type} (entry : V) : SSAVar V Var → V
  | .init _ => entry
  | .phi b _ => b
  | .defn b _ _ => b

/-- A `φ`-node at a basic block entry: binds `lhs` by selecting `args pred` depending on which
CFG predecessor block `pred` transferred control into the block. -/
structure PhiNode (V Var : Type) where
  -- SSA variable defined by this `φ`-node.
  lhs : SSAVar V Var
  -- Incoming SSA operand selected when entering from CFG predecessor `pred`.
  args : V → SSAVar V Var

/-- A concrete finite **SSA Control Flow Graph Program (`SSACFG V Var`)**. -/
structure SSACFG (V Var : Type) where
  -- Entry block of the SSA program.
  entry : V
  -- Simultaneous `φ`-nodes executed upon entering each block from a predecessor.
  phis : V → List (PhiNode V Var)
  -- Sequential SSA assignments executed in each basic block.
  stmts : V → List (SSAVar V Var × Expr (SSAVar V Var))
  -- Control-flow terminator of each basic block.
  term : V → Term V (SSAVar V Var)

/-- Underlying directed `CFG V` of an SSA program. -/
def SSACFG.toCFG {V Var : Type} (S : SSACFG V Var) : CFG V where
  entry := S.entry
  succ := fun b => (S.term b).succs

/-- Predicate that `w` is defined at a `φ`-node of block `b` in `S`. -/
def SSACFG.DefinedByPhi {V Var : Type} (S : SSACFG V Var) (b : V) (w : SSAVar V Var) : Prop :=
  ∃ φ ∈ S.phis b, φ.lhs = w

/-- Predicate that `w` is defined at statement index `idx` of block `b` in `S`. -/
def SSACFG.DefinedByStmt {V Var : Type} (S : SSACFG V Var) (b : V) (idx : Nat)
    (w : SSAVar V Var) : Prop :=
  ∃ e, (S.stmts b)[idx]? = some (w, e)

/-- **Static Single Assignment Property (`IsSSA S`):**
1. No `φ`-node or statement defines an `init` variable (entry initializations are unique).
2. Within each block, `φ`-node LHS variables are pairwise distinct, and statement LHS variables
   are pairwise distinct and disjoint from `φ`-node LHS variables.
3. Across distinct blocks `b₁ ≠ b₂`, no SSA variable is defined in both `b₁` and `b₂`. -/
structure IsSSA {V Var : Type} (S : SSACFG V Var) : Prop where
  -- No `φ`-node redefines an initial entry variable.
  phi_ne_init : ∀ b φ v, φ ∈ S.phis b → φ.lhs ≠ SSAVar.init v
  -- No statement redefines an initial entry variable.
  stmt_ne_init : ∀ b (idx : Nat) w e v, (S.stmts b)[idx]? = some (w, e) → w ≠ SSAVar.init v
  -- Distinct `φ`-nodes within a block define distinct SSA variables.
  phi_nodup : ∀ b, ((S.phis b).map PhiNode.lhs).Nodup
  -- Distinct statements within a block define distinct SSA variables.
  stmt_nodup : ∀ b, ((S.stmts b).map Prod.fst).Nodup
  -- No SSA variable is defined by both a `φ`-node and a statement (in any blocks).
  phi_stmt_disjoint : ∀ b₁ b₂ idx w, S.DefinedByPhi b₁ w → S.DefinedByStmt b₂ idx w → False
  -- No SSA variable is defined by `φ`-nodes in two distinct blocks.
  phi_block_unique : ∀ b₁ b₂ w, S.DefinedByPhi b₁ w → S.DefinedByPhi b₂ w → b₁ = b₂
  -- No SSA variable is defined by statements in two distinct blocks.
  stmt_block_unique : ∀ b₁ b₂ idx₁ idx₂ w,
    S.DefinedByStmt b₁ idx₁ w → S.DefinedByStmt b₂ idx₂ w → b₁ = b₂ ∧ idx₁ = idx₂

/-- Strict within-block ordering predicate: an `SSAVar` `w` is available *before* statement `k`
of block `b` if its defining block strictly dominates `b`, or it is defined in `b` either by
`init`/`phi` or by an earlier statement `j < k`. -/
def DefinedBeforeStmt {V Var : Type} (G : CFG V) (b : V) (k : Nat) (w : SSAVar V Var) : Prop :=
  G.Dom (w.defBlock G.entry) b ∧
    match w with
    | .init _ => True
    | .phi _ _ => True
    | .defn b' j _ => b' = b → j < k

/-- **SSA Dominance Property (`SSADominance S`):** for every reachable block `b`:
1. Every SSA variable used in statement `k` of `b` is defined at a block dominating `b` and, if
   defined in `b`, strictly precedes statement `k`.
2. Every SSA variable used in `S.term b` is defined at a block dominating `b`.
3. For every incoming edge `p → b` from a reachable predecessor `p` and every `φ ∈ S.phis b`,
   the incoming operand `φ.args p` is defined at a block dominating `p`. -/
structure SSADominance {V Var : Type} (S : SSACFG V Var) : Prop where
  -- Statement uses are dominated by their definitions (and strictly preceded if in the same block).
  stmt_uses : ∀ b (k : Nat) w e u, S.toCFG.Reachable b → (S.stmts b)[k]? = some (w, e) →
    u ∈ e.vars → DefinedBeforeStmt S.toCFG b k u
  -- Terminator uses are dominated by their definitions.
  term_uses : ∀ b u, S.toCFG.Reachable b → u ∈ (S.term b).vars →
    S.toCFG.Dom (u.defBlock S.entry) b
  -- Incoming `φ`-operands along edge `p → b` are dominated at predecessor `p`.
  phi_uses : ∀ p b φ, S.toCFG.Reachable p → S.toCFG.Edge p b → φ ∈ S.phis b →
    S.toCFG.Dom ((φ.args p).defBlock S.entry) p

/-- Simultaneous evaluation of a list of `φ`-nodes upon entering a block from predecessor `pred`:
every operand `φ.args pred` is read from the *pre-`φ`* SSA store `ρ` before any `φ.lhs` write. -/
def execPhis {V Var : Type} [DecidableEq V] [DecidableEq Var]
    (phis : List (PhiNode V Var)) (pred : V) (ρ : SSAVar V Var → Int) :
    SSAVar V Var → Int :=
  phis.foldl (fun acc φ => storeUpdate acc φ.lhs (ρ (φ.args pred))) ρ

/-- Looking up an SSA variable not written by any `φ`-node in `phis` is unchanged by `execPhis`. -/
theorem execPhis_not_mem {V Var : Type} [DecidableEq V] [DecidableEq Var]
    (phis : List (PhiNode V Var)) (pred : V) (ρ : SSAVar V Var → Int) (w : SSAVar V Var)
    (hnot : ∀ φ ∈ phis, φ.lhs ≠ w) :
    execPhis phis pred ρ w = ρ w := by
  unfold execPhis
  suffices ∀ acc, acc w = ρ w →
      (phis.foldl (fun a φ => storeUpdate a φ.lhs (ρ (φ.args pred))) acc) w = ρ w from
    this ρ rfl
  induction phis with
  | nil => intro acc h; exact h
  | cons φ rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih (fun φ' hφ' => hnot φ' (List.mem_cons_of_mem _ hφ'))
      have hne : w ≠ φ.lhs := Ne.symm (hnot φ List.mem_cons_self)
      rw [storeUpdate_ne acc hne, hacc]

/-- Looking up `φ.lhs` for a `φ ∈ phis` with pairwise-distinct LHS variables returns the
simultaneously read value `ρ (φ.args pred)`. -/
theorem execPhis_mem_of_nodup {V Var : Type} [DecidableEq V] [DecidableEq Var]
    (phis : List (PhiNode V Var)) (pred : V) (ρ : SSAVar V Var → Int)
    (hnodup : (phis.map PhiNode.lhs).Nodup) {φ : PhiNode V Var} (hmem : φ ∈ phis) :
    execPhis phis pred ρ φ.lhs = ρ (φ.args pred) := by
  unfold execPhis
  suffices ∀ acc,
      (phis.foldl (fun a ψ => storeUpdate a ψ.lhs (ρ (ψ.args pred))) acc) φ.lhs =
        ρ (φ.args pred) from
    this ρ
  induction phis with
  | nil => simp at hmem
  | cons ψ rest ih =>
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rcases hnodup with ⟨hnot_in, hnd_rest⟩
      intro acc
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · have hnot_rest : ∀ ψ' ∈ rest, ψ'.lhs ≠ φ.lhs := by
          intro ψ' hψ' heq
          exact hnot_in (heq ▸ List.mem_map.mpr ⟨ψ', hψ', rfl⟩)
        have hkeep : ∀ acc', acc' φ.lhs = ρ (φ.args pred) →
            (rest.foldl (fun a χ => storeUpdate a χ.lhs (ρ (χ.args pred))) acc') φ.lhs =
              ρ (φ.args pred) := by
          clear ih hnd_rest hnot_in hmem acc
          induction rest with
          | nil => intro acc' h; exact h
          | cons χ tl ihl =>
              intro acc' hacc'
              simp only [List.foldl_cons]
              apply ihl (fun χ' hχ' => hnot_rest χ' (List.mem_cons_of_mem _ hχ'))
              have hne : φ.lhs ≠ χ.lhs := Ne.symm (hnot_rest χ List.mem_cons_self)
              rw [storeUpdate_ne acc' hne, hacc']
        exact hkeep _ (storeUpdate_self acc φ.lhs _)
      · exact ih hnd_rest hrest _

/-- Initial SSA store populated from an imperative input store `σ₀`: binds `SSAVar.init v` to
`σ₀ v` and defaults all other SSA variables to `0`. -/
def initSSAStore {V Var : Type} (σ₀ : Var → Int) : SSAVar V Var → Int
  | .init v => σ₀ v
  | _ => 0

/-- Fuel-bounded execution loop of an SSA CFG starting *after* executing block `b` with
post-block SSA store `ρ`: evaluates `S.term b`, runs simultaneous `φ`-nodes at `b'` for
incoming predecessor `b`, executes `S.stmts b'`, and continues for `fuel` transitions. -/
def execSSALoop {V Var : Type} [DecidableEq V] [DecidableEq Var] (S : SSACFG V Var) :
    Nat → V → (SSAVar V Var → Int) → V × (SSAVar V Var → Int)
  | 0, b, ρ => (b, ρ)
  | fuel + 1, b, ρ =>
      match (S.term b).eval ρ with
      | none => (b, ρ)
      | some b' =>
          let ρ₁ := execPhis (S.phis b') b ρ
          let ρ₂ := execStmts (S.stmts b') ρ₁
          execSSALoop S fuel b' ρ₂

/-- Full operational semantics `execSSA S fuel σ₀`: initializes `initSSAStore σ₀`, executes
`S.entry`'s statements, and runs up to `fuel` transitions. -/
def execSSA {V Var : Type} [DecidableEq V] [DecidableEq Var] (S : SSACFG V Var)
    (fuel : Nat) (σ₀ : Var → Int) : V × (SSAVar V Var → Int) :=
  execSSALoop S fuel S.entry (execStmts (S.stmts S.entry) (initSSAStore σ₀))

/-! ## Section 3: Constructive Minimal SSA Translation (`toSSA`) -/

section MinimalSSAConstruction

variable {V Var : Type} [Fintype V] [DecidableEq V] [DecidableEq Var]

/-- Definition blocks `Defs(v)` of source variable `v` in `P`: includes `P.entry` (implicit
initial definition per Cytron et al. Section 3.1) together with every reachable block containing
an assignment to `v`. -/
def defsSet (P : ImpCFG V Var) (v : Var) : Finset V :=
  insert P.entry
    (Finset.univ.filter (fun b => P.toCFG.Reachable b ∧ ∃ p ∈ P.stmts b, p.1 = v))

/-- `P.entry` always belongs to `defsSet P v`. -/
theorem entry_mem_defsSet (P : ImpCFG V Var) (v : Var) : P.entry ∈ defsSet P v :=
  Finset.mem_insert_self _ _

/-- Any reachable block containing an assignment to `v` belongs to `defsSet P v`. -/
theorem mem_defsSet_of_stmt (P : ImpCFG V Var) {b : V} {v : Var} {e : Expr Var}
    (hb : P.toCFG.Reachable b) (hmem : (v, e) ∈ P.stmts b) : b ∈ defsSet P v := by
  apply Finset.mem_insert_of_mem
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hb, ⟨(v, e), hmem, rfl⟩⟩

/-- Minimal `φ`-node placement set `phiBlocks P v := DF⁺(Defs(v))`. By Cytron et al. Theorem 1
(`jPlus_iff_mem_dfPlus`), this equals the exact iterated join set `J⁺(Defs(v))`. -/
def phiBlocks (P : ImpCFG V Var) (v : Var) : Finset V :=
  DFPlus P.toCFG (defsSet P v)

/-- By Cytron et al. Theorem 1, `phiBlocks P v` coincides with the exact iterated join set
`JPlus P.toCFG (defsSet P v)`. -/
theorem mem_phiBlocks_iff_jPlus (P : ImpCFG V Var) (hwf : P.WF) (v : Var) (b : V) :
    b ∈ phiBlocks P v ↔ JPlus P.toCFG (defsSet P v) b :=
  (jPlus_iff_mem_dfPlus hwf (entry_mem_defsSet P v) b).symm

/-- Version of source variable `v` in block `b` after executing the first `k` statements of
`P.stmts b`, starting from entry version `base`. -/
def stmtOutVersion (P : ImpCFG V Var) (v : Var) (b : V) (base : SSAVar V Var) :
    Nat → SSAVar V Var
  | 0 => base
  | k + 1 =>
      match (P.stmts b)[k]? with
      | some (v', _) => if v' = v then .defn b k v else stmtOutVersion P v b base k
      | none => stmtOutVersion P v b base k

private theorem domDepth_lt_card (G : CFG V) (b : V) : G.domDepth b < Fintype.card V := by
  unfold domDepth
  have hss : G.sdomFinset b ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun heq => ?_⟩
    have hb : b ∈ G.sdomFinset b := by rw [heq]; exact Finset.mem_univ b
    exact sdom_irrefl G b ((mem_sdomFinset_iff G b b).mp hb)
  simpa using Finset.card_lt_card hss

/-- Structurally recursive fuel-bounded helper computing `inVersion` along the dominator tree. -/
def inVersionAux (P : ImpCFG V Var) (v : Var) : Nat → V → SSAVar V Var
  | 0, _ => .init v
  | fuel + 1, b =>
      if b = P.entry then .init v
      else if b ∈ phiBlocks P v then .phi b v
      else match P.toCFG.domParent b with
        | some d => stmtOutVersion P v d (inVersionAux P v fuel d) (P.stmts d).length
        | none => .init v

private theorem inVersionAux_eq_of_domDepth_lt (P : ImpCFG V Var) (v : Var) :
    ∀ k, ∀ {f₁ f₂ : Nat} {b : V}, P.toCFG.domDepth b ≤ k →
      P.toCFG.domDepth b < f₁ → P.toCFG.domDepth b < f₂ →
      inVersionAux P v f₁ b = inVersionAux P v f₂ b := by
  intro k
  induction k with
  | zero =>
      intro f₁ f₂ b hle hf₁ hf₂
      cases f₁ with
      | zero => omega
      | succ f₁' =>
          cases f₂ with
          | zero => omega
          | succ f₂' =>
              simp only [inVersionAux]
              by_cases hbe : b = P.entry
              · simp [hbe]
              · by_cases hphi : b ∈ phiBlocks P v
                · simp [hbe, hphi]
                · simp only [hbe, ↓reduceIte, hphi]
                  cases hpar : P.toCFG.domParent b with
                  | none => rfl
                  | some d =>
                      have := domDepth_of_domTreeEdge hpar
                      omega
  | succ m ih =>
      intro f₁ f₂ b hle hf₁ hf₂
      cases f₁ with
      | zero => omega
      | succ f₁' =>
          cases f₂ with
          | zero => omega
          | succ f₂' =>
              simp only [inVersionAux]
              by_cases hbe : b = P.entry
              · simp [hbe]
              · by_cases hphi : b ∈ phiBlocks P v
                · simp [hbe, hphi]
                · simp only [hbe, ↓reduceIte, hphi]
                  cases hpar : P.toCFG.domParent b with
                  | none => rfl
                  | some d =>
                      dsimp only
                      have hdep := domDepth_of_domTreeEdge hpar
                      rw [ih (f₁ := f₁') (f₂ := f₂') (b := d) (by omega) (by omega) (by omega)]

/-- Version of source variable `v` upon entering block `b` (immediately after `b`'s `φ`-nodes,
before `b`'s statements), computed structurally along the dominator tree (kernel-reducible). -/
def inVersion (P : ImpCFG V Var) (v : Var) (b : V) : SSAVar V Var :=
  inVersionAux P v (Fintype.card V) b

/-- Version of source variable `v` exiting block `b` (after all statements of `P.stmts b`). -/
def outVersion (P : ImpCFG V Var) (v : Var) (b : V) : SSAVar V Var :=
  stmtOutVersion P v b (inVersion P v b) (P.stmts b).length

/-- One-step unfolding equation for `inVersion` along the dominator tree. -/
theorem inVersion_unfold (P : ImpCFG V Var) (v : Var) (b : V) :
    inVersion P v b =
      if b = P.entry then .init v
      else if b ∈ phiBlocks P v then .phi b v
      else match P.toCFG.domParent b with
        | some d => stmtOutVersion P v d (inVersion P v d) (P.stmts d).length
        | none => .init v := by
  have hlt : P.toCFG.domDepth b < Fintype.card V := domDepth_lt_card P.toCFG b
  obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Fintype.card V ≠ 0)
  unfold inVersion
  conv_lhs => rw [hc]
  simp only [inVersionAux]
  by_cases hbe : b = P.entry
  · simp [hbe]
  · by_cases hphi : b ∈ phiBlocks P v
    · simp [hbe, hphi]
    · simp only [hbe, ↓reduceIte, hphi]
      cases hpar : P.toCFG.domParent b with
      | none => rfl
      | some d =>
          dsimp only
          have hdep := domDepth_of_domTreeEdge hpar
          have hlt_d : P.toCFG.domDepth d < Fintype.card V := domDepth_lt_card P.toCFG d
          have heq := inVersionAux_eq_of_domDepth_lt P v (P.toCFG.domDepth d)
            (f₁ := c) (f₂ := Fintype.card V) (b := d) (Nat.le_refl _) (by omega) hlt_d
          rw [heq]

/-- Unfolding equation for `inVersion` at `P.entry`. -/
@[simp] theorem inVersion_entry (P : ImpCFG V Var) (v : Var) :
    inVersion P v P.entry = .init v := by
  rw [inVersion_unfold]
  simp

/-- Unfolding equation for `inVersion` at a non-entry block `b ∈ phiBlocks P v`. -/
theorem inVersion_of_mem_phiBlocks (P : ImpCFG V Var) (hwf : P.WF) {v : Var} {b : V}
    (hphi : b ∈ phiBlocks P v) :
    inVersion P v b = .phi b v := by
  have hne : b ≠ P.entry := by
    rintro rfl
    exact entry_not_mem_dfPlus P.toCFG hwf (defsSet P v) hphi
  rw [inVersion_unfold]
  simp [hne, hphi]

/-- Unfolding equation for `inVersion` at a non-entry block `b ∉ phiBlocks P v` with immediate
dominator `d`. -/
theorem inVersion_of_not_mem_phiBlocks (P : ImpCFG V Var) {v : Var} {b d : V}
    (hne : b ≠ P.entry) (hnphi : b ∉ phiBlocks P v) (hpar : P.toCFG.domParent b = some d) :
    inVersion P v b = outVersion P v d := by
  rw [inVersion_unfold]
  simp only [hne, ↓reduceIte, hnphi, hpar]
  rfl

omit [Fintype V] [DecidableEq V] in
/-- If `b` contains no assignment to `v`, then `stmtOutVersion` preserves `base` for every `k`. -/
theorem stmtOutVersion_eq_base_of_no_def (P : ImpCFG V Var) {v : Var} {b : V}
    (base : SSAVar V Var) (hnodef : ∀ p ∈ P.stmts b, p.1 ≠ v) :
    ∀ k, stmtOutVersion P v b base k = base
  | 0 => rfl
  | k + 1 => by
      simp only [stmtOutVersion]
      cases hget : (P.stmts b)[k]? with
      | none => exact stmtOutVersion_eq_base_of_no_def P base hnodef k
      | some p =>
          have hne : p.1 ≠ v := hnodef p (List.mem_of_getElem? hget)
          simp only [hne, ↓reduceIte]
          exact stmtOutVersion_eq_base_of_no_def P base hnodef k

omit [Fintype V] [DecidableEq V] in
/-- `stmtOutVersion` preserves `SSAVar.varOf`. -/
theorem varOf_stmtOutVersion (P : ImpCFG V Var) (v : Var) (b : V) (base : SSAVar V Var)
    (hbase : base.varOf = v) :
    ∀ k, (stmtOutVersion P v b base k).varOf = v
  | 0 => hbase
  | k + 1 => by
      simp only [stmtOutVersion]
      cases (P.stmts b)[k]? with
      | none => exact varOf_stmtOutVersion P v b base hbase k
      | some p =>
          by_cases h : p.1 = v
          · simp [h, SSAVar.varOf]
          · simp only [h, ↓reduceIte]
            exact varOf_stmtOutVersion P v b base hbase k

/-- `inVersion P v b` always tags source variable `v`. -/
theorem varOf_inVersion (P : ImpCFG V Var) (v : Var) (b : V) :
    (inVersion P v b).varOf = v := by
  suffices ∀ d, ∀ b, P.toCFG.domDepth b ≤ d → (inVersion P v b).varOf = v from
    this (P.toCFG.domDepth b) b (Nat.le_refl _)
  intro d
  induction d with
  | zero =>
      intro b hd
      rw [inVersion_unfold]
      split_ifs
      · rfl
      · rfl
      · cases hpar : P.toCFG.domParent b with
        | none => rfl
        | some p =>
            have := domDepth_of_domTreeEdge hpar
            omega
  | succ m ih =>
      intro b hd
      rw [inVersion_unfold]
      split_ifs
      · rfl
      · rfl
      · cases hpar : P.toCFG.domParent b with
        | none => rfl
        | some p =>
            have hdep := domDepth_of_domTreeEdge hpar
            exact varOf_stmtOutVersion P v p (inVersion P v p) (ih p (by omega)) _

/-- `outVersion P v b` always tags source variable `v`. -/
theorem varOf_outVersion (P : ImpCFG V Var) (v : Var) (b : V) :
    (outVersion P v b).varOf = v :=
  varOf_stmtOutVersion P v b (inVersion P v b) (varOf_inVersion P v b) _

omit [Fintype V] [DecidableEq V] in
/-- Defining block of `stmtOutVersion` either equals `b` (at a statement index `< k`) or equals
the defining block of `base`. -/
theorem definedBeforeStmt_stmtOutVersion (P : ImpCFG V Var) (v : Var) (b : V) (base : SSAVar V Var)
    (hbase : P.toCFG.Dom (base.defBlock P.entry) b ∧
      match base with
      | .init _ => True
      | .phi _ _ => True
      | .defn b' _ _ => b' ≠ b) :
    ∀ k, DefinedBeforeStmt P.toCFG b k (stmtOutVersion P v b base k)
  | 0 => by
      refine ⟨hbase.1, ?_⟩
      cases base with
      | init _ => trivial
      | phi _ _ => trivial
      | defn b' j _ => intro heq; exact absurd heq hbase.2
  | k + 1 => by
      simp only [stmtOutVersion]
      cases (P.stmts b)[k]? with
      | none =>
          have ih := definedBeforeStmt_stmtOutVersion P v b base hbase k
          refine ⟨ih.1, ?_⟩
          cases hcur : stmtOutVersion P v b base k with
          | init _ => trivial
          | phi _ _ => trivial
          | defn b' j _ =>
              intro heq
              have hlt : j < k := by
                have := ih.2; rw [hcur] at this; exact this heq
              omega
      | some p =>
          by_cases h : p.1 = v
          · simp only [h, ↓reduceIte]
            exact ⟨P.toCFG.dom_refl b, fun _ => Nat.lt_succ_self k⟩
          · simp only [h, ↓reduceIte]
            have ih := definedBeforeStmt_stmtOutVersion P v b base hbase k
            refine ⟨ih.1, ?_⟩
            cases hcur : stmtOutVersion P v b base k with
            | init _ => trivial
            | phi _ _ => trivial
            | defn b' j _ =>
                intro heq
                have hlt : j < k := by
                  have := ih.2; rw [hcur] at this; exact this heq
                omega

/-- Every `inVersion P v b` is defined at a block dominating `b`, and is never a `.defn b _ _`. -/
theorem inVersion_dom_and_not_local_defn (P : ImpCFG V Var) (v : Var) (b : V) :
    P.toCFG.Dom ((inVersion P v b).defBlock P.entry) b ∧
      match inVersion P v b with
      | .init _ => True
      | .phi _ _ => True
      | .defn b' _ _ => b' ≠ b := by
  suffices ∀ d, ∀ b, P.toCFG.domDepth b ≤ d →
      P.toCFG.Dom ((inVersion P v b).defBlock P.entry) b ∧
        match inVersion P v b with
        | .init _ => True
        | .phi _ _ => True
        | .defn b' _ _ => b' ≠ b from
    this (P.toCFG.domDepth b) b (Nat.le_refl _)
  intro d
  induction d with
  | zero =>
      intro b hd
      rw [inVersion_unfold]
      split_ifs
      · exact ⟨P.toCFG.dom_entry b, trivial⟩
      · exact ⟨P.toCFG.dom_refl b, trivial⟩
      · cases hpar : P.toCFG.domParent b with
        | none => exact ⟨P.toCFG.dom_entry b, trivial⟩
        | some p =>
            have := domDepth_of_domTreeEdge hpar
            omega
  | succ m ih =>
      intro b hd
      rw [inVersion_unfold]
      split_ifs
      · exact ⟨P.toCFG.dom_entry b, trivial⟩
      · exact ⟨P.toCFG.dom_refl b, trivial⟩
      · cases hpar : P.toCFG.domParent b with
        | none => exact ⟨P.toCFG.dom_entry b, trivial⟩
        | some p =>
            dsimp only
            have hdep := domDepth_of_domTreeEdge hpar
            have ⟨hb_r, hid_pb⟩ := (domParent_eq_some_iff P.toCFG p b).mp hpar
            have hih := ih p (by omega)
            have hstmt := definedBeforeStmt_stmtOutVersion P v p (inVersion P v p) hih (P.stmts p).length
            have hdom_b : P.toCFG.Dom
                ((stmtOutVersion P v p (inVersion P v p) (P.stmts p).length).defBlock P.entry) b :=
              dom_trans hstmt.1 hid_pb.1.1
            refine ⟨hdom_b, ?_⟩
            cases hw : stmtOutVersion P v p (inVersion P v p) (P.stmts p).length with
            | init _ => trivial
            | phi _ _ => trivial
            | defn b' j _ =>
                intro heq
                subst heq
                have hbp : P.toCFG.Dom b' p := by
                  have := hstmt.1; rw [hw] at this; exact this
                exact hid_pb.1.2 (dom_antisymm hb_r hid_pb.1.1 hbp)

/-- Every `outVersion P v b` is defined at a block dominating `b`. -/
theorem dom_defBlock_outVersion (P : ImpCFG V Var) (v : Var) (b : V) :
    P.toCFG.Dom ((outVersion P v b).defBlock P.entry) b :=
  (definedBeforeStmt_stmtOutVersion P v b (inVersion P v b)
    (inVersion_dom_and_not_local_defn P v b) (P.stmts b).length).1

/-- **Key Semantic Invariance Lemma (`outVersion_eq_of_edge_not_mem_phiBlocks`):** if `p` is
reachable, `p → b` is a CFG edge, `b ∉ phiBlocks P v`, and `P.toCFG.domParent b = some d`, then
`outVersion P v p = outVersion P v d`.
Proof: walk up the dominator tree from `p` to `d`; by `not_mem_union_dfPlus_of_edge_sdom_dom`,
no intermediate node `w` with `SDom d w` and `Dom w p` can define `v` or carry a `φ`-node for `v`. -/
theorem outVersion_eq_of_edge_not_mem_phiBlocks (P : ImpCFG V Var)
    {v : Var} {p b d : V} (hp : P.toCFG.Reachable p) (heb : P.toCFG.Edge p b)
    (hb_not : b ∉ phiBlocks P v) (hpar : P.toCFG.domParent b = some d) :
    outVersion P v p = outVersion P v d := by
  have ⟨hb_r, hid_db⟩ := (domParent_eq_some_iff P.toCFG d b).mp hpar
  have hdp : P.toCFG.Dom d p := dom_of_edge_sdom heb hid_db.1
  suffices ∀ depth, ∀ w, P.toCFG.domDepth w ≤ depth →
      P.toCFG.Reachable w → P.toCFG.Dom d w → P.toCFG.Dom w p →
      outVersion P v w = outVersion P v d from
    this (P.toCFG.domDepth p) p (Nat.le_refl _) hp hdp (P.toCFG.dom_refl p)
  intro depth
  induction depth with
  | zero =>
      intro w hdep hw_r hdw hwp
      by_cases heq : d = w
      · subst heq; rfl
      · have hne : w ≠ P.entry := by
          rintro rfl
          exact not_sdom_entry P.toCFG d ⟨hdw, heq⟩
        obtain ⟨q, hqpar, _⟩ := domParent_isSome_of_reachable_ne_entry P.toCFG hw_r hne
        have := domDepth_of_domTreeEdge hqpar
        omega
  | succ m ih =>
      intro w hdep hw_r hdw hwp
      by_cases heq : d = w
      · subst heq; rfl
      · have hsdw : P.toCFG.SDom d w := ⟨hdw, heq⟩
        have hw_not_mem : w ∉ defsSet P v ∪ phiBlocks P v :=
          not_mem_union_dfPlus_of_edge_sdom_dom hp heb hb_not hpar hsdw hwp
        have hw_not_defs : w ∉ defsSet P v := fun h => hw_not_mem (Finset.mem_union_left _ h)
        have hw_not_phi : w ∉ phiBlocks P v := fun h => hw_not_mem (Finset.mem_union_right _ h)
        have hw_ne_entry : w ≠ P.entry := fun h => hw_not_defs (h ▸ entry_mem_defsSet P v)
        have hw_nodef : ∀ stmt ∈ P.stmts w, stmt.1 ≠ v := by
          intro stmt hstmt hfst
          rcases stmt with ⟨v', e⟩
          dsimp only at hfst
          subst hfst
          exact hw_not_defs (mem_defsSet_of_stmt P hw_r hstmt)
        obtain ⟨q, hqpar, hid_qw⟩ := domParent_isSome_of_reachable_ne_entry P.toCFG hw_r hw_ne_entry
        have hq_r : P.toCFG.Reachable q := reachable_of_dom hw_r hid_qw.1.1
        have hq_dep : P.toCFG.domDepth q < P.toCFG.domDepth w := by
          have := domDepth_of_domTreeEdge hqpar; omega
        have hdq : P.toCFG.Dom d q := hid_qw.2 d hsdw
        have hqp : P.toCFG.Dom q p := dom_trans hid_qw.1.1 hwp
        calc outVersion P v w
            = stmtOutVersion P v w (inVersion P v w) (P.stmts w).length := rfl
          _ = inVersion P v w := stmtOutVersion_eq_base_of_no_def P _ hw_nodef _
          _ = outVersion P v q := inVersion_of_not_mem_phiBlocks P hw_ne_entry hw_not_phi hqpar
          _ = outVersion P v d := ih q (by omega) hq_r hdq hqp

/-- Explicit Cytron et al. Fig. 12 Dominator-Tree DFS renaming stack update across the statements
of block `b`: pushes `.defn b idx v` onto variable `v`'s stack at each statement `idx`. -/
def pushStmtStack (b : V) (idx : Nat) :
    List (Var × Expr Var) → (Var → List (SSAVar V Var)) → (Var → List (SSAVar V Var))
  | [], stk => stk
  | (v, _) :: rest, stk =>
      pushStmtStack b (idx + 1) rest
        (fun u => if u = v then SSAVar.defn b idx v :: stk u else stk u)

/-- Structurally recursive fuel-bounded helper computing Cytron et al. Fig. 12 DFS stacks. -/
def renameDFSStackAux (P : ImpCFG V Var) : Nat → V → Var → List (SSAVar V Var)
  | 0, _, v => [.init v]
  | fuel + 1, b, v =>
      let entryStk : Var → List (SSAVar V Var) :=
        if b = P.entry then fun u => [.init u]
        else match P.toCFG.domParent b with
          | some d =>
              let parentStk := renameDFSStackAux P fuel d
              fun u => if b ∈ phiBlocks P u then .phi b u :: parentStk u else parentStk u
          | none => fun u => [.init u]
      pushStmtStack b 0 (P.stmts b) entryStk v

private theorem renameDFSStackAux_eq_of_domDepth_lt (P : ImpCFG V Var) :
    ∀ k, ∀ {f₁ f₂ : Nat} {b : V}, P.toCFG.domDepth b ≤ k →
      P.toCFG.domDepth b < f₁ → P.toCFG.domDepth b < f₂ →
      renameDFSStackAux P f₁ b = renameDFSStackAux P f₂ b := by
  intro k
  induction k with
  | zero =>
      intro f₁ f₂ b hle hf₁ hf₂
      cases f₁ with
      | zero => omega
      | succ f₁' =>
          cases f₂ with
          | zero => omega
          | succ f₂' =>
              funext v
              simp only [renameDFSStackAux]
              by_cases hbe : b = P.entry
              · simp [hbe]
              · simp only [hbe, ↓reduceIte]
                cases hpar : P.toCFG.domParent b with
                | none => rfl
                | some d =>
                    have := domDepth_of_domTreeEdge hpar
                    omega
  | succ m ih =>
      intro f₁ f₂ b hle hf₁ hf₂
      cases f₁ with
      | zero => omega
      | succ f₁' =>
          cases f₂ with
          | zero => omega
          | succ f₂' =>
              funext v
              simp only [renameDFSStackAux]
              by_cases hbe : b = P.entry
              · simp [hbe]
              · simp only [hbe, ↓reduceIte]
                cases hpar : P.toCFG.domParent b with
                | none => rfl
                | some d =>
                    dsimp only
                    have hdep := domDepth_of_domTreeEdge hpar
                    rw [ih (f₁ := f₁') (f₂ := f₂') (b := d) (by omega) (by omega) (by omega)]

/-- Explicit Cytron et al. Fig. 12 Dominator-Tree DFS renaming stack state exiting block `b`:
starts at `P.entry` with `v ↦ [.init v]`, recurses from `idom(b)` to `b`, pushes `.phi b v`
when `b ∈ phiBlocks P v`, and pushes each statement definition of `b`. -/
def renameDFSStack (P : ImpCFG V Var) (b : V) : Var → List (SSAVar V Var) :=
  renameDFSStackAux P (Fintype.card V) b

/-- One-step unfolding of `renameDFSStack` along the dominator tree. -/
theorem renameDFSStack_unfold (P : ImpCFG V Var) (b : V) :
    renameDFSStack P b =
      pushStmtStack b 0 (P.stmts b)
        (if b = P.entry then fun u => [.init u]
         else match P.toCFG.domParent b with
           | some d =>
               fun u => if b ∈ phiBlocks P u then .phi b u :: renameDFSStack P d u
                 else renameDFSStack P d u
           | none => fun u => [.init u]) := by
  have hlt : P.toCFG.domDepth b < Fintype.card V := domDepth_lt_card P.toCFG b
  obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Fintype.card V ≠ 0)
  funext v
  unfold renameDFSStack
  conv_lhs => rw [hc]
  simp only [renameDFSStackAux]
  by_cases hbe : b = P.entry
  · simp [hbe]
  · simp only [hbe, ↓reduceIte]
    cases hpar : P.toCFG.domParent b with
    | none => rfl
    | some d =>
        dsimp only
        have hdep := domDepth_of_domTreeEdge hpar
        have hlt_d : P.toCFG.domDepth d < Fintype.card V := domDepth_lt_card P.toCFG d
        have heq := renameDFSStackAux_eq_of_domDepth_lt P (P.toCFG.domDepth d)
          (f₁ := c) (f₂ := Fintype.card V) (b := d) (Nat.le_refl _) (by omega) hlt_d
        rw [heq]

omit [Fintype V] [DecidableEq V] in
private theorem pushStmtStack_head_eq (P : ImpCFG V Var) (v : Var) (b : V) :
    ∀ (l : List (Var × Expr Var)) (idx : Nat) (stk : Var → List (SSAVar V Var))
      (cur : SSAVar V Var),
      (∀ k < l.length, (P.stmts b)[idx + k]? = l[k]?) →
      (stk v).head? = some cur →
      (pushStmtStack b idx l stk v).head? =
        some (List.foldl (fun c (p : Nat × Var) => if p.2 = v then SSAVar.defn b p.1 v else c)
          cur (l.zipIdx idx |>.map (fun x => (x.2, x.1.1)))) := by
  intro l
  induction l with
  | nil =>
      intro idx stk cur _ hhead
      simpa [pushStmtStack] using hhead
  | cons hd tl ih =>
      intro idx stk cur hmatch hhead
      rcases hd with ⟨v', e⟩
      simp only [pushStmtStack, List.zipIdx_cons, List.map_cons, List.foldl_cons]
      have hnext : ((fun u => if u = v' then SSAVar.defn b idx v' :: stk u else stk u) v).head? =
          some (if v' = v then SSAVar.defn b idx v else cur) := by
        by_cases hv : v' = v
        · subst hv; simp
        · have hv' : v ≠ v' := Ne.symm hv
          simp [hv, hv', hhead]
      exact ih (idx + 1) _ _ (fun k hk => by
        have := hmatch (k + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using this) hnext

omit [Fintype V] [DecidableEq V] in
private theorem stmtOutVersion_eq_foldl (P : ImpCFG V Var) (v : Var) (b : V)
    (base : SSAVar V Var) :
    ∀ (k : Nat), k ≤ (P.stmts b).length →
      stmtOutVersion P v b base k =
        List.foldl (fun c (p : Nat × Var) => if p.2 = v then SSAVar.defn b p.1 v else c)
          base (((P.stmts b).take k).zipIdx 0 |>.map (fun x => (x.2, x.1.1))) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ m ih =>
      intro hle
      have hm : m < (P.stmts b).length := by omega
      have htake : (P.stmts b).take (m + 1) = (P.stmts b).take m ++ [(P.stmts b)[m]] :=
        List.take_succ_eq_append_getElem hm
      rw [htake, List.zipIdx_append, List.length_take_of_le (by omega), Nat.zero_add,
        List.zipIdx_cons, List.zipIdx_nil, List.map_append, List.map_cons, List.map_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [stmtOutVersion, List.getElem?_eq_getElem hm]
      rw [ih (by omega)]

/-- **DFS Renaming Stack Equivalence (`renameDFSStack_head_eq`):** for every block `b` and
variable `v`, the top of the dominator-tree DFS renaming stack `renameDFSStack P b v` equals
`some (outVersion P v b)`. -/
theorem renameDFSStack_head_eq (P : ImpCFG V Var) (hwf : P.WF) (v : Var) (b : V) :
    (renameDFSStack P b v).head? = some (outVersion P v b) := by
  suffices ∀ d, ∀ b, P.toCFG.domDepth b ≤ d →
      (renameDFSStack P b v).head? = some (outVersion P v b) from
    this (P.toCFG.domDepth b) b (Nat.le_refl _)
  intro d
  induction d with
  | zero =>
      intro b hd
      rw [renameDFSStack_unfold]
      have hpush := pushStmtStack_head_eq P v b (P.stmts b) 0
      have hfold := stmtOutVersion_eq_foldl P v b (inVersion P v b) (P.stmts b).length (Nat.le_refl _)
      rw [List.take_length] at hfold
      unfold outVersion
      rw [hfold]
      apply hpush _ (inVersion P v b) (fun k hk => by simp [List.getElem?_eq_getElem hk])
      by_cases hbe : b = P.entry
      · subst hbe; simp
      · simp only [hbe, ↓reduceIte]
        cases hpar : P.toCFG.domParent b with
        | some p =>
            have := domDepth_of_domTreeEdge hpar
            omega
        | none =>
            have hnot_phi : b ∉ phiBlocks P v := by
              intro hphi
              have hb_r := reachable_of_mem_dfPlus hphi
              obtain ⟨p, hpar', _⟩ := domParent_isSome_of_reachable_ne_entry P.toCFG hb_r hbe
              rw [hpar'] at hpar; cases hpar
            rw [inVersion_unfold]
            simp [hbe, hnot_phi, hpar]
  | succ m ih =>
      intro b hd
      rw [renameDFSStack_unfold]
      have hpush := pushStmtStack_head_eq P v b (P.stmts b) 0
      have hfold := stmtOutVersion_eq_foldl P v b (inVersion P v b) (P.stmts b).length (Nat.le_refl _)
      rw [List.take_length] at hfold
      unfold outVersion
      rw [hfold]
      apply hpush _ (inVersion P v b) (fun k hk => by simp [List.getElem?_eq_getElem hk])
      by_cases hbe : b = P.entry
      · subst hbe; simp
      · simp only [hbe, ↓reduceIte]
        cases hpar : P.toCFG.domParent b with
        | some p =>
            have hdep := domDepth_of_domTreeEdge hpar
            by_cases hphi : b ∈ phiBlocks P v
            · simp only [hphi, ↓reduceIte, List.head?_cons]
              rw [inVersion_of_mem_phiBlocks P hwf hphi]
            · simp only [hphi, ↓reduceIte]
              rw [ih p (by omega), inVersion_of_not_mem_phiBlocks P hbe hphi hpar]
        | none =>
            have hnot_phi : b ∉ phiBlocks P v := by
              intro hphi
              have hb_r := reachable_of_mem_dfPlus hphi
              obtain ⟨p, hpar', _⟩ := domParent_isSome_of_reachable_ne_entry P.toCFG hb_r hbe
              rw [hpar'] at hpar; cases hpar
            rw [inVersion_unfold]
            simp [hbe, hnot_phi, hpar]

/-- Renames the assignment list of block `b` from statement index `idx` upward using
`stmtOutVersion P _ b (inVersion P _ b) idx` for RHS reads and `SSAVar.defn b idx v` for LHS writes. -/
def renameStmts (P : ImpCFG V Var) (b : V) :
    Nat → List (Var × Expr Var) → List (SSAVar V Var × Expr (SSAVar V Var))
  | _, [] => []
  | idx, (v, e) :: rest =>
      let rhs := e.rename (fun u => stmtOutVersion P u b (inVersion P u b) idx)
      (SSAVar.defn b idx v, rhs) :: renameStmts P b (idx + 1) rest

/-- Length of `renameStmts` equals the length of the input statement list. -/
@[simp] theorem renameStmts_length (P : ImpCFG V Var) (b : V) :
    ∀ idx l, (renameStmts P b idx l).length = l.length
  | _, [] => rfl
  | idx, (_, _) :: rest => by simp [renameStmts, renameStmts_length P b (idx + 1) rest]

/-- Indexing into `renameStmts P b idx l` at offset `k`. -/
theorem renameStmts_getElem? (P : ImpCFG V Var) (b : V) :
    ∀ (idx k : Nat) (l : List (Var × Expr Var)),
      (renameStmts P b idx l)[k]? =
        (l[k]?).map (fun p =>
          (SSAVar.defn b (idx + k) p.1,
            p.2.rename (fun u => stmtOutVersion P u b (inVersion P u b) (idx + k))))
  | _, _, [] => rfl
  | idx, 0, (v, e) :: _ => by simp [renameStmts]
  | idx, k + 1, (_, _) :: rest => by
      simp only [renameStmts, List.getElem?_cons_succ]
      rw [renameStmts_getElem? P b (idx + 1) k rest, Nat.add_assoc, Nat.add_comm 1 k]

/-- Constructive minimal SSA translation (`toSSAWith P allVars`): inserts `φ`-nodes for every
`v ∈ allVars` at `b ∈ phiBlocks P v = DF⁺(Defs(v))` and renames all statements, terminators,
and `φ`-arguments along the dominator tree. Computable without `Classical.choice`. -/
def toSSAWith (P : ImpCFG V Var) (allVars : List Var) : SSACFG V Var where
  entry := P.entry
  phis := fun b =>
    (allVars.filter (fun v => decide (b ∈ phiBlocks P v))).map (fun v =>
      { lhs := SSAVar.phi b v, args := fun pred => outVersion P v pred })
  stmts := fun b => renameStmts P b 0 (P.stmts b)
  term := fun b => (P.term b).rename (fun v => outVersion P v b)

/-- Fully computable minimal SSA translation for programs over `Var = Fin m`. -/
def toSSAFin {m : Nat} (P : ImpCFG V (Fin m)) : SSACFG V (Fin m) :=
  toSSAWith P (List.finRange m)

/-- Canonical minimal SSA translation for programs over any `[Fintype Var]`. -/
noncomputable def toSSA [Fintype Var] (P : ImpCFG V Var) : SSACFG V Var :=
  toSSAWith P Finset.univ.toList

/-- The underlying CFG of `toSSAWith P allVars` is definitionally identical to `P.toCFG`. -/
@[simp] theorem toCFG_toSSAWith (P : ImpCFG V Var) (allVars : List Var) :
    (toSSAWith P allVars).toCFG = P.toCFG := by
  unfold SSACFG.toCFG ImpCFG.toCFG toSSAWith
  simp only [Term.succs_rename]

/-- **Flagship Theorem 1(a) — Static Single Assignment (`toSSAWith_isSSA`):** whenever `allVars`
is duplicate-free, `toSSAWith P allVars` satisfies `IsSSA` (every SSA variable is defined at
most once across the entire CFG). -/
theorem toSSAWith_isSSA (P : ImpCFG V Var) (allVars : List Var) (hnd : allVars.Nodup) :
    IsSSA (toSSAWith P allVars) where
  phi_ne_init := by
    intro b φ v hφ
    simp only [toSSAWith, List.mem_map, List.mem_filter] at hφ
    obtain ⟨u, _, rfl⟩ := hφ
    intro h; cases h
  stmt_ne_init := by
    intro b idx w e v hget
    simp only [toSSAWith, renameStmts_getElem?, Nat.zero_add, Option.map_eq_some_iff] at hget
    obtain ⟨⟨u, _⟩, _, hpair⟩ := hget
    cases hpair
    intro h; cases h
  phi_nodup := by
    intro b
    simp only [toSSAWith, List.map_map]
    have hfilt : (allVars.filter (fun v => decide (b ∈ phiBlocks P v))).Nodup := hnd.filter _
    exact hfilt.map (fun a b hab => by injection hab)
  stmt_nodup := by
    intro b
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hi' : i < (P.stmts b).length := by simpa [toSSAWith] using hi
    have hj' : j < (P.stmts b).length := by simpa [toSSAWith] using hj
    have h1 : (((toSSAWith P allVars).stmts b).map Prod.fst)[i]? =
        some (SSAVar.defn b i ((P.stmts b)[i]'hi').1) := by
      simp [toSSAWith, List.getElem?_map, renameStmts_getElem?, List.getElem?_eq_getElem hi']
    have h2 : (((toSSAWith P allVars).stmts b).map Prod.fst)[j]? =
        some (SSAVar.defn b j ((P.stmts b)[j]'hj').1) := by
      simp [toSSAWith, List.getElem?_map, renameStmts_getElem?, List.getElem?_eq_getElem hj']
    have h12 : (((toSSAWith P allVars).stmts b).map Prod.fst)[i]? =
        (((toSSAWith P allVars).stmts b).map Prod.fst)[j]? := by
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
      exact congrArg some heq
    rw [h1, h2] at h12
    injection h12 with hdef
    injection hdef with _ hij _
    exact Fin.ext hij
  phi_stmt_disjoint := by
    intro b₁ b₂ idx w ⟨φ, hφ, hwl⟩ ⟨e, hget⟩
    simp only [toSSAWith, List.mem_map, List.mem_filter] at hφ
    obtain ⟨u, _, rfl⟩ := hφ
    simp only [toSSAWith, renameStmts_getElem?, Nat.zero_add, Option.map_eq_some_iff] at hget
    obtain ⟨⟨u', _⟩, _, hpair⟩ := hget
    cases hpair
    cases hwl
  phi_block_unique := by
    intro b₁ b₂ w ⟨φ₁, hφ₁, hwl₁⟩ ⟨φ₂, hφ₂, hwl₂⟩
    simp only [toSSAWith, List.mem_map, List.mem_filter] at hφ₁ hφ₂
    obtain ⟨u₁, _, rfl⟩ := hφ₁
    obtain ⟨u₂, _, rfl⟩ := hφ₂
    rw [← hwl₁] at hwl₂
    injection hwl₂ with hb _
    exact hb.symm
  stmt_block_unique := by
    intro b₁ b₂ idx₁ idx₂ w ⟨e₁, h₁⟩ ⟨e₂, h₂⟩
    simp only [toSSAWith, renameStmts_getElem?, Nat.zero_add, Option.map_eq_some_iff] at h₁ h₂
    obtain ⟨⟨u₁, _⟩, _, hp₁⟩ := h₁
    obtain ⟨⟨u₂, _⟩, _, hp₂⟩ := h₂
    cases hp₁
    injection hp₂ with hdef _
    injection hdef with hb hidx _
    exact ⟨hb.symm, hidx.symm⟩

/-- **Flagship Theorem 1(b) — Strict Dominance of Uses (`toSSAWith_dominance`):** every use in
statements, terminators, and incoming `φ`-arguments of `toSSAWith P allVars` is dominated by its
unique definition site (and strictly preceded when defined in the same block). -/
theorem toSSAWith_dominance (P : ImpCFG V Var) (allVars : List Var) :
    SSADominance (toSSAWith P allVars) where
  stmt_uses := by
    intro b k w e u _ hget hu
    rw [toCFG_toSSAWith]
    simp only [toSSAWith, renameStmts_getElem?, Nat.zero_add, Option.map_eq_some_iff] at hget
    obtain ⟨⟨v, e₀⟩, _, hpair⟩ := hget
    injection hpair with _ he_eq
    subst he_eq
    obtain ⟨v₀, _, rfl⟩ := Expr.mem_vars_rename hu
    exact definedBeforeStmt_stmtOutVersion P v₀ b (inVersion P v₀ b)
      (inVersion_dom_and_not_local_defn P v₀ b) k
  term_uses := by
    intro b u _ hu
    rw [toCFG_toSSAWith]
    obtain ⟨v₀, _, rfl⟩ := Term.mem_vars_rename hu
    exact dom_defBlock_outVersion P v₀ b
  phi_uses := by
    intro p b φ _ _ hφ
    rw [toCFG_toSSAWith]
    simp only [toSSAWith, List.mem_map, List.mem_filter] at hφ
    obtain ⟨v₀, _, rfl⟩ := hφ
    exact dom_defBlock_outVersion P v₀ p

/-- Helper: executing `renameStmts` in lockstep with `execStmts` preserves the version-store
correspondence `∀ v, ρ (stmtOutVersion P v b (inVersion P v b) k) = σ v`. -/
private theorem execStmts_rename_lockstep (P : ImpCFG V Var) (b : V) :
    ∀ (l : List (Var × Expr Var)) (idx : Nat) (σ : Var → Int) (ρ : SSAVar V Var → Int),
      (∀ k < l.length, (P.stmts b)[idx + k]? = l[k]?) →
      (∀ v, ρ (stmtOutVersion P v b (inVersion P v b) idx) = σ v) →
      ∀ v, execStmts (renameStmts P b idx l) ρ
          (stmtOutVersion P v b (inVersion P v b) (idx + l.length)) =
        execStmts l σ v := by
  intro l
  induction l with
  | nil =>
      intro idx σ ρ _ hmatch v
      simpa [renameStmts, execStmts] using hmatch v
  | cons hd tl ih =>
      intro idx σ ρ hlen_match hmatch v
      rcases hd with ⟨v', e⟩
      simp only [renameStmts, execStmts, List.length_cons]
      have hget0 : (P.stmts b)[idx]? = some (v', e) := by
        have := hlen_match 0 (Nat.zero_lt_succ _)
        simpa using this
      have heval : (e.rename (fun u => stmtOutVersion P u b (inVersion P u b) idx)).eval ρ =
          e.eval σ := by
        rw [Expr.eval_rename]
        congr 1
        funext u
        exact hmatch u
      rw [heval]
      have hstep_match : ∀ u,
          storeUpdate ρ (SSAVar.defn b idx v') (e.eval σ)
            (stmtOutVersion P u b (inVersion P u b) (idx + 1)) =
          storeUpdate σ v' (e.eval σ) u := by
        intro u
        simp only [stmtOutVersion, hget0]
        by_cases huv : v' = u
        · subst huv
          simp only [↓reduceIte, storeUpdate_self]
        · have huv' : u ≠ v' := Ne.symm huv
          simp only [huv, ↓reduceIte, storeUpdate_ne σ huv']
          have hne_ssa : stmtOutVersion P u b (inVersion P u b) idx ≠ SSAVar.defn b idx v' := by
            intro heq
            have hvar := congrArg SSAVar.varOf heq
            rw [varOf_stmtOutVersion P u b (inVersion P u b) (varOf_inVersion P u b) idx] at hvar
            exact huv' hvar
          rw [storeUpdate_ne ρ hne_ssa, hmatch u]
      have hres := ih (idx + 1) (storeUpdate σ v' (e.eval σ))
        (storeUpdate ρ (SSAVar.defn b idx v') (e.eval σ))
        (fun k hk => by
          have := hlen_match (k + 1) (Nat.succ_lt_succ hk)
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using this)
        hstep_match v
      simpa [Nat.add_assoc, Nat.add_comm 1 tl.length] using hres

/-- Step simulation across `execPhis` + `execStmts` along a CFG edge `p → b`. -/
private theorem step_lockstep_edge (P : ImpCFG V Var) (hwf : P.WF) (allVars : List Var)
    (hnd : allVars.Nodup) (hall : ∀ v : Var, v ∈ allVars)
    {p b : V} (hp : P.toCFG.Reachable p) (heb : P.toCFG.Edge p b)
    {σ : Var → Int} {ρ : SSAVar V Var → Int}
    (hmatch : ∀ v, ρ (outVersion P v p) = σ v) :
    ∀ v,
      execStmts ((toSSAWith P allVars).stmts b)
        (execPhis ((toSSAWith P allVars).phis b) p ρ)
        (outVersion P v b) =
      execStmts (P.stmts b) σ v := by
  have hphi_match : ∀ v,
      execPhis ((toSSAWith P allVars).phis b) p ρ (inVersion P v b) = σ v := by
    intro v
    by_cases hphi : b ∈ phiBlocks P v
    · rw [inVersion_of_mem_phiBlocks P hwf hphi]
      let φv : PhiNode V Var := { lhs := SSAVar.phi b v, args := fun pred => outVersion P v pred }
      have hmem : φv ∈ (toSSAWith P allVars).phis b := by
        simp only [toSSAWith, List.mem_map, List.mem_filter]
        exact ⟨v, ⟨hall v, decide_eq_true hphi⟩, rfl⟩
      have hnd_phi : (((toSSAWith P allVars).phis b).map PhiNode.lhs).Nodup :=
        (toSSAWith_isSSA P allVars hnd).phi_nodup b
      have hval := execPhis_mem_of_nodup ((toSSAWith P allVars).phis b) p ρ hnd_phi hmem
      exact hval.trans (hmatch v)
    · have hb_ne_entry : b ≠ P.entry := by
        rintro rfl
        exact hwf p heb
      have hb_r : P.toCFG.Reachable b := reachable_of_edge hp heb
      obtain ⟨d, hpar, _⟩ := domParent_isSome_of_reachable_ne_entry P.toCFG hb_r hb_ne_entry
      rw [inVersion_of_not_mem_phiBlocks P hb_ne_entry hphi hpar]
      have hnot_written : ∀ φ ∈ (toSSAWith P allVars).phis b, φ.lhs ≠ outVersion P v d := by
        intro φ hφ heq
        simp only [toSSAWith, List.mem_map, List.mem_filter] at hφ
        obtain ⟨u, ⟨_, hu_phi⟩, rfl⟩ := hφ
        have hvar := congrArg SSAVar.varOf heq
        rw [varOf_outVersion P v d] at hvar
        change u = v at hvar
        subst hvar
        exact hphi (of_decide_eq_true hu_phi)
      rw [execPhis_not_mem _ p ρ _ hnot_written,
        ← outVersion_eq_of_edge_not_mem_phiBlocks P hp heb hphi hpar, hmatch v]
  have hrun := execStmts_rename_lockstep P b (P.stmts b) 0 σ
    (execPhis ((toSSAWith P allVars).phis b) p ρ)
    (fun k hk => by simp [List.getElem?_eq_getElem hk]) hphi_match
  intro v
  simpa [toSSAWith, outVersion] using hrun v

/-- **Flagship Theorem 1(c) — Exact Semantic Equivalence (`execSSA_toSSAWith_eq_execCFG`):**
for every well-formed imperative CFG `P`, duplicate-free complete variable list `allVars`,
fuel bound `fuel`, and initial store `σ₀`:
1. `execSSA (toSSAWith P allVars) fuel σ₀` terminates at the exact same basic block `b` as
   `execCFG P fuel σ₀`.
2. For every source variable `v`, the SSA value of `outVersion P v b` equals the imperative
   value of `v` in `execCFG P fuel σ₀`. -/
theorem execSSA_toSSAWith_eq_execCFG (P : ImpCFG V Var) (hwf : P.WF)
    (allVars : List Var) (hnd : allVars.Nodup) (hall : ∀ v : Var, v ∈ allVars)
    (fuel : Nat) (σ₀ : Var → Int) :
    (execSSA (toSSAWith P allVars) fuel σ₀).1 = (execCFG P fuel σ₀).1 ∧
    ∀ v, (execSSA (toSSAWith P allVars) fuel σ₀).2
      (outVersion P v (execCFG P fuel σ₀).1) = (execCFG P fuel σ₀).2 v := by
  have hloop : ∀ n, ∀ b σ ρ, P.toCFG.Reachable b →
      (∀ v, ρ (outVersion P v b) = σ v) →
      (execSSALoop (toSSAWith P allVars) n b ρ).1 = (execCFGLoop P n b σ).1 ∧
      ∀ v, (execSSALoop (toSSAWith P allVars) n b ρ).2
        (outVersion P v (execCFGLoop P n b σ).1) = (execCFGLoop P n b σ).2 v := by
    intro n
    induction n with
    | zero =>
        intro b σ ρ _ hmatch
        exact ⟨rfl, hmatch⟩
    | succ k ih =>
        intro b σ ρ hb_r hmatch
        simp only [execSSALoop, execCFGLoop]
        have hterm : ((toSSAWith P allVars).term b).eval ρ = (P.term b).eval σ := by
          simp only [toSSAWith, Term.eval_rename]
          congr 1
          funext v
          exact hmatch v
        rw [hterm]
        cases hnext : (P.term b).eval σ with
        | none => exact ⟨rfl, hmatch⟩
        | some b' =>
            have heb : P.toCFG.Edge b b' := Term.eval_mem_succs hnext
            have hb'_r : P.toCFG.Reachable b' := reachable_of_edge hb_r heb
            have hstep := step_lockstep_edge P hwf allVars hnd hall hb_r heb hmatch
            exact ih b' _ _ hb'_r hstep
  have hentry_match : ∀ v,
      execStmts ((toSSAWith P allVars).stmts P.entry) (initSSAStore σ₀) (outVersion P v P.entry) =
      execStmts (P.stmts P.entry) σ₀ v := by
    have hinit : ∀ v, initSSAStore σ₀ (stmtOutVersion P v P.entry (inVersion P v P.entry) 0) = σ₀ v := by
      intro v; simp [stmtOutVersion, initSSAStore]
    have hrun := execStmts_rename_lockstep P P.entry (P.stmts P.entry) 0 σ₀ (initSSAStore σ₀)
      (fun k hk => by simp [List.getElem?_eq_getElem hk]) hinit
    intro v
    simpa [toSSAWith, outVersion] using hrun v
  exact hloop fuel P.entry _ _ P.toCFG.reachable_entry hentry_match

/-- Projected SSA semantics returning `(finalBlock, sourceStore)` by reading `outVersion P v b`. -/
def execSSAProjected (P : ImpCFG V Var) (allVars : List Var) (fuel : Nat) (σ₀ : Var → Int) :
    V × (Var → Int) :=
  let res := execSSA (toSSAWith P allVars) fuel σ₀
  (res.1, fun v => res.2 (outVersion P v res.1))

/-- **Exact Functional Semantic Equivalence (`execSSAProjected_eq_execCFG`):**
`execSSAProjected P allVars fuel σ₀ = execCFG P fuel σ₀`. -/
theorem execSSAProjected_eq_execCFG (P : ImpCFG V Var) (hwf : P.WF)
    (allVars : List Var) (hnd : allVars.Nodup) (hall : ∀ v : Var, v ∈ allVars)
    (fuel : Nat) (σ₀ : Var → Int) :
    execSSAProjected P allVars fuel σ₀ = execCFG P fuel σ₀ := by
  have ⟨hb, hval⟩ := execSSA_toSSAWith_eq_execCFG P hwf allVars hnd hall fuel σ₀
  dsimp only [execSSAProjected]
  ext
  · exact hb
  · dsimp only; rw [hb]; exact hval _

/-- **Flagship Theorem 1 (`cytron91_minimal_ssa_construction_theorem`):**
packages all four pillars of Cytron et al. (1991) minimal SSA construction for any well-formed
imperative CFG `P`:
1. Exact minimality characterization `phiBlocks P v = DF⁺(Defs(v)) = J⁺(Defs(v))`,
2. Static Single Assignment (`IsSSA`),
3. Strict SSA Dominance (`SSADominance`),
4. Exact Semantic Equivalence (`execSSAProjected P allVars fuel σ₀ = execCFG P fuel σ₀`) and
   Dominator-Tree DFS stack top agreement (`renameDFSStack_head_eq`). -/
theorem cytron91_minimal_ssa_construction_theorem (P : ImpCFG V Var) (hwf : P.WF)
    (allVars : List Var) (hnd : allVars.Nodup) (hall : ∀ v : Var, v ∈ allVars) :
    (∀ v b, b ∈ phiBlocks P v ↔ JPlus P.toCFG (defsSet P v) b) ∧
    IsSSA (toSSAWith P allVars) ∧
    SSADominance (toSSAWith P allVars) ∧
    (∀ fuel σ₀, execSSAProjected P allVars fuel σ₀ = execCFG P fuel σ₀) ∧
    (∀ v b, (renameDFSStack P b v).head? = some (outVersion P v b)) :=
  ⟨fun v b => mem_phiBlocks_iff_jPlus P hwf v b,
   toSSAWith_isSSA P allVars hnd,
   toSSAWith_dominance P allVars,
   fun fuel σ₀ => execSSAProjected_eq_execCFG P hwf allVars hnd hall fuel σ₀,
   fun v b => renameDFSStack_head_eq P hwf v b⟩

end MinimalSSAConstruction

/-! ## Section 4: Concrete `rfl`/`decide` Diamond & While-Loop Witnesses & Missing-`φ` Sharpness -/

section ConcreteWitnessesAndSharpness

/-- Concrete **Diamond Imperative CFG (`diamondImpCFG`)** on `Fin 4` blocks
(`0 = entry`, `1 = then`, `2 = else`, `3 = join`) and `Fin 2` variables (`0 = cond`, `1 = x`):
- block `0`: branches on `cond` (`var 0`) to `1` (`then`) or `2` (`else`);
- block `1`: `x := 10`; jump `3`;
- block `2`: `x := 20`; jump `3`;
- block `3`: `x := x + 1`; halt. -/
def diamondImpCFG : ImpCFG (Fin 4) (Fin 2) where
  entry := 0
  stmts
    | ⟨0, _⟩ => []
    | ⟨1, _⟩ => [(1, .const 10)]
    | ⟨2, _⟩ => [(1, .const 20)]
    | ⟨3, _⟩ => [(1, .binop .add (.var 1) (.const 1))]
  term
    | ⟨0, _⟩ => .branch (.var 0) 1 2
    | ⟨1, _⟩ => .jump 3
    | ⟨2, _⟩ => .jump 3
    | ⟨3, _⟩ => .halt

/-- `diamondImpCFG` is well-formed (entry `0` has no incoming edges). -/
theorem diamondImpCFG_wf : diamondImpCFG.WF := by
  intro u; fin_cases u <;> decide

/-- Concrete **While-Loop Imperative CFG (`whileLoopImpCFG`)** on `Fin 4` blocks
(`0 = entry`, `1 = header`, `2 = body`, `3 = exit`) and `Fin 2` variables (`0 = n`, `1 = sum`):
- block `0`: `sum := 0`; jump `1`;
- block `1`: branch on `n` (`var 0`) to `2` (`body`) or `3` (`exit`);
- block `2`: `sum := sum + n`; `n := n - 1`; jump `1`;
- block `3`: halt. -/
def whileLoopImpCFG : ImpCFG (Fin 4) (Fin 2) where
  entry := 0
  stmts
    | ⟨0, _⟩ => [(1, .const 0)]
    | ⟨1, _⟩ => []
    | ⟨2, _⟩ =>
        [(1, .binop .add (.var 1) (.var 0)),
         (0, .binop .sub (.var 0) (.const 1))]
    | ⟨3, _⟩ => []
  term
    | ⟨0, _⟩ => .jump 1
    | ⟨1, _⟩ => .branch (.var 0) 2 3
    | ⟨2, _⟩ => .jump 1
    | ⟨3, _⟩ => .halt

/-- `whileLoopImpCFG` is well-formed (entry `0` has no incoming edges). -/
theorem whileLoopImpCFG_wf : whileLoopImpCFG.WF := by
  intro u; fin_cases u <;> decide

/-- Kernel-checked `decide`/`rfl` witness bundle for `diamondImpCFG`:
1. Exact dominator tree (`domParent 1 = 0`, `domParent 2 = 0`, `domParent 3 = 0`);
2. Exact dominance frontiers (`DF 0 = ∅`, `DF 1 = {3}`, `DF 2 = {3}`, `DF 3 = ∅`);
3. Exact minimal `φ`-placement (`phiBlocks x = {3}`, `phiBlocks cond = ∅`);
4. Exact Control Dependence Graph (`RDFFin 3 1 = {0}`, `RDFFin 3 2 = {0}`, `RDFFin 3 3 = ∅`);
5. Exact imperative and SSA execution traces on both branches (`cond = 1 ↦ x = 11`,
   `cond = 0 ↦ x = 21`). -/
theorem diamond_witness_bundle :
    -- Dominator tree parents:
    (diamondImpCFG.toCFG.domParent 0 = none ∧
     diamondImpCFG.toCFG.domParent 1 = some 0 ∧
     diamondImpCFG.toCFG.domParent 2 = some 0 ∧
     diamondImpCFG.toCFG.domParent 3 = some 0) ∧
    -- Dominance frontiers:
    (DF diamondImpCFG.toCFG 0 = ∅ ∧
     DF diamondImpCFG.toCFG 1 = {3} ∧
     DF diamondImpCFG.toCFG 2 = {3} ∧
     DF diamondImpCFG.toCFG 3 = ∅) ∧
    -- Minimal φ-placement:
    (phiBlocks diamondImpCFG 1 = {3} ∧ phiBlocks diamondImpCFG 0 = ∅) ∧
    -- Control Dependence Graph (reverse dominance frontier from exit = 3):
    (RDFFin diamondImpCFG.toCFG 3 1 = {0} ∧
     RDFFin diamondImpCFG.toCFG 3 2 = {0} ∧
     RDFFin diamondImpCFG.toCFG 3 3 = ∅) ∧
    -- Concrete execution traces (then branch: cond = 1 ↦ x = 11; else branch: cond = 0 ↦ x = 21):
    ((execCFG diamondImpCFG 5 (fun v => if v = 0 then 1 else 0)).1 = 3 ∧
     (execCFG diamondImpCFG 5 (fun v => if v = 0 then 1 else 0)).2 1 = 11 ∧
     (execSSAProjected diamondImpCFG (List.finRange 2) 5 (fun v => if v = 0 then 1 else 0)).2 1 = 11 ∧
     (execCFG diamondImpCFG 5 (fun _ => 0)).1 = 3 ∧
     (execCFG diamondImpCFG 5 (fun _ => 0)).2 1 = 21 ∧
     (execSSAProjected diamondImpCFG (List.finRange 2) 5 (fun _ => 0)).2 1 = 21) := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide, by decide⟩,
          ⟨by decide, by decide⟩,
          ⟨by decide, by decide, by decide⟩,
          ⟨rfl, rfl, by decide, rfl, rfl, by decide⟩⟩

/-- Kernel-checked `decide`/`rfl` witness bundle for `whileLoopImpCFG`:
1. Exact dominator tree (`domParent 1 = 0`, `domParent 2 = 1`, `domParent 3 = 1`);
2. Exact dominance frontiers (`DF 0 = ∅`, `DF 1 = {1}`, `DF 2 = {1}`, `DF 3 = ∅`);
3. Exact minimal `φ`-placement (`phiBlocks n = {1}`, `phiBlocks sum = {1}`);
4. Exact Control Dependence Graph (`RDFFin 3 2 = {1}`, `RDFFin 3 1 = {1}`, `RDFFin 3 3 = ∅`);
5. Exact imperative and SSA execution traces computing `sum = 3 + 2 + 1 = 6` for `n = 3`. -/
theorem whileLoop_witness_bundle :
    -- Dominator tree parents:
    (whileLoopImpCFG.toCFG.domParent 0 = none ∧
     whileLoopImpCFG.toCFG.domParent 1 = some 0 ∧
     whileLoopImpCFG.toCFG.domParent 2 = some 1 ∧
     whileLoopImpCFG.toCFG.domParent 3 = some 1) ∧
    -- Dominance frontiers:
    (DF whileLoopImpCFG.toCFG 0 = ∅ ∧
     DF whileLoopImpCFG.toCFG 1 = {1} ∧
     DF whileLoopImpCFG.toCFG 2 = {1} ∧
     DF whileLoopImpCFG.toCFG 3 = ∅) ∧
    -- Minimal φ-placement at the loop header:
    (phiBlocks whileLoopImpCFG 0 = {1} ∧ phiBlocks whileLoopImpCFG 1 = {1}) ∧
    -- Control Dependence Graph (reverse dominance frontier from exit = 3):
    (RDFFin whileLoopImpCFG.toCFG 3 2 = {1} ∧
     RDFFin whileLoopImpCFG.toCFG 3 1 = {1} ∧
     RDFFin whileLoopImpCFG.toCFG 3 3 = ∅) ∧
    -- Concrete loop execution trace (n = 3 ↦ sum = 6, n = 0, halted at exit = 3):
    ((execCFG whileLoopImpCFG 15 (fun v => if v = 0 then 3 else 99)).1 = 3 ∧
     (execCFG whileLoopImpCFG 15 (fun v => if v = 0 then 3 else 99)).2 1 = 6 ∧
     (execCFG whileLoopImpCFG 15 (fun v => if v = 0 then 3 else 99)).2 0 = 0 ∧
     (execSSAProjected whileLoopImpCFG (List.finRange 2) 15
       (fun v => if v = 0 then 3 else 99)).2 1 = 6 ∧
     (execSSAProjected whileLoopImpCFG (List.finRange 2) 15
       (fun v => if v = 0 then 3 else 99)).2 0 = 0) := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide, by decide⟩,
          ⟨by decide, by decide⟩,
          ⟨by decide, by decide, by decide⟩,
          ⟨rfl, rfl, rfl, by decide, by decide⟩⟩

/-- **Flagship Theorem 2(a) — Missing-`φ` Sharpness on Diamond CFG (`missing_phi_breaks_diamond`):**
Constructs the diamond SSA CFG *without* the `φ`-node at `join = 3 ∈ DF⁺(Defs(x))`, parameterized
by any candidate reaching SSA variable `cand` used in block `3`'s statement `x := cand + 1`.
Proves that **no** choice of `cand : SSAVar (Fin 4) (Fin 2)` can simultaneously:
1. satisfy SSA dominance at block `3` (`DefinedBeforeStmt diamondImpCFG.toCFG 3 0 cand`), and
2. agree with `execCFG diamondImpCFG 5` on both `cond = 1` (expecting `11`) and `cond = 0`
   (expecting `21`). -/
def diamondNoPhiSSA (cand : SSAVar (Fin 4) (Fin 2)) : SSACFG (Fin 4) (Fin 2) where
  entry := 0
  phis := fun _ => []
  stmts
    | ⟨0, _⟩ => []
    | ⟨1, _⟩ => [(.defn 1 0 1, .const 10)]
    | ⟨2, _⟩ => [(.defn 2 0 1, .const 20)]
    | ⟨3, _⟩ => [(.defn 3 0 1, .binop .add (.var cand) (.const 1))]
  term
    | ⟨0, _⟩ => .branch (.var (.init 0)) 1 2
    | ⟨1, _⟩ => .jump 3
    | ⟨2, _⟩ => .jump 3
    | ⟨3, _⟩ => .halt

/-- **Missing-`φ` Sharpness on Diamond CFG:** omitting the `φ`-node at `3 ∈ DF⁺(Defs(1))` makes
it impossible for *any* candidate SSA variable `cand` to simultaneously satisfy SSA dominance at
block `3` and preserve semantics on both branch inputs (`cond = 1` and `cond = 0`). -/
theorem missing_phi_breaks_diamond (cand : SSAVar (Fin 4) (Fin 2)) :
    ¬ (SSADominance (diamondNoPhiSSA cand) ∧
       (execSSA (diamondNoPhiSSA cand) 5 (fun v => if v = 0 then 1 else 0)).2 (.defn 3 0 1) =
         (execCFG diamondImpCFG 5 (fun v => if v = 0 then 1 else 0)).2 1 ∧
       (execSSA (diamondNoPhiSSA cand) 5 (fun _ => 0)).2 (.defn 3 0 1) =
         (execCFG diamondImpCFG 5 (fun _ => 0)).2 1) := by
  rintro ⟨hdom, htrue, hfalse⟩
  have hcfg : (diamondNoPhiSSA cand).toCFG = diamondImpCFG.toCFG := by
    unfold SSACFG.toCFG ImpCFG.toCFG diamondNoPhiSSA diamondImpCFG
    congr 1; funext b; fin_cases b <;> rfl
  have hreach3 : (diamondNoPhiSSA cand).toCFG.Reachable 3 := by
    rw [hcfg]; decide
  have huse : DefinedBeforeStmt (diamondNoPhiSSA cand).toCFG 3 0 cand :=
    hdom.stmt_uses 3 0 (.defn 3 0 1) (.binop .add (.var cand) (.const 1)) cand
      hreach3 rfl (by simp [Expr.vars])
  have hdom_blk : diamondImpCFG.toCFG.Dom (cand.defBlock 0) 3 := by
    have := huse.1; rw [hcfg] at this; exact this
  have h1 : (execSSA (diamondNoPhiSSA cand) 5 (fun v => if v = 0 then 1 else 0)).2 (.defn 3 0 1) =
      11 := htrue
  have h0 : (execSSA (diamondNoPhiSSA cand) 5 (fun _ => 0)).2 (.defn 3 0 1) = 21 := hfalse
  cases cand with
  | init v =>
      fin_cases v
      · simp [diamondNoPhiSSA, execSSA, execSSALoop, execStmts, execPhis,
          initSSAStore, Term.eval, Expr.eval, BinOp.eval, storeUpdate] at h0
      · simp [diamondNoPhiSSA, execSSA, execSSALoop, execStmts, execPhis,
          initSSAStore, Term.eval, Expr.eval, BinOp.eval, storeUpdate] at h1
  | phi b v =>
      simp [diamondNoPhiSSA, execSSA, execSSALoop, execStmts, execPhis,
        initSSAStore, Term.eval, Expr.eval, BinOp.eval, storeUpdate] at h1
  | defn b idx v =>
      fin_cases b
      · simp [diamondNoPhiSSA, execSSA, execSSALoop, execStmts, execPhis,
          initSSAStore, Term.eval, Expr.eval, BinOp.eval, storeUpdate] at h1
      · have : ¬ diamondImpCFG.toCFG.Dom 1 3 := by decide
        exact this hdom_blk
      · have : ¬ diamondImpCFG.toCFG.Dom 2 3 := by decide
        exact this hdom_blk
      · have hlt : idx < 0 := huse.2 rfl
        omega

/-- While-loop SSA CFG *without* `φ`-nodes at `header = 1 ∈ DF⁺(Defs(n))`, parameterized by
candidate SSA variable `candN` tested in `header`'s branch condition. -/
def whileLoopNoPhiSSA (candN : SSAVar (Fin 4) (Fin 2)) : SSACFG (Fin 4) (Fin 2) where
  entry := 0
  phis := fun _ => []
  stmts
    | ⟨0, _⟩ => [(.defn 0 0 1, .const 0)]
    | ⟨1, _⟩ => []
    | ⟨2, _⟩ =>
        [(.defn 2 0 1, .binop .add (.var (.defn 0 0 1)) (.var candN)),
         (.defn 2 1 0, .binop .sub (.var candN) (.const 1))]
    | ⟨3, _⟩ => []
  term
    | ⟨0, _⟩ => .jump 1
    | ⟨1, _⟩ => .branch (.var candN) 2 3
    | ⟨2, _⟩ => .jump 1
    | ⟨3, _⟩ => .halt

/-- **Missing-`φ` Sharpness on While-Loop CFG (`missing_phi_breaks_whileLoop`):** omitting the
`φ`-node at loop header `1 ∈ DF⁺(Defs(0))` makes it impossible for any single candidate `candN`
to simultaneously satisfy SSA dominance at block `1` and halt at `exit = 3` on both `n = 0`
(0 iterations) and `n = 1` (1 iteration) while matching `execCFG whileLoopImpCFG 10`. -/
theorem missing_phi_breaks_whileLoop (candN : SSAVar (Fin 4) (Fin 2)) :
    ¬ (SSADominance (whileLoopNoPhiSSA candN) ∧
       (execSSA (whileLoopNoPhiSSA candN) 10 (fun _ => 0)).1 = 3 ∧
       (execSSA (whileLoopNoPhiSSA candN) 10 (fun v => if v = 0 then 1 else 0)).1 = 3 ∧
       (execSSA (whileLoopNoPhiSSA candN) 10 (fun v => if v = 0 then 1 else 0)).2 (.defn 2 1 0) = 0 ∧
       (execSSA (whileLoopNoPhiSSA candN) 10 (fun v => if v = 0 then 1 else 0)).2 (.defn 2 0 1) = 1) := by
  rintro ⟨hdom, _, hhalt1, _, hsum1⟩
  have hcfg : (whileLoopNoPhiSSA candN).toCFG = whileLoopImpCFG.toCFG := by
    unfold SSACFG.toCFG ImpCFG.toCFG whileLoopNoPhiSSA whileLoopImpCFG
    congr 1; funext b; fin_cases b <;> rfl
  have hreach1 : (whileLoopNoPhiSSA candN).toCFG.Reachable 1 := by
    rw [hcfg]; decide
  have hdom_blk : whileLoopImpCFG.toCFG.Dom (candN.defBlock 0) 1 := by
    have := hdom.term_uses 1 candN hreach1 (by simp [whileLoopNoPhiSSA, Term.vars, Expr.vars])
    rw [hcfg] at this; exact this
  cases candN with
  | init v =>
      fin_cases v
      · -- `candN = init 0`: stays `1` forever on `n = 1`, never exits to block `3`!
        simp [whileLoopNoPhiSSA, execSSA, execSSALoop, execStmts, execPhis,
          initSSAStore, Term.eval, Expr.eval, BinOp.eval, storeUpdate] at hhalt1
      · -- `candN = init 1`: `0` on `n = 1`, skips loop body so `defn 2 0 1` stays `0 ≠ 1`!
        simp [whileLoopNoPhiSSA, execSSA, execSSALoop, execStmts, execPhis,
          initSSAStore, Term.eval, Expr.eval, storeUpdate] at hsum1
  | phi b v =>
      simp [whileLoopNoPhiSSA, execSSA, execSSALoop, execStmts, execPhis,
        initSSAStore, Term.eval, Expr.eval, storeUpdate] at hsum1
  | defn b idx v =>
      fin_cases b
      · -- `defn 0 idx v`: either `defn 0 0 1` (always `0`, skips body) or unset `0` (skips body)
        by_cases h0 : idx = 0 ∧ v = 1
        · rcases h0 with ⟨rfl, rfl⟩
          simp [whileLoopNoPhiSSA, execSSA, execSSALoop, execStmts, execPhis,
            initSSAStore, Term.eval, Expr.eval, storeUpdate] at hsum1
        · have hne : SSAVar.defn (0 : Fin 4) idx v ≠ SSAVar.defn 0 0 1 := by
            intro heq; injection heq with _ hi hv; exact h0 ⟨hi, hv⟩
          simp [whileLoopNoPhiSSA, execSSA, execSSALoop, execStmts, execPhis,
            initSSAStore, Term.eval, Expr.eval, storeUpdate, hne] at hsum1
      · -- `defn 1 idx v`: block `1` has no statements, so value is always `0`, skips body
        have hne : SSAVar.defn (1 : Fin 4) idx v ≠ SSAVar.defn 0 0 1 := by intro h; cases h
        simp [whileLoopNoPhiSSA, execSSA, execSSALoop, execStmts, execPhis,
          initSSAStore, Term.eval, Expr.eval, storeUpdate, hne] at hsum1
      · have : ¬ whileLoopImpCFG.toCFG.Dom 2 1 := by decide
        exact this hdom_blk
      · have : ¬ whileLoopImpCFG.toCFG.Dom 3 1 := by decide
        exact this hdom_blk

end ConcreteWitnessesAndSharpness

/-! ## Section 5: `Ω(n²)` Worst-Case `φ`-Placement Lower Bound vs. Linear Straight-Line CFG -/

section QuadraticLowerBound

/-- Left-spine vertex `L_i = 1 + i` in `ladderImpCFG m` (`Fin (2 * m + 2)`). -/
def ladderL (m : Nat) (i : Fin m) : Fin (2 * m + 2) :=
  ⟨1 + i.val, by omega⟩

/-- Right-spine vertex `R_i = 1 + m + i` in `ladderImpCFG m` (`Fin (2 * m + 2)`). -/
def ladderR (m : Nat) (i : Fin m) : Fin (2 * m + 2) :=
  ⟨1 + m + i.val, by omega⟩

/-- Exit vertex `E = 2 * m + 1` in `ladderImpCFG m` (`Fin (2 * m + 2)`). -/
def ladderExit (m : Nat) : Fin (2 * m + 2) :=
  ⟨2 * m + 1, by omega⟩

/-- **Cytron et al. (1991) Quadratic-`φ` Ladder Imperative CFG (`ladderImpCFG m`):**
an out-degree-`≤ 2` well-formed imperative CFG with `2m + 2` basic blocks and `m` variables:
- `0` (entry): branches to `L_0` and `R_0` (or halts if `m = 0`);
- `L_i` (`0 ≤ i < m`): assigns variable `i := 1`, then branches to `L_{i+1}` (or `E`) and `R_i`;
- `R_i` (`0 ≤ i < m`): empty block, jumps to `R_{i+1}` (or `E`);
- `E`: halts. -/
def ladderImpCFG (m : Nat) : ImpCFG (Fin (2 * m + 2)) (Fin m) where
  entry := ⟨0, by omega⟩
  stmts := fun b =>
    if h1 : 1 ≤ b.val ∧ b.val < 1 + m then
      [(⟨b.val - 1, by omega⟩, .const 1)]
    else []
  term := fun b =>
    if h0 : b.val = 0 then
      if hm : 0 < m then
        .branch (.const 1) (ladderL m ⟨0, hm⟩) (ladderR m ⟨0, hm⟩)
      else .halt
    else if hL : 1 ≤ b.val ∧ b.val < 1 + m then
      let nextL : Fin (2 * m + 2) :=
        if hnext : b.val + 1 < 1 + m then ⟨b.val + 1, by omega⟩ else ladderExit m
      let crossR : Fin (2 * m + 2) := ⟨b.val + m, by omega⟩
      .branch (.const 1) nextL crossR
    else if hR : 1 + m ≤ b.val ∧ b.val < 2 * m + 1 then
      let nextR : Fin (2 * m + 2) :=
        if hnext : b.val + 1 < 2 * m + 1 then ⟨b.val + 1, by omega⟩ else ladderExit m
      .jump nextR
    else .halt

/-- Every edge `u → v` in `ladderImpCFG m` strictly increases vertex index (`u.val < v.val`). -/
theorem ladderImpCFG_edge_lt (m : Nat) {u v : Fin (2 * m + 2)}
    (he : (ladderImpCFG m).toCFG.Edge u v) : u.val < v.val := by
  unfold ImpCFG.toCFG CFG.Edge ladderImpCFG at he
  dsimp only at he
  by_cases h0 : u.val = 0
  · simp only [h0, ↓reduceDIte] at he
    by_cases hm : 0 < m
    · simp only [hm, ↓reduceDIte, Term.succs, List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl <;> simp [ladderL, ladderR, h0]
    · simp [hm, Term.succs] at he
  · simp only [h0, ↓reduceDIte] at he
    by_cases hL : 1 ≤ u.val ∧ u.val < 1 + m
    · simp only [hL, and_self, ↓reduceDIte, Term.succs, List.mem_cons, List.mem_nil_iff,
        or_false] at he
      rcases he with heq | heq
      · rw [heq]
        by_cases hn : u.val + 1 < 1 + m
        · simp [hn]
        · simp [hn, ladderExit]; omega
      · rw [heq]; simp; omega
    · simp only [hL, ↓reduceDIte] at he
      by_cases hR : 1 + m ≤ u.val ∧ u.val < 2 * m + 1
      · simp only [hR, and_self, ↓reduceDIte, Term.succs, List.mem_singleton] at he
        rw [he]
        by_cases hn : u.val + 1 < 2 * m + 1
        · simp [hn]
        · simp [hn, ladderExit]; omega
      · simp [hR, Term.succs] at he

/-- `ladderImpCFG m` is well-formed (entry `0` has no incoming edges). -/
theorem ladderImpCFG_wf (m : Nat) : (ladderImpCFG m).WF := by
  intro u he
  have hlt := ladderImpCFG_edge_lt m he
  simp [ladderImpCFG] at hlt

/-- Every edge `L_i → R_i` exists in `ladderImpCFG m`. -/
theorem ladderImpCFG_edge_L_R (m : Nat) (i : Fin m) :
    (ladderImpCFG m).toCFG.Edge (ladderL m i) (ladderR m i) := by
  unfold ImpCFG.toCFG CFG.Edge ladderImpCFG
  dsimp only
  have h0 : ¬ (ladderL m i).val = 0 := by simp [ladderL]
  have hL : 1 ≤ (ladderL m i).val ∧ (ladderL m i).val < 1 + m := by
    simp [ladderL]
  simp only [h0, ↓reduceDIte, hL, and_self, Term.succs]
  apply List.mem_cons_of_mem
  rw [List.mem_singleton]
  ext
  simp [ladderL, ladderR]
  omega

/-- Every left-spine edge `L_i → L_{i+1}` exists when `i + 1 < m`. -/
theorem ladderImpCFG_edge_L_succ (m : Nat) {i : Nat} (hi : i + 1 < m) :
    (ladderImpCFG m).toCFG.Edge (ladderL m ⟨i, by omega⟩) (ladderL m ⟨i + 1, hi⟩) := by
  unfold ImpCFG.toCFG CFG.Edge ladderImpCFG
  dsimp only
  have h0 : ¬ (ladderL m ⟨i, by omega⟩).val = 0 := by simp [ladderL]
  have hL : 1 ≤ (ladderL m ⟨i, by omega⟩).val ∧ (ladderL m ⟨i, by omega⟩).val < 1 + m := by
    simp [ladderL]; omega
  have hnext : (ladderL m ⟨i, by omega⟩).val + 1 < 1 + m := by simp [ladderL]; omega
  simp only [h0, ↓reduceDIte, hL, and_self, hnext, Term.succs]
  have heq : ladderL m ⟨i + 1, hi⟩ = ⟨(ladderL m ⟨i, by omega⟩).val + 1, by
      simp [ladderL]; omega⟩ := by
    ext; simp [ladderL]; omega
  rw [heq]
  exact List.mem_cons_self

/-- Every right-spine edge `R_i → R_{i+1}` exists when `i + 1 < m`. -/
theorem ladderImpCFG_edge_R_succ (m : Nat) {i : Nat} (hi : i + 1 < m) :
    (ladderImpCFG m).toCFG.Edge (ladderR m ⟨i, by omega⟩) (ladderR m ⟨i + 1, hi⟩) := by
  unfold ImpCFG.toCFG CFG.Edge ladderImpCFG
  dsimp only
  have h0 : ¬ (ladderR m ⟨i, by omega⟩).val = 0 := by simp [ladderR]
  have hL : ¬ (1 ≤ (ladderR m ⟨i, by omega⟩).val ∧ (ladderR m ⟨i, by omega⟩).val < 1 + m) := by
    simp [ladderR]
  have hR : 1 + m ≤ (ladderR m ⟨i, by omega⟩).val ∧ (ladderR m ⟨i, by omega⟩).val < 2 * m + 1 := by
    simp [ladderR]; omega
  have hnext : (ladderR m ⟨i, by omega⟩).val + 1 < 2 * m + 1 := by simp [ladderR]; omega
  simp only [h0, ↓reduceDIte, hL, hR, and_self, hnext, Term.succs, List.mem_singleton]
  ext
  simp [ladderR]
  omega

/-- Every left-spine vertex `L_j` is reachable from `entry = 0` in `ladderImpCFG m`. -/
theorem ladderImpCFG_reachable_L (m : Nat) (j : Fin m) :
    (ladderImpCFG m).toCFG.Reachable (ladderL m j) := by
  rcases j with ⟨k, hk⟩
  induction k with
  | zero =>
      refine ⟨[⟨0, by omega⟩, ladderL m ⟨0, hk⟩], Path.single ?_⟩
      unfold ImpCFG.toCFG CFG.Edge ladderImpCFG
      dsimp only
      simp [hk, Term.succs]
  | succ k ih =>
      have hk' : k < m := by omega
      exact reachable_of_edge (ih hk') (ladderImpCFG_edge_L_succ m hk)

/-- Every right-spine vertex `R_j` has a path from `entry = 0` avoiding all left-spine vertices
`L_i` (namely `0 → R_0 → R_1 → ... → R_j`). -/
theorem ladderImpCFG_path_R_avoiding_L (m : Nat) (j : Fin m) :
    ∃ p, (ladderImpCFG m).toCFG.Path ⟨0, by omega⟩ (ladderR m j) p ∧
      ∀ v ∈ p, v.val = 0 ∨ 1 + m ≤ v.val := by
  rcases j with ⟨k, hk⟩
  induction k with
  | zero =>
      refine ⟨[⟨0, by omega⟩, ladderR m ⟨0, hk⟩], Path.single ?_, ?_⟩
      · unfold ImpCFG.toCFG CFG.Edge ladderImpCFG
        dsimp only
        simp [hk, Term.succs]
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl
        · left; rfl
        · right; simp [ladderR]
  | succ k ih =>
      obtain ⟨p, hp, hsafe⟩ := ih (by omega)
      refine ⟨p ++ [ladderR m ⟨k + 1, hk⟩], hp.snoc (ladderImpCFG_edge_R_succ m hk), ?_⟩
      intro v hv
      rcases List.mem_append.mp hv with h1 | h2
      · exact hsafe v h1
      · simp only [List.mem_singleton] at h2
        subst h2; right; simp [ladderR]

/-- No left-spine vertex `L_i` dominates any right-spine vertex `R_j`. -/
theorem ladderImpCFG_not_dom_L_R (m : Nat) (i j : Fin m) :
    ¬ (ladderImpCFG m).toCFG.Dom (ladderL m i) (ladderR m j) := by
  intro hdom
  obtain ⟨p, hp, hsafe⟩ := ladderImpCFG_path_R_avoiding_L m j
  have hmem := hdom p hp
  rcases hsafe (ladderL m i) hmem with h0 | hbig
  · simp [ladderL] at h0
  · simp [ladderL] at hbig; omega

/-- Every incoming edge into a left-spine vertex `L_{k+1}` comes solely from `L_k`. -/
theorem ladderImpCFG_pred_L_succ (m : Nat) {k : Nat} (hk : k + 1 < m) {u : Fin (2 * m + 2)}
    (he : (ladderImpCFG m).toCFG.Edge u (ladderL m ⟨k + 1, hk⟩)) :
    u = ladderL m ⟨k, by omega⟩ := by
  unfold ImpCFG.toCFG CFG.Edge ladderImpCFG at he
  dsimp only at he
  by_cases h0 : u.val = 0
  · simp only [h0, ↓reduceDIte] at he
    by_cases hm : 0 < m
    · simp only [hm, ↓reduceDIte, Term.succs, List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with heq | heq
      · have := congrArg Fin.val heq; simp [ladderL] at this
      · have := congrArg Fin.val heq; simp [ladderL, ladderR] at this; omega
    · simp [hm, Term.succs] at he
  · simp only [h0, ↓reduceDIte] at he
    by_cases hL : 1 ≤ u.val ∧ u.val < 1 + m
    · simp only [hL, and_self, ↓reduceDIte, Term.succs, List.mem_cons, List.mem_nil_iff,
        or_false] at he
      rcases he with heq | heq
      · by_cases hnext : u.val + 1 < 1 + m
        · simp only [hnext, ↓reduceDIte] at heq
          have := congrArg Fin.val heq; simp [ladderL] at this
          ext; simp [ladderL]; omega
        · simp only [hnext, ↓reduceDIte] at heq
          have := congrArg Fin.val heq; simp [ladderL, ladderExit] at this; omega
      · have := congrArg Fin.val heq; simp [ladderL] at this; omega
    · simp only [hL, ↓reduceDIte] at he
      by_cases hR : 1 + m ≤ u.val ∧ u.val < 2 * m + 1
      · simp only [hR, and_self, ↓reduceDIte, Term.succs, List.mem_singleton] at he
        by_cases hnext : u.val + 1 < 2 * m + 1
        · simp only [hnext, ↓reduceDIte] at he
          have := congrArg Fin.val he; simp [ladderL] at this; omega
        · simp only [hnext, ↓reduceDIte] at he
          have := congrArg Fin.val he; simp [ladderL, ladderExit] at this; omega
      · simp [hR, Term.succs] at he

/-- Along the left spine of `ladderImpCFG m`, `L_i` dominates `L_j` whenever `i ≤ j`. -/
theorem ladderImpCFG_dom_L_L (m : Nat) {i j : Fin m} (hle : i.val ≤ j.val) :
    (ladderImpCFG m).toCFG.Dom (ladderL m i) (ladderL m j) := by
  rcases j with ⟨k, hk⟩
  induction k with
  | zero =>
      have hi0 : i = ⟨0, hk⟩ := Fin.ext (Nat.le_zero.mp hle)
      subst hi0
      exact (ladderImpCFG m).toCFG.dom_refl _
  | succ k ih =>
      by_cases heq : i.val = k + 1
      · have hi : i = ⟨k + 1, hk⟩ := Fin.ext heq
        subst hi
        exact (ladderImpCFG m).toCFG.dom_refl _
      · have hle_k : i.val ≤ (⟨k, by omega⟩ : Fin m).val := by
          change i.val ≤ k; change i.val ≤ k + 1 at hle; omega
        have hdom_k : (ladderImpCFG m).toCFG.Dom (ladderL m i) (ladderL m ⟨k, by omega⟩) :=
          ih (by omega) hle_k
        intro p hp
        have hne : (⟨0, by omega⟩ : Fin (2 * m + 2)) ≠ ladderL m ⟨k + 1, hk⟩ := by
          intro h; have := congrArg Fin.val h; simp [ladderL] at this
        obtain ⟨u, hpu, heu, _⟩ := (hp.toPathPos_of_ne hne).split_snoc
        have hu_eq : u = ladderL m ⟨k, by omega⟩ := ladderImpCFG_pred_L_succ m hk heu
        subst hu_eq
        exact mem_of_mem_dropLast (hdom_k p.dropLast hpu)

/-- For every `i ≤ j < m`, right-spine vertex `R_j` belongs to `DF (ladderImpCFG m).toCFG (L_i)`
and hence to `phiBlocks (ladderImpCFG m) i`. -/
theorem ladderImpCFG_mem_phiBlocks (m : Nat) {i j : Fin m} (hle : i.val ≤ j.val) :
    ladderR m j ∈ phiBlocks (ladderImpCFG m) i := by
  have hdef : ladderL m i ∈ defsSet (ladderImpCFG m) i := by
    apply mem_defsSet_of_stmt (ladderImpCFG m) (ladderImpCFG_reachable_L m i) (e := .const 1)
    unfold ladderImpCFG
    dsimp only
    have hL : 1 ≤ (ladderL m i).val ∧ (ladderL m i).val < 1 + m := by simp [ladderL]
    simp only [hL, and_self, ↓reduceDIte, List.mem_singleton, Prod.mk.injEq, and_true]
    ext; simp [ladderL]
  have hdf : ladderR m j ∈ DF (ladderImpCFG m).toCFG (ladderL m i) := by
    rw [mem_df_iff]
    refine ⟨⟨ladderL m j, ladderImpCFG_reachable_L m j, ladderImpCFG_edge_L_R m j,
      ladderImpCFG_dom_L_L m hle⟩, fun hs => ladderImpCFG_not_dom_L_R m i j hs.1⟩
  exact dfSet_subset_dfPlus (ladderImpCFG m).toCFG (defsSet (ladderImpCFG m) i)
    ((mem_dfSet_iff _ _ _).mpr ⟨ladderL m i, hdef, hdf⟩)

/-- Helper: `2 * ∑_{i : Fin m} (m - i) = m * (m + 1)`. -/
private theorem two_mul_sum_sub_fin : ∀ m : Nat,
    2 * (∑ i : Fin m, (m - i.val)) = m * (m + 1)
  | 0 => rfl
  | m + 1 => by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
      rw [Nat.mul_add, two_mul_sum_sub_fin m]
      calc 2 * (m + 1) + m * (m + 1)
          = (2 + m) * (m + 1) := (Nat.add_mul 2 m (m + 1)).symm
        _ = (m + 1) * (m + 1 + 1) := by rw [Nat.mul_comm, Nat.add_comm 2 m, Nat.add_assoc]

/-- **Flagship Theorem 2(b) — `Ω(n²)` Worst-Case `φ`-Placement Lower Bound
(`quadratic_phi_placement_lower_bound`):** on the out-degree-`≤ 2` well-formed imperative CFG
`ladderImpCFG m` (`2m + 2` basic blocks, `m` variables, `m` assignments), the minimal Cytron
et al. SSA construction inserts at least `m * (m + 1) / 2` `φ`-nodes (quadratic in program size). -/
theorem quadratic_phi_placement_lower_bound (m : Nat) :
    m * (m + 1) / 2 ≤ ∑ i : Fin m, (phiBlocks (ladderImpCFG m) i).card := by
  have hper : ∀ i : Fin m, m - i.val ≤ (phiBlocks (ladderImpCFG m) i).card := by
    intro i
    let S : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => i.val ≤ j.val)
    have hsub : S.image (ladderR m) ⊆ phiBlocks (ladderImpCFG m) i := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact ladderImpCFG_mem_phiBlocks m (Finset.mem_filter.mp hj).2
    have hinj : Function.Injective (ladderR m) := by
      intro a b hab
      have := congrArg Fin.val hab
      simp [ladderR] at this
      exact Fin.ext (by omega)
    have hcard_img : (S.image (ladderR m)).card = S.card :=
      Finset.card_image_of_injective S hinj
    have hcard_S : S.card = m - i.val := by
      have hbij : S = (Finset.Ico i.val m).attach.image
          (fun x => (⟨x.1, (Finset.mem_Ico.mp x.2).2⟩ : Fin m)) := by
        ext j
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
        constructor
        · intro hle
          exact ⟨j.val, ⟨hle, j.isLt⟩, rfl⟩
        · rintro ⟨k, ⟨hk1, _⟩, rfl⟩
          exact hk1
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact Subtype.ext (congrArg Fin.val hab)
    calc m - i.val = S.card := hcard_S.symm
      _ = (S.image (ladderR m)).card := hcard_img.symm
      _ ≤ (phiBlocks (ladderImpCFG m) i).card := Finset.card_le_card hsub
  have hsum : ∑ i : Fin m, (m - i.val) ≤ ∑ i : Fin m, (phiBlocks (ladderImpCFG m) i).card :=
    Finset.sum_le_sum (fun i _ => hper i)
  have h2 := two_mul_sum_sub_fin m
  omega

/-- Straight-line imperative CFG `straightLineImpCFG m` on `m + 1` blocks (`0 → 1 → ... → m`)
assigning `m` variables (`0..m-1`), for contrast with `ladderImpCFG m`. -/
def straightLineImpCFG (m : Nat) : ImpCFG (Fin (m + 1)) (Fin m) where
  entry := ⟨0, Nat.zero_lt_succ m⟩
  stmts := fun b =>
    if h : b.val < m then [(⟨b.val, h⟩, .const 1)] else []
  term := fun b =>
    if h : b.val + 1 < m + 1 then .jump ⟨b.val + 1, h⟩ else .halt

/-- In `straightLineImpCFG m`, `u` dominates `v` whenever `u.val ≤ v.val`. -/
theorem straightLineImpCFG_dom (m : Nat) {u v : Fin (m + 1)} (hle : u.val ≤ v.val) :
    (straightLineImpCFG m).toCFG.Dom u v := by
  rcases v with ⟨k, hk⟩
  induction k with
  | zero =>
      have hu : u = ⟨0, hk⟩ := Fin.ext (Nat.le_zero.mp hle)
      subst hu
      exact (straightLineImpCFG m).toCFG.dom_refl _
  | succ k ih =>
      by_cases heq : u.val = k + 1
      · have hu : u = ⟨k + 1, hk⟩ := Fin.ext heq
        subst hu
        exact (straightLineImpCFG m).toCFG.dom_refl _
      · have hle_k : u.val ≤ (⟨k, by omega⟩ : Fin (m + 1)).val := by
          change u.val ≤ k; change u.val ≤ k + 1 at hle; omega
        have hdom_k : (straightLineImpCFG m).toCFG.Dom u ⟨k, by omega⟩ :=
          ih (by omega) hle_k
        intro p hp
        have hne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ ⟨k + 1, hk⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        obtain ⟨w, hpw, hew, _⟩ := (hp.toPathPos_of_ne hne).split_snoc
        have hw : w = ⟨k, by omega⟩ := by
          unfold ImpCFG.toCFG CFG.Edge straightLineImpCFG at hew
          dsimp only at hew
          split_ifs at hew with hnext
          · simp only [Term.succs, List.mem_singleton] at hew
            have := congrArg Fin.val hew; dsimp only at this
            ext; dsimp only; omega
          · simp [Term.succs] at hew
        subst hw
        exact mem_of_mem_dropLast (hdom_k p.dropLast hpw)

/-- **Linear Straight-Line Zero-`φ` Bound (`straightLine_zero_phi`):** every node in
`straightLineImpCFG m` has empty dominance frontier, so minimal SSA inserts `0` `φ`-nodes. -/
theorem straightLine_zero_phi (m : Nat) :
    (∀ u : Fin (m + 1), DF (straightLineImpCFG m).toCFG u = ∅) ∧
    (∑ i : Fin m, (phiBlocks (straightLineImpCFG m) i).card = 0) := by
  have hdf_empty : ∀ u : Fin (m + 1), DF (straightLineImpCFG m).toCFG u = ∅ := by
    intro u
    ext y
    simp only [mem_df_iff, Finset.notMem_empty, iff_false, not_and, not_not]
    rintro ⟨p, _, hep, hup⟩
    have hp_lt_y : p.val + 1 = y.val := by
      unfold ImpCFG.toCFG CFG.Edge straightLineImpCFG at hep
      dsimp only at hep
      split_ifs at hep with hnext
      · simp only [Term.succs, List.mem_singleton] at hep
        have := congrArg Fin.val hep; dsimp only at this
        omega
      · simp [Term.succs] at hep
    have hu_le_p : u.val ≤ p.val := by
      -- Construct direct path `0 → 1 → ... → p` of vertices `≤ p.val`.
      have hpath : ∀ k (hk : k < m + 1),
          ∃ q, (straightLineImpCFG m).toCFG.Path ⟨0, Nat.zero_lt_succ m⟩ ⟨k, hk⟩ q ∧
            ∀ z ∈ q, z.val ≤ k := by
        intro k
        induction k with
        | zero =>
            intro hk
            exact ⟨[⟨0, hk⟩], Path.nil _, fun z hz => by
              simp only [List.mem_singleton] at hz; subst hz; exact Nat.le_refl 0⟩
        | succ k ihk =>
            intro hk
            obtain ⟨q, hq, hbd⟩ := ihk (by omega)
            have he : (straightLineImpCFG m).toCFG.Edge ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
              unfold ImpCFG.toCFG CFG.Edge straightLineImpCFG
              dsimp only
              simp [hk, Term.succs]
            refine ⟨q ++ [⟨k + 1, hk⟩], hq.snoc he, fun z hz => ?_⟩
            rcases List.mem_append.mp hz with h1 | h2
            · have := hbd z h1; omega
            · simp only [List.mem_singleton] at h2; subst h2; exact Nat.le_refl _
      obtain ⟨q, hq, hbd⟩ := hpath p.val p.isLt
      exact hbd u (hup q hq)
    refine ⟨straightLineImpCFG_dom m (by omega), ?_⟩
    intro heq
    have := congrArg Fin.val heq
    omega
  refine ⟨hdf_empty, ?_⟩
  have hzero : ∀ i : Fin m, phiBlocks (straightLineImpCFG m) i = ∅ := by
    intro i
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    have hsub : phiBlocks (straightLineImpCFG m) i ⊆ ∅ := by
      apply dfPlus_least
      intro z hz
      obtain ⟨u, _, hzu⟩ := (mem_dfSet_iff _ _ z).mp hz
      rw [hdf_empty u] at hzu
      exact absurd hzu (Finset.notMem_empty z)
    exact Finset.notMem_empty y (hsub hy)
  simp [hzero]

end QuadraticLowerBound

end PNP.Cytron91MinimalSSASemanticsTheorem
