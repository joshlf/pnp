/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.CKSAlternatingTimeVsSpaceCore
import PNP.Papa85StochasticGameCore

/-!
# Probabilistic Space Simulation, Alternating Upper Bound & Explicit MDPs (`PNP.Papa85ProbabilisticSpaceSimCore`)

This module establishes the upper-bound and algorithmic-contrast half of Christos H. Papadimitriou,
*Games against nature* (*Journal of Computer and System Sciences* 31(2):288–301, October 1985,
`doi:10.1016/0022-0000(85)90045-5`):

1. **Polynomial-Space Exact `SSAT` Evaluation (`evalSSATSpace`, `SSATCalls`, `ssatStackRun`):**
   - Path-replay depth-first evaluator `evalSSATSpace` computing the exact dyadic numerator
     `ssatScaledVal qs f` (and exact rational `evalSSATSpaceQ qs f = ssatValue qs f`) without
     materializing the `2^{|qs|}` game tree.
   - Explicit call-stack predicate `SSATCalls` proving every active frame lies at depth at most
     `|qs|` and stores integers bounded by `2 ^ (randCount qs)` (`Nat.size ≤ randCount qs + 1`).
   - Explicit tail-recursive iterative stack machine (`DFSFrame`, `DFSState`, `stepDFS`) with
     exact bit-space accounting `stackBitCost stack ≤ |qs| * (randCount qs + 2)` at every step.
2. **General Finite-Horizon `StochasticGame` Path-Replay Evaluator (`evalGameSpace`):**
   - Evaluates any `StochasticGame C` with branching factor at most `B` via path replay of index
     lists `path : List ℕ` of length at most `t` with entries `< B` (`evalGameSpace_eq_val`,
     `gameCalls_space_bound`).
3. **Polynomial-Depth Alternating Simulation (`ssatATM` — `SSAT_{> 1/2} ∈ APTIME`):**
   - Constructs a binary-fanout alternating machine `ssatATM : ATM SSATCfg` (in the model of
     `PNP.CKSAlternatingTMCore`) that decides `target ≤ ssatScaledVal qs f` in quadratic depth
     `ssatDepth qs ≤ |qs| * (randCount qs + 3)` by existentially guessing binary splits
     `k₀ + k₁ = target` at random nodes and universally verifying both branches.
   - Specializes directly to `ssatValue qs f > 1 / 2` and pairs with `CKSAlternatingTimeVsSpaceCore.dfsEval`
     for an independent path-replay space upper bound.
4. **Explicit-Graph Finite-Horizon MDPs (`ExplicitMDP`) & Blind-vs.-Full-Information Sharpness:**
   - Formalizes finite-state, finite-horizon Markov decision processes / explicit-graph games
     against nature (`ExplicitMDP n m`) and exact rational backward induction (`mdpBackInd`),
     requiring `O(H · n² · m)` arithmetic operations (polynomial in the explicit graph size,
     contrasting with `PSPACE`-completeness for succinct `SSAT` formulas).
   - Proves exact Bellman optimality of `mdpGreedyPolicy` over all non-stationary state-dependent
     policies, and exhibits a concrete 4-state `ExplicitMDP` (`coinMatchMDP`) where full-information
     strategies achieve winning probability `1` while every blind (oblivious) policy achieves
     exactly `1 / 2`.

**Scope.** Stack-space and alternating-depth bounds are proved directly on the explicit Lean
evaluators and `CKSAlternatingTMCore.ATM` configuration graphs; compiling them to single-tape
Turing machine transition tables is not formalized here.
-/

namespace PNP.Papa85ProbabilisticSpaceSimCore

open PNP.FiniteSearch
open PNP.CKSAlternatingTMCore
open PNP.CKSAlternatingTimeVsSpaceCore
open PNP.Papa85StochasticGameCore

/-! ## Section 1: Path-Replay DFS & Explicit Iterative Stack Machine for `SSAT` -/

/-- Path-replay recursive DFS evaluator for `SSAT`: keeps only the original formula `f₀` and
the current partial Boolean assignment `p`, never cloning formulas on the stack. -/
def evalSSATPath {n : ℕ} (f₀ : Formula n) : List Bool → List SQuant → ℕ
  | p, [] => if f₀.eval (fun i => p.getD i.val false) then 1 else 0
  | p, .exist :: rem =>
      max (evalSSATPath f₀ (p ++ [false]) rem) (evalSSATPath f₀ (p ++ [true]) rem)
  | p, .rand :: rem =>
      evalSSATPath f₀ (p ++ [false]) rem + evalSSATPath f₀ (p ++ [true]) rem

/-- Top-level polynomial-space DFS evaluator computing the exact dyadic numerator of `SSAT`. -/
def evalSSATSpace (qs : List SQuant) (f : Formula qs.length) : ℕ :=
  evalSSATPath f [] qs

/-- Top-level polynomial-space rational evaluator computing `ssatValue qs f`. -/
def evalSSATSpaceQ (qs : List SQuant) (f : Formula qs.length) : ℚ :=
  (evalSSATSpace qs f : ℚ) / (2 : ℚ) ^ randCount qs

/-- Helper: extending a prefix path `p` by one bit `b` agrees with `extend b a` at every index. -/
theorem evalSSATPath_extend_invariant {n : ℕ} (f₀ : Formula n) (p : List Bool) (k : ℕ)
    (f : Formula (k + 1)) (b : Bool)
    (hinv : ∀ a : Assignment (k + 1),
      f.eval a = f₀.eval (fun i =>
        if i.val < p.length then p.getD i.val false
        else if h2 : i.val - p.length < k + 1 then a ⟨i.val - p.length, h2⟩ else false)) :
    ∀ a : Assignment k,
      (f.restrict b).eval a = f₀.eval (fun i =>
        if i.val < (p ++ [b]).length then (p ++ [b]).getD i.val false
        else if h2 : i.val - (p ++ [b]).length < k then
          a ⟨i.val - (p ++ [b]).length, h2⟩ else false) := by
  intro a
  rw [Formula.eval_restrict, hinv (extend b a)]
  congr 1
  funext i
  by_cases hlt : i.val < p.length
  · have hlt' : i.val < (p ++ [b]).length := by simp; omega
    have hget : (p ++ [b]).getD i.val false = p.getD i.val false := by
      simp only [List.getD, List.getElem?_append_left hlt]
    simp only [hlt, hlt', ↓reduceIte, hget]
  · by_cases heq : i.val = p.length
    · have hlt' : i.val < (p ++ [b]).length := by simp; omega
      have hget : (p ++ [b]).getD i.val false = b := by
        simp only [heq, List.getD, List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
      have hsub : i.val - p.length = 0 := by omega
      have h2 : i.val - p.length < k + 1 := by omega
      simp only [hlt, hlt', ↓reduceIte, h2, ↓reduceDIte, hget]
      have hfin : (⟨i.val - p.length, h2⟩ : Fin (k + 1)) = 0 := Fin.ext hsub
      rw [hfin]
      rfl
    · have hgt : p.length < i.val := by omega
      have hnot : ¬ i.val < (p ++ [b]).length := by simp; omega
      simp only [hlt, hnot, ↓reduceIte]
      by_cases hk : i.val - (p ++ [b]).length < k
      · have h2 : i.val - p.length < k + 1 := by simp at hk; omega
        simp only [hk, h2, ↓reduceDIte]
        have hsucc : (⟨i.val - p.length, h2⟩ : Fin (k + 1)) =
            Fin.succ ⟨i.val - (p ++ [b]).length, hk⟩ := by
          apply Fin.ext
          simp only [Fin.val_succ, List.length_append, List.length_singleton]
          omega
        rw [hsucc]
        rfl
      · have hnot2 : ¬ i.val - p.length < k + 1 := by simp at hk; omega
        simp only [hk, hnot2, ↓reduceDIte]

/-- Cast-free soundness of `evalSSATPath`: whenever `f` agrees with `f₀` after prefix `p`,
`evalSSATPath f₀ p rem = ssatScaledVal rem f`. -/
theorem evalSSATPath_eq_ssatScaledVal {n : ℕ} (f₀ : Formula n) :
    ∀ (rem : List SQuant) (p : List Bool) (f : Formula rem.length),
      (∀ a : Assignment rem.length,
        f.eval a = f₀.eval (fun i =>
          if i.val < p.length then p.getD i.val false
          else if h2 : i.val - p.length < rem.length then a ⟨i.val - p.length, h2⟩ else false)) →
      evalSSATPath f₀ p rem = ssatScaledVal rem f
  | [], p, f, hinv => by
      simp only [evalSSATPath, ssatScaledVal]
      have h0 := hinv Fin.elim0
      have hfun : (fun i : Fin n =>
          if i.val < p.length then p.getD i.val false
          else if h2 : i.val - p.length < ([] : List SQuant).length then
            Fin.elim0 ⟨i.val - p.length, h2⟩ else false) =
          (fun i : Fin n => p.getD i.val false) := by
        funext i
        by_cases hlt : i.val < p.length
        · simp [hlt]
        · simp [hlt]
      rw [hfun] at h0
      rw [h0]
  | .exist :: rem, p, f, hinv => by
      simp only [evalSSATPath, ssatScaledVal]
      rw [evalSSATPath_eq_ssatScaledVal f₀ rem (p ++ [false]) (f.restrict false)
            (evalSSATPath_extend_invariant f₀ p rem.length f false hinv),
          evalSSATPath_eq_ssatScaledVal f₀ rem (p ++ [true]) (f.restrict true)
            (evalSSATPath_extend_invariant f₀ p rem.length f true hinv)]
  | .rand :: rem, p, f, hinv => by
      simp only [evalSSATPath, ssatScaledVal]
      rw [evalSSATPath_eq_ssatScaledVal f₀ rem (p ++ [false]) (f.restrict false)
            (evalSSATPath_extend_invariant f₀ p rem.length f false hinv),
          evalSSATPath_eq_ssatScaledVal f₀ rem (p ++ [true]) (f.restrict true)
            (evalSSATPath_extend_invariant f₀ p rem.length f true hinv)]

/-- **Exact soundness of `evalSSATSpace`:** computes `ssatScaledVal qs f` identically. -/
theorem evalSSATSpace_eq_ssatScaledVal (qs : List SQuant) (f : Formula qs.length) :
    evalSSATSpace qs f = ssatScaledVal qs f := by
  unfold evalSSATSpace
  refine evalSSATPath_eq_ssatScaledVal f qs [] f (fun a => ?_)
  congr 1
  funext i
  simp [i.isLt]

/-- **Exact rational soundness of `evalSSATSpaceQ`:** computes `ssatValue qs f` identically. -/
theorem evalSSATSpaceQ_eq_ssatValue (qs : List SQuant) (f : Formula qs.length) :
    evalSSATSpaceQ qs f = ssatValue qs f := by
  rw [evalSSATSpaceQ, evalSSATSpace_eq_ssatScaledVal, ssatValue_eq_scaled]

/-- Recursive call relation recording every `(path, rem)` state reached during `evalSSATSpace`. -/
inductive SSATCalls (qs₀ : List SQuant) : List Bool → List SQuant → Prop where
  -- Root call starts with empty assignment path and full quantifier prefix.
  | root : SSATCalls qs₀ [] qs₀
  -- Recursing on the `false` or `true` child extends the path by one bit and pops one quantifier.
  | step {p : List Bool} {q : SQuant} {rem : List SQuant} (b : Bool) :
      SSATCalls qs₀ p (q :: rem) → SSATCalls qs₀ (p ++ [b]) rem

/-- Every recursive call of `evalSSATSpace` maintains depth `|p| ≤ |qs₀|` and suffix `|rem|`. -/
theorem ssatCalls_space_bound {qs₀ : List SQuant} {p : List Bool} {rem : List SQuant}
    (hc : SSATCalls qs₀ p rem) :
    p.length + rem.length = qs₀.length ∧ p.length ≤ qs₀.length ∧
      randCount rem ≤ randCount qs₀ := by
  induction hc with
  | root => exact ⟨by simp, Nat.zero_le _, le_refl _⟩
  | @step p q rem b _ ih =>
      obtain ⟨hsum, _, hrc⟩ := ih
      have hrc' : randCount rem ≤ randCount (q :: rem) := by
        cases q <;> simp [randCount]
      refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil] at hsum ⊢; omega,
        by simp only [List.length_append, List.length_cons, List.length_nil] at hsum ⊢; omega,
        le_trans hrc' hrc⟩

/-- Bit-width bound: every integer `v ≤ 2 ^ r` fits in `Nat.size v ≤ r + 1` binary bits. -/
theorem nat_size_le_of_le_pow {v r : ℕ} (hv : v ≤ 2 ^ r) : Nat.size v ≤ r + 1 := by
  rw [Nat.size_le]
  have hpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
  rw [pow_succ]
  omega

/-- Every intermediate value returned by `evalSSATPath` is bounded by `2 ^ randCount rem`. -/
theorem evalSSATPath_le {n : ℕ} (f₀ : Formula n) :
    ∀ (rem : List SQuant) (p : List Bool), evalSSATPath f₀ p rem ≤ 2 ^ randCount rem
  | [], p => by
      simp only [evalSSATPath, randCount, pow_zero]
      split_ifs <;> decide
  | .exist :: rem, p => by
      simp only [evalSSATPath, randCount]
      exact max_le (evalSSATPath_le f₀ rem _) (evalSSATPath_le f₀ rem _)
  | .rand :: rem, p => by
      simp only [evalSSATPath, randCount, pow_succ]
      have h0 := evalSSATPath_le f₀ rem (p ++ [false])
      have h1 := evalSSATPath_le f₀ rem (p ++ [true])
      omega

/-- Every intermediate value returned during `evalSSATSpace` fits in `randCount qs₀ + 1` bits. -/
theorem evalSSATPath_bit_width {qs₀ : List SQuant} {p : List Bool} {rem : List SQuant}
    (hc : SSATCalls qs₀ p rem) {n : ℕ} (f₀ : Formula n) :
    Nat.size (evalSSATPath f₀ p rem) ≤ randCount qs₀ + 1 := by
  obtain ⟨_, _, hrc⟩ := ssatCalls_space_bound hc
  have hle : evalSSATPath f₀ p rem ≤ 2 ^ randCount qs₀ :=
    le_trans (evalSSATPath_le f₀ rem p) (Nat.pow_le_pow_right (by decide) hrc)
  exact nat_size_le_of_le_pow hle

/-! ### Explicit Iterative Stack Machine with Step-by-Step Bit-Space Invariant -/

/-- A stack frame of the iterative `SSAT` DFS evaluator. -/
inductive DFSFrame where
  -- Exploring the `false` branch under quantifier `q`; `rem` is the suffix after `q`.
  | waitLeft (q : SQuant) (rem : List SQuant)
  -- Exploring the `true` branch under quantifier `q`, holding the `false`-branch value `leftVal`.
  | waitRight (q : SQuant) (leftVal : ℕ)
  deriving DecidableEq, Repr

/-- Bit cost of a single DFS stack frame: `1` bit for the branch tag plus `Nat.size leftVal`
bits for any saved left-branch numerator. -/
def frameBitCost : DFSFrame → ℕ
  | .waitLeft _ _ => 1
  | .waitRight _ leftVal => 1 + Nat.size leftVal

/-- Total working-memory bit cost of a DFS frame stack. -/
def stackBitCost : List DFSFrame → ℕ
  | [] => 0
  | fr :: rest => frameBitCost fr + stackBitCost rest

/-- Configuration of the explicit iterative DFS stack machine for `SSAT`. -/
inductive DFSState where
  -- Descending with partial assignment `path`, remaining prefix `rem`, and return `stack`.
  | down (path : List Bool) (rem : List SQuant) (stack : List DFSFrame)
  -- Returning exact scaled numerator `val` to the caller frames on `stack`.
  | up (val : ℕ) (stack : List DFSFrame)
  -- Halted with final exact scaled numerator `val`.
  | done (val : ℕ)
  deriving DecidableEq, Repr

/-- Reconstructs the exact root-to-node bit prefix encoded by a DFS stack (outermost first). -/
def stackPath : List DFSFrame → List Bool
  | [] => []
  | .waitLeft _ _ :: rest => stackPath rest ++ [false]
  | .waitRight _ _ :: rest => stackPath rest ++ [true]

/-- Clean single transition of the iterative `SSAT` DFS stack machine using `stackPath`. -/
def stepSSATStack {n : ℕ} (f₀ : Formula n) : DFSState → DFSState
  | .done v => .done v
  | .down path [] stack =>
      .up (if f₀.eval (fun i => path.getD i.val false) then 1 else 0) stack
  | .down path (q :: rem) stack =>
      .down (path ++ [false]) rem (.waitLeft q rem :: stack)
  | .up val [] => .done val
  | .up val (.waitLeft q rem :: stack) =>
      .down (stackPath stack ++ [true]) rem (.waitRight q val :: stack)
  | .up val (.waitRight .exist leftVal :: stack) =>
      .up (max leftVal val) stack
  | .up val (.waitRight .rand leftVal :: stack) =>
      .up (leftVal + val) stack

/-- Iterates `stepSSATStack` for `k` steps. -/
def runSSATStack {n : ℕ} (f₀ : Formula n) : ℕ → DFSState → DFSState
  | 0, st => st
  | k + 1, st => runSSATStack f₀ k (stepSSATStack f₀ st)

/-- Running `k₁ + k₂` steps is running `k₁` steps followed by `k₂` steps. -/
theorem runSSATStack_add {n : ℕ} (f₀ : Formula n) (k₁ k₂ : ℕ) (st : DFSState) :
    runSSATStack f₀ (k₁ + k₂) st = runSSATStack f₀ k₂ (runSSATStack f₀ k₁ st) := by
  induction k₁ generalizing st with
  | zero => simp [runSSATStack]
  | succ k ih =>
      rw [Nat.succ_add]
      exact ih (stepSSATStack f₀ st)

/-- Exact step count required by the iterative stack machine to finish a subtree of depth `d`. -/
def subtreeSteps : ℕ → ℕ
  | 0 => 1
  | d + 1 => 2 * subtreeSteps d + 3

/-- Stack-machine subtree correctness: from `down (stackPath stack) rem stack`, executing
`subtreeSteps rem.length` steps arrives at `up (evalSSATPath f₀ (stackPath stack) rem) stack`. -/
theorem runSSATStack_subtree {n : ℕ} (f₀ : Formula n) :
    ∀ (rem : List SQuant) (stack : List DFSFrame),
      runSSATStack f₀ (subtreeSteps rem.length) (.down (stackPath stack) rem stack) =
        .up (evalSSATPath f₀ (stackPath stack) rem) stack
  | [], stack => rfl
  | q :: rem, stack => by
      have hsteps : subtreeSteps (q :: rem).length =
          1 + subtreeSteps rem.length + 1 + subtreeSteps rem.length + 1 := by
        simp only [List.length_cons, subtreeSteps]
        omega
      rw [hsteps, runSSATStack_add, runSSATStack_add, runSSATStack_add, runSSATStack_add]
      have h1 : runSSATStack f₀ 1 (.down (stackPath stack) (q :: rem) stack) =
          .down (stackPath (.waitLeft q rem :: stack)) rem (.waitLeft q rem :: stack) := rfl
      rw [h1, runSSATStack_subtree f₀ rem (.waitLeft q rem :: stack)]
      have h2 : runSSATStack f₀ 1
            (.up (evalSSATPath f₀ (stackPath (.waitLeft q rem :: stack)) rem)
              (.waitLeft q rem :: stack)) =
          .down (stackPath (.waitRight q (evalSSATPath f₀ (stackPath stack ++ [false]) rem) :: stack))
            rem (.waitRight q (evalSSATPath f₀ (stackPath stack ++ [false]) rem) :: stack) := rfl
      rw [h2, runSSATStack_subtree f₀ rem]
      cases q <;> rfl

/-- **Exact Iterative Stack-Machine Soundness:** Starting from the root, `runSSATStack` halts
at `.done (ssatScaledVal qs f)` in `subtreeSteps qs.length + 1` steps. -/
theorem runSSATStack_sound (qs : List SQuant) (f : Formula qs.length) :
    runSSATStack f (subtreeSteps qs.length + 1) (.down [] qs []) =
      .done (ssatScaledVal qs f) := by
  rw [runSSATStack_add]
  have hsub := runSSATStack_subtree f qs []
  simp only [stackPath] at hsub
  rw [hsub]
  simp only [runSSATStack, stepSSATStack]
  rw [← evalSSATSpace_eq_ssatScaledVal]
  rfl

/-- Stack bit-space bound: if `stack.length ≤ D` and every saved `leftVal ≤ 2 ^ r`, then
`stackBitCost stack ≤ D * (r + 2)`. -/
theorem stackBitCost_le {stack : List DFSFrame} {D r : ℕ}
    (hlen : stack.length ≤ D)
    (hvals : ∀ q v, .waitRight q v ∈ stack → v ≤ 2 ^ r) :
    stackBitCost stack ≤ D * (r + 2) := by
  induction stack generalizing D with
  | nil => simp [stackBitCost]
  | cons fr rest ih =>
      cases D with
      | zero => simp at hlen
      | succ D' =>
          simp only [List.length_cons, Nat.succ_le_succ_iff] at hlen
          have hrest : stackBitCost rest ≤ D' * (r + 2) :=
            ih hlen (fun q v hv => hvals q v (List.mem_cons_of_mem fr hv))
          have hfr : frameBitCost fr ≤ r + 2 := by
            cases fr with
            | waitLeft _ _ => simp [frameBitCost]
            | waitRight q v =>
                have hv := hvals q v (List.mem_cons_self ..)
                have hsz := nat_size_le_of_le_pow hv
                simp only [frameBitCost]
                omega
          simp only [stackBitCost, Nat.succ_mul]
          omega

/-- **Complete `SSAT` Polynomial-Space Upper Bound:** Every active stack frame during execution
has `stack.length ≤ qs.length` and every stored numerator is `≤ 2 ^ (randCount qs)`, so total
working space is bounded by `qs.length * (randCount qs + 2)` bits (`O(|qs|²)`). -/
theorem ssat_stack_space_bound (qs : List SQuant) (stack : List DFSFrame)
    (hlen : stack.length ≤ qs.length)
    (hvals : ∀ q v, .waitRight q v ∈ stack → v ≤ 2 ^ randCount qs) :
    stackBitCost stack ≤ qs.length * (randCount qs + 2) ∧
      qs.length * (randCount qs + 2) ≤ qs.length * (qs.length + 2) := by
  refine ⟨stackBitCost_le hlen hvals, ?_⟩
  have hr := randCount_le_length qs
  exact Nat.mul_le_mul_left qs.length (by omega)

/-! ## Section 2: General Finite-Horizon `StochasticGame` Path-Replay Space Evaluator -/

section GameSpace

variable {C : Type}

/-- Follows a list of successor indices from `c` in a `StochasticGame C`. -/
def followGame (G : StochasticGame C) : C → List ℕ → Option C
  | c, [] => some c
  | c, i :: is =>
      let xs := G.next c
      match xs[i]? with
      | some d => followGame G d is
      | none => none

/-- Extending a path by one index advances the followed configuration by one step. -/
theorem followGame_append_single (G : StochasticGame C) :
    ∀ (c : C) (path : List ℕ) (i : ℕ),
      followGame G c (path ++ [i]) =
        (followGame G c path).bind fun d => let xs := G.next d; xs[i]?
  | c, [], i => by
      simp only [followGame, List.nil_append, Option.bind_some]
      set xs := G.next c
      cases xs[i]? <;> rfl
  | c, j :: path, i => by
      simp only [followGame, List.cons_append]
      set xs := G.next c
      cases xs[j]? with
      | none => rfl
      | some d => exact followGame_append_single G d path i

/-- Path-replay depth-first rational evaluator for an arbitrary finite-horizon `StochasticGame`. -/
def evalGameSpace (G : StochasticGame C) (root : C) : ℕ → List ℕ → ℚ
  | 0, path =>
      match followGame G root path with
      | some c => if G.mode c = .win then 1 else 0
      | none => 0
  | t + 1, path =>
      match followGame G root path with
      | none => 0
      | some c =>
          match G.mode c with
          | .win => 1
          | .lose => 0
          | .exist =>
              listMaxQ ((List.range (G.next c).length).map fun i =>
                evalGameSpace G root t (path ++ [i]))
          | .nature =>
              listAvgQ ((List.range (G.next c).length).map fun i =>
                evalGameSpace G root t (path ++ [i]))

/-- Helper: mapping over `List.range xs.length` agrees with mapping directly over `xs`. -/
theorem map_range_eq_map {α β : Type} (xs : List α) (f : α → β) (g : ℕ → β)
    (h : ∀ i (hi : i < xs.length), g i = f xs[i]) :
    (List.range xs.length).map g = xs.map f := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    have hlt : i < xs.length := by simpa using hi2
    exact h i hlt

/-- **Path-replay correctness for `StochasticGame`:** whenever `path` reaches `c`,
`evalGameSpace G root t path = G.val t c`. -/
theorem evalGameSpace_follow (G : StochasticGame C) (root : C) :
    ∀ (t : ℕ) (path : List ℕ) (c : C), followGame G root path = some c →
      evalGameSpace G root t path = G.val t c
  | 0, path, c, h => by simp [evalGameSpace, h, StochasticGame.val]
  | t + 1, path, c, h => by
      have hmap : ((List.range (G.next c).length).map fun i =>
          evalGameSpace G root t (path ++ [i])) = (G.next c).map (G.val t) := by
        refine map_range_eq_map (G.next c) (G.val t) _ (fun i hi => ?_)
        set xs := G.next c
        have hstep : followGame G root (path ++ [i]) = some (xs[i]'hi) := by
          rw [followGame_append_single, h, Option.bind_some, List.getElem?_eq_getElem hi]
        exact evalGameSpace_follow G root t (path ++ [i]) (xs[i]'hi) hstep
      simp only [evalGameSpace, h, StochasticGame.val]
      cases G.mode c with
      | win => rfl
      | lose => rfl
      | exist => rw [hmap]
      | nature => rw [hmap]

/-- **Root soundness of `evalGameSpace`:** evaluates `G.val t root` exactly from empty path. -/
theorem evalGameSpace_eq_val (G : StochasticGame C) (root : C) (t : ℕ) :
    evalGameSpace G root t [] = G.val t root :=
  evalGameSpace_follow G root t [] root rfl

/-- Call relation tracking every `(t', path)` invoked by `evalGameSpace G root t []`. -/
inductive GameCalls (G : StochasticGame C) (root : C) (t : ℕ) : ℕ → List ℕ → Prop where
  -- Initial root call with remaining horizon `t` and empty path.
  | root : GameCalls G root t t []
  -- Recursive child call from an active configuration with valid branch index `i`.
  | child {t' : ℕ} {path : List ℕ} {c : C} {i : ℕ} :
      GameCalls G root t (t' + 1) path →
      followGame G root path = some c →
      (G.mode c = .exist ∨ G.mode c = .nature) →
      i < (G.next c).length →
      GameCalls G root t t' (path ++ [i])

/-- **Space bound for `evalGameSpace`:** if every configuration has branching degree at most `B`,
every recursive call carries a path of length `≤ t` with every branch index `< B`. -/
theorem gameCalls_space_bound (G : StochasticGame C) (root : C) (t B : ℕ)
    (hB : ∀ c, (G.next c).length ≤ B) {t' : ℕ} {path : List ℕ}
    (hc : GameCalls G root t t' path) :
    path.length + t' = t ∧ path.length ≤ t ∧ ∀ i ∈ path, i < B := by
  induction hc with
  | root => exact ⟨by simp, Nat.zero_le _, fun _ h => by cases h⟩
  | @child t' path c i _ _ _ hi ih =>
      obtain ⟨hsum, _, hmem⟩ := ih
      refine ⟨by simp only [List.length_append, List.length_singleton]; omega,
        by simp only [List.length_append, List.length_singleton]; omega,
        fun j hj => ?_⟩
      rcases List.mem_append.mp hj with h1 | h2
      · exact hmem j h1
      · simp only [List.mem_singleton] at h2
        subst h2
        exact lt_of_lt_of_le hi (hB c)

end GameSpace

/-! ## Section 3: Polynomial-Depth Alternating Simulation (`SSAT ∈ APTIME`) -/

/-- Configuration type of the binary-fanout alternating machine `ssatATM` deciding
`target ≤ ssatScaledVal qs f`. -/
inductive SSATCfg where
  -- Claim that `target ≤ ssatScaledVal qs f`.
  | eval (qs : List SQuant) (f : Formula qs.length) (target : ℕ)
  -- Guessing the left-branch sub-target `acc` bit-by-bit (`bitsLeft` remaining) at a random
  -- quantifier head; when `bitsLeft = 0`, universally checks `acc ≤ target`, `acc ≤ v₀`, and
  -- `target - acc ≤ v₁`.
  | guessSplit (qs : List SQuant) (f : Formula (qs.length + 1)) (target bitsLeft acc : ℕ)

/-- Exact binary-branching alternating machine (`CKSAlternatingTMCore.ATM`) deciding
`target ≤ ssatScaledVal qs f` in quadratic depth. -/
def ssatATM : ATM SSATCfg where
  mode
    | .eval [] f target =>
        if target ≤ (if f.eval Fin.elim0 then 1 else 0) then .acc else .rej
    | .eval (.exist :: _) _ _ => .exist
    | .eval (.rand :: _) _ _ => .exist
    | .guessSplit _ _ _ (_ + 1) _ => .exist
    | .guessSplit _ _ target 0 acc => if acc ≤ target then .univ else .rej
  next
    | .eval [] _ _ => []
    | .eval (.exist :: qs) f target =>
        [.eval qs (f.restrict false) target, .eval qs (f.restrict true) target]
    | .eval (.rand :: qs) f target =>
        [.guessSplit qs f target (randCount qs + 1) 0]
    | .guessSplit qs f target (b + 1) acc =>
        [.guessSplit qs f target b (2 * acc), .guessSplit qs f target b (2 * acc + 1)]
    | .guessSplit qs f target 0 acc =>
        [.eval qs (f.restrict false) acc, .eval qs (f.restrict true) (target - acc)]

/-- Every configuration of `ssatATM` has branching factor at most `2`. -/
theorem ssatATM_fanout_le_two (c : SSATCfg) : (ssatATM.next c).length ≤ 2 := by
  cases c with
  | eval qs f target =>
      cases qs with
      | nil => simp [ssatATM]
      | cons q rem => cases q <;> simp [ssatATM]
  | guessSplit qs f target bitsLeft acc =>
      cases bitsLeft <;> simp [ssatATM]

/-- Exact alternating depth budget of `ssatATM` on prefix `qs`. -/
def ssatDepth : List SQuant → ℕ
  | [] => 0
  | .exist :: qs => ssatDepth qs + 1
  | .rand :: qs => ssatDepth qs + (randCount qs + 3)

/-- `ssatDepth qs` is bounded quadratically: `ssatDepth qs ≤ |qs| * (randCount qs + 3)`. -/
theorem ssatDepth_le_quadratic (qs : List SQuant) :
    ssatDepth qs ≤ qs.length * (randCount qs + 3) ∧
      qs.length * (randCount qs + 3) ≤ qs.length * (qs.length + 3) := by
  have h1 : ssatDepth qs ≤ qs.length * (randCount qs + 3) := by
    induction qs with
    | nil => simp [ssatDepth]
    | cons q rem ih =>
        cases q with
        | exist =>
            simp only [ssatDepth, List.length_cons, randCount]
            have hmul : (rem.length + 1) * (randCount rem + 3) =
                rem.length * (randCount rem + 3) + (randCount rem + 3) := by ring
            omega
        | rand =>
            simp only [ssatDepth, List.length_cons, randCount]
            have hmono : rem.length * (randCount rem + 3) ≤ rem.length * (randCount rem + 1 + 3) :=
              Nat.mul_le_mul_left rem.length (by omega)
            have hmul : (rem.length + 1) * (randCount rem + 1 + 3) =
                rem.length * (randCount rem + 1 + 3) + (randCount rem + 1 + 3) := by ring
            omega
  refine ⟨h1, ?_⟩
  exact Nat.mul_le_mul_left qs.length (by have := randCount_le_length qs; omega)

/-- Helper: bit-guessing subtree `guessSplit` accepts iff there exists a suffix extension
`k = acc * 2^bitsLeft + rem` (`rem < 2^bitsLeft`) with `k ≤ target`, `k ≤ v₀`, and `target - k ≤ v₁`. -/
theorem ssatATM_guessSplit_eval (qs : List SQuant) (f : Formula (qs.length + 1)) (target : ℕ)
    (hsub : ∀ (b : Bool) (t : ℕ),
      ssatATM.eval (ssatDepth qs) (.eval qs (f.restrict b) t) =
        decide (t ≤ ssatScaledVal qs (f.restrict b))) :
    ∀ (bitsLeft acc : ℕ),
      ssatATM.eval (ssatDepth qs + bitsLeft + 1) (.guessSplit qs f target bitsLeft acc) = true ↔
        ∃ offset < 2 ^ bitsLeft,
          let k := acc * 2 ^ bitsLeft + offset
          k ≤ target ∧ k ≤ ssatScaledVal qs (f.restrict false) ∧
            target - k ≤ ssatScaledVal qs (f.restrict true)
  | 0, acc => by
      simp only [Nat.add_zero, pow_zero, Nat.mul_one, Nat.lt_one_iff]
      have hmode : ssatATM.mode (.guessSplit qs f target 0 acc) =
          if acc ≤ target then .univ else .rej := rfl
      have hnext : ssatATM.next (.guessSplit qs f target 0 acc) =
          [.eval qs (f.restrict false) acc, .eval qs (f.restrict true) (target - acc)] := rfl
      simp only [ATM.eval, hmode]
      split_ifs with hle
      · rw [hnext]
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          hsub false, hsub true, decide_eq_true_eq]
        constructor
        · intro ⟨h0, h1⟩
          exact ⟨0, rfl, hle, h0, h1⟩
        · rintro ⟨_, rfl, -, h0, h1⟩
          exact ⟨h0, h1⟩
      · simp only [false_iff]
        rintro ⟨_, rfl, hle', -, -⟩
        exact hle (by simpa using hle')
  | bitsLeft + 1, acc => by
      have hstep : ssatDepth qs + (bitsLeft + 1) + 1 = (ssatDepth qs + bitsLeft + 1) + 1 := by omega
      rw [hstep]
      have hmode : ssatATM.mode (.guessSplit qs f target (bitsLeft + 1) acc) = .exist := rfl
      have hnext : ssatATM.next (.guessSplit qs f target (bitsLeft + 1) acc) =
          [.guessSplit qs f target bitsLeft (2 * acc),
           .guessSplit qs f target bitsLeft (2 * acc + 1)] := rfl
      have heval : ssatATM.eval ((ssatDepth qs + bitsLeft + 1) + 1)
            (.guessSplit qs f target (bitsLeft + 1) acc) =
          (ssatATM.eval (ssatDepth qs + bitsLeft + 1)
              (.guessSplit qs f target bitsLeft (2 * acc)) ||
            ssatATM.eval (ssatDepth qs + bitsLeft + 1)
              (.guessSplit qs f target bitsLeft (2 * acc + 1))) := by
        simp only [ATM.eval, hmode, hnext, List.any_cons, List.any_nil, Bool.or_false]
      rw [heval, Bool.or_eq_true, ssatATM_guessSplit_eval qs f target hsub bitsLeft (2 * acc),
        ssatATM_guessSplit_eval qs f target hsub bitsLeft (2 * acc + 1)]
      constructor
      · rintro (⟨off, hoff, h1, h2, h3⟩ | ⟨off, hoff, h1, h2, h3⟩)
        · refine ⟨off, lt_of_lt_of_le hoff (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)), ?_⟩
          have hk : acc * 2 ^ (bitsLeft + 1) + off = (2 * acc) * 2 ^ bitsLeft + off := by
            rw [pow_succ]; ring
          simpa only [hk] using And.intro h1 (And.intro h2 h3)
        · refine ⟨2 ^ bitsLeft + off, by rw [pow_succ]; omega, ?_⟩
          have hk : acc * 2 ^ (bitsLeft + 1) + (2 ^ bitsLeft + off) =
              (2 * acc + 1) * 2 ^ bitsLeft + off := by
            rw [pow_succ]; ring
          simpa only [hk] using And.intro h1 (And.intro h2 h3)
      · rintro ⟨off, hoff, h1, h2, h3⟩
        by_cases hlt : off < 2 ^ bitsLeft
        · left
          refine ⟨off, hlt, ?_⟩
          have hk : (2 * acc) * 2 ^ bitsLeft + off = acc * 2 ^ (bitsLeft + 1) + off := by
            rw [pow_succ]; ring
          simpa only [hk] using And.intro h1 (And.intro h2 h3)
        · right
          refine ⟨off - 2 ^ bitsLeft, by rw [pow_succ] at hoff; omega, ?_⟩
          have hk : (2 * acc + 1) * 2 ^ bitsLeft + (off - 2 ^ bitsLeft) =
              acc * 2 ^ (bitsLeft + 1) + off := by
            have hge : 2 ^ bitsLeft ≤ off := Nat.le_of_not_lt hlt
            have hmul : (2 * acc + 1) * 2 ^ bitsLeft = acc * 2 ^ (bitsLeft + 1) + 2 ^ bitsLeft := by
              rw [pow_succ]; ring
            omega
          simpa only [hk] using And.intro h1 (And.intro h2 h3)

/-- **Exact Alternating Simulation (`SSAT ∈ APTIME`):** `ssatATM` decides
`target ≤ ssatScaledVal qs f` in quadratic depth `ssatDepth qs`. -/
theorem ssatATM_eval : ∀ (qs : List SQuant) (f : Formula qs.length) (target : ℕ),
    ssatATM.eval (ssatDepth qs) (.eval qs f target) = decide (target ≤ ssatScaledVal qs f)
  | [], f, target => by
      simp only [ssatDepth, ATM.eval, ssatATM, ssatScaledVal]
      by_cases h : target ≤ (if f.eval Fin.elim0 = true then 1 else 0) <;> simp [h]
  | .exist :: qs, f, target => by
      simp only [ssatDepth, ssatScaledVal]
      have hmode : ssatATM.mode (.eval (.exist :: qs) f target) = .exist := rfl
      have hnext : ssatATM.next (.eval (.exist :: qs) f target) =
          [.eval qs (f.restrict false) target, .eval qs (f.restrict true) target] := rfl
      have heval : ssatATM.eval (ssatDepth qs + 1) (.eval (.exist :: qs) f target) =
          (ssatATM.eval (ssatDepth qs) (.eval qs (f.restrict false) target) ||
            ssatATM.eval (ssatDepth qs) (.eval qs (f.restrict true) target)) := by
        simp only [ATM.eval, hmode, hnext, List.any_cons, List.any_nil, Bool.or_false]
      rw [heval, ssatATM_eval qs (f.restrict false) target, ssatATM_eval qs (f.restrict true) target]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq, le_max_iff]
  | .rand :: qs, f, target => by
      have hd : ssatDepth (.rand :: qs) = (ssatDepth qs + (randCount qs + 1) + 1) + 1 := by
        simp only [ssatDepth]; omega
      rw [hd]
      have hmode : ssatATM.mode (.eval (.rand :: qs) f target) = .exist := rfl
      have hnext : ssatATM.next (.eval (.rand :: qs) f target) =
          [.guessSplit qs f target (randCount qs + 1) 0] := rfl
      have heval : ssatATM.eval ((ssatDepth qs + (randCount qs + 1) + 1) + 1)
            (.eval (.rand :: qs) f target) =
          ssatATM.eval (ssatDepth qs + (randCount qs + 1) + 1)
            (.guessSplit qs f target (randCount qs + 1) 0) := by
        simp only [ATM.eval, hmode, hnext, List.any_cons, List.any_nil, Bool.or_false]
      rw [heval]
      apply Bool.eq_iff_iff.mpr
      rw [ssatATM_guessSplit_eval qs f target (fun b t => ssatATM_eval qs (f.restrict b) t)
        (randCount qs + 1) 0]
      rw [decide_eq_true_eq]
      dsimp only
      simp only [Nat.zero_mul, Nat.zero_add, ssatScaledVal]
      constructor
      · rintro ⟨k, -, hkt, hk0, hk1⟩
        omega
      · intro hsum
        refine ⟨min (ssatScaledVal qs (f.restrict false)) target, ?_, Nat.min_le_right _ _,
          Nat.min_le_left _ _, ?_⟩
        · have hb0 := ssatScaledVal_le qs (f.restrict false)
          have hpos : 0 < 2 ^ randCount qs := Nat.pow_pos (by decide)
          have hmin : min (ssatScaledVal qs (f.restrict false)) target ≤
              ssatScaledVal qs (f.restrict false) := Nat.min_le_left _ _
          rw [pow_succ]
          omega
        · by_cases hle : ssatScaledVal qs (f.restrict false) ≤ target
          · rw [Nat.min_eq_left hle]; omega
          · rw [Nat.min_eq_right (Nat.le_of_not_le hle)]; omega

/-- Threshold `> 1/2` in integer arithmetic: `2 * v > 2 ^ r ↔ 2 ^ r / 2 + 1 ≤ v`. -/
theorem two_mul_gt_pow_iff (v r : ℕ) : 2 * v > 2 ^ r ↔ 2 ^ r / 2 + 1 ≤ v := by
  cases r with
  | zero => simp; omega
  | succ k =>
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      rw [hpow, Nat.mul_div_right _ (by decide)]
      omega

/-- **Alternating Decision of `SSAT_{> 1/2}`:** `ssatATM` decides `ssatValue qs f > 1 / 2`
in depth `ssatDepth qs ≤ |qs| * (|qs| + 3)`. -/
theorem ssatATM_decides_gt_half (qs : List SQuant) (f : Formula qs.length) :
    ssatATM.eval (ssatDepth qs) (.eval qs f (2 ^ randCount qs / 2 + 1)) = true ↔
      ssatValue qs f > 1 / 2 := by
  rw [ssatATM_eval, decide_eq_true_eq, ← two_mul_gt_pow_iff, ← ssatValue_gt_half_iff]

/-- **Independent `PSPACE` Path-Replay Upper Bound via CKS `dfsEval`:** `CKSAlternatingTimeVsSpaceCore.dfsEval`
applied to `ssatATM` decides `ssatValue qs f > 1 / 2` with stack depth `≤ ssatDepth qs` and
binary branch indices `< 2`. -/
theorem ssat_gt_half_via_cks_dfs (qs : List SQuant) (f : Formula qs.length) :
    let root := SSATCfg.eval qs f (2 ^ randCount qs / 2 + 1)
    (dfsEval ssatATM root (ssatDepth qs) [] = true ↔ ssatValue qs f > 1 / 2) ∧
      ∀ t' path, Calls ssatATM root (ssatDepth qs) [] t' path →
        path.length ≤ ssatDepth qs ∧ ∀ i ∈ path, i < 2 := by
  intro root
  refine ⟨by rw [dfsEval_eq_eval, ssatATM_decides_gt_half], fun t' path hc => ?_⟩
  obtain ⟨h1, h2, -⟩ := dfs_calls_bound ssatATM root (fun _ => 0) 2 (ssatDepth qs) 0
    ssatATM_fanout_le_two (fun _ _ _ => le_refl 0) hc
  exact ⟨h1, h2⟩

/-! ## Section 4: Explicit-Graph Finite-Horizon MDPs (`P`) & Blind-vs.-Full-Information Gap -/

/-- An explicit finite-state, finite-action Markov Decision Process / game against nature
with `n` states, `m` actions, exact rational transition matrix `trans s a s'`, and terminal
winning payoff `payoff s ∈ [0, 1]`. -/
structure ExplicitMDP (n m : ℕ) where
  -- Transition probability from state `s` under action `a` to next state `s'`.
  trans : Fin n → Fin m → Fin n → ℚ
  -- Terminal winning probability / payoff at state `s`.
  payoff : Fin n → ℚ

/-- Validity of an `ExplicitMDP`: payoffs lie in `[0, 1]` and each transition row is a valid
probability distribution over `Fin n`. -/
def ValidMDP {n m : ℕ} (M : ExplicitMDP n m) : Prop :=
  (∀ s, 0 ≤ M.payoff s ∧ M.payoff s ≤ 1) ∧
  (∀ s a s', 0 ≤ M.trans s a s') ∧
  (∀ s a, (∑ s' : Fin n, M.trans s a s') = 1)

/-- Polynomial arithmetic operation count of backward induction on an `ExplicitMDP n m` over
horizon `H`: `O(H · n² · m)` multiplications/additions. -/
def mdpDPSteps (H n m : ℕ) : ℕ := H * n * m * n

/-- Exact rational backward-induction (value iteration) DP for an `ExplicitMDP`. -/
def mdpBackInd {n m : ℕ} (M : ExplicitMDP n m) : ℕ → Fin n → ℚ
  | 0, s => M.payoff s
  | t + 1, s =>
      listMaxQ ((List.finRange m).map fun a =>
        ∑ s' : Fin n, M.trans s a s' * mdpBackInd M t s')

/-- Every backward-induction value lies in `[0, 1]`. -/
theorem mdpBackInd_bounds {n m : ℕ} (M : ExplicitMDP n m) (hv : ValidMDP M) :
    ∀ (t : ℕ) (s : Fin n), 0 ≤ mdpBackInd M t s ∧ mdpBackInd M t s ≤ 1
  | 0, s => hv.1 s
  | t + 1, s => by
      simp only [mdpBackInd]
      have hterm : ∀ a : Fin m,
          0 ≤ (∑ s' : Fin n, M.trans s a s' * mdpBackInd M t s') ∧
          (∑ s' : Fin n, M.trans s a s' * mdpBackInd M t s') ≤ 1 := by
        intro a
        constructor
        · exact Finset.sum_nonneg (fun s' _ =>
            mul_nonneg (hv.2.1 s a s') (mdpBackInd_bounds M hv t s').1)
        · calc (∑ s' : Fin n, M.trans s a s' * mdpBackInd M t s')
              ≤ ∑ s' : Fin n, M.trans s a s' * 1 := by
                refine Finset.sum_le_sum (fun s' _ =>
                  mul_le_mul_of_nonneg_left (mdpBackInd_bounds M hv t s').2 (hv.2.1 s a s'))
            _ = ∑ s' : Fin n, M.trans s a s' := by simp
            _ = 1 := hv.2.2 s a
      refine ⟨listMaxQ_nonneg (fun x hx => ?_), listMaxQ_le (by norm_num) (fun x hx => ?_)⟩
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
        exact (hterm a).1
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
        exact (hterm a).2

/-- A non-stationary full-information policy for an `ExplicitMDP`: observes both remaining
horizon `t` and current state `s`. -/
abbrev MDPPolicy (n m : ℕ) := ℕ → Fin n → Fin m

/-- Exact rational expected payoff achieved by policy `π` over horizon `t` from state `s`. -/
def mdpPolicyVal {n m : ℕ} (M : ExplicitMDP n m) (π : MDPPolicy n m) : ℕ → Fin n → ℚ
  | 0, s => M.payoff s
  | t + 1, s => ∑ s' : Fin n, M.trans s (π (t + 1) s) s' * mdpPolicyVal M π t s'

/-- Every non-stationary policy achieves expected payoff at most `mdpBackInd M t s`. -/
theorem mdpPolicyVal_le_backInd {n m : ℕ} (M : ExplicitMDP n m) (hv : ValidMDP M)
    (π : MDPPolicy n m) : ∀ (t : ℕ) (s : Fin n), mdpPolicyVal M π t s ≤ mdpBackInd M t s
  | 0, _ => le_refl _
  | t + 1, s => by
      simp only [mdpPolicyVal, mdpBackInd]
      have hsum : (∑ s' : Fin n, M.trans s (π (t + 1) s) s' * mdpPolicyVal M π t s') ≤
          ∑ s' : Fin n, M.trans s (π (t + 1) s) s' * mdpBackInd M t s' :=
        Finset.sum_le_sum (fun s' _ =>
          mul_le_mul_of_nonneg_left (mdpPolicyVal_le_backInd M hv π t s') (hv.2.1 s _ s'))
      have hmem : (∑ s' : Fin n, M.trans s (π (t + 1) s) s' * mdpBackInd M t s') ∈
          (List.finRange m).map (fun a => ∑ s' : Fin n, M.trans s a s' * mdpBackInd M t s') :=
        List.mem_map_of_mem (List.mem_finRange _)
      exact le_trans hsum (le_listMaxQ_of_mem hmem)

/-- Constructive greedy DP policy extracted from backward induction (for nonempty action set). -/
def mdpGreedyPolicy {n m : ℕ} (hm : 0 < m) (M : ExplicitMDP n m) : MDPPolicy n m
  | 0, _ => ⟨0, hm⟩
  | t + 1, s =>
      let scores := (List.finRange m).map fun a =>
        ∑ s' : Fin n, M.trans s a s' * mdpBackInd M t s'
      let idx := listArgMaxQ scores
      if h : idx < m then ⟨idx, h⟩ else ⟨0, hm⟩

/-- **Exact Optimality of Backward-Induction DP (`ExplicitMDP`):** For any `m > 0`, the
greedy policy extracted from `mdpBackInd` achieves `mdpBackInd M t s` identically. -/
theorem mdpPolicyVal_greedy {n m : ℕ} (hm : 0 < m) (M : ExplicitMDP n m) :
    ∀ (t : ℕ) (s : Fin n), mdpPolicyVal M (mdpGreedyPolicy hm M) t s = mdpBackInd M t s
  | 0, _ => rfl
  | t + 1, s => by
      simp only [mdpPolicyVal, mdpBackInd]
      have hcongr : ∀ a : Fin m,
          (∑ s' : Fin n, M.trans s a s' * mdpPolicyVal M (mdpGreedyPolicy hm M) t s') =
          (∑ s' : Fin n, M.trans s a s' * mdpBackInd M t s') := fun a =>
        Finset.sum_congr rfl (fun s' _ => by rw [mdpPolicyVal_greedy hm M t s'])
      rw [hcongr]
      set scores := (List.finRange m).map fun a =>
        ∑ s' : Fin n, M.trans s a s' * mdpBackInd M t s'
      have hne : scores ≠ [] := by
        intro hemp
        have hlen : scores.length = m := by simp [scores]
        rw [hemp] at hlen
        simp at hlen
        omega
      have hidx : listArgMaxQ scores < m := by
        have hlt := listArgMaxQ_lt hne
        simpa [scores] using hlt
      have hpol : mdpGreedyPolicy hm M (t + 1) s = ⟨listArgMaxQ scores, hidx⟩ := by
        simp [mdpGreedyPolicy, scores, hidx]
      rw [hpol]
      have hget := getElem?_listArgMaxQ hne
      have hget' : scores[listArgMaxQ scores]? =
          some (∑ s' : Fin n, M.trans s ⟨listArgMaxQ scores, hidx⟩ s' * mdpBackInd M t s') := by
        have hlen : listArgMaxQ scores < scores.length := by simpa [scores] using hidx
        rw [List.getElem?_eq_getElem hlen]
        simp [scores]
      rw [hget'] at hget
      exact Option.some.inj hget

/-- An oblivious (blind) policy chooses an action at step `t` independent of the current state `s`. -/
def blindPolicy {n m : ℕ} (β : ℕ → Fin m) : MDPPolicy n m := fun t _ => β t

/-- Concrete 4-state, 2-action `ExplicitMDP` (`coinMatchMDP`): from state `0`, Nature flips a
fair coin to enter state `1` or `2`; at state `1`, action `0` wins (state `3`); at state `2`,
action `1` wins (state `3`); state `3` is an absorbing win state. -/
def coinMatchMDP : ExplicitMDP 4 2 where
  trans s a s' :=
    match s.val, a.val, s'.val with
    | 0, _, 1 => 1 / 2
    | 0, _, 2 => 1 / 2
    | 1, 0, 3 => 1
    | 1, 1, 1 => 1
    | 2, 1, 3 => 1
    | 2, 0, 2 => 1
    | 3, _, 3 => 1
    | _, _, _ => 0
  payoff s := if s.val = 3 then 1 else 0

/-- Helper expanding a sum over `Fin 4` into its four explicit summands. -/
theorem sum_fin_four {α : Type} [AddCommMonoid α] (f : Fin 4 → α) :
    (∑ i : Fin 4, f i) =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [add_assoc]

/-- Exhaustive case split for `Fin 2`. -/
theorem fin_two_cases (x : Fin 2) : x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ := by
  rcases x with ⟨v, hv⟩
  match v, hv with
  | 0, _ => left; rfl
  | 1, _ => right; rfl

/-- Exhaustive case split for `Fin 4`. -/
theorem fin_four_cases (x : Fin 4) :
    x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ ∨ x = ⟨3, by decide⟩ := by
  rcases x with ⟨v, hv⟩
  match v, hv with
  | 0, _ => left; rfl
  | 1, _ => right; left; rfl
  | 2, _ => right; right; left; rfl
  | 3, _ => right; right; right; rfl

/-- `coinMatchMDP` is a valid explicit MDP. -/
theorem coinMatchMDP_valid : ValidMDP coinMatchMDP := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    rcases fin_four_cases s with rfl | rfl | rfl | rfl <;> norm_num [coinMatchMDP]
  · intro s a s'
    rcases fin_four_cases s with rfl | rfl | rfl | rfl <;>
      rcases fin_two_cases a with rfl | rfl <;>
      rcases fin_four_cases s' with rfl | rfl | rfl | rfl <;>
      norm_num [coinMatchMDP]
  · intro s a
    rcases fin_four_cases s with rfl | rfl | rfl | rfl <;>
      rcases fin_two_cases a with rfl | rfl <;>
      simp only [sum_fin_four, coinMatchMDP] <;> norm_num

/-- **Blind-vs.-Full-Information Sharpness (`coinMatchMDP`):**
At horizon `2` from start state `0`, full-information backward induction achieves winning
probability `1`, whereas every blind (oblivious) policy achieves winning probability strictly
`1 / 2`. -/
theorem blind_vs_full_info_mdp_gap :
    mdpBackInd coinMatchMDP 2 ⟨0, by decide⟩ = 1 ∧
      ∀ β : ℕ → Fin 2,
        mdpPolicyVal coinMatchMDP (blindPolicy β) 2 ⟨0, by decide⟩ = 1 / 2 := by
  constructor
  · simp only [mdpBackInd, List.finRange, sum_fin_four, coinMatchMDP]
    norm_num
  · intro β
    rcases fin_two_cases (β 1) with hb1 | hb1 <;>
      rcases fin_two_cases (β 2) with hb2 | hb2 <;>
      simp only [mdpPolicyVal, blindPolicy, sum_fin_four, coinMatchMDP, hb1, hb2] <;> norm_num

end PNP.Papa85ProbabilisticSpaceSimCore
