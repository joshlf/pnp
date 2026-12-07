/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Launchbury93CBNConnectionCore

/-!
# Launchbury (1993) Bidirectional Adequacy, Exponential Sharing Speedup, & Sharpness

This module proves the three flagship theorems for John Launchbury's natural semantics
for lazy evaluation (POPL '93, pp. 144–154, `doi:10.1145/158511.158618`):

1. **Flagship Theorem 1 — Exact Bidirectional Call-by-Need ↔ Call-by-Name Adequacy
   (`launchbury93_bidirectional_adequacy`):**
   On every acyclic Launchbury program `e` and observable natural-number result `n`,
   Launchbury call-by-need evaluates `e` to `natLit n` if and only if call-by-name
   evaluates the unwound program `unwind [] [] e` to `natLit n` (also generalized to
   arbitrary fresh acyclic heaps `launchbury93_bidirectional_adequacy_heap`).
2. **Flagship Theorem 2 — Exponential `O(k)` vs. `Ω(2^k)` Memoization Sharing Speedup
   (`launchbury93_exponential_sharing_speedup`):**
   On the classic nested doubling family
   `let x₀ = 1 + 1 in let x₁ = x₀ + x₀ in ... in let x_{k-1} = x_{k-2} + x_{k-2} in x_{k-1}`
   (`doublingExpr k`):
   - **Call-by-Need (`NeedEvalCost`):** evaluates to `2 ^ k` in strictly linear time
     **`5 * k` steps** (`1` step for `k = 0`), because each thunk is forced once and
     memoized on the heap.
   - **Call-by-Name (`CBNEvalCost` / `WHStepN`):** evaluates to the same `2 ^ k`, but
     requires **`2 ^ (k + 1) - 1 ≥ 2 ^ k`** big-step CBN steps (and `2 ^ k - 1`
     weak-head steps) due to exponential thunk re-evaluation.
   - Strict separation `5 * k < 2 ^ (k + 1) - 1` holds for every `k ≥ 5`.
3. **Flagship Theorem 3 — Non-Strictness Separation vs. CBV, Black-Hole Cycle Detection,
   and Concrete `rfl`/`decide` Traces (`launchbury93_nonstrictness_blackhole_and_traces`):**
   - **Non-Strictness vs. CBV:** `let x = Ω in 42` evaluates to `42` in `2` steps under
     Launchbury call-by-need, whereas eager call-by-value (`CBVEval`) diverges on `Ω`
     and has no derivation.
   - **Black-Hole Cycle Detection:** on the direct self-referential thunk `let x = x in x`,
     black-holing (`heapRemove Γ x` in `NeedEvalCost.var`) detects the cycle as `.stuck`
     for every `fuel ≥ 3` (and proves zero `NeedEvalCost` derivations exist), whereas a
     non-black-holing evaluator returns `.outOfFuel` for every fuel budget `f`.
   - **Kernel-Checked `rfl` Traces:** executable witnesses for `k = 1..5` doubling
     (comparing linear Need steps `5, 10, 15, 20, 25` against exponential CBN steps
     `3, 7, 15, 31, 63`), non-strict `let x = Ω in 42`, and black-hole detection.

## Prior Art & Honest Scope Disclosure

Call-by-need adequacy, memoization sharing speedup, non-strictness, and black-holing
originate with Launchbury (POPL 1993, `doi:10.1145/158511.158618`), Sestoft (1997),
and Ariola & Felleisen (1997), with prior mechanizations including Breitner's
Isabelle/HOL AFP `Launchbury` (2013). Our bidirectional adequacy theorem covers
acyclic heaps and non-recursive `letE` programs; cyclic `letrec` programs are
represented directly in `NeedEvalCost` and analyzed via black-holing sharpness.
-/

namespace PNP.Launchbury93AdequacyAndMemoTheorem

open PNP.Launchbury93HeapLazyCore
open PNP.Launchbury93CBNConnectionCore

/-! ## Flagship Theorem 1: Exact Bidirectional Call-by-Need ↔ Call-by-Name Adequacy -/

/-- The empty heap satisfies `HeapAllVarsLt` for every bound. -/
theorem heapAllVarsLt_nil (bound : Nat) : HeapAllVarsLt bound [] := by
  intro _ _ h; cases h

/-- The empty heap satisfies `HeapAcyclicExprs`. -/
theorem heapAcyclicExprs_nil : HeapAcyclicExprs [] := by
  intro _ _ h; cases h

/-- The empty heap is acyclic (`AcyclicHeap []`). -/
theorem acyclicHeap_nil : AcyclicHeap [] :=
  ⟨fun u => Acc.intro u (fun _ h => by rcases h with ⟨_, hl, _⟩; simp [heapLookup] at hl)⟩

/-- **Flagship Theorem 1 (Heap-Parameterized Bidirectional Adequacy):**
For every fresh acyclic heap `Γ` and acyclic expression `e`, call-by-need evaluates
`(Γ, next, e)` to observable `natLit n` if and only if call-by-name evaluates
`unwind Γ [] e` to `natLit n`. -/
theorem launchbury93_bidirectional_adequacy_heap
    (Γ : Heap) (next : Nat) (e : LExpr) (n : Nat)
    (hΓ : HeapAllVarsLt next Γ) (he : e.allVarsLt next)
    (haΓ : HeapAcyclicExprs Γ) (hae : e.acyclic) (hac : AcyclicHeap Γ) :
    (∃ Δ next', NeedEval Γ next e Δ next' (.natLit n)) ↔
      CBNEval (unwind Γ [] e) (.natLit n) := by
  constructor
  · rintro ⟨Δ, next', hneed⟩
    exact needEval_sound_cbn_nat hneed hΓ he haΓ hae hac
  · intro hcbn
    obtain ⟨Δ, next', c, hc⟩ := cbnEval_complete_need_nat hΓ he haΓ hae hac hcbn
    exact ⟨Δ, next', c, hc⟩

/-- **Flagship Theorem 1 (Closed-Program Bidirectional Adequacy):**
On any acyclic program `e` evaluated from the empty heap with fresh-name bound
`e.maxVarBound`, Launchbury call-by-need produces observable natural number `n`
if and only if call-by-name evaluation of `unwind [] [] e` produces `n`. -/
theorem launchbury93_bidirectional_adequacy (e : LExpr) (hae : e.acyclic) (n : Nat) :
    (∃ Δ next', NeedEval [] e.maxVarBound e Δ next' (.natLit n)) ↔
      CBNEval (unwind [] [] e) (.natLit n) :=
  launchbury93_bidirectional_adequacy_heap [] e.maxVarBound e n
    (heapAllVarsLt_nil _) e.allVarsLt_maxVarBound heapAcyclicExprs_nil hae acyclicHeap_nil

/-! ## Flagship Theorem 2: Exponential `O(k)` vs. `Ω(2^k)` Memoization Sharing Speedup -/

/-- Nested doubling `let`-chain starting from variable `prev`:
`doublingChain i 0 = var i`,
`doublingChain i (m + 1) = let (i + 1) = var i + var i in doublingChain (i + 1) m`. -/
def doublingChain (prev : Var) : Nat → LExpr
  | 0 => .var prev
  | m + 1 => .letE (prev + 1) (.add (.var prev) (.var prev)) (doublingChain (prev + 1) m)

/-- Classic nested doubling program computing `2 ^ k`:
`doublingExpr 0 = 1`,
`doublingExpr (k + 1) = let x₀ = 1 + 1 in let x₁ = x₀ + x₀ in ... in x_k`. -/
def doublingExpr : Nat → LExpr
  | 0 => .natLit 1
  | k + 1 => .letE 0 (.add (.natLit 1) (.natLit 1)) (doublingChain 0 k)

/-- Unwound call-by-name doubling binary tree of depth `k`:
`doublingCBN 0 = 1`, `doublingCBN (k + 1) = doublingCBN k + doublingCBN k`. -/
def doublingCBN : Nat → CBNExpr
  | 0 => .natLit 1
  | k + 1 => .add (doublingCBN k) (doublingCBN k)

/-- Heap produced by allocating the `m + 1` doubling thunks at consecutive pointers
`base, base + 1, ..., base + m`. -/
def doublingHeap (base : Nat) : Nat → Heap
  | 0 => [(base, .add (.natLit 1) (.natLit 1))]
  | m + 1 => (base + m + 1, .add (.var (base + m)) (.var (base + m))) :: doublingHeap base m

/-- Every free variable of `doublingChain prev m` is equal to `prev`. -/
theorem doublingChain_freeVars_eq (prev : Var) (m : Nat) (v : Var) :
    v ∈ (doublingChain prev m).freeVars → v = prev := by
  induction m generalizing prev with
  | zero =>
      simp [doublingChain, LExpr.freeVars]
  | succ m ih =>
      intro hv
      simp only [doublingChain, LExpr.freeVars, List.mem_filter, List.mem_append,
        bne_iff_ne, ne_eq] at hv
      rcases hv.1 with (h1 | h2) | h3
      · simp at h1; exact h1
      · simp at h2; exact h2
      · exact absurd (ih (prev + 1) h3) hv.2

/-- Every `doublingChain prev m` is acyclic. -/
theorem doublingChain_acyclic (prev : Var) (m : Nat) : (doublingChain prev m).acyclic := by
  induction m generalizing prev with
  | zero => trivial
  | succ m ih =>
      refine ⟨?_, ⟨trivial, trivial⟩, ih (prev + 1)⟩
      simp [LExpr.freeVars]

/-- Every `doublingExpr k` is acyclic. -/
theorem doublingExpr_acyclic (k : Nat) : (doublingExpr k).acyclic := by
  cases k with
  | zero => trivial
  | succ k => exact ⟨by simp [LExpr.freeVars], ⟨trivial, trivial⟩, doublingChain_acyclic 0 k⟩

/-- Variable bound for `doublingChain prev m`: all variables are `< prev + m + 1`. -/
theorem doublingChain_allVarsLt (prev m : Nat) :
    (doublingChain prev m).allVarsLt (prev + m + 1) := by
  induction m generalizing prev with
  | zero => simp [doublingChain, LExpr.allVarsLt]
  | succ m ih =>
      simp only [doublingChain, LExpr.allVarsLt]
      refine ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self (prev + 1)) (by omega),
              ⟨by change prev < _; omega, by change prev < _; omega⟩, ?_⟩
      have h := ih (prev + 1)
      have heq : prev + 1 + m + 1 = prev + (m + 1) + 1 := by omega
      exact heq ▸ h

/-- Variable bound for `doublingExpr k`: all variables are `< k + 1`. -/
theorem doublingExpr_allVarsLt (k : Nat) : (doublingExpr k).allVarsLt (k + 1) := by
  cases k with
  | zero => trivial
  | succ k =>
      simp only [doublingExpr, LExpr.allVarsLt]
      refine ⟨Nat.zero_lt_succ _, ⟨trivial, trivial⟩, ?_⟩
      have h := doublingChain_allVarsLt 0 k
      have heq : 0 + k + 1 = k + 1 := by omega
      exact (heq ▸ h).mono (Nat.le_succ _)

/-- Key `k > base + m` is absent from `doublingHeap base m`. -/
theorem heapLookup_doublingHeap_gt (base m k : Nat) (hgt : base + m < k) :
    heapLookup (doublingHeap base m) k = none := by
  induction m with
  | zero =>
      have hne : base ≠ k := by omega
      simp [doublingHeap, heapLookup, hne]
  | succ m ih =>
      have hne : base + m + 1 ≠ k := by omega
      simp [doublingHeap, hne, ih (by omega)]

/-- Removing the top key `base + m + 1` from `doublingHeap base (m + 1)` yields
`doublingHeap base m`. -/
theorem heapRemove_doublingHeap_top (base m : Nat) :
    heapRemove (doublingHeap base (m + 1)) (base + m + 1) = doublingHeap base m := by
  simp only [doublingHeap, heapRemove, List.filter_cons, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte]
  exact heapRemove_of_lookup_none (heapLookup_doublingHeap_gt base m (base + m + 1) (by omega))

/-- **Call-by-Need Memoization Lemma on `doublingHeap`:**
Evaluating `var (base + m)` in `doublingHeap base m` produces `natLit (2 ^ (m + 1))`
in exactly **`4 * m + 4`** steps, leaving `base + m` memoized in the resulting heap. -/
theorem needEvalCost_doublingHeap (base next : Nat) :
    ∀ m : Nat, ∃ Δ,
      NeedEvalCost (doublingHeap base m) next (.var (base + m)) Δ next
        (.natLit (2 ^ (m + 1))) (4 * m + 4) ∧
      heapLookup Δ (base + m) = some (.natLit (2 ^ (m + 1))) := by
  intro m
  induction m with
  | zero =>
      refine ⟨heapUpdate [] base (.natLit 2), ?_, by simp⟩
      have hrem : heapRemove (doublingHeap base 0) base = [] := by
        simp [doublingHeap, heapRemove]
      have hadd : NeedEvalCost [] next (.add (.natLit 1) (.natLit 1)) [] next (.natLit 2) 3 :=
        .add (.lit [] next 1) (.lit [] next 1)
      have hvar := NeedEvalCost.var (Γ := doublingHeap base 0) (x := base)
        (by simp [doublingHeap]) (hrem ▸ hadd)
      simpa [hrem] using hvar
  | succ m ih =>
      obtain ⟨Δ, hneed_m, hmemo_m⟩ := ih
      have hsecond : NeedEvalCost Δ next (.var (base + m))
          (heapUpdate (heapRemove Δ (base + m)) (base + m) (.natLit (2 ^ (m + 1))))
          next (.natLit (2 ^ (m + 1))) 2 :=
        .var hmemo_m (.lit _ next (2 ^ (m + 1)))
      have hadd := NeedEvalCost.add hneed_m hsecond
      have hval : 2 ^ (m + 1) + 2 ^ (m + 1) = 2 ^ (m + 1 + 1) := by
        rw [Nat.pow_succ]; omega
      have hcost : 1 + (1 + (4 * m + 4) + 2) = 4 * (m + 1) + 4 := by omega
      have hlook : heapLookup (doublingHeap base (m + 1)) (base + m + 1) =
          some (.add (.var (base + m)) (.var (base + m))) := by
        simp [doublingHeap]
      have hrem : heapRemove (doublingHeap base (m + 1)) (base + m + 1) = doublingHeap base m :=
        heapRemove_doublingHeap_top base m
      have hvar := NeedEvalCost.var hlook (hrem ▸ (hval ▸ hadd))
      exact ⟨_, hcost ▸ hvar, heapLookup_update_self _ _ _⟩

/-- Substituting a variable `p` for `prev` in `doublingChain prev (m + 1)` only rewrites
the immediate right-hand side `add (var prev) (var prev)` because `prev` does not occur
free in `doublingChain (prev + 1) m`. -/
theorem substVar_doublingChain_succ (prev p m : Nat) :
    substVar (doublingChain prev (m + 1)) prev p =
      .letE (prev + 1) (.add (.var p) (.var p)) (doublingChain (prev + 1) m) := by
  have hnot : prev ∉ (doublingChain (prev + 1) m).freeVars := by
    intro hm
    have heq : prev = prev + 1 := doublingChain_freeVars_eq (prev + 1) m prev hm
    omega
  simp [doublingChain, substVar, substVar_of_not_mem_freeVars hnot]

/-- Allocation induction for `doublingChain`: starting with `doublingHeap base i` (where
`2 ≤ base`) and counter `base + i + 1`, evaluating `substVar (doublingChain i m) i (base + i)`
allocates the remaining `m` thunks in `m` `Let` steps and forces `var (base + i + m)` in
`4 * (i + m) + 4` steps. -/
theorem needEvalCost_doublingChain (base : Nat) (hbase : 2 ≤ base) :
    ∀ m i : Nat, ∃ Δ,
      NeedEvalCost (doublingHeap base i) (base + i + 1)
        (substVar (doublingChain i m) i (base + i))
        Δ (base + i + m + 1) (.natLit (2 ^ (i + m + 1))) (m + (4 * (i + m) + 4)) := by
  intro m
  induction m with
  | zero =>
      intro i
      obtain ⟨Δ, hneed, _⟩ := needEvalCost_doublingHeap base (base + i + 1) i
      simpa [doublingChain, substVar] using ⟨Δ, hneed⟩
  | succ m ih =>
      intro i
      rw [substVar_doublingChain_succ]
      have hne : base + i ≠ i + 1 := by omega
      have hsub₁ : substVar (.add (.var (base + i)) (.var (base + i))) (i + 1) (base + i + 1) =
          .add (.var (base + i)) (.var (base + i)) := by
        simp [substVar, hne]
      obtain ⟨Δ, hnext⟩ := ih (i + 1)
      have hnext' : NeedEvalCost
          ((base + i + 1, substVar (.add (.var (base + i)) (.var (base + i)))
              (i + 1) (base + i + 1)) :: doublingHeap base i)
          (base + i + 1 + 1)
          (substVar (doublingChain (i + 1) m) (i + 1) (base + i + 1))
          Δ (base + i + (m + 1) + 1) (.natLit (2 ^ (i + (m + 1) + 1)))
          (m + (4 * (i + (m + 1)) + 4)) := by
        rw [hsub₁]
        have h1 : base + (i + 1) = base + i + 1 := by omega
        have h2 : base + i + 1 + m + 1 = base + i + (m + 1) + 1 := by omega
        have h4 : i + 1 + m + 1 = i + (m + 1) + 1 := by omega
        have h5 : m + (4 * (i + 1 + m) + 4) = m + (4 * (i + (m + 1)) + 4) := by omega
        simpa only [doublingHeap, h1, h2, h4, h5] using hnext
      have hstep := NeedEvalCost.letE hnext'
      have hcost : 1 + (m + (4 * (i + (m + 1)) + 4)) =
          (m + 1) + (4 * (i + (m + 1)) + 4) := by omega
      exact ⟨Δ, hcost ▸ hstep⟩

/-- **Call-by-Need Linear `O(k)` Evaluation on `doublingExpr k`:**
For every `k ≥ 1`, Launchbury call-by-need evaluates `doublingExpr k` to `natLit (2 ^ k)`
in exactly `5 * k` steps (`1` step for `k = 0`). -/
theorem needEvalCost_doublingExpr (k : Nat) :
    ∃ Δ next',
      NeedEvalCost [] (k + 1) (doublingExpr k) Δ next'
        (.natLit (2 ^ k)) (if k = 0 then 1 else 5 * k) := by
  cases k with
  | zero =>
      exact ⟨[], 1, .lit [] 1 1⟩
  | succ k =>
      have hbase : 2 ≤ k + 2 := by omega
      obtain ⟨Δ, hchain⟩ := needEvalCost_doublingChain (k + 2) hbase k 0
      have hheap : ((k + 2, substVar (.add (.natLit 1) (.natLit 1)) 0 (k + 2)) :: []) =
          doublingHeap (k + 2) 0 := by
        simp [substVar, doublingHeap]
      have hstep := NeedEvalCost.letE (Γ := []) (next := k + 2) (y := 0)
        (e₁ := .add (.natLit 1) (.natLit 1)) (e₂ := doublingChain 0 k) (hheap.symm ▸ hchain)
      have hcost : 1 + (k + (4 * k + 4)) = 5 * (k + 1) := by omega
      have hpow : 0 + k + 1 = k + 1 := by omega
      refine ⟨Δ, k + 2 + 0 + k + 1, ?_⟩
      simpa [doublingExpr, hpow, hcost, Nat.add_assoc] using hstep

/-- `unwind [] (q :: env) (doublingChain q m)` is independent of the trailing environment `env`
because `q` is the sole free variable of `doublingChain q m`. -/
theorem unwind_doublingChain_env_indep (q : Var) (m : Nat) (env : List Var) :
    unwind [] (q :: env) (doublingChain q m) = unwind [] [q] (doublingChain q m) := by
  induction m generalizing q env with
  | zero =>
      have h1 : envIdx? (q :: env) q = some 0 := by simp [envIdx?]
      have h2 : envIdx? [q] q = some 0 := by simp [envIdx?]
      simp [doublingChain, unwind_var_env h1, unwind_var_env h2]
  | succ m ih =>
      have h1 : envIdx? (q :: env) q = some 0 := by simp [envIdx?]
      have h2 : envIdx? [q] q = some 0 := by simp [envIdx?]
      simp only [doublingChain, unwind_letE, unwind_add, unwind_var_env h1, unwind_var_env h2]
      rw [ih (q + 1) (q :: env), ih (q + 1) [q]]

/-- Unwinding `doublingChain prev m` with `prev` bound in `env` at index `0` and substituting
`doublingCBN d` for index `0` yields `doublingCBN (d + m)`. -/
theorem unwind_doublingChain_subst (prev d : Nat) :
    ∀ (m : Nat) (env : List Var),
      substBVar 0 (doublingCBN d) (unwind [] (prev :: env) (doublingChain prev m)) =
        doublingCBN (d + m) := by
  intro m
  induction m generalizing prev d with
  | zero =>
      intro env
      have hidx : envIdx? (prev :: env) prev = some 0 := by simp [envIdx?]
      simp [doublingChain, unwind_var_env hidx, substBVar]
  | succ m ih =>
      intro env
      have hidx : envIdx? (prev :: env) prev = some 0 := by simp [envIdx?]
      simp only [doublingChain, unwind_letE, unwind_add, unwind_var_env hidx]
      have hclosed : (doublingCBN d).closedAt 0 := by
        clear ih
        induction d with
        | zero => trivial
        | succ d ihd => exact ⟨ihd, ihd⟩
      rw [unwind_doublingChain_env_indep (prev + 1) m (prev :: env),
          substBVar_substBVar _ _ _ (Nat.zero_le 0), shift_of_closedAt_zero hclosed]
      have h1 : substBVar 1 (doublingCBN d) (unwind [] [prev + 1] (doublingChain (prev + 1) m)) =
          unwind [] [prev + 1] (doublingChain (prev + 1) m) :=
        substBVar_closedAt (unwind_closedAt [] [prev + 1] (doublingChain (prev + 1) m))
      rw [h1]
      have h2 : substBVar 0 (doublingCBN d) (.add (.bvar 0) (.bvar 0)) = doublingCBN (d + 1) := by
        simp [substBVar, doublingCBN]
      rw [h2]
      have h3 := ih (prev + 1) (d + 1) []
      have heq : d + 1 + m = d + (m + 1) := by omega
      exact heq ▸ h3

/-- Unwinding `doublingExpr k` in the empty heap produces the complete binary addition tree
`doublingCBN k`. -/
theorem unwind_doublingExpr (k : Nat) : unwind [] [] (doublingExpr k) = doublingCBN k := by
  cases k with
  | zero => simp [doublingExpr, doublingCBN]
  | succ k =>
      simp only [doublingExpr, unwind_letE, unwind_add, unwind_natLit]
      have h1 : CBNExpr.add (.natLit 1) (.natLit 1) = doublingCBN 1 := rfl
      rw [h1, unwind_doublingChain_subst 0 1 k []]
      have heq : 1 + k = k + 1 := by omega
      rw [heq]

/-- **Call-by-Name Exponential Exact Cost on `doublingCBN k`:**
Big-step call-by-name evaluates `doublingCBN k` to `natLit (2 ^ k)` in exactly
`2 ^ (k + 1) - 1` steps. -/
theorem cbnEvalCost_doublingCBN (k : Nat) :
    CBNEvalCost (doublingCBN k) (.natLit (2 ^ k)) (2 ^ (k + 1) - 1) := by
  induction k with
  | zero => exact .lit 1
  | succ k ih =>
      have hadd := CBNEvalCost.add ih ih
      have hval : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      have hcost : 1 + (2 ^ (k + 1) - 1) + (2 ^ (k + 1) - 1) = 2 ^ (k + 2) - 1 := by
        have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        omega
      exact hcost ▸ (hval ▸ hadd)

/-- Weak-head CBN reduction on `doublingCBN k` takes exactly `2 ^ k - 1` steps. -/
theorem whStepN_doublingCBN (k : Nat) :
    WHStepN (2 ^ k - 1) (doublingCBN k) (.natLit (2 ^ k)) := by
  induction k with
  | zero => exact .zero _
  | succ k ih =>
      have htot := whStepN_trans (whStepN_addL (doublingCBN k) ih)
        (whStepN_trans (whStepN_addR (2 ^ k) ih) (.succ (.add (2 ^ k) (2 ^ k)) (.zero _)))
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hval : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      have hsteps : (2 ^ k - 1) + ((2 ^ k - 1) + 1) = 2 ^ (k + 1) - 1 := by
        rw [Nat.pow_succ]; omega
      exact hsteps ▸ (hval ▸ htot)

/-- Elementary exponential-beats-linear inequality: `5 * k < 2 ^ (k + 1) - 1` for all `k ≥ 5`. -/
theorem five_mul_lt_two_pow_succ_sub_one (k : Nat) (hk : 5 ≤ k) :
    5 * k < 2 ^ (k + 1) - 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
      by_cases hm : 5 ≤ m
      · have ihm := ih hm
        have hpow : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
        omega
      · have hmeq : m = 4 := by omega
        subst hmeq
        decide

/-- **Flagship Theorem 2 — Exponential `O(k)` vs. `Ω(2^k)` Memoization Sharing Speedup:**
On the nested doubling family `doublingExpr k` (`k ≥ 1`):
1. Launchbury call-by-need evaluates `doublingExpr k` to `natLit (2 ^ k)` in strictly
   linear `5 * k` steps;
2. Every call-by-name evaluation of `unwind [] [] (doublingExpr k)` produces the same
   `natLit (2 ^ k)`, and requires exactly `2 ^ (k + 1) - 1 ≥ 2 ^ k` big-step CBN steps
   (and `2 ^ k - 1` weak-head reduction steps);
3. For all `k ≥ 5`, the call-by-need cost `5 * k` is strictly smaller than the
   call-by-name cost `2 ^ (k + 1) - 1`. -/
theorem launchbury93_exponential_sharing_speedup :
    (∀ k ≥ 1, ∃ Δ next',
      NeedEvalCost [] (k + 1) (doublingExpr k) Δ next' (.natLit (2 ^ k)) (5 * k)) ∧
    (∀ k : Nat,
      CBNEvalCost (unwind [] [] (doublingExpr k)) (.natLit (2 ^ k)) (2 ^ (k + 1) - 1) ∧
      (∀ v c, CBNEvalCost (unwind [] [] (doublingExpr k)) v c →
        v = .natLit (2 ^ k) ∧ 2 ^ k ≤ c) ∧
      WHStepN (2 ^ k - 1) (unwind [] [] (doublingExpr k)) (.natLit (2 ^ k))) ∧
    (∀ k ≥ 5, 5 * k < 2 ^ (k + 1) - 1) := by
  refine ⟨?_, ?_, five_mul_lt_two_pow_succ_sub_one⟩
  · intro k hk
    obtain ⟨Δ, next', h⟩ := needEvalCost_doublingExpr k
    have hne : k ≠ 0 := by omega
    simp only [hne, ↓reduceIte] at h
    exact ⟨Δ, next', h⟩
  · intro k
    rw [unwind_doublingExpr]
    refine ⟨cbnEvalCost_doublingCBN k, ?_, whStepN_doublingCBN k⟩
    intro v c hc
    obtain ⟨rfl, rfl⟩ := cbnEvalCost_det hc (cbnEvalCost_doublingCBN k)
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    exact ⟨rfl, by omega⟩

/-! ## Flagship Theorem 3: Non-Strictness vs. CBV, Black-Hole Cycle Detection, & Traces -/

/-- Closure-based call-by-value runtime values for comparing eager CBV against Launchbury
call-by-need on identical `LExpr` programs. -/
inductive CBVVal : Type
  | nat (n : Nat)
  | clos (env : List (Var × CBVVal)) (y : Var) (body : LExpr)

/-- Variable lookup in a call-by-value value environment. -/
def cbvLookup : List (Var × CBVVal) → Var → Option CBVVal
  | [], _ => none
  | (k, v) :: rest, x => if k = x then some v else cbvLookup rest x

/-- Standard eager call-by-value big-step evaluation on `LExpr`: `letE y e₁ e₂` strictly
evaluates `e₁` to a value before evaluating `e₂`. -/
inductive CBVEval : List (Var × CBVVal) → LExpr → CBVVal → Prop
  | var {ρ : List (Var × CBVVal)} {x : Var} {v : CBVVal} :
      cbvLookup ρ x = some v → CBVEval ρ (.var x) v
  | lam (ρ : List (Var × CBVVal)) (y : Var) (b : LExpr) :
      CBVEval ρ (.lam y b) (.clos ρ y b)
  | lit (ρ : List (Var × CBVVal)) (n : Nat) :
      CBVEval ρ (.natLit n) (.nat n)
  | add {ρ : List (Var × CBVVal)} {e₁ e₂ : LExpr} {n₁ n₂ : Nat} :
      CBVEval ρ e₁ (.nat n₁) → CBVEval ρ e₂ (.nat n₂) →
      CBVEval ρ (.add e₁ e₂) (.nat (n₁ + n₂))
  | app {ρ ρ' : List (Var × CBVVal)} {e b : LExpr} {x y : Var} {vx v : CBVVal} :
      CBVEval ρ e (.clos ρ' y b) →
      cbvLookup ρ x = some vx →
      CBVEval ((y, vx) :: ρ') b v →
      CBVEval ρ (.app e x) v
  | letE {ρ : List (Var × CBVVal)} {y : Var} {e₁ e₂ : LExpr} {v₁ v₂ : CBVVal} :
      CBVEval ρ e₁ v₁ →
      CBVEval ((y, v₁) :: ρ) e₂ v₂ →
      CBVEval ρ (.letE y e₁ e₂) v₂

/-- Self-application diverger `Ω = let f = (λx. x x) in f f` in normalized Launchbury syntax. -/
def omegaExpr : LExpr :=
  .letE 1 (.lam 0 (.app (.var 0) 0)) (.app (.var 1) 1)

/-- Unused diverging binding `let x = Ω in 42`, separating non-strict call-by-need from CBV. -/
def unusedOmegaExpr : LExpr :=
  .letE 2 omegaExpr (.natLit 42)

/-- Direct self-referential black-hole expression `let x = x in x`. -/
def blackHoleExpr : LExpr :=
  .letE 0 (.var 0) (.var 0)

/-- `Ω` diverges under eager call-by-value in every environment. -/
theorem omegaExpr_diverges_cbv (ρ : List (Var × CBVVal)) (v : CBVVal) :
    ¬ CBVEval ρ omegaExpr v := by
  have hloop : ∀ (env : List (Var × CBVVal)) (e : LExpr) (w : CBVVal),
      CBVEval env e w →
      (∃ ρ₀, env = (0, .clos ρ₀ 0 (.app (.var 0) 0)) :: ρ₀ ∧ e = .app (.var 0) 0) →
      False := by
    intro env e w h
    induction h with
    | app h₁ hlook h₂ _ ih₂ =>
        rintro ⟨ρ₀, rfl, heq⟩
        injection heq with he₁ hx
        subst he₁; subst hx
        cases h₁ with
        | var hlook₁ =>
            simp only [cbvLookup, ↓reduceIte, Option.some.injEq] at hlook hlook₁
            injection hlook₁ with hρ' hy hb
            subst hρ'; subst hy; subst hb; subst hlook
            exact ih₂ ⟨ρ₀, rfl, rfl⟩
    | _ => rintro ⟨_, _, heq⟩; cases heq
  intro h
  cases h with
  | letE h₁ h₂ =>
      cases h₁
      cases h₂ with
      | app hf hlook hb =>
          cases hf with
          | var hlf =>
              simp only [cbvLookup, ↓reduceIte, Option.some.injEq] at hlook hlf
              injection hlf with hρ' hy hb'
              subst hρ'; subst hy; subst hb'; subst hlook
              exact hloop _ _ _ hb ⟨ρ, rfl, rfl⟩

/-- `let x = Ω in 42` has no eager call-by-value derivation. -/
theorem unusedOmega_diverges_cbv (v : CBVVal) : ¬ CBVEval [] unusedOmegaExpr v := by
  intro h
  cases h with
  | letE h₁ _ => exact omegaExpr_diverges_cbv [] _ h₁

/-- `let x = Ω in 42` terminates in strictly `2` steps (`O(1)`) under Launchbury call-by-need. -/
theorem unusedOmega_terminates_need :
    ∃ Δ next', NeedEvalCost [] 3 unusedOmegaExpr Δ next' (.natLit 42) 2 := by
  refine ⟨[(3, substVar omegaExpr 2 3)], 4, ?_⟩
  have h := NeedEvalCost.letE (Γ := []) (next := 3) (y := 2) (e₁ := omegaExpr) (e₂ := .natLit 42)
    (.lit [(3, substVar omegaExpr 2 3)] 4 42)
  exact h

/-- Direct self-referential `let x = x in x` has no Launchbury call-by-need derivation
because black-holing removes `x` from the heap before forcing its thunk. -/
theorem blackHole_no_needEval (Δ : Heap) (next' : Nat) (z : LExpr) (c : Nat) :
    ¬ NeedEvalCost [] 1 blackHoleExpr Δ next' z c := by
  intro h
  cases h with
  | letE h₁ =>
      simp only [substVar, ↓reduceIte] at h₁
      cases h₁ with
      | var hlook h₂ =>
          simp only [heapLookup_cons_self, Option.some.injEq] at hlook
          subst hlook
          cases h₂ with
          | var hlook₂ _ =>
              simp [heapRemove, heapLookup] at hlook₂

/-- Three-valued diagnostic outcome distinguishing successful evaluation, detected
stuck/black-hole failure, and fuel exhaustion (infinite loop). -/
inductive EvalStatus : Type
  | ok (res : Heap × Nat × LExpr × Nat)
  | stuck
  | outOfFuel
  deriving DecidableEq, Repr

/-- Fuel-bounded call-by-need evaluator WITH black-holing (`heapRemove Γ x`), returning
`EvalStatus` to distinguish immediate black-hole detection (`.stuck`) from `.outOfFuel`. -/
def evalNeedStatus : Nat → Heap → Nat → LExpr → EvalStatus
  | 0, _, _, _ => .outOfFuel
  | _ + 1, Γ, next, .lam y body => .ok (Γ, next, .lam y body, 1)
  | _ + 1, Γ, next, .natLit n => .ok (Γ, next, .natLit n, 1)
  | fuel + 1, Γ, next, .add e₁ e₂ =>
      match evalNeedStatus fuel Γ next e₁ with
      | .ok (Δ₁, next₁, .natLit n₁, c₁) =>
          match evalNeedStatus fuel Δ₁ next₁ e₂ with
          | .ok (Δ₂, next₂, .natLit n₂, c₂) =>
              .ok (Δ₂, next₂, .natLit (n₁ + n₂), 1 + c₁ + c₂)
          | .outOfFuel => .outOfFuel
          | _ => .stuck
      | .outOfFuel => .outOfFuel
      | _ => .stuck
  | fuel + 1, Γ, next, .app e x =>
      match evalNeedStatus fuel Γ next e with
      | .ok (Δ, next₁, .lam y body, c₁) =>
          let (body', next₂) := freshenBinders body next₁
          match evalNeedStatus fuel Δ next₂ (substVar body' y x) with
          | .ok (Θ, next₃, z, c₂) => .ok (Θ, next₃, z, 1 + c₁ + c₂)
          | .outOfFuel => .outOfFuel
          | .stuck => .stuck
      | .outOfFuel => .outOfFuel
      | _ => .stuck
  | fuel + 1, Γ, next, .var x =>
      match heapLookup Γ x with
      | some e =>
          match evalNeedStatus fuel (heapRemove Γ x) next e with
          | .ok (Δ, next', z, c) => .ok (heapUpdate Δ x z, next', z, 1 + c)
          | .outOfFuel => .outOfFuel
          | .stuck => .stuck
      | none => .stuck
  | fuel + 1, Γ, next, .letE y e₁ e₂ =>
      match evalNeedStatus fuel ((next, substVar e₁ y next) :: Γ) (next + 1)
          (substVar e₂ y next) with
      | .ok (Δ, next', z, c) => .ok (Δ, next', z, 1 + c)
      | .outOfFuel => .outOfFuel
      | .stuck => .stuck

/-- Non-black-holing counterpart of `evalNeedStatus` that leaves `x` bound in `Γ` while
forcing `x`'s thunk (causing self-referential thunks to loop indefinitely). -/
def evalNoBlackHoleStatus : Nat → Heap → Nat → LExpr → EvalStatus
  | 0, _, _, _ => .outOfFuel
  | _ + 1, Γ, next, .lam y body => .ok (Γ, next, .lam y body, 1)
  | _ + 1, Γ, next, .natLit n => .ok (Γ, next, .natLit n, 1)
  | fuel + 1, Γ, next, .add e₁ e₂ =>
      match evalNoBlackHoleStatus fuel Γ next e₁ with
      | .ok (Δ₁, next₁, .natLit n₁, c₁) =>
          match evalNoBlackHoleStatus fuel Δ₁ next₁ e₂ with
          | .ok (Δ₂, next₂, .natLit n₂, c₂) =>
              .ok (Δ₂, next₂, .natLit (n₁ + n₂), 1 + c₁ + c₂)
          | .outOfFuel => .outOfFuel
          | _ => .stuck
      | .outOfFuel => .outOfFuel
      | _ => .stuck
  | fuel + 1, Γ, next, .app e x =>
      match evalNoBlackHoleStatus fuel Γ next e with
      | .ok (Δ, next₁, .lam y body, c₁) =>
          let (body', next₂) := freshenBinders body next₁
          match evalNoBlackHoleStatus fuel Δ next₂ (substVar body' y x) with
          | .ok (Θ, next₃, z, c₂) => .ok (Θ, next₃, z, 1 + c₁ + c₂)
          | .outOfFuel => .outOfFuel
          | .stuck => .stuck
      | .outOfFuel => .outOfFuel
      | _ => .stuck
  | fuel + 1, Γ, next, .var x =>
      match heapLookup Γ x with
      | some e =>
          match evalNoBlackHoleStatus fuel Γ next e with
          | .ok (Δ, next', z, c) => .ok (heapUpdate Δ x z, next', z, 1 + c)
          | .outOfFuel => .outOfFuel
          | .stuck => .stuck
      | none => .stuck
  | fuel + 1, Γ, next, .letE y e₁ e₂ =>
      match evalNoBlackHoleStatus fuel ((next, substVar e₁ y next) :: Γ) (next + 1)
          (substVar e₂ y next) with
      | .ok (Δ, next', z, c) => .ok (Δ, next', z, 1 + c)
      | .outOfFuel => .outOfFuel
      | .stuck => .stuck

/-- **Black-Hole Detection Theorem:** With black-holing, `let x = x in x` is immediately
detected as `.stuck` for every fuel budget `fuel ≥ 3`. -/
theorem blackHole_detected_stuck (fuel : Nat) (hf : 3 ≤ fuel) :
    evalNeedStatus fuel [] 1 blackHoleExpr = .stuck := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 3 := ⟨fuel - 3, by omega⟩
  simp [blackHoleExpr, evalNeedStatus, substVar, heapLookup, heapRemove]

/-- **Black-Hole Necessity Sharpness:** Without black-holing, `let x = x in x` loops
indefinitely, returning `.outOfFuel` for every fuel budget `fuel : Nat`. -/
theorem blackHole_noBlackHole_loops (fuel : Nat) :
    evalNoBlackHoleStatus fuel [] 1 blackHoleExpr = .outOfFuel := by
  have hloop : ∀ f, evalNoBlackHoleStatus f [(1, .var 1)] 2 (.var 1) = .outOfFuel := by
    intro f
    induction f with
    | zero => rfl
    | succ f ih => simp [evalNoBlackHoleStatus, heapLookup, ih]
  cases fuel with
  | zero => rfl
  | succ f => simp [blackHoleExpr, evalNoBlackHoleStatus, substVar, hloop f]

/-- Executable fuel-bounded big-step call-by-name evaluator returning `(v, steps)`. -/
def evalCBNFuel : Nat → CBNExpr → Option (CBNExpr × Nat)
  | 0, _ => none
  | _ + 1, .lam b => some (.lam b, 1)
  | _ + 1, .natLit n => some (.natLit n, 1)
  | fuel + 1, .add e₁ e₂ =>
      match evalCBNFuel fuel e₁ with
      | some (.natLit n₁, c₁) =>
          match evalCBNFuel fuel e₂ with
          | some (.natLit n₂, c₂) => some (.natLit (n₁ + n₂), 1 + c₁ + c₂)
          | _ => none
      | _ => none
  | fuel + 1, .app e₁ e₂ =>
      match evalCBNFuel fuel e₁ with
      | some (.lam b, c₁) =>
          match evalCBNFuel fuel (substBVar 0 e₂ b) with
          | some (v, c₂) => some (v, 1 + c₁ + c₂)
          | none => none
      | _ => none
  | _ + 1, .bvar _ => none
  | _ + 1, .fvar _ => none

/-- Soundness of the executable fuel-bounded call-by-name evaluator w.r.t. `CBNEvalCost`. -/
theorem evalCBNFuel_sound :
    ∀ {fuel : Nat} {e v : CBNExpr} {c : Nat},
      evalCBNFuel fuel e = some (v, c) → CBNEvalCost e v c
  | 0, _, _, _, h => by cases h
  | fuel + 1, e, v, c, h => by
      cases e with
      | lam b =>
          simp only [evalCBNFuel, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; exact .lam b
      | natLit n =>
          simp only [evalCBNFuel, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; exact .lit n
      | bvar _ => simp [evalCBNFuel] at h
      | fvar _ => simp [evalCBNFuel] at h
      | add e₁ e₂ =>
          simp only [evalCBNFuel] at h
          cases h₁ : evalCBNFuel fuel e₁ with
          | none => simp [h₁] at h
          | some r₁ =>
              rcases r₁ with ⟨v₁, c₁⟩
              cases v₁ with
              | natLit n₁ =>
                  simp only [h₁] at h
                  cases h₂ : evalCBNFuel fuel e₂ with
                  | none => simp [h₂] at h
                  | some r₂ =>
                      rcases r₂ with ⟨v₂, c₂⟩
                      cases v₂ with
                      | natLit n₂ =>
                          simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨rfl, rfl⟩
                          exact .add (evalCBNFuel_sound h₁) (evalCBNFuel_sound h₂)
                      | _ => simp [h₂] at h
              | _ => simp [h₁] at h
      | app e₁ e₂ =>
          simp only [evalCBNFuel] at h
          cases h₁ : evalCBNFuel fuel e₁ with
          | none => simp [h₁] at h
          | some r₁ =>
              rcases r₁ with ⟨v₁, c₁⟩
              cases v₁ with
              | lam b =>
                  simp only [h₁] at h
                  cases h₂ : evalCBNFuel fuel (substBVar 0 e₂ b) with
                  | none => simp [h₂] at h
                  | some r₂ =>
                      rcases r₂ with ⟨v₂, c₂⟩
                      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact .app (evalCBNFuel_sound h₁) (evalCBNFuel_sound h₂)
              | _ => simp [h₁] at h

/-- Extracts `(value, stepCount)` from `evalNeedFuel` for concise concrete trace witnesses. -/
def needTraceValCost (fuel : Nat) (next : Nat) (e : LExpr) : Option (LExpr × Nat) :=
  (evalNeedFuel fuel [] next e).map (fun r => (r.2.2.1, r.2.2.2))

/-- Concrete `rfl` doubling & sharing trace witnesses for `k = 1, 2, 3, 4, 5`:
Call-by-need computes `2, 4, 8, 16, 32` in `5, 10, 15, 20, 25` steps, whereas
call-by-name computes the same values in `3, 7, 15, 31, 63` steps. -/
theorem doubling_concrete_traces_1_to_5 :
    (needTraceValCost 40 2 (doublingExpr 1) = some (.natLit 2, 5) ∧
     evalCBNFuel 40 (doublingCBN 1) = some (.natLit 2, 3)) ∧
    (needTraceValCost 40 3 (doublingExpr 2) = some (.natLit 4, 10) ∧
     evalCBNFuel 40 (doublingCBN 2) = some (.natLit 4, 7)) ∧
    (needTraceValCost 40 4 (doublingExpr 3) = some (.natLit 8, 15) ∧
     evalCBNFuel 40 (doublingCBN 3) = some (.natLit 8, 15)) ∧
    (needTraceValCost 40 5 (doublingExpr 4) = some (.natLit 16, 20) ∧
     evalCBNFuel 40 (doublingCBN 4) = some (.natLit 16, 31)) ∧
    (needTraceValCost 40 6 (doublingExpr 5) = some (.natLit 32, 25) ∧
     evalCBNFuel 40 (doublingCBN 5) = some (.natLit 32, 63)) := by
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- **Flagship Theorem 3 — Non-Strictness Separation vs. CBV, Black-Hole Cycle Detection,
and Concrete `rfl`/`decide` Traces:**
Combines non-strict `O(1)` termination of `let x = Ω in 42` vs. CBV divergence,
black-hole cycle detection on `let x = x in x` vs. non-black-holing infinite looping,
and kernel-checked `rfl` traces for `k = 1..5`. -/
theorem launchbury93_nonstrictness_blackhole_and_traces :
    ((∃ Δ next', NeedEvalCost [] 3 unusedOmegaExpr Δ next' (.natLit 42) 2) ∧
     (∀ v, ¬ CBVEval [] unusedOmegaExpr v)) ∧
    ((∀ Δ next' z c, ¬ NeedEvalCost [] 1 blackHoleExpr Δ next' z c) ∧
     (∀ fuel ≥ 3, evalNeedStatus fuel [] 1 blackHoleExpr = .stuck) ∧
     (∀ fuel, evalNoBlackHoleStatus fuel [] 1 blackHoleExpr = .outOfFuel)) ∧
    (needTraceValCost 10 3 unusedOmegaExpr = some (.natLit 42, 2) ∧
     evalNeedStatus 10 [] 1 blackHoleExpr = .stuck ∧
     needTraceValCost 40 6 (doublingExpr 5) = some (.natLit 32, 25) ∧
     evalCBNFuel 40 (doublingCBN 5) = some (.natLit 32, 63)) :=
  ⟨⟨unusedOmega_terminates_need, unusedOmega_diverges_cbv⟩,
   ⟨blackHole_no_needEval, blackHole_detected_stuck, blackHole_noBlackHole_loops⟩,
   ⟨rfl, rfl, rfl, rfl⟩⟩

end PNP.Launchbury93AdequacyAndMemoTheorem
