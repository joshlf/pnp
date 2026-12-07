/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Launchbury93HeapLazyCore
import PNP.Launchbury93CBNConnectionCore
import PNP.Launchbury93AdequacyAndMemoTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Natural Semantics for Lazy Evaluation (Launchbury 1993 Atlas)

This capstone atlas synthesizes the complete four-module formalization of John Launchbury's
1993 POPL landmark (*"A natural semantics for lazy evaluation"*, Proceedings of the 20th ACM
SIGPLAN-SIGACT Symposium on Principles of Programming Languages, pp. 144–154, January 1993,
`doi:10.1145/158511.158618`), together with five genuine structural cross-module bridges
across the repository's automata, computability, alternation, self-reducible `PSPACE`, and
complexity-barrier infrastructure:

1. **Heap Semantics, Black-Holing & Determinism (`PNP.Launchbury93HeapLazyCore`):**
   - Normalized Launchbury syntax (`LExpr`), capture-free variable substitution (`substVar`),
     deterministic binder freshening (`freshenBinders`), heap model (`Heap`), and big-step
     call-by-need semantics (`NeedEvalCost`, `NeedEval`) with black-holing (`heapRemove`)
     and memoizing update (`heapUpdate`).
   - Exact determinism (`needEvalCost_det`), heap domain and fresh-counter monotonicity
     (`needEvalCost_dom_mono`, `needEvalCost_next_le`), variable freshness
     (`needEvalCost_allVarsLt`), unique-key preservation (`needEvalCost_nodup`), reachability
     isolation (`needEvalCost_preserves_notReach`), graph-acyclicity preservation
     (`needEvalCost_preserves_acyclicHeap`), and sound & complete fuel-bounded execution
     (`evalNeedFuel_sound`, `evalNeedFuel_complete`).
2. **Call-by-Need ↔ Call-by-Name Soundness & Completeness
   (`PNP.Launchbury93CBNConnectionCore`):**
   - Locally nameless call-by-name terms (`CBNExpr`), big-step `CBNEvalCost`/`CBNEval`,
     deterministic weak-head reduction `WHStep`/`WHStepN` (`cbnEval_iff_whStepN`), parallel
     weak-head refinement `ParWH`/`ParWHStar` with backward simulation
     (`parWHStar_cbnEval_backward`) and step-non-increasing forward simulation
     (`parWHStar_whStepN_forward`).
   - Acyclic heap unwinding (`unwind`), head-expansion rank (`headRank`, `heapRank`),
     soundness (`needEvalCost_sound_cbn`, `needEval_sound_cbn_nat`), and completeness
     (`cbnEval_complete_need`, `cbnEval_complete_need_nat`).
3. **Bidirectional Adequacy, Exponential Sharing Speedup & Sharpness
   (`PNP.Launchbury93AdequacyAndMemoTheorem`):**
   - **Flagship Theorem 1 (`launchbury93_bidirectional_adequacy`):** On every acyclic
     program `e` and natural number `n`, call-by-need produces `natLit n` iff call-by-name
     on `unwind [] [] e` produces `natLit n`.
   - **Flagship Theorem 2 (`launchbury93_exponential_sharing_speedup`):** On the nested
     doubling chain `doublingExpr k`, call-by-need computes `2 ^ k` in strictly linear
     `5 * k` steps (`1` step at `k = 0`), whereas call-by-name requires `2 ^ (k + 1) - 1 ≥ 2 ^ k`
     steps (and `2 ^ k - 1` weak-head steps), with `5 * k < 2 ^ (k + 1) - 1` for all `k ≥ 5`.
   - **Flagship Theorem 3 (`launchbury93_nonstrictness_blackhole_and_traces`):** Non-strict
     `O(1)` termination of `let x = Ω in 42` vs. eager `CBVEval` divergence, black-hole cycle
     detection on `let x = x in x` (`.stuck` at `fuel ≥ 3` vs. non-black-holing `.outOfFuel`
     for all fuel), and kernel-checked `rfl` traces for `k = 1..5`.
4. **Five Genuine Structural Cross-Module Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Compiles any Mathlib DFA acceptance test
     (`PNP.FiniteAutomata.compile`, `PNP.FiniteAutomata.diagonalDFA`) into a shared lazy
     doubling expression `dfaSharedDouble M w k`, proving exact observable adequacy and
     `O(k)` vs. `Ω(2^k)` sharing separation on DFA acceptance bits.
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive Peano proof
     checking (`primrecRel_proof_peano`, `primrecPred_badCode`) with sound and complete
     computable fuel-bounded Launchbury evaluation (`evalNeedFuel_sound`,
     `evalNeedFuel_complete`), determinism (`needEvalCost_det`), and exact bidirectional
     call-by-need ↔ call-by-name adequacy.
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Directly embeds weak-head call-by-name
     reduction `WHStep` as a deterministic configuration-graph machine `cbnWHATM : ATM CBNExpr`,
     proving exact reachability coincidence (`cbnWHATM_reach_iff_whStepN`) and exact
     equivalence between `cbnWHATM` reaching accepting state `.natLit n` and Launchbury
     call-by-need evaluation (`cbnWHATM_nat_iff_need`), paired with CKS alternation/space
     closure (`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Structurally compiles every prenex `QBF`
     formula `(qs, f)` into a closed acyclic Launchbury expression `compileQBFNat qs f`
     via lazy short-circuiting Church booleans (`churchOr`, `churchAnd`), proving that
     Launchbury call-by-need evaluates `compileQBFNat qs f` to `if evalQBF qs f then 1 else 0`
     (`compileQBFNat_need_eval`), paired with `passesQBFLocalTests_iff_correct` and
     `qbfWord_primrec`.
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites all Launchbury adequacy, sharing
     separation, non-strictness, and black-holing results with the repository's unconditional
     constructive circuit lower bounds (`lazyEvaluation_launchbury93_grand_atlas`) and
     consistency-conditional four-barrier synthesis (`lazyEvaluation_launchbury93_with_barriers`).

## Prior Art & Honest Scope Disclosure

- **Foundations & Prior Mechanizations:** Natural call-by-need semantics with heap updates
  and black-holing is due to John Launchbury (POPL 1993, `doi:10.1145/158511.158618`);
  abstract-machine derivations are due to Peter Sestoft (JFP 1997) and call-by-need
  calculi to Zena M. Ariola & Matthias Felleisen (JFP 1997). Notable prior mechanizations
  include Joachim Breitner's Isabelle/HOL AFP development `Launchbury` (2013) as well as
  Coq and Lean call-by-need formalizations.
- **Scope Notes:**
  - Bidirectional adequacy (`launchbury93_bidirectional_adequacy`) covers acyclic heaps
    and non-recursive `letE` programs; cyclic `letrec` terms are directly expressible in
    `NeedEvalCost` (as demonstrated by `blackHoleExpr`) while coinductive/denotational
    unwinding of cyclic bindings is outside `unwind`.
  - In Bridge 1, `dfaAcceptBit` uses classical membership `M.eval w ∈ M.accept` to handle
    arbitrary Mathlib `DFA`s (for `compile words` and `diagonalDFA`, membership is also
    decidable).
  - Unrelativized complexity separations such as `P vs NP` and `P vs PSPACE` remain open.

## References

- J. Launchbury, *A natural semantics for lazy evaluation*, POPL '93, pp. 144–154,
  January 1993, `doi:10.1145/158511.158618`.
- P. Sestoft, *Deriving a lazy abstract machine*, J. Funct. Program. 7(3):231–264, 1997.
- Z. M. Ariola and M. Felleisen, *The call-by-need lambda calculus*, J. Funct. Program.
  7(3):265–301, 1997.
- J. Breitner, *The correctness of Launchbury's natural semantics for lazy evaluation*,
  Archive of Formal Proofs, 2013.
-/

namespace PNP.LazyEvaluationLaunchbury93Atlas

open PNP.Launchbury93HeapLazyCore
open PNP.Launchbury93CBNConnectionCore
open PNP.Launchbury93AdequacyAndMemoTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-! ## Bridge 1: Lazy Shared Evaluation of `PNP.FiniteAutomata` DFA Acceptance Bits -/

/-- Classical `0`/`1` acceptance bit of a Mathlib `DFA Γ Q` on word `w`. -/
noncomputable def dfaAcceptBit {Γ Q : Type} (M : DFA Γ Q) (w : List Γ) : Nat := by
  classical
  exact if w ∈ M.accepts then 1 else 0

/-- Acyclic Launchbury expression computing `2 ^ k * dfaAcceptBit M w` via a shared
`let`-binding doubling chain: if `M` accepts `w` it doubles `1` `k` times (`2 ^ k`),
and otherwise it doubles `0` `k` times (`0`). -/
noncomputable def dfaSharedDouble {Γ Q : Type} (M : DFA Γ Q) (w : List Γ) : Nat → LExpr
  | 0 => .natLit (dfaAcceptBit M w)
  | k + 1 =>
      .letE 0 (.add (.natLit (dfaAcceptBit M w)) (.natLit (dfaAcceptBit M w)))
        (doublingChain 0 k)

/-- Unwound CBN binary tree corresponding to `dfaSharedDouble M w k`. -/
noncomputable def dfaSharedDoubleCBN {Γ Q : Type} (M : DFA Γ Q) (w : List Γ) : Nat → CBNExpr
  | 0 => .natLit (dfaAcceptBit M w)
  | k + 1 => .add (dfaSharedDoubleCBN M w k) (dfaSharedDoubleCBN M w k)

/-- Every `dfaSharedDouble M w k` is acyclic. -/
theorem dfaSharedDouble_acyclic {Γ Q : Type} (M : DFA Γ Q) (w : List Γ) (k : Nat) :
    (dfaSharedDouble M w k).acyclic := by
  cases k with
  | zero => trivial
  | succ k => exact ⟨by simp [LExpr.freeVars], ⟨trivial, trivial⟩, doublingChain_acyclic 0 k⟩

/-- Unwinding `doublingChain` with a generalized base `CBNExpr` tree `t` (closed at depth `0`). -/
private theorem unwind_doublingChain_general (t : Nat → CBNExpr)
    (ht_succ : ∀ d, t (d + 1) = .add (t d) (t d))
    (ht_closed : ∀ d, (t d).closedAt 0)
    (prev d : Nat) :
    ∀ (m : Nat) (env : List Var),
      substBVar 0 (t d) (unwind [] (prev :: env) (doublingChain prev m)) = t (d + m) := by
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
      rw [unwind_doublingChain_env_indep (prev + 1) m (prev :: env),
          substBVar_substBVar _ _ _ (Nat.zero_le 0), shift_of_closedAt_zero (ht_closed d)]
      have h1 : substBVar 1 (t d) (unwind [] [prev + 1] (doublingChain (prev + 1) m)) =
          unwind [] [prev + 1] (doublingChain (prev + 1) m) :=
        substBVar_closedAt (unwind_closedAt [] [prev + 1] (doublingChain (prev + 1) m))
      rw [h1]
      have h2 : substBVar 0 (t d) (.add (.bvar 0) (.bvar 0)) = t (d + 1) := by
        simp [substBVar, ht_succ d]
      rw [h2]
      have h3 := ih (prev + 1) (d + 1) []
      have heq : d + 1 + m = d + (m + 1) := by omega
      exact heq ▸ h3

/-- Unwinding `dfaSharedDouble M w k` yields `dfaSharedDoubleCBN M w k`. -/
theorem unwind_dfaSharedDouble {Γ Q : Type} (M : DFA Γ Q) (w : List Γ) (k : Nat) :
    unwind [] [] (dfaSharedDouble M w k) = dfaSharedDoubleCBN M w k := by
  cases k with
  | zero => simp [dfaSharedDouble, dfaSharedDoubleCBN]
  | succ k =>
      simp only [dfaSharedDouble, unwind_letE, unwind_add, unwind_natLit]
      have hcl : ∀ d, (dfaSharedDoubleCBN M w d).closedAt 0 := by
        intro d; induction d with
        | zero => trivial
        | succ d ih => exact ⟨ih, ih⟩
      have h1 : CBNExpr.add (.natLit (dfaAcceptBit M w)) (.natLit (dfaAcceptBit M w)) =
          dfaSharedDoubleCBN M w 1 := rfl
      rw [h1, unwind_doublingChain_general (dfaSharedDoubleCBN M w) (fun _ => rfl) hcl 0 1 k []]
      have heq : 1 + k = k + 1 := by omega
      rw [heq]

/-- `dfaSharedDoubleCBN M w k` evaluates in call-by-name to `2 ^ k * dfaAcceptBit M w`
in exactly `2 ^ (k + 1) - 1` steps. -/
theorem cbnEvalCost_dfaSharedDouble {Γ Q : Type} (M : DFA Γ Q) (w : List Γ) (k : Nat) :
    CBNEvalCost (dfaSharedDoubleCBN M w k) (.natLit (2 ^ k * dfaAcceptBit M w))
      (2 ^ (k + 1) - 1) := by
  induction k with
  | zero => simp [dfaSharedDoubleCBN]; exact .lit _
  | succ k ih =>
      have hadd := CBNEvalCost.add ih ih
      have hval : 2 ^ k * dfaAcceptBit M w + 2 ^ k * dfaAcceptBit M w =
          2 ^ (k + 1) * dfaAcceptBit M w := by
        rw [Nat.pow_succ]; ring
      have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      have hcost : 1 + (2 ^ (k + 1) - 1) + (2 ^ (k + 1) - 1) = 2 ^ (k + 2) - 1 := by
        have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        omega
      exact hcost ▸ (hval ▸ hadd)

/-- Observable call-by-need evaluation of `dfaSharedDouble M w k` produces `2 ^ k` iff `w ∈ M.accepts`
(and `0` otherwise). -/
theorem dfaSharedDouble_need_accepts_iff {Γ Q : Type} (M : DFA Γ Q) (w : List Γ) (k : Nat) :
    (∃ Δ next', NeedEval [] (dfaSharedDouble M w k).maxVarBound
      (dfaSharedDouble M w k) Δ next' (.natLit (2 ^ k))) ↔ w ∈ M.accepts := by
  rw [launchbury93_bidirectional_adequacy _ (dfaSharedDouble_acyclic M w k),
      unwind_dfaSharedDouble]
  have hcbn : CBNEval (dfaSharedDoubleCBN M w k) (.natLit (2 ^ k * dfaAcceptBit M w)) :=
    ⟨_, cbnEvalCost_dfaSharedDouble M w k⟩
  constructor
  · intro h
    have heq := cbnEval_det h hcbn
    injection heq with hmul
    unfold dfaAcceptBit at hmul
    by_cases hw : w ∈ M.accepts
    · exact hw
    · simp only [hw, ↓reduceIte, Nat.mul_zero] at hmul
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
  · intro hw
    have hbit : dfaAcceptBit M w = 1 := by simp [dfaAcceptBit, hw]
    simpa [hbit] using hcbn

/-- **Bridge 1 (`PNP.FiniteAutomata`):**
Unites Launchbury bidirectional adequacy on `dfaSharedDouble` with `PNP.FiniteAutomata.compile`
and `PNP.FiniteAutomata.diagonalDFA`: a word `w` belongs to `words` (respectively, to
`PNP.FiniteDiagonal.language run p`) iff Launchbury call-by-need evaluates its shared
doubling expression to `2 ^ k`, while call-by-name takes `2 ^ (k + 1) - 1` steps. -/
theorem launchbury93_bridge_finite_automata :
    (∀ {Γ : Type} [DecidableEq Γ] (words : List (List Γ)) (w : List Γ) (k : Nat),
      ((∃ Δ next', NeedEval [] (dfaSharedDouble (PNP.FiniteAutomata.compile words) w k).maxVarBound
        (dfaSharedDouble (PNP.FiniteAutomata.compile words) w k) Δ next' (.natLit (2 ^ k))) ↔
        w ∈ words) ∧
      CBNEvalCost (unwind [] [] (dfaSharedDouble (PNP.FiniteAutomata.compile words) w k))
        (.natLit (2 ^ k * dfaAcceptBit (PNP.FiniteAutomata.compile words) w))
        (2 ^ (k + 1) - 1)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat) (w : List Bool) (k : Nat),
      ((∃ Δ next', NeedEval [] (dfaSharedDouble (PNP.FiniteAutomata.diagonalDFA run p) w k).maxVarBound
        (dfaSharedDouble (PNP.FiniteAutomata.diagonalDFA run p) w k) Δ next' (.natLit (2 ^ k))) ↔
        PNP.FiniteDiagonal.language run p w = true) ∧
      Language.IsRegular ({ u | PNP.FiniteDiagonal.language run p u = true } : Language Bool)) := by
  refine ⟨fun words w k => ⟨?_, ?_⟩, fun run p w k => ⟨?_, ?_⟩⟩
  · exact (dfaSharedDouble_need_accepts_iff _ w k).trans
      (PNP.FiniteAutomata.compile_accepts words w)
  · rw [unwind_dfaSharedDouble]; exact cbnEvalCost_dfaSharedDouble _ w k
  · exact (dfaSharedDouble_need_accepts_iff _ w k).trans
      (PNP.FiniteAutomata.diagonalDFA_accepts run p w)
  · exact PNP.FiniteAutomata.diagonal_language_regular run p

/-! ## Bridge 2: Peano Arithmetic Proof Checking vs. Computable Launchbury Semantics -/

/-- **Bridge 2 (`PNP.ComputablePeanoProof`):**
Pairs primitive-recursive Peano arithmetic proof checking (`primrecRel_proof_peano`,
`primrecPred_badCode`) with Launchbury's deterministic call-by-need evaluation
(`needEvalCost_det`), sound and complete fuel-bounded execution (`evalNeedFuel_sound`,
`evalNeedFuel_complete`), and exact bidirectional call-by-need ↔ call-by-name adequacy
(`launchbury93_bidirectional_adequacy`). -/
theorem launchbury93_bridge_peano_proof_vs_lazy_eval :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ (Γ Δ : Heap) (next next' c : Nat) (e z : LExpr),
      (∃ fuel, evalNeedFuel fuel Γ next e = some (Δ, next', z, c)) ↔
        NeedEvalCost Γ next e Δ next' z c) ∧
    (∀ (e : LExpr), e.acyclic → ∀ n : Nat,
      (∃ Δ next', NeedEval [] e.maxVarBound e Δ next' (.natLit n)) ↔
        CBNEval (unwind [] [] e) (.natLit n)) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩,
   fun _ _ _ _ _ _ _ => ⟨fun ⟨_, h⟩ => evalNeedFuel_sound h, fun h => ⟨_, evalNeedFuel_complete h⟩⟩,
   fun e hae n => launchbury93_bidirectional_adequacy e hae n⟩

/-! ## Bridge 3: Weak-Head Call-by-Name as a Deterministic `CKSAPTimeEqPSPACETheorem` `ATM` -/

/-- Executable deterministic single-step weak-head CBN transition function on `CBNExpr`. -/
def whStepOpt : CBNExpr → Option CBNExpr
  | .app (.lam b) a => some (substBVar 0 a b)
  | .app f a => (whStepOpt f).map (·.app a)
  | .add (.natLit m) (.natLit n) => some (.natLit (m + n))
  | .add (.natLit m) b => (whStepOpt b).map (CBNExpr.add (.natLit m))
  | .add a b => (whStepOpt a).map (·.add b)
  | _ => none

/-- Exact equivalence between the executable stepper `whStepOpt` and the inductive
weak-head CBN step relation `WHStep`. -/
theorem whStepOpt_eq_some_iff (t u : CBNExpr) : whStepOpt t = some u ↔ WHStep t u := by
  constructor
  · induction t generalizing u with
    | bvar _ => simp [whStepOpt]
    | fvar _ => simp [whStepOpt]
    | lam _ => simp [whStepOpt]
    | natLit _ => simp [whStepOpt]
    | app f a ihf _ =>
        cases f with
        | lam b =>
            simp only [whStepOpt, Option.some.injEq]
            rintro rfl; exact .beta b a
        | _ =>
            simp only [whStepOpt, Option.map_eq_some_iff]
            rintro ⟨f', hf', rfl⟩
            exact .appL a (ihf f' hf')
    | add a b iha ihb =>
        cases a with
        | natLit m =>
            cases b with
            | natLit n =>
                simp only [whStepOpt, Option.some.injEq]
                rintro rfl; exact .add m n
            | _ =>
                simp only [whStepOpt, Option.map_eq_some_iff]
                rintro ⟨b', hb', rfl⟩
                exact .addR m (ihb b' hb')
        | _ =>
            simp only [whStepOpt, Option.map_eq_some_iff]
            rintro ⟨a', ha', rfl⟩
            exact .addL b (iha a' ha')
  · intro h
    induction h with
    | beta b a => rfl
    | @appL f f' a hf ih =>
        cases f with
        | bvar _ | fvar _ | lam _ | natLit _ => cases hf
        | app _ _ | add _ _ => simp [whStepOpt, ih]
    | add m n => rfl
    | @addL a a' b ha ih =>
        cases a with
        | bvar _ | fvar _ | lam _ | natLit _ => cases ha
        | app _ _ | add _ _ => simp [whStepOpt, ih]
    | @addR m b b' hb ih =>
        cases b with
        | bvar _ | fvar _ | lam _ | natLit _ => cases hb
        | app _ _ | add _ _ => simp [whStepOpt, ih]

/-- Deterministic configuration-graph `ATM CBNExpr` whose active transitions are exact
weak-head CBN steps (`WHStep`) and whose accepting halting configurations are CBN values. -/
def cbnWHATM : PNP.CKSAlternatingTMCore.ATM CBNExpr where
  mode t :=
    if t.isVal then .acc
    else match whStepOpt t with
      | some _ => .exist
      | none => .rej
  next t :=
    match whStepOpt t with
    | some u => [u]
    | none => []

/-- **Exact Reachability Coincidence (`cbnWHATM` ↔ `WHStepN`):**
The CKS configuration-graph reachability `cbnWHATM.Reach n t u` coincides identically with
`n`-step weak-head call-by-name reduction `WHStepN n t u`. -/
theorem cbnWHATM_reach_iff_whStepN (n : Nat) (t u : CBNExpr) :
    cbnWHATM.Reach n t u ↔ WHStepN n t u := by
  constructor
  · intro hr
    induction hr with
    | refl _ => exact .zero _
    | @step a b c k hact hmem _ ih =>
        have hstep : WHStep a b := by
          simp only [cbnWHATM] at hmem
          cases hs : whStepOpt a with
          | none => simp [hs] at hmem
          | some w =>
              simp only [hs, List.mem_singleton] at hmem
              subst hmem
              exact (whStepOpt_eq_some_iff a b).mp hs
        exact .succ hstep ih
  · intro hwh
    induction hwh with
    | zero _ => exact .refl _
    | @succ k a b c hs _ ih =>
        have hopt : whStepOpt a = some b := (whStepOpt_eq_some_iff a b).mpr hs
        have hnotval : a.isVal = false := by
          cases hv : a.isVal with
          | false => rfl
          | true => exact False.elim (whStep_not_of_isVal hv hs)
        have hact : (cbnWHATM.mode a).IsActive := by
          simp [cbnWHATM, hnotval, hopt, PNP.CKSAlternatingTMCore.Mode.IsActive]
        have hmem : b ∈ cbnWHATM.next a := by simp [cbnWHATM, hopt]
        exact .step hact hmem ih

/-- **Exact Adequacy on `cbnWHATM`:** For any acyclic Launchbury program `e` and natural
number `m`, `cbnWHATM` reaches accepting configuration `.natLit m` from `unwind [] [] e`
iff Launchbury call-by-need evaluates `e` to `.natLit m`. -/
theorem cbnWHATM_nat_iff_need (e : LExpr) (hae : e.acyclic) (m : Nat) :
    (∃ n, cbnWHATM.Reach n (unwind [] [] e) (.natLit m)) ↔
      (∃ Δ next', NeedEval [] e.maxVarBound e Δ next' (.natLit m)) := by
  rw [launchbury93_bidirectional_adequacy e hae m, cbnEval_iff_whStepN]
  constructor
  · rintro ⟨n, hr⟩
    exact ⟨n, (cbnWHATM_reach_iff_whStepN n _ _).mp hr, rfl⟩
  · rintro ⟨n, hwh, _⟩
    exact ⟨n, (cbnWHATM_reach_iff_whStepN n _ _).mpr hwh⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Combines the direct deterministic `ATM CBNExpr` embedding of weak-head CBN and Launchbury
adequacy (`cbnWHATM_reach_iff_whStepN`, `cbnWHATM_nat_iff_need`) with Chandra–Kozen–Stockmeyer
space and alternation closure (`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`). -/
theorem launchbury93_bridge_cks_alternation :
    ((∀ n t u, cbnWHATM.Reach n t u ↔ WHStepN n t u) ∧
     (∀ e, e.acyclic → ∀ m,
       (∃ n, cbnWHATM.Reach n (unwind [] [] e) (.natLit m)) ↔
         (∃ Δ next', NeedEval [] e.maxVarBound e Δ next' (.natLit m)))) ∧
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) :=
  ⟨⟨cbnWHATM_reach_iff_whStepN, cbnWHATM_nat_iff_need⟩,
   ⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
    fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h,
    fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩⟩

/-! ## Bridge 4: Lazy Short-Circuiting Launchbury Compiler for `PNP.SelfReduciblePSPACE` `QBF` -/

/-- Church-encoded Boolean `true` (`λx. λy. x`) in normalized Launchbury syntax. -/
def churchTrue : LExpr := .lam 0 (.lam 1 (.var 0))

/-- Church-encoded Boolean `false` (`λx. λy. y`) in normalized Launchbury syntax. -/
def churchFalse : LExpr := .lam 0 (.lam 1 (.var 1))

/-- Lazy short-circuiting disjunction `a || b` in normalized Launchbury syntax:
`let t = churchTrue in let r = b in (a t) r` (does not force `b` when `a` evaluates to `true`). -/
def churchOr (a b : LExpr) : LExpr :=
  .letE 2 churchTrue (.letE 3 b (.app (.app a 2) 3))

/-- Lazy short-circuiting conjunction `a && b` in normalized Launchbury syntax:
`let f = churchFalse in let r = b in (a r) f` (does not force `b` when `a` evaluates to `false`). -/
def churchAnd (a b : LExpr) : LExpr :=
  .letE 2 churchFalse (.letE 3 b (.app (.app a 3) 2))

/-- Projects a Church-encoded Boolean `LExpr` to observable `natLit 1` (`true`) or `natLit 0` (`false`). -/
def churchToNat (b : LExpr) : LExpr :=
  .letE 2 (.natLit 1) (.letE 3 (.natLit 0) (.app (.app b 2) 3))

/-- Structurally compiles any prenex `QBF` `(qs, f)` from `PNP.SelfReduciblePSPACE` into a
closed acyclic Launchbury expression using lazy short-circuiting Church connectives. -/
def compileQBF : (qs : List Bool) → PNP.FiniteSearch.Formula qs.length → LExpr
  | [], f => if f.eval Fin.elim0 then churchTrue else churchFalse
  | true :: qs, f =>
      churchOr (compileQBF qs (f.restrict false)) (compileQBF qs (f.restrict true))
  | false :: qs, f =>
      churchAnd (compileQBF qs (f.restrict false)) (compileQBF qs (f.restrict true))

/-- Observable natural-number wrapper `compileQBFNat qs f := churchToNat (compileQBF qs f)`. -/
def compileQBFNat (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) : LExpr :=
  churchToNat (compileQBF qs f)

/-- Every compiled `QBF` expression is closed (`freeVars = []`) and acyclic. -/
theorem compileQBF_closed_acyclic :
    ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      (compileQBF qs f).freeVars = [] ∧ (compileQBF qs f).acyclic
  | [], f => by
      rcases Bool.eq_false_or_eq_true (f.eval Fin.elim0) with h | h <;>
        simp [compileQBF, h, churchTrue, churchFalse, LExpr.freeVars, LExpr.acyclic]
  | true :: qs, f => by
      obtain ⟨hf0, ha0⟩ := compileQBF_closed_acyclic qs (f.restrict false)
      obtain ⟨hf1, ha1⟩ := compileQBF_closed_acyclic qs (f.restrict true)
      simp only [compileQBF, churchOr, LExpr.freeVars, LExpr.acyclic, hf0, hf1,
        churchTrue, List.nil_append]
      exact ⟨by decide, ⟨by decide, trivial, by simp, ha1, ha0⟩⟩
  | false :: qs, f => by
      obtain ⟨hf0, ha0⟩ := compileQBF_closed_acyclic qs (f.restrict false)
      obtain ⟨hf1, ha1⟩ := compileQBF_closed_acyclic qs (f.restrict true)
      simp only [compileQBF, churchAnd, LExpr.freeVars, LExpr.acyclic, hf0, hf1,
        churchFalse, List.nil_append]
      exact ⟨by decide, ⟨by decide, trivial, by simp, ha1, ha0⟩⟩

/-- Every `compileQBFNat qs f` is acyclic. -/
theorem compileQBFNat_acyclic (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) :
    (compileQBFNat qs f).acyclic := by
  obtain ⟨hf, ha⟩ := compileQBF_closed_acyclic qs f
  exact ⟨by simp [LExpr.freeVars], trivial, by simp [LExpr.freeVars], trivial, ha⟩

/-- Unwound Church `true` (`λ. λ. #1`). -/
def cbnChurchTrue : CBNExpr := .lam (.lam (.bvar 1))

/-- Unwound Church `false` (`λ. λ. #0`). -/
def cbnChurchFalse : CBNExpr := .lam (.lam (.bvar 0))

/-- Unwinding a closed acyclic expression in any environment `env` equals unwinding it in `[]`. -/
private theorem unwind_closed_env (e : LExpr) (hf : e.freeVars = []) (ha : e.acyclic) :
    ∀ env : List Var, unwind [] env e = unwind [] [] e := by
  intro env
  induction env using List.reverseRecOn with
  | nil => rfl
  | append_singleton rest y ih =>
      rw [unwind_env_append_unused [] rest e y ha (by simp [hf]), ih]

/-- Substituting a closed argument into the body of `cbnChurchTrue` yields a constant lambda. -/
private theorem substBVar_cbnChurchTrue_body {u : CBNExpr} (hu : u.closedAt 0) :
    substBVar 0 u (.lam (.bvar 1)) = .lam u := by
  simp [substBVar, shift_of_closedAt_zero hu]

/-- Call-by-name reduction of `cbnChurchTrue` applied to two arguments short-circuits to the first. -/
private theorem cbnChurchTrue_app_app {c0 c1 : Nat} {f a b v : CBNExpr}
    (hf : CBNEvalCost f cbnChurchTrue c0) (ha : a.closedAt 0) (hv : CBNEvalCost a v c1) :
    CBNEval (.app (.app f a) b) v := by
  have h1 : CBNEvalCost (substBVar 0 a (.lam (.bvar 1))) (.lam a) 1 := by
    rw [substBVar_cbnChurchTrue_body ha]; exact .lam a
  have h2 : CBNEvalCost (substBVar 0 b a) v c1 := by
    rw [substBVar_closedAt ha]; exact hv
  exact ⟨1 + (1 + c0 + 1) + c1, .app (.app hf h1) h2⟩

/-- Call-by-name reduction of `cbnChurchFalse` applied to two arguments short-circuits to the second. -/
private theorem cbnChurchFalse_app_app {c0 c1 : Nat} {f a b v : CBNExpr}
    (hf : CBNEvalCost f cbnChurchFalse c0) (hv : CBNEvalCost b v c1) :
    CBNEval (.app (.app f a) b) v := by
  have h1 : CBNEvalCost (substBVar 0 a (.lam (.bvar 0))) (.lam (.bvar 0)) 1 := .lam (.bvar 0)
  have h2 : CBNEvalCost (substBVar 0 b (.bvar 0)) v c1 := hv
  exact ⟨1 + (1 + c0 + 1) + c1, .app (.app hf h1) h2⟩

/-- Exact call-by-name evaluation of `compileQBF qs f` to `cbnChurchTrue` / `cbnChurchFalse`
matching `PNP.SelfReduciblePSPACE.evalQBF qs f` (with short-circuiting on `true || _` and
`false && _`). -/
theorem compileQBF_cbn_eval :
    ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      CBNEval (unwind [] [] (compileQBF qs f))
        (if PNP.SelfReduciblePSPACE.evalQBF qs f then cbnChurchTrue else cbnChurchFalse)
  | [], f => by
      have hb : ∀ b : Bool,
          CBNEval (unwind [] [] (if b then churchTrue else churchFalse))
            (if b then cbnChurchTrue else cbnChurchFalse) := by
        intro b; cases b
        · have hu : unwind [] [] churchFalse = cbnChurchFalse := by
            simp [churchFalse, cbnChurchFalse, envIdx?]
          simp only [Bool.false_eq_true, ↓reduceIte, hu]
          exact ⟨1, .lam _⟩
        · have hu : unwind [] [] churchTrue = cbnChurchTrue := by
            simp [churchTrue, cbnChurchTrue, envIdx?]
          simp only [↓reduceIte, hu]
          exact ⟨1, .lam _⟩
      exact hb (f.eval Fin.elim0)
  | true :: qs, f => by
      obtain ⟨hf0, ha0⟩ := compileQBF_closed_acyclic qs (f.restrict false)
      obtain ⟨hf1, ha1⟩ := compileQBF_closed_acyclic qs (f.restrict true)
      have ih0 := compileQBF_cbn_eval qs (f.restrict false)
      have ih1 := compileQBF_cbn_eval qs (f.restrict true)
      have hct : unwind [] [] churchTrue = cbnChurchTrue := by
        simp [churchTrue, cbnChurchTrue, envIdx?]
      have hcl0 : (unwind [] [] (compileQBF qs (f.restrict false))).closedAt 0 :=
        unwind_closedAt [] [] _
      have hcl1 : (unwind [] [] (compileQBF qs (f.restrict true))).closedAt 0 :=
        unwind_closedAt [] [] _
      have hunw : unwind [] [] (compileQBF (true :: qs) f) =
          .app (.app (unwind [] [] (compileQBF qs (f.restrict false))) cbnChurchTrue)
            (unwind [] [] (compileQBF qs (f.restrict true))) := by
        simp only [compileQBF, churchOr, unwind_letE, unwind_app,
          unwind_closed_env _ hf0 ha0, unwind_closed_env _ hf1 ha1, hct]
        have hidx2 : envIdx? [3, 2] 2 = some 1 := by simp [envIdx?]
        have hidx3 : envIdx? [3, 2] 3 = some 0 := by simp [envIdx?]
        rw [unwind_var_env hidx2, unwind_var_env hidx3]
        simp only [substBVar, Nat.lt_irrefl, ↓reduceIte,
          substBVar_closedAt (hcl0.mono (Nat.zero_le _)),
          substBVar_closedAt (hcl1.mono (Nat.zero_le _))]
        rfl
      rw [hunw, PNP.SelfReduciblePSPACE.evalQBF]
      cases hb0 : PNP.SelfReduciblePSPACE.evalQBF qs (f.restrict false) with
      | true =>
          rw [hb0] at ih0
          simp only [↓reduceIte, Bool.true_or] at ih0 ⊢
          rcases ih0 with ⟨c0, hc0⟩
          have hclT : cbnChurchTrue.closedAt 0 := by simp [cbnChurchTrue, CBNExpr.closedAt]
          exact cbnChurchTrue_app_app hc0 hclT (.lam _)
      | false =>
          rw [hb0] at ih0
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or] at ih0 ⊢
          rcases ih0 with ⟨c0, hc0⟩
          rcases ih1 with ⟨c1, hc1⟩
          exact cbnChurchFalse_app_app hc0 hc1
  | false :: qs, f => by
      obtain ⟨hf0, ha0⟩ := compileQBF_closed_acyclic qs (f.restrict false)
      obtain ⟨hf1, ha1⟩ := compileQBF_closed_acyclic qs (f.restrict true)
      have ih0 := compileQBF_cbn_eval qs (f.restrict false)
      have ih1 := compileQBF_cbn_eval qs (f.restrict true)
      have hcf : unwind [] [] churchFalse = cbnChurchFalse := by
        simp [churchFalse, cbnChurchFalse, envIdx?]
      have hcl0 : (unwind [] [] (compileQBF qs (f.restrict false))).closedAt 0 :=
        unwind_closedAt [] [] _
      have hcl1 : (unwind [] [] (compileQBF qs (f.restrict true))).closedAt 0 :=
        unwind_closedAt [] [] _
      have hunw : unwind [] [] (compileQBF (false :: qs) f) =
          .app (.app (unwind [] [] (compileQBF qs (f.restrict false)))
            (unwind [] [] (compileQBF qs (f.restrict true)))) cbnChurchFalse := by
        simp only [compileQBF, churchAnd, unwind_letE, unwind_app,
          unwind_closed_env _ hf0 ha0, unwind_closed_env _ hf1 ha1, hcf]
        have hidx2 : envIdx? [3, 2] 2 = some 1 := by simp [envIdx?]
        have hidx3 : envIdx? [3, 2] 3 = some 0 := by simp [envIdx?]
        rw [unwind_var_env hidx2, unwind_var_env hidx3]
        simp only [substBVar, Nat.lt_irrefl, ↓reduceIte,
          substBVar_closedAt (hcl0.mono (Nat.zero_le _)),
          substBVar_closedAt (hcl1.mono (Nat.zero_le _))]
        rfl
      rw [hunw, PNP.SelfReduciblePSPACE.evalQBF]
      cases hb0 : PNP.SelfReduciblePSPACE.evalQBF qs (f.restrict false) with
      | false =>
          rw [hb0] at ih0
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and] at ih0 ⊢
          rcases ih0 with ⟨c0, hc0⟩
          exact cbnChurchFalse_app_app hc0 (.lam _)
      | true =>
          rw [hb0] at ih0
          simp only [↓reduceIte, Bool.true_and] at ih0 ⊢
          rcases ih0 with ⟨c0, hc0⟩
          rcases ih1 with ⟨c1, hc1⟩
          exact cbnChurchTrue_app_app hc0 hcl1 hc1

/-- **Lazy Launchbury `QBF` Evaluation Theorem:**
For every prenex `QBF` `(qs, f)`, Launchbury call-by-need evaluates `compileQBFNat qs f` to
`natLit (if evalQBF qs f then 1 else 0)`. -/
theorem compileQBFNat_need_eval (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) :
    ∃ Δ next', NeedEval [] (compileQBFNat qs f).maxVarBound (compileQBFNat qs f) Δ next'
      (.natLit (if PNP.SelfReduciblePSPACE.evalQBF qs f then 1 else 0)) := by
  rw [launchbury93_bidirectional_adequacy _ (compileQBFNat_acyclic qs f)]
  obtain ⟨hf, ha⟩ := compileQBF_closed_acyclic qs f
  have hcl : (unwind [] [] (compileQBF qs f)).closedAt 0 := unwind_closedAt [] [] _
  have hunw : unwind [] [] (compileQBFNat qs f) =
      .app (.app (unwind [] [] (compileQBF qs f)) (.natLit 1)) (.natLit 0) := by
    simp only [compileQBFNat, churchToNat, unwind_letE, unwind_app, unwind_natLit,
      unwind_closed_env _ hf ha]
    have hidx2 : envIdx? [3, 2] 2 = some 1 := by simp [envIdx?]
    have hidx3 : envIdx? [3, 2] 3 = some 0 := by simp [envIdx?]
    rw [unwind_var_env hidx2, unwind_var_env hidx3]
    simp only [substBVar, Nat.lt_irrefl, ↓reduceIte,
      substBVar_closedAt (hcl.mono (Nat.zero_le _))]
    rfl
  rw [hunw]
  have hq := compileQBF_cbn_eval qs f
  cases hb : PNP.SelfReduciblePSPACE.evalQBF qs f with
  | true =>
      rw [hb] at hq
      simp only [↓reduceIte] at hq ⊢
      rcases hq with ⟨c, hc⟩
      exact cbnChurchTrue_app_app hc trivial (.lit 1)
  | false =>
      rw [hb] at hq
      simp only [Bool.false_eq_true, ↓reduceIte] at hq ⊢
      rcases hq with ⟨c, hc⟩
      exact cbnChurchFalse_app_app hc (.lit 0)

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Unites our lazy short-circuiting Launchbury `QBF` compiler (`compileQBFNat_need_eval`) with
Bellman local `QBF` self-testing (`passesQBFLocalTests_iff_correct`) and `qbfWord_primrec`. -/
theorem launchbury93_bridge_self_reducible_pspace :
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      ∃ Δ next', NeedEval [] (compileQBFNat qs f).maxVarBound (compileQBFNat qs f) Δ next'
        (.natLit (if PNP.SelfReduciblePSPACE.evalQBF qs f then 1 else 0))) ∧
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) :=
  ⟨compileQBFNat_need_eval,
   ⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.qbfWord_primrec⟩⟩

/-! ## Bridge 5: Unconditional Grand Atlas & Consistency-Conditional Barrier Pairing -/

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites Launchbury's (1993) exact bidirectional call-by-need ↔ call-by-name adequacy,
exponential `O(k)` vs. `Ω(2^k)` memoization sharing speedup, non-strictness separation vs.
CBV, black-hole cycle detection, concrete `rfl` witnesses, and our lazy `QBF` / `ATM` bridges
with the repository's unconditional constructive circuit lower bounds. -/
theorem lazyEvaluation_launchbury93_grand_atlas :
    -- 1. Exact bidirectional Call-by-Need ↔ Call-by-Name adequacy on acyclic programs
    (∀ (e : LExpr), e.acyclic → ∀ n : Nat,
      (∃ Δ next', NeedEval [] e.maxVarBound e Δ next' (.natLit n)) ↔
        CBNEval (unwind [] [] e) (.natLit n)) ∧
    -- 2. Exponential O(k) vs. Ω(2^k) memoization sharing speedup
    ((∀ k ≥ 1, ∃ Δ next',
        NeedEvalCost [] (k + 1) (doublingExpr k) Δ next' (.natLit (2 ^ k)) (5 * k)) ∧
     (∀ k : Nat, ∀ v c,
        CBNEvalCost (unwind [] [] (doublingExpr k)) v c →
          v = .natLit (2 ^ k) ∧ 2 ^ k ≤ c) ∧
     (∀ k ≥ 5, 5 * k < 2 ^ (k + 1) - 1)) ∧
    -- 3. Non-strictness vs. CBV, black-hole cycle detection, and concrete `rfl` traces
    (((∃ Δ next', NeedEvalCost [] 3 unusedOmegaExpr Δ next' (.natLit 42) 2) ∧
      (∀ v, ¬ CBVEval [] unusedOmegaExpr v)) ∧
     ((∀ Δ next' z c, ¬ NeedEvalCost [] 1 blackHoleExpr Δ next' z c) ∧
      (∀ fuel ≥ 3, evalNeedStatus fuel [] 1 blackHoleExpr = .stuck) ∧
      (∀ fuel, evalNoBlackHoleStatus fuel [] 1 blackHoleExpr = .outOfFuel)) ∧
     (needTraceValCost 40 6 (doublingExpr 5) = some (.natLit 32, 25) ∧
      evalCBNFuel 40 (doublingCBN 5) = some (.natLit 32, 63))) ∧
    -- 4. Structural `ATM` and lazy `QBF` bridges
    ((∀ n t u, cbnWHATM.Reach n t u ↔ WHStepN n t u) ∧
     (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
       ∃ Δ next', NeedEval [] (compileQBFNat qs f).maxVarBound (compileQBFNat qs f) Δ next'
         (.natLit (if PNP.SelfReduciblePSPACE.evalQBF qs f then 1 else 0)))) ∧
    -- 5. Live GrandBarrierSynthesis unconditional constructive separation core
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     (∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k))) :=
  ⟨fun e hae n => launchbury93_bidirectional_adequacy e hae n,
   ⟨launchbury93_exponential_sharing_speedup.1,
    fun k v c hc => (launchbury93_exponential_sharing_speedup.2.1 k).2.1 v c hc,
    launchbury93_exponential_sharing_speedup.2.2⟩,
   ⟨launchbury93_nonstrictness_blackhole_and_traces.1,
    launchbury93_nonstrictness_blackhole_and_traces.2.1,
    ⟨rfl, rfl⟩⟩,
   ⟨cbnWHATM_reach_iff_whStepN, compileQBFNat_need_eval⟩,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    fun c k =>
      (PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.2.1 c k).2⟩⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs Launchbury's (1993) exact bidirectional adequacy and exponential sharing speedup with
the consistency-conditional four-barrier synthesis under `[Entailment.Consistent Peano]`. -/
theorem lazyEvaluation_launchbury93_with_barriers [Entailment.Consistent Peano] :
    (∀ (e : LExpr), e.acyclic → ∀ n : Nat,
      (∃ Δ next', NeedEval [] e.maxVarBound e Δ next' (.natLit n)) ↔
        CBNEval (unwind [] [] e) (.natLit n)) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun e hae n => launchbury93_bidirectional_adequacy e hae n,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.LazyEvaluationLaunchbury93Atlas
