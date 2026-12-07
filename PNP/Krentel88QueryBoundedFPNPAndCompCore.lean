/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import PNP.ClockedAlternationCookLevin
import PNP.Krentel88OptPAndMetricRedCore

/-!
# Krentel (1988) Query-Bounded `FP^{NP[q(n)]}`, Exact `OptP[z]` Equivalence, and Metric Completeness

This module formalizes Flagship Theorems 1 and 2 of Mark W. Krentel, *"The complexity of
optimization problems"*, *Journal of Computer and System Sciences* **36**(3):490–509 (June 1988),
`doi:10.1016/0022-0000(88)90039-6`, directly over the concrete `CorePolyTimeFn` / `OptPMachine`
foundation of `PNP.Krentel88OptPAndMetricRedCore`.

## Main Contents

1. **Concrete Adaptive Oracle Trees and `FP^{NP[q(n)]}` (`Section 1`):**
   - Executable binary arithmetic incrementer `incBin`, `core_incBin`, binary length
     `core_natToBin_length`, and logarithmic unary budget `core_unary_log2`.
   - Concrete executable adaptive decision trees `AdaptiveQueryTree Q` with `depth`, `eval`,
     `trace`, `evalAlong`, and finite leaf set `leafValues` (`card_leafValues_le_two_pow`).
   - Concrete uniform polynomial-time adaptive `NP`-oracle machines `FPNPMachine` generating
     concrete trees of depth `q(|x|)`, defining `InFPNPBound`, `InFPNPConst`, `InFPNPLog`,
     `InFPNP`, with downward closure under metric reductions (`fpNPConst_downward_closed_metricRed`,
     `fpNPLog_downward_closed_metricRed`, `fpNP_downward_closed_metricRed`).
2. **Flagship Theorem 1 — Exact `OptP[z(n)]` ↔ `FP^{NP[z(n)]}` Characterization (`Section 2`):**
   - **(a) Exact Binary-Search Recovery (`optP_binarySearch_exact`, `optP_subset_fpNP_queries`):**
     Every `M : OptPMachine` with unary-poly-time output bound `z` is computed in exact `z(|x|)`
     adaptive threshold queries `"M.optMax x ≥ mid"` to an `InBM_NP` oracle (`optPThreshOracle M`).
   - **(b) Oracle-Answer-Vector Maximization (`lexMax_valid_trace_eq_true_trace`,
     `fpNP_subset_metricRed_optP`):** Every `FPNPMachine M` with query bound `q` metric-reduces
     to a concrete `OptP[q(n)]` machine whose valid witnesses certify all `1`-bits of a candidate
     answer vector, proving the lexicographically maximum valid answer vector equals the exact true
     oracle execution trace.
   - Exact two-sided characterizations `fpNPConst_iff_optPClosure_const`,
     `fpNPLog_iff_optPLogClosure`, and `fpNP_iff_optPPolyClosure`.
3. **Flagship Theorem 2 — Concrete `MAX-WEIGHT-SAT` Completeness, `MAX-CLAUSE-SAT`, and
   `MAX-CLIQUE` (`Section 3`):**
   - Concrete CNF syntax, evaluation, self-delimiting `CorePolyTimeFn` codec (`encodeCNF` /
     `decodeCNF`), and concrete `maxWeightSatWord`, `maxClauseSatWord`, and `maxCliqueWord`.
   - Direct `CorePolyTimeFn` Cook–Levin `BinaryMachine → CNF` tableau compiler (`bmTableauCNF`)
     with exact public witness-bit preservation on variables `0 .. m - 1`, proving
     `maxWeightSat_in_optP` and `maxWeightSat_optP_complete` (`≤ₘ`-completeness for `OptP`).
   - Concrete logarithmic membership proofs `maxClauseSat_in_optPLog` and `maxClique_in_optPLog`.
-/

set_option autoImplicit false

namespace PNP.Krentel88

open PNP.SATCertificate (Word initWindowCells classifyTrans acceptsState applyWindowOp windowStep)
open PNP.ClockedAlternationCookLevin (bmTabQ bmTabW bmSymOfIdx windowStep_iterate_spec
  evaluate_eq_some_true_iff_windowStep)
open PNP.HeytingRefutationLattice (pairWord unpairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord unpairWord_pairWord pairWord_inj
  fstWord_length_le sndWord_length_le isPairWord_iff isPairWord_pairWord)
open PNP.HeytingFPBinaryBridge
open PNP.PolyTimeTransducerBridge hiding Word

/-! ## Section 1: Binary Counters, Adaptive Oracle Trees, and `FP^{NP[q(n)]}` -/

/-- Concrete executable adaptive oracle decision tree over query type `Q`, outputting `ℕ`. -/
inductive AdaptiveQueryTree (Q : Type*) where
  -- Terminal leaf outputting a natural number.
  | leaf : ℕ → AdaptiveQueryTree Q
  -- Adaptive query node: asks `q`, takes left branch on `false`, right branch on `true`.
  | query : Q → AdaptiveQueryTree Q → AdaptiveQueryTree Q → AdaptiveQueryTree Q

/-- Query depth (maximum number of adaptive oracle queries along any root-to-leaf path). -/
def AdaptiveQueryTree.depth {Q : Type*} : AdaptiveQueryTree Q → ℕ
  | .leaf _ => 0
  | .query _ lo hi => 1 + max lo.depth hi.depth

/-- Evaluate an adaptive query tree against a Boolean oracle `O : Q → Bool`. -/
def AdaptiveQueryTree.eval {Q : Type*} (O : Q → Bool) : AdaptiveQueryTree Q → ℕ
  | .leaf v => v
  | .query q lo hi => if O q then hi.eval O else lo.eval O

/-- Record the exact MSB-first sequence of oracle answers along the execution path of `T` under `O`. -/
def AdaptiveQueryTree.trace {Q : Type*} (O : Q → Bool) : AdaptiveQueryTree Q → Word
  | .leaf _ => []
  | .query q lo hi =>
    let b := O q
    b :: if b then hi.trace O else lo.trace O

/-- Evaluate an adaptive query tree along an explicit answer vector `ans : Word` without calling
an oracle (defaulting to `false` if `ans` terminates early). -/
def AdaptiveQueryTree.evalAlong {Q : Type*} : AdaptiveQueryTree Q → Word → ℕ
  | .leaf v, _ => v
  | .query _ lo _, [] => lo.evalAlong []
  | .query _ lo hi, b :: bs => if b then hi.evalAlong bs else lo.evalAlong bs

/-- Finite set of all distinct leaf outputs appearing anywhere in an `AdaptiveQueryTree`. -/
def AdaptiveQueryTree.leafValues {Q : Type*} : AdaptiveQueryTree Q → Finset ℕ
  | .leaf v => {v}
  | .query _ lo hi => lo.leafValues ∪ hi.leafValues

/-- Length of `T.trace O` is bounded by `T.depth`. -/
theorem AdaptiveQueryTree.trace_length_le_depth {Q : Type*} (O : Q → Bool)
    (T : AdaptiveQueryTree Q) : (T.trace O).length ≤ T.depth := by
  induction T with
  | leaf _ => simp [trace, depth]
  | query q lo hi ihlo ihhi =>
    simp only [trace, depth, List.length_cons]
    cases O q <;> simp <;> omega

/-- Evaluating `T` along its own oracle trace `T.trace O` reproduces `T.eval O` identically. -/
theorem AdaptiveQueryTree.evalAlong_trace {Q : Type*} (O : Q → Bool) (T : AdaptiveQueryTree Q) :
    T.evalAlong (T.trace O) = T.eval O := by
  induction T with
  | leaf _ => rfl
  | query q lo hi ihlo ihhi =>
    simp only [trace, eval]
    cases hq : O q <;> simp [evalAlong, ihlo, ihhi]

/-- For every oracle `O`, `T.eval O` belongs to `T.leafValues`. -/
theorem AdaptiveQueryTree.eval_mem_leafValues {Q : Type*} (O : Q → Bool)
    (T : AdaptiveQueryTree Q) : T.eval O ∈ T.leafValues := by
  induction T with
  | leaf v => simp [eval, leafValues]
  | query q lo hi ihlo ihhi =>
    simp only [eval, leafValues, Finset.mem_union]
    cases O q
    · exact Or.inl ihlo
    · exact Or.inr ihhi

/-- For every answer sequence `ans`, `T.evalAlong ans` belongs to `T.leafValues`. -/
theorem AdaptiveQueryTree.evalAlong_mem_leafValues {Q : Type*} (T : AdaptiveQueryTree Q)
    (ans : Word) : T.evalAlong ans ∈ T.leafValues := by
  induction T generalizing ans with
  | leaf v => simp [evalAlong, leafValues]
  | query q lo hi ihlo ihhi =>
    cases ans with
    | nil =>
      simp only [evalAlong, leafValues, Finset.mem_union]
      exact Or.inl (ihlo [])
    | cons b bs =>
      simp only [evalAlong, leafValues, Finset.mem_union]
      cases b
      · exact Or.inl (ihlo bs)
      · exact Or.inr (ihhi bs)

/-- **Exact `2^k` Leaf-Cardinality Bound:** every adaptive query tree of depth `≤ k` has at most
`2 ^ k` distinct leaf values. -/
theorem AdaptiveQueryTree.card_leafValues_le_two_pow {Q : Type*} (T : AdaptiveQueryTree Q)
    {k : ℕ} (hk : T.depth ≤ k) : T.leafValues.card ≤ 2 ^ k := by
  induction T generalizing k with
  | leaf v =>
    simp only [leafValues, Finset.card_singleton]
    exact Nat.one_le_pow k 2 (by decide)
  | query q lo hi ihlo ihhi =>
    simp only [depth] at hk
    cases k with
    | zero => omega
    | succ k' =>
      have hlo : lo.depth ≤ k' := by omega
      have hhi : hi.depth ≤ k' := by omega
      calc (lo.leafValues ∪ hi.leafValues).card
          ≤ lo.leafValues.card + hi.leafValues.card := Finset.card_union_le _ _
        _ ≤ 2 ^ k' + 2 ^ k' := Nat.add_le_add (ihlo hlo) (ihhi hhi)
        _ = 2 ^ (k' + 1) := by rw [pow_succ']; ring

/-- Concrete uniform polynomial-time adaptive `NP`-oracle machine (`FPNPMachine`):
makes `qBound |x|` adaptive queries to a concrete `InBM_NP` oracle `oracle`, computing each next
query and the final `ℕ` output via `CorePolyTimeFn`. -/
structure FPNPMachine where
  -- Concrete `NP` oracle language.
  oracle : Word → Bool
  -- Proof that `oracle` lies in physical `BinaryMachine` `NP`.
  oracle_in_NP : UniversalMachineNKt.InBM_NP oracle
  -- Query-count bound `q(|x|)`.
  qBound : ℕ → ℕ
  -- Unary query budget is computable in `CorePolyTimeFn`.
  qBound_poly : CorePolyTimeFn (fun x => List.replicate (qBound x.length) true)
  -- Polynomial-time adaptive next-query generator taking `(x, answerPrefix)`.
  nextQuery : Word → Word → Word
  -- Next-query generator is computable in `CorePolyTimeFn`.
  nextQuery_poly : CorePolyTimeFn (fun p => nextQuery (fstWord p) (sndWord p))
  -- Polynomial-time final output function taking `(x, fullAnswerHistory)`.
  finish : Word → Word → ℕ
  -- Final output function is computable in `CorePolyTimeFn`.
  finish_poly : CorePolyTimeFn (fun p => natToBin (finish (fstWord p) (sndWord p)))

/-- Execute `t` adaptive oracle steps of `M` on input `x`, recording MSB-first answers. -/
def FPNPMachine.runTraceStep (M : FPNPMachine) (x : Word) : ℕ → Word
  | 0 => []
  | t + 1 =>
    let h := M.runTraceStep x t
    h ++ [M.oracle (M.nextQuery x h)]

/-- Full `q(|x|)`-bit adaptive oracle execution trace of `M` on input `x`. -/
def FPNPMachine.runTrace (M : FPNPMachine) (x : Word) : Word :=
  M.runTraceStep x (M.qBound x.length)

/-- Output `M.eval x := M.finish x (M.runTrace x)` of an `FPNPMachine` on input `x`. -/
def FPNPMachine.eval (M : FPNPMachine) (x : Word) : ℕ :=
  M.finish x (M.runTrace x)

/-- `M.runTraceStep x t` has exact length `t`. -/
@[simp] theorem FPNPMachine.runTraceStep_length (M : FPNPMachine) (x : Word) (t : ℕ) :
    (M.runTraceStep x t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [runTraceStep, ih]

/-- `M.runTrace x` has exact length `M.qBound x.length`. -/
@[simp] theorem FPNPMachine.runTrace_length (M : FPNPMachine) (x : Word) :
    (M.runTrace x).length = M.qBound x.length :=
  M.runTraceStep_length x (M.qBound x.length)

/-- Prefix coherence of `runTraceStep`: taking the first `i ≤ t` bits recovers `runTraceStep x i`. -/
theorem FPNPMachine.runTraceStep_take (M : FPNPMachine) (x : Word) {i t : ℕ} (hi : i ≤ t) :
    (M.runTraceStep x t).take i = M.runTraceStep x i := by
  induction t with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; rfl
  | succ t ih =>
    by_cases heq : i = t + 1
    · subst heq; simp
    · have hlt : i ≤ t := by omega
      simp only [runTraceStep]
      rw [List.take_append_of_le_length (by simp [hlt])]
      exact ih hlt

/-- Bit `i` of `M.runTraceStep x t` (`i < t`) is `M.oracle (M.nextQuery x (M.runTraceStep x i))`. -/
theorem FPNPMachine.runTraceStep_getElem (M : FPNPMachine) (x : Word) {i t : ℕ}
    (hi : i < t) :
    (M.runTraceStep x t).getD i false = M.oracle (M.nextQuery x (M.runTraceStep x i)) := by
  induction t with
  | zero => omega
  | succ t ih =>
    simp only [runTraceStep]
    by_cases heq : i = t
    · subst heq
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
      simp
    · have hlt : i < t := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hlt]),
        ← List.getD_eq_getElem?_getD]
      exact ih hlt

/-- Auxiliary builder unfolding an `FPNPMachine` into its concrete `AdaptiveQueryTree Word`. -/
def FPNPMachine.toTreeAux (M : FPNPMachine) (x : Word) (hist : Word) : ℕ → AdaptiveQueryTree Word
  | 0 => .leaf (M.finish x hist)
  | rem + 1 =>
    .query (M.nextQuery x hist)
      (M.toTreeAux x (hist ++ [false]) rem)
      (M.toTreeAux x (hist ++ [true]) rem)

/-- Concrete `AdaptiveQueryTree Word` generated by `M` on input `x`. -/
def FPNPMachine.toTree (M : FPNPMachine) (x : Word) : AdaptiveQueryTree Word :=
  M.toTreeAux x [] (M.qBound x.length)

/-- `M.toTreeAux x hist rem` has exact depth `rem`. -/
theorem FPNPMachine.toTreeAux_depth (M : FPNPMachine) (x hist : Word) (rem : ℕ) :
    (M.toTreeAux x hist rem).depth = rem := by
  induction rem generalizing hist with
  | zero => rfl
  | succ rem ih =>
    simp [toTreeAux, AdaptiveQueryTree.depth, ih]
    omega

/-- `M.toTree x` has exact depth `M.qBound x.length`. -/
theorem FPNPMachine.toTree_depth (M : FPNPMachine) (x : Word) :
    (M.toTree x).depth = M.qBound x.length :=
  M.toTreeAux_depth x [] (M.qBound x.length)

/-- Evaluating `M.toTreeAux x (M.runTraceStep x t) rem` under `M.oracle` equals
`M.finish x (M.runTraceStep x (t + rem))`. -/
theorem FPNPMachine.toTreeAux_eval (M : FPNPMachine) (x : Word) (t rem : ℕ) :
    (M.toTreeAux x (M.runTraceStep x t) rem).eval M.oracle =
      M.finish x (M.runTraceStep x (t + rem)) := by
  induction rem generalizing t with
  | zero => simp [toTreeAux, AdaptiveQueryTree.eval]
  | succ rem ih =>
    simp only [toTreeAux, AdaptiveQueryTree.eval]
    have hstep : M.runTraceStep x (t + 1) =
        M.runTraceStep x t ++ [M.oracle (M.nextQuery x (M.runTraceStep x t))] := rfl
    cases hq : M.oracle (M.nextQuery x (M.runTraceStep x t)) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : M.runTraceStep x t ++ [false] = M.runTraceStep x (t + 1) := by rw [hstep, hq]
      rw [h1, ih (t + 1), show t + 1 + rem = t + (rem + 1) by omega]
    | true =>
      simp only [↓reduceIte]
      have h1 : M.runTraceStep x t ++ [true] = M.runTraceStep x (t + 1) := by rw [hstep, hq]
      rw [h1, ih (t + 1), show t + 1 + rem = t + (rem + 1) by omega]

/-- Evaluating `M.toTree x` under `M.oracle` equals `M.eval x`. -/
theorem FPNPMachine.toTree_eval (M : FPNPMachine) (x : Word) :
    (M.toTree x).eval M.oracle = M.eval x := by
  simpa [toTree, eval, runTrace, runTraceStep] using M.toTreeAux_eval x 0 (M.qBound x.length)

/-- Every leaf value of `M.toTreeAux x hist rem` is `M.finish x (hist ++ suffix)` for some
`suffix` of length `rem`. -/
theorem FPNPMachine.toTreeAux_evalAlong (M : FPNPMachine) (x hist ans : Word) (rem : ℕ)
    (hlen : ans.length = rem) :
    (M.toTreeAux x hist rem).evalAlong ans = M.finish x (hist ++ ans) := by
  induction rem generalizing hist ans with
  | zero =>
    have ha : ans = [] := List.eq_nil_of_length_eq_zero hlen
    subst ha; simp [toTreeAux, AdaptiveQueryTree.evalAlong]
  | succ rem ih =>
    cases ans with
    | nil => simp at hlen
    | cons b bs =>
      have hbs : bs.length = rem := Nat.succ.inj hlen
      simp only [toTreeAux, AdaptiveQueryTree.evalAlong]
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ih (hist ++ [false]) bs hbs, List.append_assoc,
          List.singleton_append]
      | true =>
        simp only [↓reduceIte, ih (hist ++ [true]) bs hbs, List.append_assoc, List.singleton_append]

/-- Every answer vector `ans` of length `M.qBound x.length` evaluates `M.toTree x` to
`M.finish x ans`. -/
theorem FPNPMachine.toTree_evalAlong (M : FPNPMachine) (x ans : Word)
    (hlen : ans.length = M.qBound x.length) :
    (M.toTree x).evalAlong ans = M.finish x ans := by
  simpa [toTree] using M.toTreeAux_evalAlong x [] ans (M.qBound x.length) hlen

/-- Query-bounded adaptive oracle function class `FP^{NP[q(n)]}`. -/
def InFPNPBound (q : ℕ → ℕ) (f : Word → ℕ) : Prop :=
  ∃ M : FPNPMachine, (∀ n, M.qBound n ≤ q n) ∧ ∀ x : Word, f x = M.eval x

/-- Constant-query adaptive class `FP^{NP[k]}`. -/
def InFPNPConst (k : ℕ) (f : Word → ℕ) : Prop :=
  InFPNPBound (fun _ => k) f

/-- Logarithmically query-bounded adaptive class `FP^{NP[O(log n)]}`. -/
def InFPNPLog (f : Word → ℕ) : Prop :=
  ∃ c d : ℕ, InFPNPBound (fun n => c * Nat.log 2 (n + 2) + d) f

/-- Full polynomial-query adaptive class `FP^{NP} = FP^{NP[poly(n)]}`. -/
def InFPNP (f : Word → ℕ) : Prop :=
  ∃ c d : ℕ, InFPNPBound (fun n => c * (n + 1) ^ d) f

/-- Monotonicity of `InFPNPBound` in the query bound `q`. -/
theorem inFPNPBound_mono {q₁ q₂ : ℕ → ℕ} {f : Word → ℕ}
    (hle : ∀ n, q₁ n ≤ q₂ n) (hf : InFPNPBound q₁ f) : InFPNPBound q₂ f := by
  obtain ⟨M, hM, heq⟩ := hf
  exact ⟨M, fun n => (hM n).trans (hle n), heq⟩

/-- Exact identity `FP = FP^{NP[0]}`. -/
theorem inFP_iff_inFPNPZero (f : Word → ℕ) : InFP f ↔ InFPNPConst 0 f := by
  constructor
  · intro hf
    refine ⟨{
      oracle := SATCertificate.satWord
      oracle_in_NP := UniversalMachineNKt.inBM_NP_satWord
      qBound := fun _ => 0
      qBound_poly := core_const []
      nextQuery := fun _ _ => []
      nextQuery_poly := core_const []
      finish := fun x _ => f x
      finish_poly := core_comp hf core_fst
    }, fun _ => le_rfl, fun x => rfl⟩
  · rintro ⟨M, hM, heq⟩
    have hq0 : ∀ x : Word, M.runTrace x = [] := fun x => by
      have h0 : M.qBound x.length = 0 := Nat.eq_zero_of_le_zero (hM x.length)
      simp [FPNPMachine.runTrace, h0, FPNPMachine.runTraceStep]
    refine (core_comp M.finish_poly (core_pair core_id (core_const []))).of_eq fun x => ?_
    simp only [fstWord_pairWord, sndWord_pairWord, heq x, FPNPMachine.eval, hq0 x]

/-- Metric pullback of an `FPNPMachine` along `(T₁, T₂)` when the input-length query bound
`fun n => ...` is dominated by a unary-poly-time bound `q'`. -/
private def FPNPMachine.metricPullback (M : FPNPMachine)
    (T₁ : Word → Word) (T₂ : Word → ℕ → ℕ)
    (hT₁ : CorePolyTimeFn T₁)
    (hT₂ : CorePolyTimeFn (fun p => natToBin (T₂ (fstWord p) (binToNat (sndWord p)))))
    (q' : ℕ → ℕ)
    (hq'_poly : CorePolyTimeFn (fun x => List.replicate (q' x.length) true)) : FPNPMachine where
  oracle := M.oracle
  oracle_in_NP := M.oracle_in_NP
  qBound := q'
  qBound_poly := hq'_poly
  nextQuery := fun x h => M.nextQuery (T₁ x) h
  nextQuery_poly :=
    (core_comp M.nextQuery_poly (core_pair (core_comp hT₁ core_fst) core_snd)).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  finish := fun x h => T₂ x (M.finish (T₁ x) (h.take (M.qBound (T₁ x).length)))
  finish_poly := by
    have htake : CorePolyTimeFn (fun p =>
        (sndWord p).take (M.qBound (T₁ (fstWord p)).length)) :=
      (core_take_by_len core_snd (core_comp M.qBound_poly (core_comp hT₁ core_fst))).of_eq fun p => by
        simp only [List.length_replicate]
    have hMfin : CorePolyTimeFn (fun p =>
        natToBin (M.finish (T₁ (fstWord p)) ((sndWord p).take (M.qBound (T₁ (fstWord p)).length)))) :=
      (core_comp M.finish_poly (core_pair (core_comp hT₁ core_fst) htake)).of_eq fun p => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    exact (core_comp hT₂ (core_pair core_fst hMfin)).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord, binToNat_natToBin]

private theorem FPNPMachine.metricPullback_eval (M : FPNPMachine)
    (T₁ : Word → Word) (T₂ : Word → ℕ → ℕ)
    (hT₁ : CorePolyTimeFn T₁)
    (hT₂ : CorePolyTimeFn (fun p => natToBin (T₂ (fstWord p) (binToNat (sndWord p)))))
    (q' : ℕ → ℕ)
    (hq'_poly : CorePolyTimeFn (fun x => List.replicate (q' x.length) true))
    (hq'_ge : ∀ x : Word, M.qBound (T₁ x).length ≤ q' x.length) (x : Word) :
    (M.metricPullback T₁ T₂ hT₁ hT₂ q' hq'_poly).eval x = T₂ x (M.eval (T₁ x)) := by
  let M' := M.metricPullback T₁ T₂ hT₁ hT₂ q' hq'_poly
  have hstep : ∀ t, M'.runTraceStep x t = M.runTraceStep (T₁ x) t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [FPNPMachine.runTraceStep, ih]
      rfl
  show T₂ x (M.finish (T₁ x) ((M'.runTraceStep x (q' x.length)).take (M.qBound (T₁ x).length))) =
    T₂ x (M.finish (T₁ x) (M.runTraceStep (T₁ x) (M.qBound (T₁ x).length)))
  rw [hstep (q' x.length), M.runTraceStep_take (T₁ x) (hq'_ge x)]

/-- Downward closure of `FP^{NP[k]}` (constant `k`) under Krentel metric reductions. -/
theorem fpNPConst_downward_closed_metricRed {k : ℕ} {f g : Word → ℕ}
    (hfg : MetricRed f g) (hg : InFPNPConst k g) : InFPNPConst k f := by
  obtain ⟨T₁, T₂, hT₁, hT₂, hspec⟩ := hfg
  obtain ⟨M, hM, hMeq⟩ := hg
  refine ⟨M.metricPullback T₁ T₂ hT₁ hT₂ (fun _ => k) (core_const (List.replicate k true)),
    fun _ => le_rfl, fun x => ?_⟩
  rw [M.metricPullback_eval T₁ T₂ hT₁ hT₂ _ _ (fun y => hM (T₁ y).length) x, ← hMeq (T₁ x), hspec x]

/-- Downward closure of `FP^{NP[O(log n)]}` under Krentel metric reductions. -/
theorem fpNPLog_downward_closed_metricRed {f g : Word → ℕ}
    (hfg : MetricRed f g) (hg : InFPNPLog g) : InFPNPLog f := by
  obtain ⟨T₁, T₂, hT₁, hT₂, hspec⟩ := hfg; obtain ⟨c, d, M, hM, hMeq⟩ := hg; rcases hT₁ with ⟨w₁⟩
  let c' := c * (w₁.deg + 1); let d' := c * (Nat.log 2 (w₁.coeff + 2) + w₁.deg + 2) + d
  have hbound : ∀ x : Word, M.qBound (T₁ x).length ≤ c' * Nat.log 2 (x.length + 2) + d' := fun x => by
    have h1 : M.qBound (T₁ x).length ≤ c * Nat.log 2 ((T₁ x).length + 2) + d := hM (T₁ x).length
    have hl := w₁.toPolyWitness.len_le x
    have hlen : (T₁ x).length + 2 ≤ (w₁.coeff + 2) * (x.length + 2) ^ w₁.deg := by
      have hpow1 : 1 ≤ (x.length + 2) ^ w₁.deg := Nat.one_le_pow _ _ (by omega)
      have hcm := Nat.mul_le_mul_left w₁.coeff (Nat.pow_le_pow_left (by omega : x.length + 1 ≤ x.length + 2) w₁.deg)
      rw [Nat.add_mul]; omega
    have hlog_le : Nat.log 2 ((T₁ x).length + 2) ≤
        Nat.log 2 (w₁.coeff + 2) + 1 + w₁.deg * (Nat.log 2 (x.length + 2) + 1) := by
      have hlt_c := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (w₁.coeff + 2)
      have hlt_x := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (x.length + 2)
      have hpow_x : (x.length + 2) ^ w₁.deg ≤ 2 ^ (w₁.deg * (Nat.log 2 (x.length + 2) + 1)) := by
        calc (x.length + 2) ^ w₁.deg ≤ (2 ^ (Nat.log 2 (x.length + 2) + 1)) ^ w₁.deg :=
              Nat.pow_le_pow_left (Nat.le_of_lt hlt_x) w₁.deg
          _ = 2 ^ (w₁.deg * (Nat.log 2 (x.length + 2) + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
      have hprod : (w₁.coeff + 2) * (x.length + 2) ^ w₁.deg <
          2 ^ (Nat.log 2 (w₁.coeff + 2) + 1 + w₁.deg * (Nat.log 2 (x.length + 2) + 1)) := by
        rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_le' hlt_c hpow_x (by positivity)
      have hlt_log := Nat.log_lt_of_lt_pow (by positivity) hprod
      have hmono := Nat.log_mono_right (b := 2) hlen; omega
    have hlin : Nat.log 2 (w₁.coeff + 2) + 1 + w₁.deg * (Nat.log 2 (x.length + 2) + 1) ≤
        (w₁.deg + 1) * Nat.log 2 (x.length + 2) + (Nat.log 2 (w₁.coeff + 2) + w₁.deg + 2) := by
      set L := Nat.log 2 (x.length + 2)
      have : w₁.deg * (L + 1) = w₁.deg * L + w₁.deg := by ring
      have : (w₁.deg + 1) * L = w₁.deg * L + L := by ring
      omega
    have hcmul := Nat.mul_le_mul_left c (hlog_le.trans hlin)
    have hrew : c * ((w₁.deg + 1) * Nat.log 2 (x.length + 2) + (Nat.log 2 (w₁.coeff + 2) + w₁.deg + 2)) =
        c' * Nat.log 2 (x.length + 2) + c * (Nat.log 2 (w₁.coeff + 2) + w₁.deg + 2) := by dsimp only [c']; ring
    dsimp only [c', d'] at hrew ⊢; omega
  refine ⟨c', d', M.metricPullback T₁ T₂ ⟨w₁⟩ hT₂ (fun n => c' * Nat.log 2 (n + 2) + d')
    (core_logBudget c' d'), fun _ => le_rfl, fun x => ?_⟩
  rw [M.metricPullback_eval T₁ T₂ ⟨w₁⟩ hT₂ _ _ hbound x, ← hMeq (T₁ x), hspec x]

/-- Downward closure of `FP^{NP}` under Krentel metric reductions. -/
theorem fpNP_downward_closed_metricRed {f g : Word → ℕ}
    (hfg : MetricRed f g) (hg : InFPNP g) : InFPNP f := by
  obtain ⟨T₁, T₂, hT₁, hT₂, hspec⟩ := hfg; obtain ⟨c, d, M, hM, hMeq⟩ := hg; rcases hT₁ with ⟨w₁⟩
  let c' := c * (w₁.coeff + 1) ^ d; let d' := d * w₁.deg
  have hbound : ∀ x : Word, M.qBound (T₁ x).length ≤ c' * (x.length + 1) ^ d' := fun x => by
    have hl := w₁.toPolyWitness.len_le x
    have h1 : 1 ≤ (x.length + 1) ^ w₁.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hle : (T₁ x).length + 1 ≤ (w₁.coeff + 1) * (x.length + 1) ^ w₁.deg := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hp := Nat.pow_le_pow_left hle d; rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm w₁.deg d] at hp
    exact (hM (T₁ x).length).trans (by simpa [c', d', Nat.mul_assoc] using Nat.mul_le_mul_left c hp)
  refine ⟨c', d', M.metricPullback T₁ T₂ ⟨w₁⟩ hT₂ (fun n => c' * (n + 1) ^ d')
    (core_polyBudget c' d'), fun _ => le_rfl, fun x => ?_⟩
  rw [M.metricPullback_eval T₁ T₂ ⟨w₁⟩ hT₂ _ _ hbound x, ← hMeq (T₁ x), hspec x]

/-! ## Section 2: Flagship Theorem 1 — Exact `OptP[z(n)]` ↔ `FP^{NP[z(n)]}` Characterization -/

/-- Exact MSB-first binary search query threshold after prefix `h : Word` out of `z` total bits:
`mid(z, h) := (2 * bitsToNatMSB h + 1) * 2 ^ (z - h.length - 1)`. -/
def binarySearchMid (z : ℕ) (h : Word) : ℕ :=
  (2 * bitsToNatMSB h + 1) * 2 ^ (z - h.length - 1)

/-- Execute `t` steps of MSB-first binary search over `[0, 2^z)` against threshold oracle `O`. -/
def binarySearchTrace (O : ℕ → Bool) (z : ℕ) : ℕ → Word
  | 0 => []
  | t + 1 =>
    let h := binarySearchTrace O z t
    h ++ [O (binarySearchMid z h)]

/-- Full `z`-step binary-search recovery of a natural number `< 2^z` from its threshold oracle. -/
def binarySearchRun (O : ℕ → Bool) (z : ℕ) : ℕ :=
  bitsToNatMSB (binarySearchTrace O z z)

/-- `binarySearchTrace O z t` has exact length `t`. -/
@[simp] theorem binarySearchTrace_length (O : ℕ → Bool) (z t : ℕ) :
    (binarySearchTrace O z t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [binarySearchTrace, ih]

/-- **Flagship Theorem 1A (Combinatorial Binary-Search Exactness):**
for any target `v < 2 ^ z`, `t ≤ z` adaptive queries to the threshold oracle `k ↦ decide (k ≤ v)`
maintain the exact bracket `bitsToNatMSB h * 2 ^ (z - t) ≤ v < (bitsToNatMSB h + 1) * 2 ^ (z - t)`. -/
theorem binarySearchTrace_bracket {v z : ℕ} (hv : v < 2 ^ z) :
    ∀ t ≤ z,
      bitsToNatMSB (binarySearchTrace (fun k => decide (k ≤ v)) z t) * 2 ^ (z - t) ≤ v ∧
      v < (bitsToNatMSB (binarySearchTrace (fun k => decide (k ≤ v)) z t) + 1) * 2 ^ (z - t) := by
  intro t; induction t with
  | zero => intro _; simp [binarySearchTrace, hv]
  | succ t ih =>
    intro ht; obtain ⟨hlo, hhi⟩ := ih (by omega)
    set h := binarySearchTrace (fun k => decide (k ≤ v)) z t
    have hpow : 2 ^ (z - t) = 2 * 2 ^ (z - (t + 1)) := by rw [show z - t = (z - (t + 1)) + 1 by omega, pow_succ']
    have hmid : binarySearchMid z h = (2 * bitsToNatMSB h + 1) * 2 ^ (z - (t + 1)) := by
      rw [binarySearchMid, binarySearchTrace_length, Nat.sub_sub]
    simp only [binarySearchTrace]
    change bitsToNatMSB (h ++ [decide (binarySearchMid z h ≤ v)]) * 2 ^ (z - (t + 1)) ≤ v ∧
      v < (bitsToNatMSB (h ++ [decide (binarySearchMid z h ≤ v)]) + 1) * 2 ^ (z - (t + 1))
    simp only [bitsToNatMSB_append, List.length_singleton, pow_one]
    by_cases hge : binarySearchMid z h ≤ v
    · rw [show bitsToNatMSB [decide (binarySearchMid z h ≤ v)] = 1 by simp [hge, bitsToNatMSB_cons]]
      rw [hmid] at hge; rw [hpow] at hhi; set k := 2 ^ (z - (t + 1)); set b := bitsToNatMSB h
      have h1 : (b * 2 + 1) * k = (2 * b + 1) * k := by ring
      have h2 : (b * 2 + 1 + 1) * k = (b + 1) * (2 * k) := by ring
      omega
    · rw [show bitsToNatMSB [decide (binarySearchMid z h ≤ v)] = 0 by simp [hge, bitsToNatMSB_cons], Nat.add_zero]
      rw [hpow] at hlo; rw [hmid] at hge
      have h1 : bitsToNatMSB h * 2 * 2 ^ (z - (t + 1)) = bitsToNatMSB h * (2 * 2 ^ (z - (t + 1))) := by ring
      have h2 : (bitsToNatMSB h * 2 + 1) * 2 ^ (z - (t + 1)) = (2 * bitsToNatMSB h + 1) * 2 ^ (z - (t + 1)) := by ring
      omega

/-- **Exact `z`-Query Binary-Search Recovery (`optP_binarySearch_exact`):**
for every `v < 2 ^ z`, `binarySearchRun (fun k => decide (k ≤ v)) z = v`. -/
theorem optP_binarySearch_exact {v z : ℕ} (hv : v < 2 ^ z) :
    binarySearchRun (fun k => decide (k ≤ v)) z = v := by
  have ⟨hlo, hhi⟩ := binarySearchTrace_bracket hv z le_rfl
  simp only [Nat.sub_self, pow_zero, Nat.mul_one] at hlo hhi
  exact Nat.le_antisymm hlo (Nat.lt_succ_iff.mp hhi)

/-- Canonical binary encoding of `binarySearchMid z h` equals
`List.replicate (z - h.length - 1) false ++ true :: (stripLeadingFalse h).reverse`. -/
theorem natToBin_binarySearchMid (z : ℕ) (h : Word) :
    natToBin (binarySearchMid z h) =
      List.replicate (z - h.length - 1) false ++ true :: (stripLeadingFalse h).reverse := by
  have h1 : ∀ (s m : ℕ),
      natToBin ((2 * m + 1) * 2 ^ s) = List.replicate s false ++ true :: natToBin m := by
    intro s m
    induction s with
    | zero =>
      simp only [pow_zero, Nat.mul_one, List.replicate_zero, List.nil_append]
      have := natToBin_two_mul_add m true
      simpa using this
    | succ s ih =>
      have hne : (2 * m + 1) * 2 ^ (s + 1) ≠ 0 := by positivity
      rw [natToBin_of_ne_zero hne, List.replicate_succ, List.cons_append]
      have hm : (2 * m + 1) * 2 ^ (s + 1) % 2 = 0 := by
        rw [pow_succ, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ 2
      have hd : (2 * m + 1) * 2 ^ (s + 1) / 2 = (2 * m + 1) * 2 ^ s := by
        rw [pow_succ, ← Nat.mul_assoc]; exact Nat.mul_div_cancel _ (by decide)
      have h01 : (0 == 1) = false := rfl
      simp only [hm, h01, hd, ih]
  rw [binarySearchMid, h1 (z - h.length - 1) (bitsToNatMSB h), natToBin_bitsToNatMSB]

/-- Threshold `NP` oracle of an `OptPMachine`: accepts `pairWord x (natToBin k)` iff
`k ≤ M.optMax x`. -/
def optPThreshOracle (M : OptPMachine) (u : Word) : Bool :=
  decide (isPairWord u = true ∧ binToNat (sndWord u) ≤ M.optMax (fstWord u))

/-- The threshold oracle `optPThreshOracle M` of every `OptPMachine M` belongs to physical
`BinaryMachine` `NP` (`UniversalMachineNKt.InBM_NP`). -/
theorem optPThreshOracle_in_NP (M : OptPMachine) :
    UniversalMachineNKt.InBM_NP (optPThreshOracle M) := by
  let ver : Word → Word → Bool := fun u w =>
    isPairWord u &&
    M.valid (fstWord u) (w.take (M.witLen (fstWord u))) &&
    decide (binToNat (sndWord u) ≤ M.val (fstWord u) (w.take (M.witLen (fstWord u))))
  have htake : CorePolyTimeFn (fun p =>
      (sndWord p).take (M.witLen (fstWord (fstWord p)))) :=
    (core_take_by_len core_snd
      (core_comp (core_polyBudget M.wCoeff M.wDeg) (core_fst_of core_fst))).of_eq fun p => by
      simp only [List.length_replicate, OptPMachine.witLen]
  have hval_p : CorePolyTimeFn (fun p =>
      natToBin (M.val (fstWord (fstWord p)) ((sndWord p).take (M.witLen (fstWord (fstWord p)))))) :=
    (core_comp M.val_poly (core_pair (core_fst_of core_fst) htake)).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hcan_bin : CorePolyTimeFn (fun w : Word => natToBin (binToNat w)) := by
    have h1 : CorePolyTimeFn (fun w : Word => (stripLeadingFalse w.reverse).reverse) :=
      core_comp core_reverse_word (core_comp core_stripLeadingFalse core_reverse_word)
    refine h1.of_eq fun w => ?_
    rw [← natToBin_bitsToNatMSB w.reverse, ← binToNat_reverse w.reverse, List.reverse_reverse]
  have hk_p : InFP (fun p => binToNat (sndWord (fstWord p))) :=
    core_comp hcan_bin (core_snd_of core_fst)
  have hle_p : CorePolyTimeFn (fun p =>
      [decide (binToNat (sndWord (fstWord p)) ≤
        M.val (fstWord (fstWord p)) ((sndWord p).take (M.witLen (fstWord (fstWord p)))))]) :=
    core_inFP_le hval_p hk_p
  have hvalid_p : CorePolyTimeFn (fun p =>
      [M.valid (fstWord (fstWord p)) ((sndWord p).take (M.witLen (fstWord (fstWord p))))]) :=
    (core_comp M.valid_poly (core_pair (core_fst_of core_fst) htake)).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hisp : CorePolyTimeFn (fun p => [isPairWord (fstWord p)]) :=
    core_comp ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr bmPolyTimeFn_isPairWord) core_fst
  have hver : CorePolyTimeFn (fun p => [ver (fstWord p) (sndWord p)]) :=
    (core_iteBool hisp
      (core_iteBool hvalid_p hle_p (core_const [false]))
      (core_const [false])).of_eq fun p => by
      dsimp only [ver]
      cases isPairWord (fstWord p) <;>
        cases M.valid (fstWord (fstWord p)) ((sndWord p).take (M.witLen (fstWord (fstWord p)))) <;>
        simp
  refine inBM_NP_of_core_verifier M.wCoeff M.wDeg ver hver fun u => ?_
  simp only [optPThreshOracle, decide_eq_true_eq, ver, Bool.and_eq_true]
  constructor
  · rintro ⟨hp, hle⟩
    obtain ⟨w, hw_len, hw_val, hw_ge⟩ := (M.le_optMax_iff (fstWord u) (binToNat (sndWord u))).mp hle
    have hfst_le : (fstWord u).length ≤ u.length :=
      PNP.HeytingRefutationLattice.fstWord_length_le u
    have hpad_le : M.witLen (fstWord u) ≤ M.wCoeff * (u.length + 1) ^ M.wDeg :=
      Nat.mul_le_mul_left M.wCoeff (Nat.pow_le_pow_left (by omega) M.wDeg)
    let w' := w ++ List.replicate (M.wCoeff * (u.length + 1) ^ M.wDeg - M.witLen (fstWord u)) false
    refine ⟨w', ?_, ?_⟩
    · simp only [w', List.length_append, hw_len, List.length_replicate]; omega
    · have htake_eq : w'.take (M.witLen (fstWord u)) = w := by
        simp only [w']
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      rw [htake_eq]
      exact ⟨⟨hp, hw_val⟩, hw_ge⟩
  · rintro ⟨w', hw'_len, ⟨hp, hval⟩, hge⟩
    have hfst_le : (fstWord u).length ≤ u.length :=
      PNP.HeytingRefutationLattice.fstWord_length_le u
    have hpad_le : M.witLen (fstWord u) ≤ M.wCoeff * (u.length + 1) ^ M.wDeg :=
      Nat.mul_le_mul_left M.wCoeff (Nat.pow_le_pow_left (by omega) M.wDeg)
    refine ⟨hp, (M.le_optMax_iff (fstWord u) (binToNat (sndWord u))).mpr ?_⟩
    exact ⟨w'.take (M.witLen (fstWord u)), by simp [hw'_len, hpad_le], hval, hge⟩

/-- **Flagship Theorem 1A (`optP_subset_fpNP_queries`):**
every `OptPMachine M` whose output bit-length bound `z := M.zBound` is unary-poly-time computable
is computed in exact `z(|x|)` adaptive `NP` threshold queries (`InFPNPBound M.zBound M.optMax`). -/
theorem optP_subset_fpNP_queries (M : OptPMachine)
    (hz_poly : CorePolyTimeFn (fun x => List.replicate (M.zBound x.length) true)) :
    InFPNPBound M.zBound M.optMax := by
  have hshift : CorePolyTimeFn (fun p =>
      List.replicate (M.zBound (fstWord p).length - (sndWord p).length - 1) false) := by
    have hdrop := core_drop_by_len (core_comp hz_poly core_fst) (core_consBit_of core_snd true)
    exact (core_replicate_by_len false hdrop).of_eq fun p => by
      simp only [List.length_drop, List.length_replicate, List.length_cons]
      rfl
  have hmid_poly : CorePolyTimeFn (fun p =>
      natToBin (binarySearchMid (M.zBound (fstWord p).length) (sndWord p))) :=
    (core_append hshift (core_consBit_of
      (core_comp core_reverse_word (core_comp core_stripLeadingFalse core_snd)) true)).of_eq fun p =>
      (natToBin_binarySearchMid (M.zBound (fstWord p).length) (sndWord p)).symm
  let F : FPNPMachine := {
    oracle := optPThreshOracle M
    oracle_in_NP := optPThreshOracle_in_NP M
    qBound := M.zBound
    qBound_poly := hz_poly
    nextQuery := fun x h => pairWord x (natToBin (binarySearchMid (M.zBound x.length) h))
    nextQuery_poly := core_pair core_fst hmid_poly
    finish := fun _ h => bitsToNatMSB h
    finish_poly := core_comp core_natToBin_bitsToNatMSB core_snd
  }
  refine ⟨F, fun _ => le_rfl, fun x => ?_⟩
  have htrace : ∀ t, F.runTraceStep x t =
      binarySearchTrace (fun k => decide (k ≤ M.optMax x)) (M.zBound x.length) t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [FPNPMachine.runTraceStep, binarySearchTrace, ih]
      congr 2
      simp [F, optPThreshOracle, PNP.HeytingRefutationLattice.isPairWord_pairWord]
  show M.optMax x = bitsToNatMSB (F.runTraceStep x (M.zBound x.length))
  rw [htrace (M.zBound x.length)]
  exact (optP_binarySearch_exact (M.optMax_lt x)).symm

private def OptPMachine.widenZ (M : OptPMachine) (z' : ℕ → ℕ)
    (hz : ∀ n, M.zBound n ≤ z' n) : OptPMachine where
  wCoeff := M.wCoeff
  wDeg := M.wDeg
  zBound := z'
  valid := M.valid
  val := M.val
  valid_poly := M.valid_poly
  val_poly := M.val_poly
  nonempty := M.nonempty
  val_lt := fun x w hl hv => lt_of_lt_of_le (M.val_lt x w hl hv) (Nat.pow_le_pow_right (by decide) (hz x.length))

/-- Corollary: `OptP[k] ⊆ FP^{NP[k]}` for every constant `k : ℕ`. -/
theorem optPConst_subset_fpNPConst {k : ℕ} {f : Word → ℕ} (hf : OptPConst k f) : InFPNPConst k f := by
  obtain ⟨M, hM, heq⟩ := hf
  obtain ⟨F, hFq, hFeq⟩ := optP_subset_fpNP_queries (M.widenZ (fun _ => k) hM) (core_const (List.replicate k true))
  exact ⟨F, hFq, fun x => (heq x).trans (hFeq x)⟩

/-- Corollary: `OptP[O(log n)] ⊆ FP^{NP[O(log n)]}`. -/
theorem optPLog_subset_fpNPLog {f : Word → ℕ} (hf : OptPLog f) : InFPNPLog f := by
  obtain ⟨c, d, M, hM, heq⟩ := hf
  let b : ℕ → ℕ := fun n => c * Nat.log 2 (n + 2) + d
  obtain ⟨F, hFq, hFeq⟩ := optP_subset_fpNP_queries (M.widenZ b hM) (core_logBudget c d)
  exact ⟨c, d, F, hFq, fun x => (heq x).trans (hFeq x)⟩

/-- Corollary: `OptP ⊆ FP^{NP}`. -/
theorem optP_subset_fpNP {f : Word → ℕ} (hf : OptP f) : InFPNP f := by
  obtain ⟨c, d, M, hM, heq⟩ := hf
  obtain ⟨F, hFq, hFeq⟩ := optP_subset_fpNP_queries (M.widenZ (fun n => c * (n + 1) ^ d) hM) (core_polyBudget c d)
  exact ⟨c, d, F, hFq, fun x => (heq x).trans (hFeq x)⟩

/-- **Krentel's Oracle-Answer-Vector Maximization Lemma (`lexMax_valid_trace_eq_true_trace`):**
given any adaptive oracle machine `M` and input `x`, if `ans` is any `q(|x|)`-bit candidate
answer vector whose `1`-bits are all oracle-certified (`ans[i] = true → M.oracle (M.nextQuery x (ans.take i)) = true`),
then `bitsToNatMSB ans ≤ bitsToNatMSB (M.runTrace x)`, with strict inequality whenever
`ans ≠ M.runTrace x`. -/
theorem lexMax_valid_trace_le_true_trace (M : FPNPMachine) (x ans : Word)
    (hlen : ans.length = M.qBound x.length)
    (hcert : ∀ (i : ℕ) (hi : i < ans.length),
      ans[i] = true → M.oracle (M.nextQuery x (ans.take i)) = true) :
    bitsToNatMSB ans ≤ bitsToNatMSB (M.runTrace x) ∧
      (ans ≠ M.runTrace x → bitsToNatMSB ans < bitsToNatMSB (M.runTrace x)) := by
  by_cases heq : ans = M.runTrace x
  · subst heq
    exact ⟨le_rfl, fun h => absurd rfl h⟩
  · set tr := M.runTrace x
    have hlen_eq : ans.length = tr.length := by rw [hlen, M.runTrace_length]
    obtain ⟨i, hi, hpre, hdiff⟩ := exists_first_diff hlen_eq heq
    have htrue_i : tr[i]'(by omega) = M.oracle (M.nextQuery x (M.runTraceStep x i)) := by
      have hgd : tr.getD i false = tr[i]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < tr.length)]
      rw [← hgd]
      exact M.runTraceStep_getElem x (by omega)
    have hpre_step : ans.take i = M.runTraceStep x i := by
      rw [hpre]
      exact M.runTraceStep_take x (by omega)
    have hans_false : ans[i] = false := by
      cases hbi : ans[i] with
      | false => rfl
      | true =>
        have hor : M.oracle (M.nextQuery x (ans.take i)) = true := hcert i hi hbi
        rw [hpre_step] at hor
        rw [htrue_i, hor] at hdiff
        exact absurd hbi hdiff
    have htr_true : tr[i]'(by omega) = true := by
      cases hti : tr[i]'(by omega) with
      | true => rfl
      | false => exact absurd (hans_false.trans hti.symm) hdiff
    have hlt := bitsToNatMSB_lt_of_first_diff hlen_eq hi hpre hans_false htr_true
    exact ⟨Nat.le_of_lt hlt, fun _ => hlt⟩

/-- Executable slice verifier checking all `1`-bits of a candidate answer vector `ans` against
fixed-stride witness slices of length `stride` for an `FPNPMachine` `M` and verifier `ver`. -/
private def checkTraceWitnesses (M : FPNPMachine) (ver : Word → Word → Bool)
    (cw kw stride : ℕ) (x ans wits : Word) : Bool :=
  let rec go (pref remAns remWits : Word) : Bool :=
    match remAns with
    | [] => true
    | b :: bs =>
      let okStep :=
        if b then
          let q := M.nextQuery x pref
          let w := (remWits.take stride).take (cw * (q.length + 1) ^ kw)
          ver q w
        else true
      okStep && go (pref ++ [b]) bs (remWits.drop stride)
  go [] ans wits

private theorem checkTraceWitnesses_go_true_iff (M : FPNPMachine) (ver : Word → Word → Bool)
    (cw kw stride : ℕ) (x pref remAns remWits : Word) :
    checkTraceWitnesses.go M ver cw kw stride x pref remAns remWits = true ↔
      ∀ (i : ℕ) (hi : i < remAns.length),
        remAns[i] = true →
          let q := M.nextQuery x (pref ++ remAns.take i)
          ver q (((remWits.drop (i * stride)).take stride).take (cw * (q.length + 1) ^ kw)) = true := by
  induction remAns generalizing pref remWits with
  | nil => simp [checkTraceWitnesses.go]
  | cons b bs ih =>
    simp only [checkTraceWitnesses.go, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, hrest⟩ i hi hbi
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hbi
        simpa [hbi, Nat.zero_mul] using h0
      | succ i' =>
        simp only [List.getElem_cons_succ] at hbi
        have h := hrest i' (Nat.lt_of_succ_lt_succ hi) hbi
        have hdrop : (remWits.drop stride).drop (i' * stride) = remWits.drop ((i' + 1) * stride) := by
          rw [List.drop_drop, Nat.add_mul, Nat.one_mul, Nat.add_comm stride]
        have hpref : pref ++ [b] ++ bs.take i' = pref ++ (b :: bs).take (i' + 1) := by
          simp [List.append_assoc]
        simpa [hdrop, hpref] using h
    · intro hall
      refine ⟨?_, ?_⟩
      · cases b with
        | false => rfl
        | true =>
          simpa [Nat.zero_mul] using hall 0 (Nat.zero_lt_succ _) rfl
      · intro i' hi' hbi'
        have h := hall (i' + 1) (Nat.succ_lt_succ hi') hbi'
        have hdrop : (remWits.drop stride).drop (i' * stride) = remWits.drop ((i' + 1) * stride) := by
          rw [List.drop_drop, Nat.add_mul, Nat.one_mul, Nat.add_comm stride]
        have hpref : pref ++ [b] ++ bs.take i' = pref ++ (b :: bs).take (i' + 1) := by
          simp [List.append_assoc]
        simpa [hdrop, hpref] using h

/-- **Flagship Theorem 1B (`fpNP_subset_metricRed_optP`):**
every function in `FP^{NP[q(n)]}` metric-reduces to an `OptP[q(n)]` function (`OptPClosure q f`)
via Krentel's oracle-answer-vector maximization construction! -/
theorem fpNP_subset_metricRed_optP {q : ℕ → ℕ} {f : Word → ℕ}
    (hf : InFPNPBound q f) : OptPClosure q f := by
  obtain ⟨M, hMq, hMeq⟩ := hf
  obtain ⟨cw, kw, ver, hver, hspec⟩ := core_verifier_of_inBM_NP M.oracle_in_NP
  rcases M.qBound_poly with ⟨wq⟩; rcases M.nextQuery_poly with ⟨wnq⟩
  let dQ := max wq.deg 1; let cQ := wnq.coeff * (2 + wq.coeff + 3) ^ wnq.deg; let degQ := dQ * wnq.deg
  let cStride := cw * (cQ + 1) ^ kw; let degStride := kw * degQ
  have hq_poly_le : ∀ x : Word, M.qBound x.length ≤ wq.coeff * (x.length + 1) ^ wq.deg :=
    fun x => by simpa only [List.length_replicate] using wq.toPolyWitness.len_le x
  have hnq_len : ∀ x h : Word, h.length ≤ M.qBound x.length →
      (M.nextQuery x h).length ≤ cQ * (x.length + 1) ^ degQ := by
    intro x h hh
    have h1 := wnq.toPolyWitness.len_le (pairWord x h); simp only [fstWord_pairWord, sndWord_pairWord] at h1
    have hx1 : 1 ≤ x.length + 1 := Nat.succ_pos _
    have hpow1 : x.length + 1 ≤ (x.length + 1) ^ dQ := Nat.le_self_pow (by dsimp [dQ]; omega) _
    have hpowq : (x.length + 1) ^ wq.deg ≤ (x.length + 1) ^ dQ := Nat.pow_le_pow_right hx1 (le_max_left _ _)
    have hpl : (pairWord x h).length + 1 ≤ (2 + wq.coeff + 3) * (x.length + 1) ^ dQ := by
      rw [pairWord_length]
      have hhl : h.length ≤ wq.coeff * (x.length + 1) ^ dQ :=
        hh.trans ((hq_poly_le x).trans (Nat.mul_le_mul_left _ hpowq))
      have h1d : 1 ≤ (x.length + 1) ^ dQ := Nat.one_le_pow _ _ hx1
      simp only [Nat.add_mul]; omega
    have hp := Nat.pow_le_pow_left hpl wnq.deg; rw [Nat.mul_pow, ← Nat.pow_mul] at hp
    exact h1.trans (by simpa [cQ, degQ, Nat.mul_assoc] using Nat.mul_le_mul_left wnq.coeff hp)
  have hwit_le_stride : ∀ (x h : Word), h.length ≤ M.qBound x.length →
      cw * ((M.nextQuery x h).length + 1) ^ kw ≤ cStride * (x.length + 1) ^ degStride := fun x h hh => by
    have h1 := hnq_len x h hh; have hpow1 : 1 ≤ (x.length + 1) ^ degQ := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hle : (M.nextQuery x h).length + 1 ≤ (cQ + 1) * (x.length + 1) ^ degQ := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hp := Nat.pow_le_pow_left hle kw; rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm degQ kw] at hp
    simpa [cStride, degStride, Nat.mul_assoc] using Nat.mul_le_mul_left cw hp
  let wCoeff := wq.coeff * (1 + cStride); let wDeg := wq.deg + degStride
  let strideFn (x : Word) : ℕ := cStride * (x.length + 1) ^ degStride
  have hstride_poly : CorePolyTimeFn (fun x => List.replicate (strideFn x) true) := core_polyBudget cStride degStride
  have htot_le : ∀ x : Word,
      M.qBound x.length + M.qBound x.length * strideFn x ≤ wCoeff * (x.length + 1) ^ wDeg := fun x => by
    have hs1 : 1 ≤ (x.length + 1) ^ degStride := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hle : 1 + strideFn x ≤ (1 + cStride) * (x.length + 1) ^ degStride := by
      dsimp only [strideFn]; rw [Nat.add_mul, Nat.one_mul]; omega
    have hmul := Nat.mul_le_mul (hq_poly_le x) hle
    have hrew : wq.coeff * (x.length + 1) ^ wq.deg * ((1 + cStride) * (x.length + 1) ^ degStride) =
        wCoeff * (x.length + 1) ^ wDeg := by dsimp only [wCoeff, wDeg]; rw [pow_add]; ring
    rw [Nat.mul_add, Nat.mul_one] at hmul; omega
  have hvalid_poly : CorePolyTimeFn (fun p =>
      let x := fstWord p; let w := sndWord p; let qn := M.qBound x.length
      [checkTraceWitnesses M ver cw kw (strideFn x) x (w.take qn) (w.drop qn)]) := by
    let step : Bool → Word → Word → Word := fun _ acc p =>
      let x := fstWord p; let ok := fstWord acc; let rest := sndWord acc
      let pref := fstWord rest; let rem := sndWord rest; let remAns := fstWord rem; let remWits := sndWord rem
      if remAns.isEmpty then acc
      else
        let b := remAns.headD false
        let ok' := if ok.headD false then (if b then let q := M.nextQuery x pref
            [ver q ((remWits.take (strideFn x)).take (cw * (q.length + 1) ^ kw))] else [true]) else [false]
        pairWord ok' (pairWord (pref ++ [b]) (pairWord remAns.tail (remWits.drop (strideFn x))))
    have hacc : CorePolyTimeFn (fun z : Word => fstWord (sndWord z)) := core_fst_of core_snd
    have hp_z : CorePolyTimeFn (fun z : Word => sndWord (sndWord z)) := core_snd_of core_snd
    have hx_z := core_fst_of hp_z; have hok := core_fst_of hacc; have hrest := core_snd_of hacc
    have hpref := core_fst_of hrest; have hrem := core_snd_of hrest; have hremAns := core_fst_of hrem
    have hremWits := core_snd_of hrem; have hstride_z := core_comp hstride_poly hx_z
    let xZ (z : Word) := fstWord (sndWord (sndWord z))
    let prefZ (z : Word) := fstWord (sndWord (fstWord (sndWord z)))
    let witsZ (z : Word) := sndWord (sndWord (sndWord (fstWord (sndWord z))))
    have hq_z : CorePolyTimeFn (fun z => M.nextQuery (xZ z) (prefZ z)) :=
      (core_comp M.nextQuery_poly (core_pair hx_z hpref)).of_eq fun _ => by
        simp only [xZ, prefZ, fstWord_pairWord, sndWord_pairWord]
    have htake1_z : CorePolyTimeFn (fun z => (witsZ z).take (strideFn (xZ z))) :=
      (core_take_by_len hremWits hstride_z).of_eq fun _ => by simp [xZ, witsZ, List.length_replicate]
    have hwslice_z : CorePolyTimeFn (fun z =>
        ((witsZ z).take (strideFn (xZ z))).take (cw * ((M.nextQuery (xZ z) (prefZ z)).length + 1) ^ kw)) :=
      (core_take_by_len htake1_z (core_comp (core_polyBudget cw kw) hq_z)).of_eq fun _ => by
        simp [xZ, prefZ, witsZ, List.length_replicate]
    have hver_z : CorePolyTimeFn (fun z => [ver (M.nextQuery (xZ z) (prefZ z))
        (((witsZ z).take (strideFn (xZ z))).take (cw * ((M.nextQuery (xZ z) (prefZ z)).length + 1) ^ kw))]) :=
      (core_comp hver (core_pair hq_z hwslice_z)).of_eq fun _ => by simp only [fstWord_pairWord, sndWord_pairWord]
    have hb_word : CorePolyTimeFn (fun z => [(fstWord (sndWord (sndWord (fstWord (sndWord z))))).headD false]) :=
      (core_ite (core_headBit_of hremAns) (core_const [true]) (core_const [false])).of_eq fun z => by
        cases fstWord (sndWord (sndWord (fstWord (sndWord z)))) with | nil => rfl | cons b _ => cases b <;> rfl
    have hstep : CorePolyTimeFn (fun z =>
        step ((fstWord z).headD false) (fstWord (sndWord z)) (sndWord (sndWord z))) := by
      have hok' := core_ite (core_headBit_of hok)
        (core_ite (core_headBit_of hremAns) hver_z (core_const [true])) (core_const [false])
      have hdrop_z : CorePolyTimeFn (fun z => (witsZ z).drop (strideFn (xZ z))) :=
        (core_drop_by_len hremWits hstride_z).of_eq fun _ => by simp [xZ, witsZ, List.length_replicate]
      refine (core_ite (core_isNil_of hremAns) hacc (core_pair hok'
        (core_pair (core_append hpref hb_word) (core_pair (core_tailW_of hremAns) hdrop_z)))).of_eq fun z => ?_
      dsimp only [step]
      cases fstWord (sndWord (sndWord (fstWord (sndWord z)))) with
      | nil => rfl
      | cons b _ =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
        cases fstWord (fstWord (sndWord z)) with | nil => cases b <;> rfl | cons o _ => cases o <;> cases b <;> rfl
    have hqn_p : CorePolyTimeFn (fun p => List.replicate (M.qBound (fstWord p).length) true) := core_comp ⟨wq⟩ core_fst
    have hans_p : CorePolyTimeFn (fun p => (sndWord p).take (M.qBound (fstWord p).length)) :=
      (core_take_by_len core_snd hqn_p).of_eq fun _ => by simp
    have hwits_p : CorePolyTimeFn (fun p => (sndWord p).drop (M.qBound (fstWord p).length)) :=
      (core_drop_by_len core_snd hqn_p).of_eq fun _ => by simp
    have hloop := core_loopBits_bounded hqn_p
      (core_pair (core_const [true]) (core_pair (core_const []) (core_pair hans_p hwits_p))) hstep
      (fun p acc => ∃ ok pref remAns remWits, acc = pairWord [ok] (pairWord pref (pairWord remAns remWits)) ∧
        pref.length + remAns.length ≤ (sndWord p).length ∧ remWits.length ≤ (sndWord p).length) 10 1
      (fun p => ⟨true, [], (sndWord p).take (M.qBound (fstWord p).length),
        (sndWord p).drop (M.qBound (fstWord p).length), rfl, by simp, by simp⟩)
      (fun p _ acc ⟨ok, pref, remAns, remWits, hacc, hl1, hl2⟩ => by
        subst hacc; have hsnd_le := sndWord_length_le p
        refine ⟨by rw [pairWord_length, pairWord_length, pairWord_length, List.length_singleton, pow_one]; omega, ?_⟩
        cases remAns with
        | nil => exact ⟨ok, pref, [], remWits, by simp [step], hl1, hl2⟩
        | cons b bs =>
          refine ⟨if ok then (if b then ver (M.nextQuery (fstWord p) pref) ((remWits.take (strideFn (fstWord p))).take
              (cw * ((M.nextQuery (fstWord p) pref).length + 1) ^ kw)) else true) else false,
            pref ++ [b], bs, remWits.drop (strideFn (fstWord p)), ?_, by simp at hl1 ⊢; omega, by simp; omega⟩
          simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
            ↓reduceIte, List.headD_cons, List.tail_cons]
          cases ok <;> cases b <;> rfl)
    have hfold : ∀ (xs p : Word) (ok : Bool) (pref remAns remWits : Word), remAns.length ≤ xs.length →
        fstWord (xs.foldl (fun a c => step c a p) (pairWord [ok] (pairWord pref (pairWord remAns remWits)))) =
          [ok && checkTraceWitnesses.go M ver cw kw (strideFn (fstWord p)) (fstWord p) pref remAns remWits] := by
      intro xs; induction xs with
      | nil =>
        intro p ok pref remAns remWits hlen
        have hr : remAns = [] := by simp at hlen; exact hlen
        subst hr; simp [checkTraceWitnesses.go]
      | cons c xs ih =>
        intro p ok pref remAns remWits hlen
        cases remAns with
        | nil =>
          have hst : step c (pairWord [ok] (pairWord pref (pairWord [] remWits))) p =
              pairWord [ok] (pairWord pref (pairWord [] remWits)) := by simp [step]
          rw [List.foldl_cons, hst]
          simpa [checkTraceWitnesses.go] using ih p ok pref [] remWits (Nat.zero_le _)
        | cons b bs =>
          let okStep := if b then ver (M.nextQuery (fstWord p) pref) ((remWits.take (strideFn (fstWord p))).take
            (cw * ((M.nextQuery (fstWord p) pref).length + 1) ^ kw)) else true
          have hst : step c (pairWord [ok] (pairWord pref (pairWord (b :: bs) remWits))) p =
              pairWord [ok && okStep] (pairWord (pref ++ [b]) (pairWord bs (remWits.drop (strideFn (fstWord p))))) := by
            simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              List.headD_cons, List.tail_cons, okStep]; cases ok <;> cases b <;> rfl
          rw [List.foldl_cons, hst, ih p (ok && okStep) (pref ++ [b]) bs
            (remWits.drop (strideFn (fstWord p))) (by simp at hlen; omega)]
          simp [checkTraceWitnesses.go, okStep, Bool.and_assoc]
    exact (core_fst_of hloop).of_eq fun p => by
      simpa [checkTraceWitnesses] using hfold (List.replicate (M.qBound (fstWord p).length) true) p true []
        ((sndWord p).take (M.qBound (fstWord p).length)) ((sndWord p).drop (M.qBound (fstWord p).length)) (by simp)
  let G : OptPMachine := {
    wCoeff := wCoeff, wDeg := wDeg, zBound := M.qBound
    valid := fun x w =>
      checkTraceWitnesses M ver cw kw (strideFn x) x (w.take (M.qBound x.length)) (w.drop (M.qBound x.length))
    val := fun x w => bitsToNatMSB (w.take (M.qBound x.length))
    valid_poly := hvalid_poly
    val_poly := core_comp core_natToBin_bitsToNatMSB
      ((core_take_by_len core_snd (core_comp ⟨wq⟩ core_fst)).of_eq fun _ => by simp)
    nonempty := fun x => ⟨List.replicate (wCoeff * (x.length + 1) ^ wDeg) false, by simp, by
      unfold checkTraceWitnesses; rw [checkTraceWitnesses_go_true_iff]; intro i hi hbi
      have hmem : (List.replicate (wCoeff * (x.length + 1) ^ wDeg) false).take (M.qBound x.length) =
          List.replicate (min (M.qBound x.length) (wCoeff * (x.length + 1) ^ wDeg)) false := List.take_replicate
      simp only [hmem, List.getElem_replicate] at hbi; cases hbi⟩
    val_lt := fun x w _ _ =>
      lt_of_lt_of_le (bitsToNatMSB_lt_two_pow _) (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
  }
  have hG_exact : ∀ x : Word, G.optMax x = bitsToNatMSB (M.runTrace x) := fun x => by
    set qn := M.qBound x.length; have hqn_le : qn + qn * strideFn x ≤ G.witLen x := htot_le x
    apply Nat.le_antisymm
    · obtain ⟨w, hw_len, hw_val, hw_eq⟩ := G.optMax_attained x; rw [← hw_eq]
      have hans_len : (w.take qn).length = qn := by rw [List.length_take, hw_len]; exact Nat.min_eq_left (by omega)
      refine (lexMax_valid_trace_le_true_trace M x (w.take qn) hans_len fun i hi hbi => ?_).1
      have hchk :=
        (checkTraceWitnesses_go_true_iff M ver cw kw (strideFn x) x [] (w.take qn) (w.drop qn)).mp hw_val i hi hbi
      simp only [List.nil_append] at hchk; set q_i := M.nextQuery x ((w.take qn).take i)
      have hwi_le := hwit_le_stride x ((w.take qn).take i)
        (by rw [List.length_take]; exact (Nat.min_le_right _ _).trans (by omega))
      have hdrop_len : strideFn x ≤ ((w.drop qn).drop (i * strideFn x)).length := by
        simp only [List.length_drop, hw_len]
        have himul := Nat.mul_le_mul_right (strideFn x) (by omega : i + 1 ≤ qn)
        rw [Nat.add_mul, Nat.one_mul] at himul; omega
      exact (hspec q_i).mpr
        ⟨_, by rw [List.length_take, List.length_take, Nat.min_eq_left hdrop_len, Nat.min_eq_left hwi_le], hchk⟩
    · have hslice_exists : ∀ (i : ℕ) (_hi : i < qn), ∃ s : Word, s.length = strideFn x ∧
          ((M.runTrace x).getD i false = true → let q_i := M.nextQuery x ((M.runTrace x).take i)
            ver q_i (s.take (cw * (q_i.length + 1) ^ kw)) = true) := fun i hi => by
        by_cases hbi : (M.runTrace x).getD i false = true
        · set q_i := M.nextQuery x ((M.runTrace x).take i)
          have hor : M.oracle q_i = true := by
            have := M.runTraceStep_getElem x hi
            rw [← M.runTraceStep_take x (Nat.le_of_lt hi)] at this; exact this.symm.trans hbi
          obtain ⟨u, hu_len, hu_ver⟩ := (hspec q_i).mp hor
          have hwi_le : cw * (q_i.length + 1) ^ kw ≤ strideFn x :=
            hwit_le_stride x ((M.runTrace x).take i) (by simp)
          refine ⟨u ++ List.replicate (strideFn x - cw * (q_i.length + 1) ^ kw) false,
            by simp only [List.length_append, hu_len, List.length_replicate]; omega, fun _ => ?_⟩
          dsimp only
          have htk : (u ++ List.replicate (strideFn x - cw * (q_i.length + 1) ^ kw) false).take
              (cw * (q_i.length + 1) ^ kw) = u := by
            rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
          rwa [htk]
        · exact ⟨List.replicate (strideFn x) false, by simp, fun h => absurd h hbi⟩
      choose sliceFn hslice_len hslice_ok using hslice_exists
      have hlen_map : ∀ l : List (Fin qn),
          (l.flatMap fun j => sliceFn j.val j.isLt).length = l.length * strideFn x := fun l => by
        induction l with | nil => simp | cons _ _ ihl => simp [hslice_len, ihl, Nat.add_mul, Nat.add_comm]
      let wits : Word := (List.finRange qn).flatMap (fun i => sliceFn i.val i.isLt)
      have hwits_len : wits.length = qn * strideFn x := by simpa [wits] using hlen_map (List.finRange qn)
      let pad := List.replicate (G.witLen x - (qn + qn * strideFn x)) false; let wStar := M.runTrace x ++ wits ++ pad
      have hwStar_len : wStar.length = G.witLen x := by
        simp only [wStar, List.length_append, M.runTrace_length, hwits_len, pad, List.length_replicate]; omega
      have htake_star : wStar.take qn = M.runTrace x := by
        simp only [wStar, List.append_assoc]
        rw [List.take_append_of_le_length (by simp [qn]), List.take_of_length_le (by simp [qn])]
      have hdrop_star : wStar.drop qn = wits ++ pad := by
        simp only [wStar, List.append_assoc]; rw [List.drop_append_of_le_length (by simp [qn])]; simp [qn]
      have hwits_slice : ∀ (i : ℕ) (hi : i < qn),
          ((wits ++ pad).drop (i * strideFn x)).take (strideFn x) = sliceFn i hi := fun i hi => by
        have hsplit : wits = ((List.finRange qn).take i).flatMap (fun j => sliceFn j.val j.isLt) ++
            ((List.finRange qn).drop i).flatMap (fun j => sliceFn j.val j.isLt) := by
          rw [← List.flatMap_append, List.take_append_drop]
        rw [hsplit, List.append_assoc]
        have hpre_len : (((List.finRange qn).take i).flatMap fun j => sliceFn j.val j.isLt).length =
            i * strideFn x := by
          rw [hlen_map, List.length_take, List.length_finRange, Nat.min_eq_left (Nat.le_of_lt hi)]
        have hdrop_fin : (List.finRange qn).drop i = ⟨i, hi⟩ :: (List.finRange qn).drop (i + 1) := by
          have h := List.drop_eq_getElem_cons (l := List.finRange qn) (i := i) (by simp [hi]); simpa using h
        rw [← hpre_len, List.drop_left, hdrop_fin, List.flatMap_cons, List.append_assoc,
          List.take_append_of_le_length (by rw [hslice_len]), List.take_of_length_le (by rw [hslice_len])]
      have hvalid_star : G.valid x wStar = true := by
        show checkTraceWitnesses M ver cw kw (strideFn x) x (wStar.take qn) (wStar.drop qn) = true
        rw [htake_star, hdrop_star]; unfold checkTraceWitnesses; rw [checkTraceWitnesses_go_true_iff]
        intro i hi hbi; have hi' : i < qn := by simpa [M.runTrace_length] using hi
        simp only [List.nil_append, hwits_slice i hi']
        have hgd : (M.runTrace x).getD i false = true := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact hbi
        exact hslice_ok i hi' hgd
      rw [show bitsToNatMSB (M.runTrace x) = G.val x wStar by show _ = bitsToNatMSB (wStar.take qn); rw [htake_star]]
      exact G.le_optMax hwStar_len hvalid_star
  refine ⟨G.optMax, ⟨G, hMq, fun _ => rfl⟩,
    fun x => x, fun x a => M.finish x (natToBitsMSB (M.qBound x.length) a), core_id, ?_, fun x => ?_⟩
  · have hmsb : CorePolyTimeFn (fun p => natToBitsMSB (M.qBound (fstWord p).length) (binToNat (sndWord p))) := by
      have hq_p : CorePolyTimeFn (fun p => List.replicate (M.qBound (fstWord p).length) true) := core_comp ⟨wq⟩ core_fst
      have hpad : CorePolyTimeFn (fun p => let k := M.qBound (fstWord p).length
          ((sndWord p ++ List.replicate k false).take k).reverse) :=
        core_comp core_reverse_word
          ((core_take_by_len (core_append core_snd (core_replicate_by_len false hq_p)) hq_p).of_eq fun _ => by simp)
      refine hpad.of_eq fun p => ?_
      set k := M.qBound (fstWord p).length; set y := sndWord p
      set w := ((y ++ List.replicate k false).take k).reverse
      have hw_len : w.length = k := by simp [w]
      have hw_val : bitsToNatMSB w = binToNat y % 2 ^ k := by
        rw [← binToNat_reverse]; simp only [w, List.reverse_reverse]
        have hbin_take : ∀ (n : ℕ) (xs : Word),
            binToNat ((xs ++ List.replicate n false).take n) = binToNat xs % 2 ^ n := by
          intro n; induction n with
          | zero => intro xs; simp [binToNat, Nat.mod_one]
          | succ n ihn =>
            intro xs; cases xs with
            | nil =>
              have hz : ∀ m, binToNat (List.replicate m false) = 0 := fun m => by
                induction m with | zero => rfl | succ m ihm => simp [List.replicate_succ, binToNat, ihm]
              rw [List.nil_append, List.take_replicate, Nat.min_self, hz (n + 1)]; simp [binToNat]
            | cons b bs =>
              simp only [List.cons_append, List.take_succ_cons, binToNat, pow_succ']
              have hrep : (bs ++ List.replicate (n + 1) false).take n = (bs ++ List.replicate n false).take n := by
                rw [List.take_append, List.take_append, List.take_replicate, List.take_replicate]; congr 2; omega
              rw [hrep, ihn bs]
              have hdiv : ((if b then 1 else 0) + 2 * binToNat bs) / 2 = binToNat bs := by cases b <;> (simp; try omega)
              have hrem : ((if b then 1 else 0) + 2 * binToNat bs) % 2 = if b then 1 else 0 := by cases b <;> simp
              exact (by rw [Nat.mod_mul, hdiv, hrem] : ((if b then 1 else 0) + 2 * binToNat bs) % (2 * 2 ^ n) = _).symm
        exact hbin_take k y
      have hmsb_eq := natToBitsMSB_bitsToNatMSB w; rw [hw_len, hw_val] at hmsb_eq
      exact hmsb_eq.symm.trans (bitsToNatMSB_inj_of_length_eq (by simp)
        (by rw [bitsToNatMSB_natToBitsMSB_mod, bitsToNatMSB_natToBitsMSB_mod, Nat.mod_mod]))
    exact (core_comp M.finish_poly (core_pair core_fst hmsb)).of_eq fun _ => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  · rw [hMeq x, FPNPMachine.eval, hG_exact x]; dsimp only
    rw [show natToBitsMSB (M.qBound x.length) (bitsToNatMSB (M.runTrace x)) = M.runTrace x by
      simpa only [M.runTrace_length] using natToBitsMSB_bitsToNatMSB (M.runTrace x)]

/-- **Exact Characterization (`FP^{NP[k]} = FP(OptP[k])`):** for every constant `k : ℕ`,
`InFPNPConst k f ↔ OptPClosure (fun _ => k) f`. -/
theorem fpNPConst_iff_optPClosure_const (k : ℕ) (f : Word → ℕ) :
    InFPNPConst k f ↔ OptPClosure (fun _ => k) f :=
  ⟨fpNP_subset_metricRed_optP,
   fun ⟨_, hg, hred⟩ => fpNPConst_downward_closed_metricRed hred (optPConst_subset_fpNPConst hg)⟩

/-- **Exact Characterization (`FP^{NP[O(log n)]} = FP(OptP[O(log n)])`):**
`InFPNPLog f ↔ OptPLogClosure f`. -/
theorem fpNPLog_iff_optPLogClosure (f : Word → ℕ) :
    InFPNPLog f ↔ OptPLogClosure f :=
  ⟨fun ⟨c, d, h⟩ =>
      let ⟨g, hg, hred⟩ := fpNP_subset_metricRed_optP h
      ⟨g, ⟨c, d, hg⟩, hred⟩,
   fun ⟨_, hg, hred⟩ => fpNPLog_downward_closed_metricRed hred (optPLog_subset_fpNPLog hg)⟩

/-- **Exact Characterization (`FP^{NP} = FP(OptP)`):**
`InFPNP f ↔ OptPPolyClosure f`. -/
theorem fpNP_iff_optPPolyClosure (f : Word → ℕ) :
    InFPNP f ↔ OptPPolyClosure f :=
  ⟨fun ⟨c, d, h⟩ =>
      let ⟨g, hg, hred⟩ := fpNP_subset_metricRed_optP h
      ⟨g, ⟨c, d, hg⟩, hred⟩,
   fun ⟨_, hg, hred⟩ => fpNP_downward_closed_metricRed hred (optP_subset_fpNP hg)⟩

/-! ## Section 3A: Concrete CNF, `MAX-WEIGHT-SAT ∈ OptP`, `MAX-CLAUSE-SAT`, and `MAX-CLIQUE ∈ OptP[O(log n)]` -/

private theorem decodeCNF_unpair_spec {u : Word} {n : ℕ} {cs : List CNFClause}
    (hdec : decodeCNF u = some (n, cs)) :
    isPairWord u = true ∧ (fstWord u).all id = true ∧ (fstWord u).length = n ∧
    decodeCNFClausesAux (sndWord u).length (sndWord u) = some cs := by
  unfold decodeCNF at hdec
  cases hu : unpairWord u with
  | none => simp [hu] at hdec
  | some pr =>
    rcases pr with ⟨nW, csW⟩; simp only [hu] at hdec; split_ifs at hdec with hall
    cases hcs : decodeCNFClausesAux csW.length csW with
    | none => simp [hcs] at hdec
    | some cs' =>
      simp only [hcs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdec
      rcases hdec with ⟨rfl, rfl⟩
      exact ⟨PNP.HeytingRefutationLattice.isPairWord_iff.mpr ⟨nW, csW, hu⟩,
        by simpa [fstWord, hu] using hall, by simp [fstWord, hu], by simpa [sndWord, hu] using hcs⟩

private theorem decodeCNF_of_parts {u : Word} (hisp : isPairWord u = true)
    (hall : (fstWord u).all id = true) {cs : List CNFClause}
    (hcs : decodeCNFClausesAux (sndWord u).length (sndWord u) = some cs) :
    decodeCNF u = some ((fstWord u).length, cs) := by
  obtain ⟨nW, csW, hu⟩ := PNP.HeytingRefutationLattice.isPairWord_iff.mp hisp
  have hfst : fstWord u = nW := by simp [fstWord, hu]
  have hsnd : sndWord u = csW := by simp [sndWord, hu]
  rw [hfst] at hall ⊢; rw [hsnd] at hcs; simp [decodeCNF, hu, hall, hcs]

private theorem decodeGraph_n_le {u : Word} {n : ℕ} {adj : Word}
    (hdec : decodeGraph u = some (n, adj)) : n ≤ u.length := by
  simp only [decodeGraph] at hdec
  cases hu : unpairWord u with
  | none => simp [hu] at hdec
  | some pr =>
    rcases pr with ⟨nW, adj'⟩; simp only [hu] at hdec; split_ifs at hdec with hall
    simp only [Option.some.injEq, Prod.mk.injEq] at hdec; rcases hdec with ⟨rfl, _⟩
    have hfst : fstWord u = nW := by simp [fstWord, hu]
    rw [← hfst]; exact PNP.HeytingRefutationLattice.fstWord_length_le u

/-- **Flagship Theorem 2A (`maxWeightSat_in_optP`):**
concrete `MAX-WEIGHT-SAT` (`maxWeightSatWord`) belongs to `OptP`. -/
theorem maxWeightSat_in_optP : OptP maxWeightSatWord := by
  have hisp_u : CorePolyTimeFn (fun p => [isPairWord (fstWord p)]) :=
    core_comp ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr bmPolyTimeFn_isPairWord) core_fst
  have hall_n : CorePolyTimeFn (fun p => [(fstWord (fstWord p)).all id]) :=
    core_comp core_allTrue (core_fst_of core_fst)
  have ha_p : CorePolyTimeFn (fun p => (sndWord p).tail.take (fstWord (fstWord p)).length) :=
    core_take_by_len (core_tailW_of core_snd) (core_fst_of core_fst)
  have htri : CorePolyTimeFn (fun p =>
      let res := evalCNFWordTriple (sndWord (fstWord p)).length (sndWord (fstWord p))
        ((sndWord p).tail.take (fstWord (fstWord p)).length)
      pairWord [res.1] (pairWord [res.2.1] (natToBin res.2.2))) :=
    (core_comp core_evalCNFWordTriple (core_pair (core_snd_of core_fst) ha_p)).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  let validFn : Word → Word → Bool := fun u w =>
    if !w.headD false then true
    else
      let res := evalCNFWordTriple (sndWord u).length (sndWord u) (w.tail.take (fstWord u).length)
      isPairWord u && (fstWord u).all id && res.1 && res.2.1
  let valFn : Word → Word → ℕ := fun u w =>
    if !w.headD false then 0 else bitsToNatMSB (w.tail.take (fstWord u).length)
  have hvalid_poly : CorePolyTimeFn (fun p => [validFn (fstWord p) (sndWord p)]) :=
    (core_ite (core_headBit_of core_snd)
      (core_iteBool hisp_u (core_iteBool hall_n
        (core_ite (core_headBit_of (core_fst_of htri))
          (core_ite (core_headBit_of (core_fst_of (core_snd_of htri))) (core_const [true]) (core_const [false]))
          (core_const [false])) (core_const [false])) (core_const [false]))
      (core_const [true])).of_eq fun p => by
      dsimp only [validFn]
      cases sndWord p with
      | nil => rfl
      | cons b _ =>
        cases b with
        | false => rfl
        | true =>
          simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases isPairWord (fstWord p) <;> cases (fstWord (fstWord p)).all id <;>
            cases (evalCNFWordTriple (sndWord (fstWord p)).length (sndWord (fstWord p))
              ((true :: _).tail.take (fstWord (fstWord p)).length)).1 <;>
            cases (evalCNFWordTriple (sndWord (fstWord p)).length (sndWord (fstWord p))
              ((true :: _).tail.take (fstWord (fstWord p)).length)).2.1 <;> rfl
  have hval_poly : CorePolyTimeFn (fun p => natToBin (valFn (fstWord p) (sndWord p))) :=
    (core_ite (core_headBit_of core_snd) (core_comp core_natToBin_bitsToNatMSB ha_p) (core_const [])).of_eq fun p => by
      dsimp only [valFn]; cases sndWord p with | nil => simp | cons b _ => cases b <;> simp
  let M : OptPMachine := {
    wCoeff := 1, wDeg := 1, zBound := fun n => n + 1, valid := validFn, val := valFn
    valid_poly := hvalid_poly, val_poly := hval_poly
    nonempty := fun u => ⟨List.replicate (1 * (u.length + 1) ^ 1) false, by simp, by
      simp [validFn, pow_one, List.replicate_succ]⟩
    val_lt := fun u w _ _ => by
      dsimp only [valFn]; split_ifs with hb
      · exact Nat.two_pow_pos _
      · have h1 := List.length_take_le (fstWord u).length w.tail
        have h2 := PNP.HeytingRefutationLattice.fstWord_length_le u
        exact lt_of_lt_of_le (bitsToNatMSB_lt_two_pow _) (Nat.pow_le_pow_right (by decide) (by omega))
  }
  refine ⟨1, 1, M, fun n => by simp [M], fun u => Nat.le_antisymm ?_ ?_⟩
  · unfold maxWeightSatWord
    cases hdec : decodeCNF u with
    | none => exact Nat.zero_le _
    | some φ =>
      rcases φ with ⟨n, cs⟩
      by_cases hne : ((wordsOfLen n).filter (fun a => evalCNF a cs = true)).Nonempty
      · obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup _ hne bitsToNatMSB
        dsimp only [maxWeightSatCNF]; rw [hsup]
        obtain ⟨ha_len, ha_sat⟩ := Finset.mem_filter.mp ha; rw [mem_wordsOfLen] at ha_len
        obtain ⟨hn_le, _⟩ := decodeCNF_bounds hdec
        obtain ⟨hisp, hall, hfl, hcs⟩ := decodeCNF_unpair_spec hdec
        let w := true :: (a ++ List.replicate (u.length - n) false)
        have hw_len : w.length = M.witLen u := by
          simp only [w, M, OptPMachine.witLen, List.length_cons, List.length_append, ha_len,
            List.length_replicate, Nat.one_mul, pow_one]; omega
        have htk : w.tail.take (fstWord u).length = a := by
          simp only [w, hfl, List.tail_cons]
          rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        obtain ⟨ht1, ht2⟩ := evalCNFWordTriple_spec (sndWord u).length (sndWord u) a
        have hvalid_w : M.valid u w = true := by
          dsimp only [M, validFn]; rw [htk]; simp [w, hisp, hall, ht1, hcs, (ht2 cs hcs).1, ha_sat]
        have hval_w : M.val u w = bitsToNatMSB a := by dsimp only [M, valFn]; rw [htk]; simp [w]
        rw [← hval_w]; exact M.le_optMax hw_len hvalid_w
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [maxWeightSatCNF, hne]
  · obtain ⟨w, hw_len, hw_val, hw_eq⟩ := M.optMax_attained u
    rw [← hw_eq]; dsimp only [M, validFn, valFn] at hw_val ⊢
    by_cases hb : (!w.headD false) = true
    · simp only [hb, ↓reduceIte]; exact Nat.zero_le _
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hw_val ⊢
      obtain ⟨⟨⟨hisp, hall⟩, hok⟩, hsat⟩ := hw_val
      obtain ⟨ht1, ht2⟩ := evalCNFWordTriple_spec (sndWord u).length (sndWord u) (w.tail.take (fstWord u).length)
      have hisSome : (decodeCNFClausesAux (sndWord u).length (sndWord u)).isSome = true := ht1.symm.trans hok
      cases hcs : decodeCNFClausesAux (sndWord u).length (sndWord u) with
      | none => simp [hcs] at hisSome
      | some cs =>
        rw [maxWeightSatWord, decodeCNF_of_parts hisp hall hcs]
        have ha_len : (w.tail.take (fstWord u).length).length = (fstWord u).length := by
          have hfl := PNP.HeytingRefutationLattice.fstWord_length_le u
          have hwl : w.length = u.length + 1 := by simpa [M, OptPMachine.witLen] using hw_len
          rw [List.length_take, List.length_tail, hwl]; exact Nat.min_eq_left (by omega)
        exact Finset.le_sup (f := bitsToNatMSB)
          (Finset.mem_filter.mpr ⟨mem_wordsOfLen.mpr ha_len, (ht2 cs hcs).1.symm.trans hsat⟩)

/-- **Flagship Theorem 2B (`maxClauseSat_in_optPLog`):**
concrete `MAX-CLAUSE-SAT` (`maxClauseSatWord`) belongs to `OptP[O(log n)]`. -/
theorem maxClauseSat_in_optPLog : OptPLog maxClauseSatWord := by
  have hisp_u : CorePolyTimeFn (fun p => [isPairWord (fstWord p)]) :=
    core_comp ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr bmPolyTimeFn_isPairWord) core_fst
  have hall_n : CorePolyTimeFn (fun p => [(fstWord (fstWord p)).all id]) :=
    core_comp core_allTrue (core_fst_of core_fst)
  have ha_p : CorePolyTimeFn (fun p => (sndWord p).take (fstWord (fstWord p)).length) :=
    core_take_by_len core_snd (core_fst_of core_fst)
  have htri : CorePolyTimeFn (fun p =>
      let res := evalCNFWordTriple (sndWord (fstWord p)).length (sndWord (fstWord p))
        ((sndWord p).take (fstWord (fstWord p)).length)
      pairWord [res.1] (pairWord [res.2.1] (natToBin res.2.2))) :=
    (core_comp core_evalCNFWordTriple (core_pair (core_snd_of core_fst) ha_p)).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  let valFn : Word → Word → ℕ := fun u w =>
    let res := evalCNFWordTriple (sndWord u).length (sndWord u) (w.take (fstWord u).length)
    if isPairWord u && (fstWord u).all id && res.1 then res.2.2 else 0
  have hval_poly : CorePolyTimeFn (fun p => natToBin (valFn (fstWord p) (sndWord p))) :=
    (core_iteBool hisp_u (core_iteBool hall_n
      (core_ite (core_headBit_of (core_fst_of htri)) (core_snd_of (core_snd_of htri)) (core_const []))
      (core_const [])) (core_const [])).of_eq fun p => by
      dsimp only [valFn]; simp only [fstWord_pairWord, sndWord_pairWord]
      cases isPairWord (fstWord p) <;> cases (fstWord (fstWord p)).all id <;>
        cases (evalCNFWordTriple (sndWord (fstWord p)).length (sndWord (fstWord p))
          ((sndWord p).take (fstWord (fstWord p)).length)).1 <;> simp
  let M : OptPMachine := {
    wCoeff := 1, wDeg := 1, zBound := fun n => 1 * Nat.log 2 (n + 2) + 1
    valid := fun _ _ => true, val := valFn, valid_poly := core_const [true], val_poly := hval_poly
    nonempty := fun u => ⟨List.replicate (1 * (u.length + 1) ^ 1) false, by simp, rfl⟩
    val_lt := fun u w _ _ => by
      dsimp only [valFn]; split_ifs with hcond
      · simp only [Bool.and_eq_true] at hcond; obtain ⟨⟨hisp, hall⟩, hok⟩ := hcond
        obtain ⟨ht1, ht2⟩ := evalCNFWordTriple_spec (sndWord u).length (sndWord u) (w.take (fstWord u).length)
        have hisSome : (decodeCNFClausesAux (sndWord u).length (sndWord u)).isSome = true := ht1.symm.trans hok
        cases hcs : decodeCNFClausesAux (sndWord u).length (sndWord u) with
        | none => simp [hcs] at hisSome
        | some cs =>
          have hle1 : (evalCNFWordTriple (sndWord u).length (sndWord u)
              (w.take (fstWord u).length)).2.2 ≤ cs.length := by
            rw [(ht2 cs hcs).2]; exact satClauseCount_le _ _
          have hle2 : cs.length ≤ u.length := (decodeCNF_bounds (decodeCNF_of_parts hisp hall hcs)).2
          have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (u.length + 2)
          simp only [Nat.one_mul]; omega
      · exact Nat.two_pow_pos _
  }
  refine ⟨1, 1, M, fun _ => le_rfl, fun u => Nat.le_antisymm ?_ ?_⟩
  · unfold maxClauseSatWord
    cases hdec : decodeCNF u with
    | none => exact Nat.zero_le _
    | some φ =>
      rcases φ with ⟨n, cs⟩
      have hne : (wordsOfLen n).Nonempty := ⟨List.replicate n false, mem_wordsOfLen.mpr (by simp)⟩
      obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup _ hne (fun a => satClauseCount a cs)
      dsimp only [maxClauseSatCNF]; rw [hsup]
      have ha_len : a.length = n := mem_wordsOfLen.mp ha
      obtain ⟨hn_le, _⟩ := decodeCNF_bounds hdec
      obtain ⟨hisp, hall, hfl, hcs⟩ := decodeCNF_unpair_spec hdec
      let w := a ++ List.replicate (u.length + 1 - n) false
      have hw_len : w.length = M.witLen u := by
        simp only [w, M, OptPMachine.witLen, List.length_append, ha_len, List.length_replicate,
          Nat.one_mul, pow_one]; omega
      have htk : w.take (fstWord u).length = a := by
        simp only [w, hfl]; rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      obtain ⟨ht1, ht2⟩ := evalCNFWordTriple_spec (sndWord u).length (sndWord u) a
      have hval_w : M.val u w = satClauseCount a cs := by
        dsimp only [M, valFn]; rw [htk]; simp [hisp, hall, ht1, hcs, (ht2 cs hcs).2]
      rw [← hval_w]; exact M.le_optMax hw_len rfl
  · obtain ⟨w, hw_len, _, hw_eq⟩ := M.optMax_attained u
    rw [← hw_eq]; dsimp only [M, valFn]; split_ifs with hcond
    · simp only [Bool.and_eq_true] at hcond; obtain ⟨⟨hisp, hall⟩, hok⟩ := hcond
      obtain ⟨ht1, ht2⟩ := evalCNFWordTriple_spec (sndWord u).length (sndWord u) (w.take (fstWord u).length)
      have hisSome : (decodeCNFClausesAux (sndWord u).length (sndWord u)).isSome = true := ht1.symm.trans hok
      cases hcs : decodeCNFClausesAux (sndWord u).length (sndWord u) with
      | none => simp [hcs] at hisSome
      | some cs =>
        rw [maxClauseSatWord, decodeCNF_of_parts hisp hall hcs, (ht2 cs hcs).2]
        have ha_len : (w.take (fstWord u).length).length = (fstWord u).length := by
          have hfl := PNP.HeytingRefutationLattice.fstWord_length_le u
          have hwl : w.length = u.length + 1 := by simpa [M, OptPMachine.witLen] using hw_len
          rw [List.length_take, hwl]; exact Nat.min_eq_left (by omega)
        exact Finset.le_sup (f := fun a => satClauseCount a cs) (mem_wordsOfLen.mpr ha_len)
    · exact Nat.zero_le _

/-- **Flagship Theorem 2C (`maxClique_in_optPLog`):**
concrete `MAX-CLIQUE` (`maxCliqueWord`) belongs to `OptP[O(log n)]`. -/
theorem maxClique_in_optPLog : OptPLog maxCliqueWord := by
  have hisp_u : CorePolyTimeFn (fun p => [isPairWord (fstWord p)]) :=
    core_comp ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr bmPolyTimeFn_isPairWord) core_fst
  have hall_n : CorePolyTimeFn (fun p => [(fstWord (fstWord p)).all id]) :=
    core_comp core_allTrue (core_fst_of core_fst)
  have hsel : CorePolyTimeFn (fun p => (sndWord p).take (fstWord (fstWord p)).length) :=
    core_take_by_len core_snd (core_fst_of core_fst)
  have hvalCore : CorePolyTimeFn (fun p =>
      let u := fstWord p
      if isPairWord u && (fstWord u).all id then
        let n := (fstWord u).length; let sel := (sndWord p).take n
        if isClique n (sndWord u) sel then natToBin (cliqueSize sel) else []
      else []) :=
    (core_iteBool hisp_u (core_iteBool hall_n
      (core_iteBool core_isClique_packed (core_comp core_cliqueSize hsel) (core_const []))
      (core_const [])) (core_const [])).of_eq fun p => by
        by_cases h1 : isPairWord (fstWord p) = true
        · by_cases h2 : (fstWord (fstWord p)).all id = true
          · by_cases h3 : isClique (fstWord (fstWord p)).length (sndWord (fstWord p))
                ((sndWord p).take (fstWord (fstWord p)).length) = true
            · simp [h1, h2, h3]
            · simp [h1, h2, Bool.eq_false_iff.mpr h3]
          · simp [h1, Bool.eq_false_iff.mpr h2]
        · simp [Bool.eq_false_iff.mpr h1]
  have hval_fp : InFP (fun p =>
      match decodeGraph (fstWord p) with
      | none => 0
      | some (n, adj) =>
        let sel := (sndWord p).take n; if isClique n adj sel then cliqueSize sel else 0) := by
    refine hvalCore.of_eq fun p => ?_
    simp only [decodeGraph]
    cases hu : unpairWord (fstWord p) with
    | none => simp [isPairWord_eq_false_of_unpair_none hu]
    | some pr =>
      rcases pr with ⟨nW, adj⟩
      have hisp : isPairWord (fstWord p) = true := PNP.HeytingRefutationLattice.isPairWord_iff.mpr ⟨nW, adj, hu⟩
      have hfst : fstWord (fstWord p) = nW := by change ((unpairWord (fstWord p)).getD ([], [])).1 = nW; rw [hu]; rfl
      have hsnd : sndWord (fstWord p) = adj := by change ((unpairWord (fstWord p)).getD ([], [])).2 = adj; rw [hu]; rfl
      simp only [hisp, hfst, hsnd, Bool.true_and]
      cases ha : nW.all id with
      | false => simp
      | true => simp only [↓reduceIte]; cases isClique nW.length adj ((sndWord p).take nW.length) <;> simp
  let valFn : Word → Word → ℕ := fun u w =>
    match decodeGraph u with
    | none => 0
    | some (n, adj) => let sel := w.take n; if isClique n adj sel then cliqueSize sel else 0
  let M : OptPMachine := {
    wCoeff := 1, wDeg := 1, zBound := fun n => 1 * Nat.log 2 (n + 2) + 1
    valid := fun _ _ => true, val := valFn, valid_poly := core_const [true], val_poly := hval_fp
    nonempty := fun u => ⟨List.replicate (1 * (u.length + 1) ^ 1) false, by simp, rfl⟩
    val_lt := fun u w _ _ => by
      dsimp only [valFn]
      cases hdec : decodeGraph u with
      | none => exact Nat.two_pow_pos _
      | some pr =>
        rcases pr with ⟨n, adj⟩; dsimp only; split_ifs with hc
        · have hn := decodeGraph_n_le hdec
          have hsz : cliqueSize (w.take n) ≤ n := List.count_le_length.trans (List.length_take_le n w)
          have hpow := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (u.length + 2)
          simp only [Nat.one_mul]; omega
        · exact Nat.two_pow_pos _
  }
  refine ⟨1, 1, M, fun _ => le_rfl, fun u => Nat.le_antisymm ?_ ?_⟩
  · unfold maxCliqueWord
    cases hdec : decodeGraph u with
    | none => exact Nat.zero_le _
    | some pr =>
      rcases pr with ⟨n, adj⟩; have hn := decodeGraph_n_le hdec
      have hne : ((wordsOfLen n).filter (fun sel => isClique n adj sel = true)).Nonempty :=
        ⟨List.replicate n false, Finset.mem_filter.mpr ⟨mem_wordsOfLen.mpr (by simp), isClique_replicate_false n adj⟩⟩
      obtain ⟨sel, hsel, hsup⟩ := Finset.exists_mem_eq_sup _ hne cliqueSize
      dsimp only [maxCliqueGraph]; rw [hsup]
      obtain ⟨hsel_len, hsel_clq⟩ := Finset.mem_filter.mp hsel
      have hlen : sel.length = n := mem_wordsOfLen.mp hsel_len
      let w : Word := sel ++ List.replicate (u.length + 1 - n) false
      have hw_len : w.length = M.witLen u := by
        simp only [w, M, OptPMachine.witLen, List.length_append, hlen, List.length_replicate,
          Nat.one_mul, pow_one]; omega
      have htake : w.take n = sel := by
        simp only [w]; rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      rw [show cliqueSize sel = M.val u w by simp [M, valFn, hdec, htake, hsel_clq]]
      exact M.le_optMax hw_len rfl
  · obtain ⟨w, hw_len, _, hw_eq⟩ := M.optMax_attained u
    rw [← hw_eq]; dsimp only [M, valFn]
    cases hdec : decodeGraph u with
    | none => exact Nat.zero_le _
    | some pr =>
      rcases pr with ⟨n, adj⟩; have hn := decodeGraph_n_le hdec
      rw [maxCliqueWord, hdec]; dsimp only [maxCliqueGraph]; split_ifs with hclq
      · have hwl : w.length = u.length + 1 := by simpa [M, OptPMachine.witLen] using hw_len
        have hlen : (w.take n).length = n := by rw [List.length_take, hwl]; exact Nat.min_eq_left (by omega)
        exact Finset.le_sup (f := cliqueSize) (Finset.mem_filter.mpr ⟨mem_wordsOfLen.mpr hlen, hclq⟩)
      · exact Nat.zero_le _

/-! ## Section 3B: Direct Cook–Levin `BinaryMachine → CNF` Tableau & `MAX-WEIGHT-SAT` Completeness -/

/-- State control-space size `Q := p.length + 1` for the direct CNF Cook–Levin tableau. -/
def cnfTabQ (p : BinaryMachine.Program) : ℕ := bmTabQ p

/-- Flat-window cell width `W := 2 * T + nx + m + 2` for the direct CNF Cook–Levin tableau. -/
def cnfTabW (nx m T : ℕ) : ℕ := bmTabW nx m T

/-- Number of Boolean variables per time slice in `bmTableauCNF`:
`Q` state bits, `W` head bits, `W` non-blank bits, `W` cell-value bits, `3` head-symbol bits,
and `6` action-opcode bits. -/
def cnfTabFrame (p : BinaryMachine.Program) (nx m T : ℕ) : ℕ :=
  cnfTabQ p + 3 * cnfTabW nx m T + 9

/-- Total number of variables in `bmTableauCNF p x m T`: `m` leading witness bits plus `(T + 1)`
time slices of width `cnfTabFrame p x.length m T`. -/
def cnfTabVarCount (p : BinaryMachine.Program) (x : Word) (m T : ℕ) : ℕ :=
  m + (T + 1) * cnfTabFrame p x.length m T

/-- Symbol index `0 / 1 / 2` corresponding to `none / some false / some true`. -/
def cnfSymIdx : BinaryMachine.Symbol → ℕ
  | none => 0
  | some false => 1
  | some true => 2

/-- Round-trip: `bmSymOfIdx (cnfSymIdx s) = s`. -/
theorem bmSymOfIdx_cnfSymIdx (s : BinaryMachine.Symbol) : bmSymOfIdx (cnfSymIdx s) = s := by
  cases s with
  | none => rfl
  | some b => cases b <;> rfl

/-- `cnfSymIdx s < 3` for every tape symbol `s`. -/
theorem cnfSymIdx_lt_three (s : BinaryMachine.Symbol) : cnfSymIdx s < 3 := by
  cases s with
  | none => decide
  | some b => cases b <;> decide

/-- Initial-state unit clauses for slice `0` (`q = 0` true, `q > 0` false). -/
def cnfInitQClauses (m Q : ℕ) : List CNFClause :=
  (List.range Q).map fun q => [(m + q, decide (q = 0))]

/-- Initial tape/head/witness-coupling clauses for cell `i < W` at slice `0`. -/
def cnfInitCellClauses (x : Word) (m T Q W i : ℕ) : List CNFClause :=
  let h := m + Q + i
  let isv := m + Q + W + i
  let bv := m + Q + 2 * W + i
  let cH : CNFClause := [(h, decide (i = T))]
  let cIs : CNFClause := [(isv, decide (T ≤ i) && decide (i < T + x.length + m))]
  let cB : List CNFClause :=
    if i < T then [[(bv, false)]]
    else if i < T + x.length then [[(bv, x.getD (i - T) false)]]
    else if i < T + x.length + m then cnfCondIff [] bv (i - T - x.length)
    else [[(bv, false)]]
  cH :: cIs :: cB

/-- Cell-independent transition and at-most-one clauses between slice bases `B` and `B'`. -/
def cnfStepConstClauses (p : BinaryMachine.Program) (B B' Q W : ℕ) : List CNFClause :=
  let hsym := fun s => B + Q + 3 * W + s
  let act := fun op => B + Q + 3 * W + 3 + op
  let amoHsym : List CNFClause :=
    [[(hsym 0, false), (hsym 1, false)],
     [(hsym 0, false), (hsym 2, false)],
     [(hsym 1, false), (hsym 2, false)]]
  let amoAct : List CNFClause :=
    ((List.range 6).map fun o1 =>
      ((List.range 6).filter (fun o2 => decide (o1 < o2))).map fun o2 =>
        [(act o1, false), (act o2, false)]).flatten
  let amoQ : List CNFClause :=
    ((List.range Q).map fun q1 =>
      ((List.range Q).filter (fun q2 => decide (q1 < q2))).map fun q2 =>
        [(B' + q1, false), (B' + q2, false)]).flatten
  let trans : List CNFClause :=
    ((List.range Q).map fun q =>
      ((List.range 3).map fun s =>
        let qo := classifyTrans p q (bmSymOfIdx s)
        [[(B + q, false), (hsym s, false), (B' + qo.1, true)],
         [(B + q, false), (hsym s, false), (act qo.2, true)]]).flatten).flatten
  amoHsym ++ amoAct ++ amoQ ++ trans

/-- Per-cell head-symbol, head-motion, non-head preservation, and head-write clauses for cell `i < W`
between slice bases `B` and `B'`. -/
def cnfStepCellClauses (B B' Q W i : ℕ) : List CNFClause :=
  let h := B + Q + i
  let isv := B + Q + W + i
  let bv := B + Q + 2 * W + i
  let h' := B' + Q + i
  let isv' := B' + Q + W + i
  let bv' := B' + Q + 2 * W + i
  let hsym := fun s => B + Q + 3 * W + s
  let act := fun op => B + Q + 3 * W + 3 + op
  let cHsym : List CNFClause :=
    [[(h, false), (isv, true), (hsym 0, true)],
     [(h, false), (isv, false), (bv, true), (hsym 1, true)],
     [(h, false), (isv, false), (bv, false), (hsym 2, true)]]
  let cHeadStay : List CNFClause :=
    cnfCondIff [(act 0, false)] h' h ++
    cnfCondIff [(act 3, false)] h' h ++
    cnfCondIff [(act 4, false)] h' h ++
    cnfCondIff [(act 5, false)] h' h
  let cHeadLeft : List CNFClause :=
    if i + 1 < W then cnfCondIff [(act 1, false)] h' (B + Q + (i + 1))
    else [[(act 1, false), (h', false)]]
  let cHeadRight : List CNFClause :=
    if 0 < i then cnfCondIff [(act 2, false)] h' (B + Q + (i - 1))
    else [[(act 2, false), (h', false)]]
  let cNoHead : List CNFClause :=
    cnfCondIff [(h, true)] isv' isv ++ cnfCondIff [(h, true)] bv' bv
  let cHeadNoWrite : List CNFClause :=
    cnfCondIff [(h, false), (act 0, false)] isv' isv ++
    cnfCondIff [(h, false), (act 0, false)] bv' bv ++
    cnfCondIff [(h, false), (act 1, false)] isv' isv ++
    cnfCondIff [(h, false), (act 1, false)] bv' bv ++
    cnfCondIff [(h, false), (act 2, false)] isv' isv ++
    cnfCondIff [(h, false), (act 2, false)] bv' bv
  let cHeadWrite : List CNFClause :=
    [[(h, false), (act 3, false), (isv', false)],
     [(h, false), (act 3, false), (bv', false)],
     [(h, false), (act 4, false), (isv', true)],
     [(h, false), (act 4, false), (bv', false)],
     [(h, false), (act 5, false), (isv', true)],
     [(h, false), (act 5, false), (bv', true)]]
  cHsym ++ cHeadStay ++ cHeadLeft ++ cHeadRight ++ cNoHead ++ cHeadNoWrite ++ cHeadWrite

/-- Final-slice state-acceptance unit clauses prohibiting every non-accepting state at slice `T`. -/
def cnfAcceptQClauses (p : BinaryMachine.Program) (BT Q : ℕ) : List CNFClause :=
  ((List.range Q).filter (fun q => !acceptsState p q)).map fun q => [(BT + q, false)]

/-- Final-slice head-symbol acceptance clauses enforcing `some true` under the head at slice `T`. -/
def cnfAcceptCellClauses (BT Q W i : ℕ) : List CNFClause :=
  [[(BT + Q + i, false), (BT + Q + W + i, true)],
   [(BT + Q + i, false), (BT + Q + 2 * W + i, true)]]

/-- Complete list of CNF clauses of the direct Cook–Levin tableau for program `p`, input `x`,
witness length `m`, and clock `T` (assembled in prepend order for direct `CorePolyTimeFn`
compilation). -/
def bmTableauClauses (p : BinaryMachine.Program) (x : Word) (m T : ℕ) : List CNFClause :=
  let Q := cnfTabQ p
  let W := cnfTabW x.length m T
  let F := cnfTabFrame p x.length m T
  let BT := m + T * F
  let accAcceptCells := (List.range W).foldl (fun acc i => cnfAcceptCellClauses BT Q W i ++ acc) []
  let accAccept := cnfAcceptQClauses p BT Q ++ accAcceptCells
  let accSteps := (List.range T).foldl (fun acc t =>
    let B := m + t * F
    let B' := B + F
    let accCells := (List.range W).foldl (fun acc2 i => cnfStepCellClauses B B' Q W i ++ acc2) acc
    cnfStepConstClauses p B B' Q W ++ accCells) accAccept
  let accInitCells := (List.range W).foldl (fun acc i => cnfInitCellClauses x m T Q W i ++ acc) accSteps
  cnfInitQClauses m Q ++ accInitCells

/-- Direct Cook–Levin `BinaryMachine → CNF` formula `(N, clauses)` whose first `m` variables
directly carry the witness word `w ∈ {0,1}^m`. -/
def bmTableauCNF (p : BinaryMachine.Program) (x : Word) (m T : ℕ) : CNFFormula :=
  (cnfTabVarCount p x m T, bmTableauClauses p x m T)

/-- Time-slice `t` truth assignment for `bmTableauCNF` induced by witness `w`. -/
def cnfTabSliceAssign (p : BinaryMachine.Program) (x w : Word) (m T t : ℕ) : Word :=
  let st := (windowStep p)^[t] (0, (T, initWindowCells (x ++ w) T))
  let sym := (st.2.2[st.2.1]?).getD none
  let qo := classifyTrans p st.1 sym
  (List.range (cnfTabQ p)).map (fun q => decide (q = st.1)) ++
  (List.range (cnfTabW x.length m T)).map (fun i => decide (i = st.2.1)) ++
  (List.range (cnfTabW x.length m T)).map (fun i => ((st.2.2[i]?).getD none).isSome) ++
  (List.range (cnfTabW x.length m T)).map (fun i => ((st.2.2[i]?).getD none).getD false) ++
  (List.range 3).map (fun s => decide (s = cnfSymIdx sym)) ++
  (List.range 6).map (fun op => decide (op = qo.2))

/-- Full witness-preserving satisfying assignment for `bmTableauCNF p x m T`, placing `w` verbatim
in variables `0 .. m - 1`. -/
def cnfTabAssign (p : BinaryMachine.Program) (x w : Word) (m T : ℕ) : Word :=
  w ++ ((List.range (T + 1)).map (cnfTabSliceAssign p x w m T)).flatten

private theorem cnfTabSliceAssign_length (p : BinaryMachine.Program) (x w : Word) (m T t : ℕ) :
    (cnfTabSliceAssign p x w m T t).length = cnfTabFrame p x.length m T := by
  simp only [cnfTabSliceAssign, cnfTabFrame, List.length_append, List.length_map, List.length_range]
  omega

/-- `cnfTabAssign` has exact length `cnfTabVarCount p x m T` when `w.length = m`. -/
theorem cnfTabAssign_length (p : BinaryMachine.Program) (x w : Word) (m T : ℕ) (hw : w.length = m) :
    (cnfTabAssign p x w m T).length = cnfTabVarCount p x m T := by
  simp only [cnfTabAssign, cnfTabVarCount, List.length_append, hw, List.length_flatten, List.map_map]
  have hmap : (List.map (List.length ∘ cnfTabSliceAssign p x w m T) (List.range (T + 1))) =
      List.replicate (T + 1) (cnfTabFrame p x.length m T) := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp [Function.comp_def, cnfTabSliceAssign_length]
  rw [hmap, List.sum_replicate]; simp

/-- `cnfTabAssign` preserves `w` verbatim on the leading `m` variables `0 .. m - 1`. -/
theorem cnfTabAssign_take (p : BinaryMachine.Program) (x w : Word) (m T : ℕ) (hw : w.length = m) :
    (cnfTabAssign p x w m T).take m = w := by
  simp [cnfTabAssign, hw]

private theorem getD_append_left {a b : Word} {k : ℕ} (hk : k < a.length) :
    (a ++ b).getD k false = a.getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private theorem getD_append_right {a b : Word} {k : ℕ} (hk : a.length ≤ k) :
    (a ++ b).getD k false = b.getD (k - a.length) false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hk]

private theorem getD_flatten_uniform {f : ℕ → Word} {F N t off : ℕ}
    (hlen : ∀ k, (f k).length = F) (ht : t < N) (hoff : off < F) :
    (((List.range N).map f).flatten).getD (t * F + off) false = (f t).getD off false := by
  induction N generalizing t with
  | zero => omega
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton]
    have hpre : (((List.range N).map f).flatten).length = N * F := by
      rw [List.length_flatten, List.map_map]
      have hm : (List.range N).map (List.length ∘ f) = List.replicate N F := by
        apply List.ext_getElem (by simp)
        intro i _ _; simp [Function.comp_def, hlen]
      rw [hm, List.sum_replicate]; simp
    by_cases hlt : t < N
    · have hidx : t * F + off < N * F := by
        have h1 : (t + 1) * F ≤ N * F := Nat.mul_le_mul_right F hlt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      rw [getD_append_left (by rw [hpre]; exact hidx)]
      exact ih hlt
    · have heq : t = N := by omega
      subst heq
      rw [getD_append_right (by rw [hpre]; omega), hpre, Nat.add_sub_cancel_left]

private theorem cnfTabAssign_getD_wit (p : BinaryMachine.Program) (x w : Word) (m T j : ℕ)
    (hw : w.length = m) (hj : j < m) :
    (cnfTabAssign p x w m T).getD j false = w.getD j false := by
  rw [cnfTabAssign, getD_append_left (by omega)]

private theorem cnfTabAssign_getD_slice (p : BinaryMachine.Program) (x w : Word) (m T t off : ℕ)
    (hw : w.length = m) (ht : t ≤ T) (hoff : off < cnfTabFrame p x.length m T) :
    (cnfTabAssign p x w m T).getD (m + t * cnfTabFrame p x.length m T + off) false =
      (cnfTabSliceAssign p x w m T t).getD off false := by
  rw [cnfTabAssign, getD_append_right (by omega), hw, Nat.add_assoc, Nat.add_sub_cancel_left]
  exact getD_flatten_uniform (cnfTabSliceAssign_length p x w m T) (by omega) hoff

private theorem getD_map_range {f : ℕ → Bool} {n k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k false = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

private theorem getD_append_add {a b : Word} {n k : ℕ} (ha : a.length = n) :
    (a ++ b).getD (n + k) false = b.getD k false := by
  rw [getD_append_right (by omega), ha, Nat.add_sub_cancel_left]

private theorem cnfTabSliceAssign_getD_q (p : BinaryMachine.Program) (x w : Word) (m T t q : ℕ)
    (hq : q < cnfTabQ p) :
    (cnfTabSliceAssign p x w m T t).getD q false =
      decide (q = ((windowStep p)^[t] (0, (T, initWindowCells (x ++ w) T))).1) := by
  unfold cnfTabSliceAssign; simp only [List.append_assoc]
  rw [getD_append_left (by simp [hq]), getD_map_range hq]

private theorem cnfTabSliceAssign_getD_h (p : BinaryMachine.Program) (x w : Word) (m T t i : ℕ)
    (hi : i < cnfTabW x.length m T) :
    (cnfTabSliceAssign p x w m T t).getD (cnfTabQ p + i) false =
      decide (i = ((windowStep p)^[t] (0, (T, initWindowCells (x ++ w) T))).2.1) := by
  unfold cnfTabSliceAssign; simp only [List.append_assoc]
  rw [getD_append_add (by simp), getD_append_left (by simp [hi]), getD_map_range hi]

private theorem cnfTabSliceAssign_getD_is (p : BinaryMachine.Program) (x w : Word) (m T t i : ℕ)
    (hi : i < cnfTabW x.length m T) :
    (cnfTabSliceAssign p x w m T t).getD (cnfTabQ p + cnfTabW x.length m T + i) false =
      ((((windowStep p)^[t] (0, (T, initWindowCells (x ++ w) T))).2.2[i]?).getD none).isSome := by
  unfold cnfTabSliceAssign; simp only [List.append_assoc]
  rw [Nat.add_assoc, getD_append_add (by simp), getD_append_add (by simp),
    getD_append_left (by simp [hi]), getD_map_range hi]

private theorem cnfTabSliceAssign_getD_b (p : BinaryMachine.Program) (x w : Word) (m T t i : ℕ)
    (hi : i < cnfTabW x.length m T) :
    (cnfTabSliceAssign p x w m T t).getD (cnfTabQ p + 2 * cnfTabW x.length m T + i) false =
      ((((windowStep p)^[t] (0, (T, initWindowCells (x ++ w) T))).2.2[i]?).getD none).getD false := by
  unfold cnfTabSliceAssign; simp only [List.append_assoc]
  rw [show cnfTabQ p + 2 * cnfTabW x.length m T + i =
      cnfTabQ p + (cnfTabW x.length m T + (cnfTabW x.length m T + i)) by omega,
    getD_append_add (by simp), getD_append_add (by simp), getD_append_add (by simp),
    getD_append_left (by simp [hi]), getD_map_range hi]

private theorem cnfTabSliceAssign_getD_hsym (p : BinaryMachine.Program) (x w : Word) (m T t s : ℕ)
    (hs : s < 3) :
    (cnfTabSliceAssign p x w m T t).getD (cnfTabQ p + 3 * cnfTabW x.length m T + s) false =
      let st := (windowStep p)^[t] (0, (T, initWindowCells (x ++ w) T))
      decide (s = cnfSymIdx ((st.2.2[st.2.1]?).getD none)) := by
  unfold cnfTabSliceAssign; simp only [List.append_assoc]
  rw [show cnfTabQ p + 3 * cnfTabW x.length m T + s =
        cnfTabQ p + (cnfTabW x.length m T + (cnfTabW x.length m T + (cnfTabW x.length m T + s))) by omega,
    getD_append_add (by simp), getD_append_add (by simp), getD_append_add (by simp), getD_append_add (by simp),
    getD_append_left (by simp [hs]), getD_map_range hs]

private theorem cnfTabSliceAssign_getD_act (p : BinaryMachine.Program) (x w : Word) (m T t op : ℕ)
    (hop : op < 6) :
    (cnfTabSliceAssign p x w m T t).getD (cnfTabQ p + 3 * cnfTabW x.length m T + 3 + op) false =
      let st := (windowStep p)^[t] (0, (T, initWindowCells (x ++ w) T))
      decide (op = (classifyTrans p st.1 ((st.2.2[st.2.1]?).getD none)).2) := by
  unfold cnfTabSliceAssign; simp only [List.append_assoc]
  rw [show cnfTabQ p + 3 * cnfTabW x.length m T + 3 + op =
        cnfTabQ p + (cnfTabW x.length m T + (cnfTabW x.length m T + (cnfTabW x.length m T + (3 + op)))) by omega,
    getD_append_add (by simp), getD_append_add (by simp), getD_append_add (by simp),
    getD_append_add (by simp), getD_append_add (by simp), getD_map_range hop]

private theorem evalCNF_append (a : Word) (cs1 cs2 : List CNFClause) :
    evalCNF a (cs1 ++ cs2) = (evalCNF a cs1 && evalCNF a cs2) := by
  simp [evalCNF, List.all_append]

private theorem evalCNF_foldl_nested (a : Word) (f : ℕ → List CNFClause → List CNFClause) (P : ℕ → Prop)
    (hf : ∀ k acc, evalCNF a (f k acc) = true ↔ evalCNF a acc = true ∧ P k)
    (init : List CNFClause) (N : ℕ) :
    evalCNF a ((List.range N).foldl (fun acc k => f k acc) init) = true ↔
      evalCNF a init = true ∧ ∀ k < N, P k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hf, ih]
    constructor
    · rintro ⟨⟨hinit, hlt⟩, hN⟩
      refine ⟨hinit, fun k hk => ?_⟩
      by_cases h : k < N
      · exact hlt k h
      · have heq : k = N := by omega
        subst heq; exact hN
    · rintro ⟨hinit, hall⟩
      exact ⟨⟨hinit, fun k hk => hall k (Nat.lt_succ_of_lt hk)⟩, hall N (Nat.lt_succ_self N)⟩

private theorem evalCNF_foldl_range (a : Word) (f : ℕ → List CNFClause) (init : List CNFClause) (N : ℕ) :
    evalCNF a ((List.range N).foldl (fun acc k => f k ++ acc) init) = true ↔
      evalCNF a init = true ∧ ∀ k < N, evalCNF a (f k) = true :=
  evalCNF_foldl_nested a (fun k acc => f k ++ acc) (fun k => evalCNF a (f k) = true)
    (fun k acc => by rw [evalCNF_append, Bool.and_eq_true, and_comm]) init N

private theorem evalCNFLit_eq_beq (a : Word) (v : ℕ) (pol : Bool) :
    evalCNFLit a (v, pol) = (a.getD v false == pol) := by
  simp only [evalCNFLit]
  cases pol <;> cases a.getD v false <;> rfl

private theorem evalCNFClause_unit (a : Word) (v : ℕ) (p : Bool) :
    evalCNFClause a [(v, p)] = true ↔ a.getD v false = p := by
  simp [evalCNFClause, evalCNFLit_eq_beq]

private theorem evalCNFClause_pair (a : Word) (v1 : ℕ) (p1 : Bool) (v2 : ℕ) (p2 : Bool) :
    evalCNFClause a [(v1, p1), (v2, p2)] = true ↔ a.getD v1 false = p1 ∨ a.getD v2 false = p2 := by
  simp [evalCNFClause, evalCNFLit_eq_beq]

private theorem evalCNFClause_triple (a : Word) (v1 : ℕ) (p1 : Bool) (v2 : ℕ) (p2 : Bool)
    (v3 : ℕ) (p3 : Bool) :
    evalCNFClause a [(v1, p1), (v2, p2), (v3, p3)] = true ↔
      a.getD v1 false = p1 ∨ a.getD v2 false = p2 ∨ a.getD v3 false = p3 := by
  simp [evalCNFClause, evalCNFLit_eq_beq]

private theorem evalCNFClause_quad (a : Word) (v1 : ℕ) (p1 : Bool) (v2 : ℕ) (p2 : Bool)
    (v3 : ℕ) (p3 : Bool) (v4 : ℕ) (p4 : Bool) :
    evalCNFClause a [(v1, p1), (v2, p2), (v3, p3), (v4, p4)] = true ↔
      a.getD v1 false = p1 ∨ a.getD v2 false = p2 ∨ a.getD v3 false = p3 ∨ a.getD v4 false = p4 := by
  simp [evalCNFClause, evalCNFLit_eq_beq]

private theorem evalCNF_cnfCondIff_unit (a : Word) (gv : ℕ) (gp : Bool) (u v : ℕ) :
    evalCNF a (cnfCondIff [(gv, gp)] u v) = true ↔
      (a.getD gv false ≠ gp → a.getD u false = a.getD v false) := by
  simp only [cnfCondIff, evalCNF, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    evalCNFClause_triple]
  cases a.getD gv false <;> cases gp <;> cases a.getD u false <;> cases a.getD v false <;> decide

private theorem evalCNF_cnfCondIff_pair (a : Word) (g1 : ℕ) (p1 : Bool) (g2 : ℕ) (p2 : Bool)
    (u v : ℕ) :
    evalCNF a (cnfCondIff [(g1, p1), (g2, p2)] u v) = true ↔
      (a.getD g1 false ≠ p1 → a.getD g2 false ≠ p2 → a.getD u false = a.getD v false) := by
  simp only [cnfCondIff, evalCNF, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    evalCNFClause_quad]
  cases a.getD g1 false <;> cases p1 <;> cases a.getD g2 false <;> cases p2 <;>
    cases a.getD u false <;> cases a.getD v false <;> decide

private theorem evalCNF_cnfCondIff (a : Word) (g : CNFClause) (u v : ℕ) :
    evalCNF a (cnfCondIff g u v) = true ↔
      (evalCNFClause a g = false → a.getD u false = a.getD v false) := by
  simp only [cnfCondIff, evalCNF, evalCNFClause, evalCNFLit, List.all_cons, List.all_nil,
    List.any_cons, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true]
  cases ha : a.getD u false <;> cases hb : a.getD v false <;> cases hg : g.any (evalCNFLit a) <;>
    simp

private theorem initWindowCells_getD (inp : Word) (T i : ℕ) :
    (getElem? (initWindowCells inp T) i).getD none =
      if i < T then none
      else if i < T + inp.length then some (inp.getD (i - T) false)
      else none := by
  unfold initWindowCells
  by_cases h1 : i < T
  · rw [List.append_assoc, List.getElem?_append_left (by simp [h1])]
    simp [h1]
  · rw [List.append_assoc, List.getElem?_append_right (by simp; omega), List.length_replicate]
    by_cases h2 : i < T + inp.length
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_map]
      simp only [h1, h2, ↓reduceIte, List.getD_eq_getElem?_getD]
      have hlt : i - T < inp.length := by omega
      simp [List.getElem?_eq_getElem hlt]
    · rw [List.getElem?_append_right (by simp; omega), List.length_map]
      simp only [h1, h2, ↓reduceIte]
      rcases h : getElem? (List.replicate (T + 2) (none : BinaryMachine.Symbol)) (i - T - inp.length) with _ | s
      · rfl
      · exact (List.mem_replicate.mp (List.mem_of_getElem? h)).2

private theorem classifyTrans_bounds (p : BinaryMachine.Program) (q : ℕ) (sym : BinaryMachine.Symbol)
    (hq : q < cnfTabQ p) :
    (classifyTrans p q sym).1 < cnfTabQ p ∧ (classifyTrans p q sym).2 < 6 := by
  unfold classifyTrans
  cases BinaryMachine.lookup p q sym with
  | none => exact ⟨hq, by simp⟩
  | some ins =>
    rcases ins with ⟨q', op⟩
    dsimp only
    by_cases hc : (decide (q' < p.length) && PNP.SATCertificate.validActionOp op) = true
    · simp only [hc, ↓reduceIte]
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
      have hq' : q' < p.length := of_decide_eq_true h1
      have hop : op < 6 := by
        unfold PNP.SATCertificate.validActionOp at h2
        match op with
        | 0 | 1 | 2 | 3 | 4 | 5 => decide
        | _ + 6 => simp at h2
      exact ⟨by unfold cnfTabQ bmTabQ; omega, hop⟩
    · have hcf : (decide (q' < p.length) && PNP.SATCertificate.validActionOp op) = false :=
        Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hq, by simp⟩

private theorem evalCNF_bmTableauClauses_iff (p : BinaryMachine.Program) (x a : Word) (m T : ℕ) :
    evalCNF a (bmTableauClauses p x m T) = true ↔
      evalCNF a (cnfInitQClauses m (cnfTabQ p)) = true ∧
      (∀ i < cnfTabW x.length m T,
        evalCNF a (cnfInitCellClauses x m T (cnfTabQ p) (cnfTabW x.length m T) i) = true) ∧
      (∀ t < T,
        evalCNF a (cnfStepConstClauses p (m + t * cnfTabFrame p x.length m T)
          (m + t * cnfTabFrame p x.length m T + cnfTabFrame p x.length m T)
          (cnfTabQ p) (cnfTabW x.length m T)) = true ∧
        ∀ i < cnfTabW x.length m T,
          evalCNF a (cnfStepCellClauses (m + t * cnfTabFrame p x.length m T)
            (m + t * cnfTabFrame p x.length m T + cnfTabFrame p x.length m T)
            (cnfTabQ p) (cnfTabW x.length m T) i) = true) ∧
      evalCNF a (cnfAcceptQClauses p (m + T * cnfTabFrame p x.length m T) (cnfTabQ p)) = true ∧
      (∀ i < cnfTabW x.length m T,
        evalCNF a (cnfAcceptCellClauses (m + T * cnfTabFrame p x.length m T)
          (cnfTabQ p) (cnfTabW x.length m T) i) = true) := by
  dsimp only [bmTableauClauses]
  rw [evalCNF_append, Bool.and_eq_true, evalCNF_foldl_range]
  rw [evalCNF_foldl_nested a
    (fun t acc => cnfStepConstClauses p (m + t * cnfTabFrame p x.length m T)
        (m + t * cnfTabFrame p x.length m T + cnfTabFrame p x.length m T) (cnfTabQ p)
        (cnfTabW x.length m T) ++
      (List.range (cnfTabW x.length m T)).foldl
        (fun acc2 i => cnfStepCellClauses (m + t * cnfTabFrame p x.length m T)
          (m + t * cnfTabFrame p x.length m T + cnfTabFrame p x.length m T) (cnfTabQ p)
          (cnfTabW x.length m T) i ++ acc2) acc)
    (fun t => evalCNF a (cnfStepConstClauses p (m + t * cnfTabFrame p x.length m T)
        (m + t * cnfTabFrame p x.length m T + cnfTabFrame p x.length m T) (cnfTabQ p)
        (cnfTabW x.length m T)) = true ∧
      ∀ i < cnfTabW x.length m T, evalCNF a (cnfStepCellClauses (m + t * cnfTabFrame p x.length m T)
        (m + t * cnfTabFrame p x.length m T + cnfTabFrame p x.length m T) (cnfTabQ p)
        (cnfTabW x.length m T) i) = true)
    (fun t acc => by rw [evalCNF_append, Bool.and_eq_true, evalCNF_foldl_range]; tauto)]
  rw [evalCNF_append, Bool.and_eq_true, evalCNF_foldl_range]
  simp only [evalCNF, List.all_nil, true_and]
  tauto

private theorem evalCNF_amoRange_of_decide (a : Word) (base N k0 : ℕ)
    (hget : ∀ k < N, a.getD (base + k) false = decide (k = k0)) :
    evalCNF a (((List.range N).map fun i =>
      ((List.range N).filter (fun j => decide (i < j))).map fun j =>
        [(base + i, false), (base + j, false)]).flatten) = true := by
  rw [evalCNF, List.all_eq_true]; intro c hc
  rcases List.mem_flatten.mp hc with ⟨_, hl, hcl⟩; rcases List.mem_map.mp hl with ⟨i, hi, rfl⟩
  rcases List.mem_map.mp hcl with ⟨j, hjf, rfl⟩; rcases List.mem_filter.mp hjf with ⟨hj, hlt⟩
  rw [List.mem_range] at hi hj; rw [evalCNFClause_pair, hget i hi, hget j hj]
  have hne : i ≠ j := Nat.ne_of_lt (of_decide_eq_true hlt)
  by_cases h1 : i = k0
  · right; rw [decide_eq_false_iff_not]; omega
  · left; rw [decide_eq_false_iff_not]; exact h1

private theorem evalCNF_amoRange_eq (a : Word) (base N k0 : ℕ) (hk0 : k0 < N)
    (htrue : a.getD (base + k0) false = true)
    (hamo : evalCNF a (((List.range N).map fun i =>
      ((List.range N).filter (fun j => decide (i < j))).map fun j =>
        [(base + i, false), (base + j, false)]).flatten) = true) :
    ∀ k < N, a.getD (base + k) false = decide (k = k0) := by
  intro k hk; by_cases he : k = k0
  · subst he; rw [htrue]; simp
  · rw [evalCNF, List.all_eq_true] at hamo; simp only [decide_eq_false he]
    rcases Nat.lt_or_gt_of_ne he with hlt | hgt
    · have h := hamo [(base + k, false), (base + k0, false)] (List.mem_flatten.mpr
        ⟨_, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩,
          List.mem_map.mpr ⟨k0, List.mem_filter.mpr ⟨List.mem_range.mpr hk0, decide_eq_true hlt⟩, rfl⟩⟩)
      rw [evalCNFClause_pair, htrue] at h; simpa using h
    · have h := hamo [(base + k0, false), (base + k, false)] (List.mem_flatten.mpr
        ⟨_, List.mem_map.mpr ⟨k0, List.mem_range.mpr hk0, rfl⟩,
          List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr hk, decide_eq_true hgt⟩, rfl⟩⟩)
      rw [evalCNFClause_pair, htrue] at h; simpa using h

/-- **Completeness of `bmTableauCNF` (witness-preserving):**
if `BinaryMachine.evaluate p (x ++ w) T = some true` with `w.length = m`, then
`a := cnfTabAssign p x w m T` satisfies `bmTableauCNF p x m T` with `a.length = cnfTabVarCount p x m T`
and `a.take m = w`. -/
theorem bmTableauCNF_complete (p : BinaryMachine.Program) (x w : Word) (m T : ℕ)
    (hw : w.length = m) (hev : BinaryMachine.evaluate p (x ++ w) T = some true) :
    evalCNF (cnfTabAssign p x w m T) (bmTableauCNF p x m T).2 = true := by
  dsimp only [bmTableauCNF]; rw [evalCNF_bmTableauClauses_iff]
  set a := cnfTabAssign p x w m T; set Q := cnfTabQ p
  set W := cnfTabW x.length m T; set F := cnfTabFrame p x.length m T
  let run (t : ℕ) := (windowStep p)^[t] (0, (T, initWindowCells (x ++ w) T))
  have hW_eq : W = 2 * T + x.length + m + 2 := rfl; have hF_eq : F = Q + 3 * W + 9 := rfl
  have hsl : ∀ t ≤ T, ∀ j < F, a.getD (m + t * F + j) false = (cnfTabSliceAssign p x w m T t).getD j false :=
    fun t ht j hj => cnfTabAssign_getD_slice p x w m T t j hw ht hj
  have hgetQ : ∀ t ≤ T, ∀ q < Q, a.getD (m + t * F + q) false = decide (q = (run t).1) :=
    fun t ht q hq => by rw [hsl t ht q (by omega)]; exact cnfTabSliceAssign_getD_q p x w m T t q hq
  have hgetH : ∀ t ≤ T, ∀ i < W, a.getD (m + t * F + Q + i) false = decide (i = (run t).2.1) :=
    fun t ht i hi => by rw [Nat.add_assoc, hsl t ht (Q + i) (by omega)]; exact cnfTabSliceAssign_getD_h p x w m T t i hi
  have hgetIs : ∀ t ≤ T, ∀ i < W, a.getD (m + t * F + Q + W + i) false = (((run t).2.2[i]?).getD none).isSome :=
    fun t ht i hi => by
      rw [show m + t * F + Q + W + i = m + t * F + (Q + W + i) by omega, hsl t ht _ (by omega)]
      exact cnfTabSliceAssign_getD_is p x w m T t i hi
  have hgetB : ∀ t ≤ T, ∀ i < W, a.getD (m + t * F + Q + 2 * W + i) false = (((run t).2.2[i]?).getD none).getD false :=
    fun t ht i hi => by
      rw [show m + t * F + Q + 2 * W + i = m + t * F + (Q + 2 * W + i) by omega, hsl t ht _ (by omega)]
      exact cnfTabSliceAssign_getD_b p x w m T t i hi
  have hgetHsym : ∀ t ≤ T, ∀ s < 3,
      a.getD (m + t * F + Q + 3 * W + s) false = decide (s = cnfSymIdx (((run t).2.2[(run t).2.1]?).getD none)) :=
    fun t ht s hs => by
      rw [show m + t * F + Q + 3 * W + s = m + t * F + (Q + 3 * W + s) by omega, hsl t ht _ (by omega)]
      exact cnfTabSliceAssign_getD_hsym p x w m T t s hs
  have hgetAct : ∀ t ≤ T, ∀ op < 6, a.getD (m + t * F + Q + 3 * W + 3 + op) false =
      decide (op = (classifyTrans p (run t).1 (((run t).2.2[(run t).2.1]?).getD none)).2) :=
    fun t ht op hop => by
      rw [show m + t * F + Q + 3 * W + 3 + op = m + t * F + (Q + 3 * W + 3 + op) by omega, hsl t ht _ (by omega)]
      exact cnfTabSliceAssign_getD_act p x w m T t op hop
  rw [evaluate_eq_some_true_iff_windowStep] at hev; dsimp only at hev; obtain ⟨hacc_T, hsym_T⟩ := hev
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [cnfInitQClauses, evalCNF, List.all_map, List.all_eq_true, List.mem_range,
      Function.comp_def, evalCNFClause_unit]
    intro q hq; have h := hgetQ 0 (Nat.zero_le T) q hq; rw [Nat.zero_mul, Nat.add_zero] at h; rw [h]; rfl
  · intro i hi
    have hH0 : a.getD (m + Q + i) false = decide (i = T) := by
      have h := hgetH 0 (Nat.zero_le T) i hi; rw [Nat.zero_mul, Nat.add_zero] at h; exact h
    have hIs0 : a.getD (m + Q + W + i) false = ((getElem? (initWindowCells (x ++ w) T) i).getD none).isSome := by
      have h := hgetIs 0 (Nat.zero_le T) i hi; rw [Nat.zero_mul, Nat.add_zero] at h; exact h
    have hB0 : a.getD (m + Q + 2 * W + i) false = ((getElem? (initWindowCells (x ++ w) T) i).getD none).getD false := by
      have h := hgetB 0 (Nat.zero_le T) i hi; rw [Nat.zero_mul, Nat.add_zero] at h; exact h
    simp only [cnfInitCellClauses, evalCNF, List.all_cons, Bool.and_eq_true, evalCNFClause_unit]; refine ⟨hH0, ?_, ?_⟩
    · rw [hIs0, initWindowCells_getD, List.length_append, hw]
      by_cases h1 : i < T
      · simp [h1, show ¬ T ≤ i by omega]
      · by_cases h2 : i < T + x.length + m
        · simp [h1, show T ≤ i by omega, show i < T + (x.length + m) by omega, h2]
        · simp [h1, show ¬ i < T + (x.length + m) by omega, h2]
    · by_cases h1 : i < T
      · simp only [h1, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true, evalCNFClause_unit]
        rw [hB0, initWindowCells_getD]; simp [h1]
      · by_cases h2 : i < T + x.length
        · simp only [h1, h2, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true, evalCNFClause_unit]
          rw [hB0, initWindowCells_getD, List.length_append, hw]
          simp only [h1, show i < T + (x.length + m) by omega, ↓reduceIte, Option.getD_some]
          exact getD_append_left (by omega)
        · by_cases h3 : i < T + x.length + m
          · simp only [h1, h2, h3, ↓reduceIte]
            change evalCNF a (cnfCondIff [] (m + Q + 2 * W + i) (i - T - x.length)) = true
            rw [evalCNF_cnfCondIff]; intro _; rw [hB0, initWindowCells_getD, List.length_append, hw]
            simp only [h1, show i < T + (x.length + m) by omega, ↓reduceIte, Option.getD_some]
            rw [getD_append_right (by omega), cnfTabAssign_getD_wit p x w m T (i - T - x.length) hw (by omega)]
          · simp only [h1, h2, h3, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true, evalCNFClause_unit]
            rw [hB0, initWindowCells_getD, List.length_append, hw]; simp [h1, show ¬ i < T + (x.length + m) by omega]
  · intro t ht
    have hstep_spec := windowStep_iterate_spec p (x ++ w) T t (by omega)
    set st := run t; set st' := run (t + 1)
    rw [show (windowStep p)^[t] (0, (T, initWindowCells (x ++ w) T)) = st from rfl] at hstep_spec
    have hst'_eq : st' = windowStep p st := Function.iterate_succ_apply' _ _ _
    set sym := (st.2.2[st.2.1]?).getD none; set qo := classifyTrans p st.1 sym
    have hB' : m + t * F + F = m + (t + 1) * F := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    have hcells_len : st.2.2.length = W := by
      have h := hstep_spec.2.2.2.1; rw [List.length_append, hw] at h; unfold W cnfTabW bmTabW; omega
    have hpos_lo : 1 ≤ st.2.1 := by omega
    have hpos_hi : st.2.1 + 1 < W := by omega
    have hst'_q : st'.1 = qo.1 := by rw [hst'_eq]; rfl
    have hst'_pos_cells : st'.2 = applyWindowOp qo.2 st.2.1 st.2.2 := by rw [hst'_eq]; rfl
    have hqo_b := classifyTrans_bounds p st.1 sym hstep_spec.1
    have hpos' : st'.2.1 = (applyWindowOp qo.2 st.2.1 st.2.2).1 := congrArg Prod.fst hst'_pos_cells
    have hcel' : st'.2.2 = (applyWindowOp qo.2 st.2.1 st.2.2).2 := congrArg Prod.snd hst'_pos_cells
    refine ⟨?_, ?_⟩
    · unfold cnfStepConstClauses; simp only [evalCNF_append, Bool.and_eq_true]; refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · simp only [evalCNF, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, evalCNFClause_pair]
        rw [hgetHsym t (by omega) 0 (by decide), hgetHsym t (by omega) 1 (by decide),
          hgetHsym t (by omega) 2 (by decide)]
        rcases cnfSymIdx sym with _ | _ | _ | k <;> simp
      · exact evalCNF_amoRange_of_decide a _ 6 qo.2 (hgetAct t (by omega))
      · exact evalCNF_amoRange_of_decide a _ Q st'.1 (fun q hq => by rw [hB']; exact hgetQ (t + 1) (by omega) q hq)
      · rw [evalCNF, List.all_eq_true]; intro c hc
        rcases List.mem_flatten.mp hc with ⟨_, hl1, hc1⟩; rcases List.mem_map.mp hl1 with ⟨q, hq, rfl⟩
        rcases List.mem_flatten.mp hc1 with ⟨_, hl2, hc2⟩; rcases List.mem_map.mp hl2 with ⟨s, hs, rfl⟩
        rw [List.mem_range] at hq hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc2
        rcases hc2 with rfl | rfl <;> (
          rw [evalCNFClause_triple, hgetQ t (by omega) q hq, hgetHsym t (by omega) s hs]
          by_cases hqq : q = st.1
          · by_cases hss : s = cnfSymIdx sym
            · subst hqq hss; right; right
              first
              | (rw [bmSymOfIdx_cnfSymIdx, hB', hgetQ (t + 1) (by omega) qo.1 hqo_b.1]
                 change decide (qo.1 = st'.1) = true; rw [hst'_q]; simp)
              | (rw [bmSymOfIdx_cnfSymIdx, hgetAct t (by omega) qo.2 hqo_b.2]; simp [qo, st, sym])
            · right; left; simp [hss, st, sym]
          · left; simp [hqq, st])
    · intro i hi
      unfold cnfStepCellClauses
      simp only [evalCNF_append, Bool.and_eq_true]
      refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · simp only [evalCNF, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          evalCNFClause_triple, evalCNFClause_quad]
        rw [hgetH t (by omega) i hi, hgetIs t (by omega) i hi, hgetB t (by omega) i hi,
          hgetHsym t (by omega) 0 (by decide), hgetHsym t (by omega) 1 (by decide),
          hgetHsym t (by omega) 2 (by decide)]
        by_cases hih : i = st.2.1
        · subst hih
          cases hsy : (st.2.2[st.2.1]?).getD none with
          | none => simp [st, run, cnfSymIdx]
          | some b => cases b <;> (simp only [st, run] at hsy ⊢; simp [cnfSymIdx])
        · simp [hih, st, run]
      · simp only [evalCNF_cnfCondIff_unit, hB',
          hgetH (t + 1) (by omega) i hi, hgetH t (by omega) i hi,
          hgetAct t (by omega) 0 (by decide), hgetAct t (by omega) 3 (by decide),
          hgetAct t (by omega) 4 (by decide), hgetAct t (by omega) 5 (by decide)]
        refine ⟨⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩ <;>
        · have ho := of_decide_eq_true (Bool.eq_true_of_not_eq_false h)
          change decide (i = st'.2.1) = decide (i = st.2.1)
          rw [hpos', ← ho]; rfl
      · split_ifs with hi1
        · rw [evalCNF_cnfCondIff_unit, hB', hgetH (t + 1) (by omega) i hi,
            hgetH t (by omega) (i + 1) hi1, hgetAct t (by omega) 1 (by decide)]
          intro h
          have ho : 1 = qo.2 := of_decide_eq_true (Bool.eq_true_of_not_eq_false h)
          change decide (i = st'.2.1) = decide (i + 1 = st.2.1)
          rw [hpos', ← ho]; simp only [applyWindowOp]
          exact decide_eq_decide.mpr (by omega)
        · simp only [evalCNF, List.all_cons, List.all_nil, Bool.and_true, evalCNFClause_pair,
            hB', hgetH (t + 1) (by omega) i hi, hgetAct t (by omega) 1 (by decide)]
          by_cases ho : 1 = qo.2
          · right; change decide (i = st'.2.1) = false
            rw [hpos', ← ho]; simp only [applyWindowOp, decide_eq_false_iff_not]; omega
          · left; simp [ho, qo, st, sym]
      · split_ifs with hi0
        · rw [evalCNF_cnfCondIff_unit, hB', hgetH (t + 1) (by omega) i hi,
            hgetH t (by omega) (i - 1) (by omega), hgetAct t (by omega) 2 (by decide)]
          intro h
          have ho : 2 = qo.2 := of_decide_eq_true (Bool.eq_true_of_not_eq_false h)
          change decide (i = st'.2.1) = decide (i - 1 = st.2.1)
          rw [hpos', ← ho]; simp only [applyWindowOp]
          exact decide_eq_decide.mpr (by omega)
        · simp only [evalCNF, List.all_cons, List.all_nil, Bool.and_true, evalCNFClause_pair,
            hB', hgetH (t + 1) (by omega) i hi, hgetAct t (by omega) 2 (by decide)]
          by_cases ho : 2 = qo.2
          · right; change decide (i = st'.2.1) = false
            rw [hpos', ← ho]; simp only [applyWindowOp, decide_eq_false_iff_not]; omega
          · left; simp [ho, qo, st, sym]
      · simp only [evalCNF_cnfCondIff_unit, hB',
          hgetH t (by omega) i hi, hgetIs (t + 1) (by omega) i hi, hgetIs t (by omega) i hi,
          hgetB (t + 1) (by omega) i hi, hgetB t (by omega) i hi]
        have hne_cell : i ≠ st.2.1 →
            ((applyWindowOp qo.2 st.2.1 st.2.2).2[i]?).getD none = (st.2.2[i]?).getD none := by
          intro hne; unfold applyWindowOp
          match qo.2 with
          | 0 | 1 | 2 => rfl
          | 3 | 4 | 5 => simp [List.getElem?_set_ne (Ne.symm hne)]
          | _ + 6 => rfl
        constructor <;> (intro h
                         have hne : i ≠ st.2.1 := of_decide_eq_false (Bool.eq_false_of_not_eq_true h)
                         change _ = _; rw [show ((windowStep p)^[t + 1] (0, (T, initWindowCells (x ++ w) T))).2.2 =
                           (applyWindowOp qo.2 st.2.1 st.2.2).2 from hcel', hne_cell hne])
      · simp only [evalCNF_cnfCondIff_pair, hB',
          hgetH t (by omega) i hi, hgetIs (t + 1) (by omega) i hi, hgetIs t (by omega) i hi,
          hgetB (t + 1) (by omega) i hi, hgetB t (by omega) i hi,
          hgetAct t (by omega) 0 (by decide), hgetAct t (by omega) 1 (by decide),
          hgetAct t (by omega) 2 (by decide)]
        refine ⟨⟨⟨⟨⟨fun _ ho => ?_, fun _ ho => ?_⟩, fun _ ho => ?_⟩,
          fun _ ho => ?_⟩, fun _ ho => ?_⟩, fun _ ho => ?_⟩ <;>
        · have h := of_decide_eq_true (Bool.eq_true_of_not_eq_false ho)
          change _ = _
          rw [show ((windowStep p)^[t + 1] (0, (T, initWindowCells (x ++ w) T))).2.2 =
            (applyWindowOp qo.2 st.2.1 st.2.2).2 from hcel', ← h]; rfl
      · simp only [evalCNF, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          evalCNFClause_triple, hB', hgetH t (by omega) i hi,
          hgetIs (t + 1) (by omega) i hi, hgetB (t + 1) (by omega) i hi,
          hgetAct t (by omega) 3 (by decide), hgetAct t (by omega) 4 (by decide),
          hgetAct t (by omega) 5 (by decide)]
        have hset_at : ∀ s : BinaryMachine.Symbol, (getElem? (st.2.2.set st.2.1 s) st.2.1).getD none = s :=
          fun s => by rw [List.getElem?_set_self (by omega)]; rfl
        have hwr : ∀ (k : ℕ) (P : Prop), (i = st.2.1 → k = qo.2 → P) →
            decide (i = st.2.1) = false ∨ decide (k = qo.2) = false ∨ P := fun k P hP => by
          by_cases hih : i = st.2.1
          · by_cases ho : k = qo.2
            · exact Or.inr (Or.inr (hP hih ho))
            · exact Or.inr (Or.inl (decide_eq_false ho))
          · exact Or.inl (decide_eq_false hih)
        have hc' : ((windowStep p)^[t + 1] (0, (T, initWindowCells (x ++ w) T))).2.2 =
            (applyWindowOp qo.2 st.2.1 st.2.2).2 := hcel'
        refine ⟨hwr 3 _ fun hih ho => ?_, hwr 3 _ fun hih ho => ?_, hwr 4 _ fun hih ho => ?_,
          hwr 4 _ fun hih ho => ?_, hwr 5 _ fun hih ho => ?_, hwr 5 _ fun hih ho => ?_⟩ <;>
          (subst hih; rw [hc', ← ho]; simp [applyWindowOp, hset_at])
  · -- Accept Q clauses
    simp only [cnfAcceptQClauses, evalCNF, List.all_map, List.all_eq_true, List.mem_filter,
      List.mem_range, Function.comp_def, evalCNFClause_unit, Bool.not_eq_true']
    intro q ⟨hq, hna⟩
    rw [hgetQ T le_rfl q hq, decide_eq_false_iff_not]
    intro hqeq; subst hqeq; rw [hacc_T] at hna; cases hna
  · -- Accept cell clauses
    intro i hi
    simp only [cnfAcceptCellClauses, evalCNF, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, evalCNFClause_pair]
    rw [hgetH T le_rfl i hi, hgetIs T le_rfl i hi, hgetB T le_rfl i hi]
    by_cases heq : i = (run T).2.1
    · subst heq; simp [run, hsym_T]
    · simp [heq]

/-- **Soundness of `bmTableauCNF` (witness-preserving):**
any satisfying assignment `a` of length `cnfTabVarCount p x m T` for `bmTableauCNF p x m T` extracts
witness `w := a.take m` (`w.length = m`) on which `BinaryMachine.evaluate p (x ++ w) T = some true`. -/
theorem bmTableauCNF_sound (p : BinaryMachine.Program) (x a : Word) (m T : ℕ)
    (ha_len : a.length = cnfTabVarCount p x m T)
    (hsat : evalCNF a (bmTableauCNF p x m T).2 = true) :
    (a.take m).length = m ∧ BinaryMachine.evaluate p (x ++ a.take m) T = some true := by
  let w : Word := a.take m
  have hw : w.length = m := by
    rw [List.length_take, ha_len, cnfTabVarCount]; exact Nat.min_eq_left (Nat.le_add_right m _)
  dsimp only [bmTableauCNF] at hsat; rw [evalCNF_bmTableauClauses_iff] at hsat
  set Q := cnfTabQ p; set W := cnfTabW x.length m T; set F := cnfTabFrame p x.length m T
  obtain ⟨hinitQ, hinitCells, hsteps, haccQ, haccCells⟩ := hsat
  have htrace : ∀ t ≤ T,
      let st := (windowStep p)^[t] (0, (T, initWindowCells (x ++ w) T))
      (∀ q < Q, a.getD (m + t * F + q) false = decide (q = st.1)) ∧
      (∀ i < W, a.getD (m + t * F + Q + i) false = decide (i = st.2.1)) ∧
      (∀ i < W, a.getD (m + t * F + Q + W + i) false = ((st.2.2[i]?).getD none).isSome) ∧
      (∀ i < W, a.getD (m + t * F + Q + 2 * W + i) false = ((st.2.2[i]?).getD none).getD false) := by
    intro t ht; induction t with
    | zero =>
      rw [Function.iterate_zero_apply]; simp only [Nat.zero_mul, Nat.add_zero]
      refine ⟨fun q hq => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
      · simp only [cnfInitQClauses, evalCNF, List.all_map, List.all_eq_true, List.mem_range,
          Function.comp_def, evalCNFClause_unit] at hinitQ; exact hinitQ q hq
      · have hc := hinitCells i hi
        simp only [cnfInitCellClauses, evalCNF, List.all_cons, Bool.and_eq_true, evalCNFClause_unit] at hc; exact hc.1
      · have hc := hinitCells i hi
        simp only [cnfInitCellClauses, evalCNF, List.all_cons, Bool.and_eq_true, evalCNFClause_unit] at hc
        rw [hc.2.1, initWindowCells_getD, List.length_append, hw]
        by_cases h1 : i < T
        · simp [h1, show ¬ T ≤ i by omega]
        · by_cases h2 : i < T + x.length + m
          · simp [h1, show T ≤ i by omega, show i < T + (x.length + m) by omega, h2]
          · simp [h1, show ¬ i < T + (x.length + m) by omega, h2]
      · have hc := hinitCells i hi
        simp only [cnfInitCellClauses, evalCNF, List.all_cons, Bool.and_eq_true] at hc
        have hcb := hc.2.2
        rw [initWindowCells_getD, List.length_append, hw]
        by_cases h1 : i < T
        · simp only [h1, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true,
            evalCNFClause_unit] at hcb
          rw [hcb]; simp [h1]
        · by_cases h2 : i < T + x.length
          · simp only [h1, h2, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true,
              evalCNFClause_unit] at hcb
            have hlt : i < T + (x.length + m) := by omega
            simp only [h1, hlt, ↓reduceIte, Option.getD_some]
            rw [hcb, getD_append_left (by omega)]
          · by_cases h3 : i < T + x.length + m
            · simp only [h1, h2, h3, ↓reduceIte] at hcb
              have hiff := (evalCNF_cnfCondIff a [] (m + Q + 2 * W + i) (i - T - x.length)).mp hcb
                (by simp [evalCNFClause])
              have hlt : i < T + (x.length + m) := by omega
              simp only [h1, hlt, ↓reduceIte, Option.getD_some]
              rw [hiff, getD_append_right (by omega)]
              have hj : i - T - x.length < m := by omega
              simp [w, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]
            · simp only [h1, h2, h3, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true,
                evalCNFClause_unit] at hcb
              have hge : ¬ i < T + (x.length + m) := by omega
              rw [hcb]; simp [h1, hge]
    | succ t ih =>
      obtain ⟨hq_t, hh_t, his_t, hb_t⟩ := ih (by omega)
      have hspec := windowStep_iterate_spec p (x ++ w) T t (by omega)
      set st := (windowStep p)^[t] (0, (T, initWindowCells (x ++ w) T))
      set st' := (windowStep p)^[t + 1] (0, (T, initWindowCells (x ++ w) T))
      have hst'_eq : st' = windowStep p st := Function.iterate_succ_apply' _ _ _
      set sym := (st.2.2[st.2.1]?).getD none
      set qo := classifyTrans p st.1 sym
      have hB' : m + t * F + F = m + (t + 1) * F := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      have hcells_len : st.2.2.length = W := by
        have h := hspec.2.2.2.1; rw [List.length_append, hw] at h
        unfold W cnfTabW bmTabW; omega
      have hpos_lo : 1 ≤ st.2.1 := by omega
      have hpos_hi : st.2.1 + 1 < W := by omega
      have hqo_b := classifyTrans_bounds p st.1 sym hspec.1
      obtain ⟨hconst, hcells⟩ := hsteps t (by omega)
      unfold cnfStepConstClauses at hconst
      simp only [evalCNF_append, Bool.and_eq_true] at hconst
      obtain ⟨⟨⟨_, hamoAct⟩, hamoQ⟩, htrans⟩ := hconst
      have hhsym_true : a.getD (m + t * F + Q + 3 * W + cnfSymIdx sym) false = true := by
        have hc := hcells st.2.1 (by omega); unfold cnfStepCellClauses at hc
        simp only [evalCNF_append, Bool.and_eq_true] at hc; have hch := hc.1.1.1.1.1.1
        simp only [evalCNF, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          evalCNFClause_triple, evalCNFClause_quad, hh_t st.2.1 (by omega),
          his_t st.2.1 (by omega), hb_t st.2.1 (by omega)] at hch
        cases hsy : sym with
        | none => have h0 := hch.1; simp [sym, hsy, cnfSymIdx] at h0 ⊢; exact h0
        | some b => cases b with
          | false => have h1 := hch.2.1; simp [sym, hsy, cnfSymIdx] at h1 ⊢; exact h1
          | true => have h2 := hch.2.2; simp [sym, hsy, cnfSymIdx] at h2 ⊢; exact h2
      have hq'_true : a.getD (m + (t + 1) * F + qo.1) false = true ∧
          a.getD (m + t * F + Q + 3 * W + 3 + qo.2) false = true := by
        rw [evalCNF, List.all_eq_true] at htrans
        have hmem : ∀ c ∈ [[(m + t * F + st.1, false),
              (m + t * F + Q + 3 * W + cnfSymIdx sym, false), (m + t * F + F + qo.1, true)],
            [(m + t * F + st.1, false), (m + t * F + Q + 3 * W + cnfSymIdx sym, false),
              (m + t * F + Q + 3 * W + 3 + qo.2, true)]], evalCNFClause a c = true := fun c hc =>
          htrans c (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨st.1, List.mem_range.mpr hspec.1, rfl⟩,
            List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨cnfSymIdx sym,
              List.mem_range.mpr (cnfSymIdx_lt_three sym), rfl⟩, by simpa [qo, bmSymOfIdx_cnfSymIdx] using hc⟩⟩)
        have h1 := hmem _ List.mem_cons_self
        have h2 := hmem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [evalCNFClause_triple, hq_t st.1 hspec.1, hhsym_true, hB'] at h1
        rw [evalCNFClause_triple, hq_t st.1 hspec.1, hhsym_true] at h2
        exact ⟨by simpa using h1, by simpa using h2⟩
      have hact_eq : ∀ op < 6, a.getD (m + t * F + Q + 3 * W + 3 + op) false = decide (op = qo.2) :=
        evalCNF_amoRange_eq a _ 6 qo.2 hqo_b.2 hq'_true.2 hamoAct
      have hpos' : st'.2.1 = (applyWindowOp qo.2 st.2.1 st.2.2).1 := by rw [hst'_eq]; rfl
      have hcel' : st'.2.2 = (applyWindowOp qo.2 st.2.1 st.2.2).2 := by rw [hst'_eq]; rfl
      have hcel_both : ∀ i < W,
          a.getD (m + (t + 1) * F + Q + W + i) false = ((st'.2.2[i]?).getD none).isSome ∧
          a.getD (m + (t + 1) * F + Q + 2 * W + i) false = ((st'.2.2[i]?).getD none).getD false := by
        intro i hi
        have hc := hcells i hi; unfold cnfStepCellClauses at hc; simp only [evalCNF_append, Bool.and_eq_true] at hc
        obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hNoH⟩, hNoW⟩, hWr⟩ := hc
        by_cases hih : i = st.2.1
        · subst hih
          have hset_at : ∀ s : BinaryMachine.Symbol, (getElem? (st.2.2.set st.2.1 s) st.2.1).getD none = s :=
            fun s => by rw [List.getElem?_set_self (by omega)]; rfl
          have hhh : a.getD (m + t * F + Q + st.2.1) false ≠ false := by rw [hh_t st.2.1 (by omega)]; simp
          simp only [evalCNF_cnfCondIff_pair, hB'] at hNoW
          simp only [evalCNF, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
            evalCNFClause_triple, hB', hh_t st.2.1 (by omega)] at hWr
          match hqo2 : qo.2 with
          | 0 => have ha := hact_eq 0 (by decide); rw [hqo2] at ha
                 exact ⟨by rw [hNoW.1.1.1.1.1 hhh (by rw [ha]; decide), his_t st.2.1 (by omega), hcel', hqo2]; rfl,
                   by rw [hNoW.1.1.1.1.2 hhh (by rw [ha]; decide), hb_t st.2.1 (by omega), hcel', hqo2]; rfl⟩
          | 1 => have ha := hact_eq 1 (by decide); rw [hqo2] at ha
                 exact ⟨by rw [hNoW.1.1.1.2 hhh (by rw [ha]; decide), his_t st.2.1 (by omega), hcel', hqo2]; rfl,
                   by rw [hNoW.1.1.2 hhh (by rw [ha]; decide), hb_t st.2.1 (by omega), hcel', hqo2]; rfl⟩
          | 2 => have ha := hact_eq 2 (by decide); rw [hqo2] at ha
                 exact ⟨by rw [hNoW.1.2 hhh (by rw [ha]; decide), his_t st.2.1 (by omega), hcel', hqo2]; rfl,
                   by rw [hNoW.2 hhh (by rw [ha]; decide), hb_t st.2.1 (by omega), hcel', hqo2]; rfl⟩
          | 3 => rw [hact_eq 3 (by decide), hqo2] at hWr
                 exact ⟨by rw [show a.getD (m + (t + 1) * F + Q + W + st.2.1) false = false by simpa using hWr.1,
                     hcel', hqo2]; simp [applyWindowOp, hset_at],
                   by rw [show a.getD (m + (t + 1) * F + Q + 2 * W + st.2.1) false = false by simpa using hWr.2.1,
                     hcel', hqo2]; simp [applyWindowOp, hset_at]⟩
          | 4 => rw [hact_eq 4 (by decide), hqo2] at hWr
                 exact ⟨by rw [show a.getD (m + (t + 1) * F + Q + W + st.2.1) false = true by simpa using hWr.2.2.1,
                     hcel', hqo2]; simp [applyWindowOp, hset_at],
                   by rw [show a.getD (m + (t + 1) * F + Q + 2 * W + st.2.1) false = false by simpa using hWr.2.2.2.1,
                     hcel', hqo2]; simp [applyWindowOp, hset_at]⟩
          | 5 => rw [hact_eq 5 (by decide), hqo2] at hWr
                 exact ⟨by rw [show a.getD (m + (t + 1) * F + Q + W + st.2.1) false = true by simpa using hWr.2.2.2.2.1,
                     hcel', hqo2]; simp [applyWindowOp, hset_at],
                   by rw [show a.getD (m + (t + 1) * F + Q + 2 * W + st.2.1) false = true by simpa using hWr.2.2.2.2.2,
                     hcel', hqo2]; simp [applyWindowOp, hset_at]⟩
          | _ + 6 => have := hqo_b.2; rw [hqo2] at this; omega
        · simp only [evalCNF_cnfCondIff_unit, hB'] at hNoH
          have hnh : a.getD (m + t * F + Q + i) false ≠ true := by rw [hh_t i hi]; simp [hih]
          have hcel_eq : (st'.2.2[i]?).getD none = (st.2.2[i]?).getD none := by
            rw [hcel']; unfold applyWindowOp
            match qo.2 with | 0 | 1 | 2 | _ + 6 => rfl | 3 | 4 | 5 => simp [List.getElem?_set_ne (Ne.symm hih)]
          exact ⟨by rw [hNoH.1 hnh, his_t i hi, hcel_eq], by rw [hNoH.2 hnh, hb_t i hi, hcel_eq]⟩
      refine ⟨fun q hq => ?_, fun i hi => ?_, fun i hi => (hcel_both i hi).1, fun i hi => (hcel_both i hi).2⟩
      · have hst'_q : st'.1 = qo.1 := by rw [hst'_eq]; rfl
        rw [hst'_q, ← hB']
        exact evalCNF_amoRange_eq a _ Q qo.1 hqo_b.1 (by rw [hB']; exact hq'_true.1) hamoQ q hq
      · have hc := hcells i hi; unfold cnfStepCellClauses at hc; simp only [evalCNF_append, Bool.and_eq_true] at hc
        obtain ⟨⟨⟨⟨⟨⟨_, hStay⟩, hLeft⟩, hRight⟩, _⟩, _⟩, _⟩ := hc
        simp only [evalCNF_cnfCondIff_unit, hB'] at hStay
        match hqo2 : qo.2 with
        | 0 => rw [hStay.1.1.1 (by rw [hact_eq 0 (by decide), hqo2]; decide), hh_t i hi, hpos', hqo2]; rfl
        | 3 => rw [hStay.1.1.2 (by rw [hact_eq 3 (by decide), hqo2]; decide), hh_t i hi, hpos', hqo2]; rfl
        | 4 => rw [hStay.1.2 (by rw [hact_eq 4 (by decide), hqo2]; decide), hh_t i hi, hpos', hqo2]; rfl
        | 5 => rw [hStay.2 (by rw [hact_eq 5 (by decide), hqo2]; decide), hh_t i hi, hpos', hqo2]; rfl
        | 1 =>
          rw [hpos', hqo2]; simp only [applyWindowOp]
          split_ifs at hLeft with hi1
          · rw [evalCNF_cnfCondIff_unit, hB'] at hLeft
            rw [hLeft (by rw [hact_eq 1 (by decide), hqo2]; decide), hh_t (i + 1) hi1]
            exact decide_eq_decide.mpr (by omega)
          · simp only [evalCNF, List.all_cons, List.all_nil, Bool.and_true, evalCNFClause_pair,
              hB', hact_eq 1 (by decide), hqo2] at hLeft
            rw [show a.getD (m + (t + 1) * F + Q + i) false = false by simpa using hLeft]
            symm; rw [decide_eq_false_iff_not]; omega
        | 2 =>
          rw [hpos', hqo2]; simp only [applyWindowOp]
          split_ifs at hRight with hi0
          · rw [evalCNF_cnfCondIff_unit, hB'] at hRight
            rw [hRight (by rw [hact_eq 2 (by decide), hqo2]; decide), hh_t (i - 1) (by omega)]
            exact decide_eq_decide.mpr (by omega)
          · simp only [evalCNF, List.all_cons, List.all_nil, Bool.and_true, evalCNFClause_pair,
              hB', hact_eq 2 (by decide), hqo2] at hRight
            rw [show a.getD (m + (t + 1) * F + Q + i) false = false by simpa using hRight]
            symm; rw [decide_eq_false_iff_not]; omega
        | _ + 6 => have := hqo_b.2; rw [hqo2] at this; omega
  refine ⟨hw, ?_⟩
  rw [evaluate_eq_some_true_iff_windowStep]; dsimp only
  obtain ⟨hqT, hhT, hisT, hbT⟩ := htrace T le_rfl
  have hspecT := windowStep_iterate_spec p (x ++ w) T T le_rfl
  set stT := (windowStep p)^[T] (0, (T, initWindowCells (x ++ w) T))
  have hposT_lt : stT.2.1 < W := by
    have h := hspecT.2.2.2.1; rw [List.length_append, hw] at h; unfold W cnfTabW bmTabW; omega
  constructor
  · by_contra hna; have hnf : acceptsState p stT.1 = false := Bool.eq_false_iff.mpr hna
    simp only [cnfAcceptQClauses, evalCNF, List.all_map, List.all_eq_true, List.mem_filter,
      List.mem_range, Function.comp_def, evalCNFClause_unit, Bool.not_eq_true'] at haccQ
    have h := haccQ stT.1 ⟨hspecT.1, hnf⟩; rw [hqT stT.1 hspecT.1] at h; simp at h
  · have hc := haccCells stT.2.1 hposT_lt
    simp only [cnfAcceptCellClauses, evalCNF, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, evalCNFClause_pair, hhT stT.2.1 hposT_lt, hisT stT.2.1 hposT_lt,
      hbT stT.2.1 hposT_lt] at hc
    cases hsy : (stT.2.2[stT.2.1]?).getD none with
    | none => simp [hsy] at hc
    | some b => cases b with | false => simp [hsy] at hc | true => rfl

private theorem foldl_append_shift (l : List ℕ) (base : List CNFClause) (f : ℕ → List CNFClause) :
    l.foldl (fun a j => f j ++ a) base = l.foldl (fun a j => f j ++ a) [] ++ base := by
  induction l generalizing base with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rw [ih (f y ++ base), ih (f y ++ []), List.append_assoc, List.append_nil]

private theorem mem_foldl_range_append {k : ℕ} {f : ℕ → List CNFClause} {c : CNFClause}
    (hc : c ∈ (List.range k).foldl (fun a i => f i ++ a) []) : ∃ i < k, c ∈ f i := by
  induction k with
  | zero => simp at hc
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.mem_append] at hc
    rcases hc with h1 | h2
    · exact ⟨k, Nat.lt_succ_self _, h1⟩
    · obtain ⟨i, hik, hci⟩ := ih h2; exact ⟨i, Nat.lt_succ_of_lt hik, hci⟩

private theorem length_foldl_range_le {k M : ℕ} {f : ℕ → List CNFClause}
    (hf : ∀ i < k, (f i).length ≤ M) :
    ((List.range k).foldl (fun a i => f i ++ a) []).length ≤ k * M := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append]
    have h1 := hf k (Nat.lt_succ_self _)
    have h2 := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    rw [Nat.add_mul, Nat.one_mul]; omega

/-- Generic bounded prepend loop over `k = 0 .. cnt(ctx) - 1`, prepending `emit ctx k` onto `init ctx`. -/
private theorem core_prependRangeLoop
    (cnt : Word → ℕ) (init : Word → Word) (emit : Word → ℕ → List CNFClause)
    (hcnt : CorePolyTimeFn (fun ctx => List.replicate (cnt ctx) true))
    (hinit : CorePolyTimeFn init)
    (hemit : CorePolyTimeFn (fun z =>
      encodeCNFClausesOnto (emit (sndWord z) (fstWord (fstWord z)).length) (sndWord (fstWord z))))
    (C0 C1 C2 D : ℕ)
    (hcnt_le : ∀ ctx, cnt ctx ≤ C2 * (ctx.length + 1) ^ D)
    (hinit_le : ∀ ctx, (init ctx).length ≤ C0 * (ctx.length + 1) ^ D)
    (hemit_le : ∀ ctx k acc, k < cnt ctx →
      (encodeCNFClausesOnto (emit ctx k) acc).length ≤ acc.length + C1 * (ctx.length + 1) ^ D) :
    CorePolyTimeFn (fun ctx =>
      encodeCNFClausesOnto ((List.range (cnt ctx)).foldl (fun a k => emit ctx k ++ a) []) (init ctx)) := by
  let loopStep : Bool → Word → Word → Word := fun _ st ctx =>
    let rem := fstWord st
    if rem.isEmpty then st
    else
      let ka := sndWord st
      let kW := fstWord ka
      pairWord rem.tail (pairWord (true :: kW) (encodeCNFClausesOnto (emit ctx kW.length) (sndWord ka)))
  have hst : CorePolyTimeFn (fun z : Word => fstWord (sndWord z)) := core_fst_of core_snd
  have hctx : CorePolyTimeFn (fun z : Word => sndWord (sndWord z)) := core_snd_of core_snd
  have hrem := core_fst_of hst
  have hka := core_snd_of hst
  have hnextAcc : CorePolyTimeFn (fun z =>
      encodeCNFClausesOnto (emit (sndWord (sndWord z)) (fstWord (sndWord (fstWord (sndWord z)))).length)
        (sndWord (sndWord (fstWord (sndWord z))))) :=
    (core_comp hemit (core_pair hka hctx)).of_eq fun _ => by simp only [fstWord_pairWord, sndWord_pairWord]
  have hstep : CorePolyTimeFn (fun z =>
      loopStep ((fstWord z).headD false) (fstWord (sndWord z)) (sndWord (sndWord z))) :=
    (core_ite (core_isNil_of hrem) hst
      (core_pair (core_tailW_of hrem) (core_pair (core_consBit_of (core_fst_of hka) true) hnextAcc))).of_eq
      fun z => by dsimp only [loopStep]; cases fstWord (fstWord (sndWord z)) <;> simp
  have hloop := core_loopBits_bounded hcnt (core_pair hcnt (core_pair (core_const []) hinit)) hstep
    (fun ctx st => ∃ rem k acc, st = pairWord rem (pairWord (List.replicate k true) acc) ∧
      rem.length + k = cnt ctx ∧
      acc.length ≤ C0 * (ctx.length + 1) ^ D + k * (C1 * (ctx.length + 1) ^ D))
    (6 * (C2 + C0 + C2 * C1 + 1)) (2 * D)
    (fun ctx => ⟨List.replicate (cnt ctx) true, 0, init ctx, rfl, by simp, by simpa using hinit_le ctx⟩)
    (fun ctx _ st ⟨rem, k, acc, hst_eq, hlen, haccl⟩ => by
      subst hst_eq
      have hBD : (ctx.length + 1) ^ D ≤ (ctx.length + 1) ^ (2 * D) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      have hB2 : (ctx.length + 1) ^ D * (ctx.length + 1) ^ D = (ctx.length + 1) ^ (2 * D) := by
        rw [← Nat.pow_add, two_mul]
      have hcntB := hcnt_le ctx
      have hkB : k ≤ C2 * (ctx.length + 1) ^ D := by omega
      have hmul : k * (C1 * (ctx.length + 1) ^ D) ≤ C2 * C1 * (ctx.length + 1) ^ (2 * D) :=
        calc _ ≤ (C2 * (ctx.length + 1) ^ D) * (C1 * (ctx.length + 1) ^ D) := Nat.mul_le_mul_right _ hkB
          _ = C2 * C1 * ((ctx.length + 1) ^ D * (ctx.length + 1) ^ D) := by ring
          _ = _ := by rw [hB2]
      have h1 : rem.length ≤ C2 * (ctx.length + 1) ^ (2 * D) :=
        (by omega : rem.length ≤ cnt ctx).trans (hcntB.trans (Nat.mul_le_mul_left C2 hBD))
      have h2 : k ≤ C2 * (ctx.length + 1) ^ (2 * D) := hkB.trans (Nat.mul_le_mul_left C2 hBD)
      have h3 : C0 * (ctx.length + 1) ^ D ≤ C0 * (ctx.length + 1) ^ (2 * D) := Nat.mul_le_mul_left C0 hBD
      have h1B : 1 ≤ (ctx.length + 1) ^ (2 * D) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      refine ⟨by
        rw [pairWord_length, pairWord_length, List.length_replicate]
        have : 6 * (C2 + C0 + C2 * C1 + 1) * (ctx.length + 1) ^ (2 * D) =
            6 * (C2 * (ctx.length + 1) ^ (2 * D)) + 6 * (C0 * (ctx.length + 1) ^ (2 * D)) +
            6 * (C2 * C1 * (ctx.length + 1) ^ (2 * D)) + 6 * (ctx.length + 1) ^ (2 * D) := by ring
        omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], k, acc, by simp [loopStep], hlen, haccl⟩
      | cons _ rtl =>
        have hklt : k < cnt ctx := by simp at hlen; omega
        refine ⟨rtl, k + 1, encodeCNFClausesOnto (emit ctx k) acc,
          by simp [loopStep, List.replicate_succ], by simp at hlen ⊢; omega, ?_⟩
        have he := hemit_le ctx k acc hklt; rw [Nat.add_mul, Nat.one_mul]; omega)
  have hfold : ∀ (xs rem : Word) (k : ℕ) (acc : Word) (ctx : Word), xs.length = rem.length →
      sndWord (sndWord (xs.foldl (fun a c => loopStep c a ctx)
        (pairWord rem (pairWord (List.replicate k true) acc)))) =
      encodeCNFClausesOnto ((List.range rem.length).foldl (fun a j => emit ctx (k + j) ++ a) []) acc := by
    intro xs; induction xs with
    | nil => intro rem k acc ctx hlen; cases rem with | nil => simp [encodeCNFClausesOnto] | cons _ _ => simp at hlen
    | cons c xs ih =>
      intro rem k acc ctx hlen; cases rem with
      | nil => simp at hlen
      | cons b rtl =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have hst_eq : loopStep c (pairWord (b :: rtl) (pairWord (List.replicate k true) acc)) ctx =
            pairWord rtl (pairWord (List.replicate (k + 1) true) (encodeCNFClausesOnto (emit ctx k) acc)) := by
          simp [loopStep, List.replicate_succ]
        rw [List.foldl_cons, hst_eq, ih rtl (k + 1) _ ctx hlen]
        conv_rhs =>
          rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map,
            foldl_append_shift, encodeCNFClausesOnto_append, Nat.add_zero, List.append_nil]
        congr 1; congr 1
        funext a j; simp only [show k + 1 + j = k + (j + 1) by omega]
  exact (core_snd_of (core_snd_of hloop)).of_eq fun ctx => by
    simpa using hfold (List.replicate (cnt ctx) true) (List.replicate (cnt ctx) true) 0 (init ctx) ctx rfl

private theorem length_flatten_map_le {α β : Type} (l : List α) (f : α → List β) (k : ℕ)
    (hfk : ∀ a ∈ l, (f a).length ≤ k) : ((l.map f).flatten).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    have := hfk a (by simp); have := ih (fun b hb => hfk b (by simp [hb]))
    rw [Nat.add_mul, Nat.one_mul]; omega

private theorem flatten_map_singleton {α β : Type} (l : List α) (f : α → β) :
    (l.map fun x => [f x]).flatten = l.map f := by
  induction l with | nil => rfl | cons _ _ ih => simp [ih]

private theorem flatten_map_flatten {α β : Type} (l : List (List α)) (f : α → List β) :
    (l.flatten.map f).flatten = (l.map fun s => (s.map f).flatten).flatten := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.flatten_cons, List.map_append, List.flatten_append, List.map_cons, ih]

private theorem cnfCondIff_bounds {g : CNFClause} {u v K M : ℕ}
    (hgK : g.length + 2 ≤ K) (hgu : u ≤ M) (hgv : v ≤ M) (hgM : ∀ l ∈ g, l.1 ≤ M) :
    ∀ c ∈ cnfCondIff g u v, c.length ≤ K ∧ ∀ l ∈ c, l.1 ≤ M := by
  intro c hc
  simp only [cnfCondIff, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;>
    refine ⟨by simp; omega, fun l hl => ?_⟩ <;>
    (simp only [List.mem_cons] at hl
     rcases hl with rfl | rfl | hg
     · exact hgu
     · exact hgv
     · exact hgM l hg)

private theorem cnfStepCellClauses_bounds {B B' Q W i M : ℕ}
    (hi : i < W) (hB : B + Q + 3 * W + 9 ≤ M) (hB' : B' + Q + 3 * W + 9 ≤ M) :
    (cnfStepCellClauses B B' Q W i).length ≤ 40 ∧
    ∀ c ∈ cnfStepCellClauses B B' Q W i, c.length ≤ 4 ∧ ∀ l ∈ c, l.1 ≤ M := by
  refine ⟨by unfold cnfStepCellClauses; split_ifs <;> simp [cnfCondIff], fun c hc => ?_⟩
  have h1 : ∀ v1 p1 v2 p2, v1 ≤ M → v2 ≤ M →
      ([(v1, p1), (v2, p2)] : CNFClause).length ≤ 4 ∧ ∀ l ∈ ([(v1, p1), (v2, p2)] : CNFClause), l.1 ≤ M := by
    intro v1 p1 v2 p2 hv1 hv2; refine ⟨by simp, fun l hl => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; rcases hl with rfl | rfl <;> assumption
  have h3 : ∀ v1 p1 v2 p2 v3 p3, v1 ≤ M → v2 ≤ M → v3 ≤ M →
      ([(v1, p1), (v2, p2), (v3, p3)] : CNFClause).length ≤ 4 ∧
        ∀ l ∈ ([(v1, p1), (v2, p2), (v3, p3)] : CNFClause), l.1 ≤ M := by
    intro v1 p1 v2 p2 v3 p3 hv1 hv2 hv3; refine ⟨by simp, fun l hl => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; rcases hl with rfl | rfl | rfl <;> assumption
  have h4 : ∀ v1 p1 v2 p2 v3 p3 v4 p4, v1 ≤ M → v2 ≤ M → v3 ≤ M → v4 ≤ M →
      ([(v1, p1), (v2, p2), (v3, p3), (v4, p4)] : CNFClause).length ≤ 4 ∧
        ∀ l ∈ ([(v1, p1), (v2, p2), (v3, p3), (v4, p4)] : CNFClause), l.1 ≤ M := by
    intro v1 p1 v2 p2 v3 p3 v4 p4 hv1 hv2 hv3 hv4; refine ⟨by simp, fun l hl => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> assumption
  have hi1 : ∀ gv gp u v, gv ≤ M → u ≤ M → v ≤ M →
      ∀ c ∈ cnfCondIff [(gv, gp)] u v, c.length ≤ 4 ∧ ∀ l ∈ c, l.1 ≤ M :=
    fun gv gp u v hgv hu hv => cnfCondIff_bounds (by simp) hu hv (fun l hl => by simp at hl; subst hl; exact hgv)
  have hi2 : ∀ g1 p1 g2 p2 u v, g1 ≤ M → g2 ≤ M → u ≤ M → v ≤ M →
      ∀ c ∈ cnfCondIff [(g1, p1), (g2, p2)] u v, c.length ≤ 4 ∧ ∀ l ∈ c, l.1 ≤ M :=
    fun g1 p1 g2 p2 u v hg1 hg2 hu hv => cnfCondIff_bounds (by simp) hu hv fun l hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; rcases hl with rfl | rfl <;> assumption
  unfold cnfStepCellClauses at hc
  simp only [List.mem_append] at hc
  rcases hc with (((((hA | hS) | hL) | hR) | hNH) | hNW) | hW
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl | rfl
    · exact h3 _ _ _ _ _ _ (by omega) (by omega) (by omega)
    · exact h4 _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    · exact h4 _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  · rcases hS with ((h0 | h3') | h4') | h5'
    · exact hi1 _ _ _ _ (by omega) (by omega) (by omega) c h0
    · exact hi1 _ _ _ _ (by omega) (by omega) (by omega) c h3'
    · exact hi1 _ _ _ _ (by omega) (by omega) (by omega) c h4'
    · exact hi1 _ _ _ _ (by omega) (by omega) (by omega) c h5'
  · split_ifs at hL with hlt
    · exact hi1 _ _ _ _ (by omega) (by omega) (by omega) c hL
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hL; subst hL
      exact h1 _ _ _ _ (by omega) (by omega)
  · split_ifs at hR with hgt
    · exact hi1 _ _ _ _ (by omega) (by omega) (by omega) c hR
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR; subst hR
      exact h1 _ _ _ _ (by omega) (by omega)
  · rcases hNH with h1' | h2'
    · exact hi1 _ _ _ _ (by omega) (by omega) (by omega) c h1'
    · exact hi1 _ _ _ _ (by omega) (by omega) (by omega) c h2'
  · rcases hNW with ((((h | h) | h) | h) | h) | h <;>
      exact hi2 _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) c h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
    rcases hW with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact h3 _ _ _ _ _ _ (by omega) (by omega) (by omega)

private theorem cnfStepConstClauses_bounds (p : BinaryMachine.Program) {B B' W M : ℕ}
    (hB : B + cnfTabQ p + 3 * W + 9 ≤ M) (hB' : B' + cnfTabQ p ≤ M) :
    (cnfStepConstClauses p B B' (cnfTabQ p) W).length ≤ 39 + cnfTabQ p * cnfTabQ p + 6 * cnfTabQ p ∧
    ∀ c ∈ cnfStepConstClauses p B B' (cnfTabQ p) W, c.length ≤ 3 ∧ ∀ l ∈ c, l.1 ≤ M := by
  set Q := cnfTabQ p
  constructor
  · unfold cnfStepConstClauses; simp only [List.length_append, List.length_cons, List.length_nil]
    have h2 : (((List.range 6).map fun o1 =>
        ((List.range 6).filter (fun o2 => decide (o1 < o2))).map fun o2 =>
          [(B + Q + 3 * W + 3 + o1, false), (B + Q + 3 * W + 3 + o2, false)]).flatten).length ≤ 36 := by
      have h := length_flatten_map_le (List.range 6) (fun o1 =>
        ((List.range 6).filter (fun o2 => decide (o1 < o2))).map fun o2 =>
          [(B + Q + 3 * W + 3 + o1, false), (B + Q + 3 * W + 3 + o2, false)]) 6 (fun _ _ => by
        rw [List.length_map]; exact (List.length_filter_le _ _).trans (by rw [List.length_range]))
      simpa [List.length_range] using h
    have h3 : (((List.range Q).map fun q1 =>
        ((List.range Q).filter (fun q2 => decide (q1 < q2))).map fun q2 =>
          [(B' + q1, false), (B' + q2, false)]).flatten).length ≤ Q * Q := by
      have h := length_flatten_map_le (List.range Q) (fun q1 =>
        ((List.range Q).filter (fun q2 => decide (q1 < q2))).map fun q2 =>
          [(B' + q1, false), (B' + q2, false)]) Q (fun _ _ => by
        rw [List.length_map]; exact (List.length_filter_le _ _).trans (by rw [List.length_range]))
      simpa [List.length_range] using h
    have h4 : (((List.range Q).map fun q => ((List.range 3).map fun s =>
        let qo := classifyTrans p q (bmSymOfIdx s)
        [[(B + q, false), (B + Q + 3 * W + s, false), (B' + qo.1, true)],
         [(B + q, false), (B + Q + 3 * W + s, false),
          (B + Q + 3 * W + 3 + qo.2, true)]]).flatten).flatten).length ≤ 6 * Q := by
      have h := length_flatten_map_le (List.range Q) (fun q => ((List.range 3).map fun s =>
        let qo := classifyTrans p q (bmSymOfIdx s)
        [[(B + q, false), (B + Q + 3 * W + s, false), (B' + qo.1, true)],
         [(B + q, false), (B + Q + 3 * W + s, false), (B + Q + 3 * W + 3 + qo.2, true)]]).flatten) 6 (fun q _ => by
        have h' := length_flatten_map_le (List.range 3) (fun s =>
          let qo := classifyTrans p q (bmSymOfIdx s)
          [[(B + q, false), (B + Q + 3 * W + s, false), (B' + qo.1, true)],
           [(B + q, false), (B + Q + 3 * W + s, false), (B + Q + 3 * W + 3 + qo.2, true)]]) 2 (fun _ _ => by simp)
        simpa [List.length_range] using h')
      simpa [List.length_range, Nat.mul_comm] using h
    dsimp only [Q] at h2 h3 h4 ⊢
    omega
  · intro c hc; unfold cnfStepConstClauses at hc; simp only [List.mem_append] at hc
    rcases hc with ((h1 | h2) | h3) | h4
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl <;>
        (refine ⟨by simp, fun l hl => ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
         rcases hl with rfl | rfl <;> omega)
    · rcases List.mem_flatten.mp h2 with ⟨_, hl, hcl⟩
      rcases List.mem_map.mp hl with ⟨o1, ho1, rfl⟩; rcases List.mem_map.mp hcl with ⟨o2, ho2, rfl⟩
      rw [List.mem_range] at ho1; rw [List.mem_filter, List.mem_range] at ho2
      refine ⟨by simp, fun l hl => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; rcases hl with rfl | rfl <;> omega
    · rcases List.mem_flatten.mp h3 with ⟨_, hl, hcl⟩
      rcases List.mem_map.mp hl with ⟨q1, hq1, rfl⟩; rcases List.mem_map.mp hcl with ⟨q2, hq2, rfl⟩
      rw [List.mem_range] at hq1; rw [List.mem_filter, List.mem_range] at hq2
      refine ⟨by simp, fun l hl => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; rcases hl with rfl | rfl <;> omega
    · rcases List.mem_flatten.mp h4 with ⟨_, hl1, hc1⟩
      rcases List.mem_map.mp hl1 with ⟨q, hq, rfl⟩; rcases List.mem_flatten.mp hc1 with ⟨_, hl2, hc2⟩
      rcases List.mem_map.mp hl2 with ⟨s, hs, rfl⟩; rw [List.mem_range] at hq hs
      have hqb := classifyTrans_bounds p q (bmSymOfIdx s) hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc2
      rcases hc2 with rfl | rfl <;>
        (refine ⟨by simp, fun l hl => ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
         rcases hl with rfl | rfl | rfl <;> omega)

private theorem core_encode_cnfStepCellEmit (p : BinaryMachine.Program) (m T : Word → ℕ)
    (hWU : CorePolyTimeFn (fun x => List.replicate (cnfTabW x.length (m x) (T x)) true))
    (hFU : CorePolyTimeFn (fun x => List.replicate (cnfTabFrame p x.length (m x) (T x)) true)) :
    CorePolyTimeFn (fun z =>
      let ctx := sndWord z; let x := fstWord ctx
      let B := (fstWord (sndWord ctx)).length; let B' := B + cnfTabFrame p x.length (m x) (T x)
      encodeCNFClausesOnto (cnfStepCellClauses B B' (cnfTabQ p) (cnfTabW x.length (m x) (T x))
        (fstWord (fstWord z)).length) (sndWord (fstWord z))) := by
  let Q := cnfTabQ p
  let W : Word → ℕ := fun x => cnfTabW x.length (m x) (T x)
  let F : Word → ℕ := fun x => cnfTabFrame p x.length (m x) (T x)
  let Bz : Word → ℕ := fun z => (fstWord (sndWord (sndWord z))).length
  let xz : Word → Word := fun z => fstWord (sndWord z)
  let iz : Word → ℕ := fun z => (fstWord (fstWord z)).length
  let B'z : Word → ℕ := fun z => Bz z + F (xz z)
  have hx : CorePolyTimeFn xz := core_fst_of core_snd
  have hB : CorePolyTimeFn (fun z => List.replicate (Bz z) true) :=
    core_replicate_by_len true (core_fst_of (core_snd_of core_snd))
  have hW : CorePolyTimeFn (fun z => List.replicate (W (xz z)) true) := (core_comp hWU hx).of_eq fun _ => rfl
  have hF : CorePolyTimeFn (fun z => List.replicate (F (xz z)) true) := (core_comp hFU hx).of_eq fun _ => rfl
  have hB' : CorePolyTimeFn (fun z => List.replicate (B'z z) true) := core_unaryAdd hB hF
  have hi : CorePolyTimeFn (fun z => List.replicate (iz z) true) := core_replicate_by_len true (core_fst_of core_fst)
  have hacc : CorePolyTimeFn (fun z => sndWord (fstWord z)) := core_snd_of core_fst
  have hQ : CorePolyTimeFn (fun _ => List.replicate Q true) := core_const (List.replicate Q true)
  have hH : CorePolyTimeFn (fun z => List.replicate (Bz z + Q + iz z) true) := core_unaryAdd (core_unaryAdd hB hQ) hi
  have hIs : CorePolyTimeFn (fun z => List.replicate (Bz z + Q + W (xz z) + iz z) true) :=
    core_unaryAdd (core_unaryAdd (core_unaryAdd hB hQ) hW) hi
  have hBv : CorePolyTimeFn (fun z => List.replicate (Bz z + Q + 2 * W (xz z) + iz z) true) :=
    (core_unaryAdd (core_unaryAdd (core_unaryAdd (core_unaryAdd hB hQ) hW) hW) hi).of_eq fun _ => by congr 1; omega
  have hH' : CorePolyTimeFn (fun z => List.replicate (B'z z + Q + iz z) true) := core_unaryAdd (core_unaryAdd hB' hQ) hi
  have hIs' : CorePolyTimeFn (fun z => List.replicate (B'z z + Q + W (xz z) + iz z) true) :=
    core_unaryAdd (core_unaryAdd (core_unaryAdd hB' hQ) hW) hi
  have hBv' : CorePolyTimeFn (fun z => List.replicate (B'z z + Q + 2 * W (xz z) + iz z) true) :=
    (core_unaryAdd (core_unaryAdd (core_unaryAdd (core_unaryAdd hB' hQ) hW) hW) hi).of_eq fun _ => by congr 1; omega
  have hBase3W := core_unaryAdd (core_unaryAdd (core_unaryAdd (core_unaryAdd hB hQ) hW) hW) hW
  have hHsym : ∀ s : ℕ, CorePolyTimeFn (fun z => List.replicate (Bz z + Q + 3 * W (xz z) + s) true) :=
    fun s => (core_unaryAdd hBase3W (core_const (List.replicate s true))).of_eq fun _ => by congr 1; omega
  have hAct : ∀ op : ℕ, CorePolyTimeFn (fun z => List.replicate (Bz z + Q + 3 * W (xz z) + 3 + op) true) :=
    fun op => (core_unaryAdd hBase3W (core_const (List.replicate (3 + op) true))).of_eq fun _ => by congr 1; omega
  -- Build the 7 blocks of `cnfStepCellClauses` step-by-step (avoids giant whnf trees):
  let p7 : Word → List CNFClause := fun z =>
    let h := Bz z + Q + iz z; let isv' := B'z z + Q + W (xz z) + iz z; let bv' := B'z z + Q + 2 * W (xz z) + iz z
    let act := fun op => Bz z + Q + 3 * W (xz z) + 3 + op
    [[(h, false), (act 3, false), (isv', false)], [(h, false), (act 3, false), (bv', false)],
     [(h, false), (act 4, false), (isv', true)], [(h, false), (act 4, false), (bv', false)],
     [(h, false), (act 5, false), (isv', true)], [(h, false), (act 5, false), (bv', true)]]
  have hp7 : CorePolyTimeFn (fun z => encodeCNFClausesOnto (p7 z) (sndWord (fstWord z))) :=
    core_encCl3 hH (core_const [false]) (hAct 3) (core_const [false]) hIs' (core_const [false])
    (core_encCl3 hH (core_const [false]) (hAct 3) (core_const [false]) hBv' (core_const [false])
    (core_encCl3 hH (core_const [false]) (hAct 4) (core_const [false]) hIs' (core_const [true])
    (core_encCl3 hH (core_const [false]) (hAct 4) (core_const [false]) hBv' (core_const [false])
    (core_encCl3 hH (core_const [false]) (hAct 5) (core_const [false]) hIs' (core_const [true])
    (core_encCl3 hH (core_const [false]) (hAct 5) (core_const [false]) hBv' (core_const [true]) hacc)))))
  let p6 : Word → List CNFClause := fun z =>
    let h := Bz z + Q + iz z; let isv := Bz z + Q + W (xz z) + iz z; let bv := Bz z + Q + 2 * W (xz z) + iz z
    let isv' := B'z z + Q + W (xz z) + iz z; let bv' := B'z z + Q + 2 * W (xz z) + iz z
    let act := fun op => Bz z + Q + 3 * W (xz z) + 3 + op
    cnfCondIff [(h, false), (act 0, false)] isv' isv ++ cnfCondIff [(h, false), (act 0, false)] bv' bv ++
    cnfCondIff [(h, false), (act 1, false)] isv' isv ++ cnfCondIff [(h, false), (act 1, false)] bv' bv ++
    cnfCondIff [(h, false), (act 2, false)] isv' isv ++ cnfCondIff [(h, false), (act 2, false)] bv' bv ++ p7 z
  have hp6 : CorePolyTimeFn (fun z => encodeCNFClausesOnto (p6 z) (sndWord (fstWord z))) :=
    (core_encCondIff2 hH (core_const [false]) (hAct 0) (core_const [false]) hIs' hIs
    (core_encCondIff2 hH (core_const [false]) (hAct 0) (core_const [false]) hBv' hBv
    (core_encCondIff2 hH (core_const [false]) (hAct 1) (core_const [false]) hIs' hIs
    (core_encCondIff2 hH (core_const [false]) (hAct 1) (core_const [false]) hBv' hBv
    (core_encCondIff2 hH (core_const [false]) (hAct 2) (core_const [false]) hIs' hIs
    (core_encCondIff2 hH (core_const [false]) (hAct 2) (core_const [false]) hBv' hBv hp7)))))).of_eq fun _ => by
      simp only [p6, encodeCNFClausesOnto_append]
  let p5 : Word → List CNFClause := fun z =>
    let h := Bz z + Q + iz z; let isv := Bz z + Q + W (xz z) + iz z; let bv := Bz z + Q + 2 * W (xz z) + iz z
    let isv' := B'z z + Q + W (xz z) + iz z; let bv' := B'z z + Q + 2 * W (xz z) + iz z
    cnfCondIff [(h, true)] isv' isv ++ cnfCondIff [(h, true)] bv' bv ++ p6 z
  have hp5 : CorePolyTimeFn (fun z => encodeCNFClausesOnto (p5 z) (sndWord (fstWord z))) :=
    (core_encCondIff1 hH (core_const [true]) hIs' hIs
    (core_encCondIff1 hH (core_const [true]) hBv' hBv hp6)).of_eq fun _ => by
      simp only [p5, encodeCNFClausesOnto_append]
  let p4 : Word → List CNFClause := fun z =>
    let h' := B'z z + Q + iz z; let act2 := Bz z + Q + 3 * W (xz z) + 3 + 2
    (if 0 < iz z then cnfCondIff [(act2, false)] h' (Bz z + Q + (iz z - 1)) else [[(act2, false), (h', false)]]) ++ p5 z
  have hp4 : CorePolyTimeFn (fun z => encodeCNFClausesOnto (p4 z) (sndWord (fstWord z))) :=
    (core_iteBool (core_unaryLt (core_const (List.replicate 0 true)) hi)
      (core_encCondIff1 (hAct 2) (core_const [false]) hH'
        (core_unaryAdd (core_unaryAdd hB hQ) (core_unarySub hi (core_const (List.replicate 1 true)))) hp5)
      (core_encCl2 (hAct 2) (core_const [false]) hH' (core_const [false]) hp5)).of_eq fun z => by
        dsimp only [p4]; by_cases h : 0 < iz z <;> simp [h, ← encodeCNFClausesOnto_append]
  let p3 : Word → List CNFClause := fun z =>
    let h' := B'z z + Q + iz z; let act1 := Bz z + Q + 3 * W (xz z) + 3 + 1
    (if iz z + 1 < W (xz z) then cnfCondIff [(act1, false)] h' (Bz z + Q + (iz z + 1))
      else [[(act1, false), (h', false)]]) ++ p4 z
  have hp3 : CorePolyTimeFn (fun z => encodeCNFClausesOnto (p3 z) (sndWord (fstWord z))) :=
    (core_iteBool (core_unaryLt (core_unaryAdd hi (core_const (List.replicate 1 true))) hW)
      (core_encCondIff1 (hAct 1) (core_const [false]) hH'
        (core_unaryAdd (core_unaryAdd hB hQ) (core_unaryAdd hi (core_const (List.replicate 1 true)))) hp4)
      (core_encCl2 (hAct 1) (core_const [false]) hH' (core_const [false]) hp4)).of_eq fun z => by
        dsimp only [p3]; by_cases h : iz z + 1 < W (xz z) <;> simp [h, ← encodeCNFClausesOnto_append]
  let p2 : Word → List CNFClause := fun z =>
    let h := Bz z + Q + iz z; let h' := B'z z + Q + iz z; let act := fun op => Bz z + Q + 3 * W (xz z) + 3 + op
    cnfCondIff [(act 0, false)] h' h ++ cnfCondIff [(act 3, false)] h' h ++
    cnfCondIff [(act 4, false)] h' h ++ cnfCondIff [(act 5, false)] h' h ++ p3 z
  have hp2 : CorePolyTimeFn (fun z => encodeCNFClausesOnto (p2 z) (sndWord (fstWord z))) :=
    (core_encCondIff1 (hAct 0) (core_const [false]) hH' hH
    (core_encCondIff1 (hAct 3) (core_const [false]) hH' hH
    (core_encCondIff1 (hAct 4) (core_const [false]) hH' hH
    (core_encCondIff1 (hAct 5) (core_const [false]) hH' hH hp3)))).of_eq fun _ => by
      simp only [p2, encodeCNFClausesOnto_append]
  have hp1 := core_encCl3 hH (core_const [false]) hIs (core_const [true]) (hHsym 0) (core_const [true])
    (core_encCl4 hH (core_const [false]) hIs (core_const [false]) hBv (core_const [true]) (hHsym 1) (core_const [true])
    (core_encCl4 hH (core_const [false]) hIs (core_const [false]) hBv (core_const [false])
      (hHsym 2) (core_const [true]) hp2))
  exact hp1.of_eq fun z => by
    simp only [cnfStepCellClauses, p2, p3, p4, p5, p6, p7, Bz, B'z, xz, iz, Q, W, F,
      ← encodeCNFClausesOnto_append, List.cons_append, List.nil_append, List.append_assoc]

private theorem core_encode_cnfStepCells (p : BinaryMachine.Program) (m T : Word → ℕ)
    (hWU : CorePolyTimeFn (fun x => List.replicate (cnfTabW x.length (m x) (T x)) true))
    (hFU : CorePolyTimeFn (fun x => List.replicate (cnfTabFrame p x.length (m x) (T x)) true))
    (CB DN : ℕ) (hDN : 1 ≤ DN)
    (hW_dn : ∀ x, cnfTabW x.length (m x) (T x) ≤ CB * (x.length + 1) ^ DN)
    (hF_dn : ∀ x, cnfTabFrame p x.length (m x) (T x) ≤ CB * (x.length + 1) ^ DN) :
    CorePolyTimeFn (fun ctx =>
      let x := fstWord ctx
      let B := (fstWord (sndWord ctx)).length
      let B' := B + cnfTabFrame p x.length (m x) (T x)
      encodeCNFClausesOnto ((List.range (cnfTabW x.length (m x) (T x))).foldl
        (fun a i => cnfStepCellClauses B B' (cnfTabQ p) (cnfTabW x.length (m x) (T x)) i ++ a) [])
        (sndWord (sndWord ctx))) := by
  let Q := cnfTabQ p
  let W : Word → ℕ := fun x => cnfTabW x.length (m x) (T x)
  let F : Word → ℕ := fun x => cnfTabFrame p x.length (m x) (T x)
  refine core_prependRangeLoop (fun ctx => W (fstWord ctx)) (fun ctx => sndWord (sndWord ctx))
    (fun ctx i => cnfStepCellClauses (fstWord (sndWord ctx)).length
      ((fstWord (sndWord ctx)).length + F (fstWord ctx)) Q (W (fstWord ctx)) i)
    ((core_comp hWU core_fst).of_eq fun _ => rfl) (core_snd_of core_snd)
    (core_encode_cnfStepCellEmit p m T hWU hFU)
    1 (2560 * CB + 3640) CB DN
    (fun ctx => (hW_dn (fstWord ctx)).trans (Nat.mul_le_mul_left CB
      (Nat.pow_le_pow_left (Nat.add_le_add_right (PNP.HeytingRefutationLattice.fstWord_length_le ctx) 1) DN)))
    (fun ctx => by
      have h1 : (sndWord (sndWord ctx)).length ≤ ctx.length :=
        (PNP.HeytingRefutationLattice.sndWord_length_le _).trans (PNP.HeytingRefutationLattice.sndWord_length_le ctx)
      have h2 : ctx.length + 1 ≤ (ctx.length + 1) ^ DN :=
        le_trans (by simp) (Nat.pow_le_pow_right (Nat.succ_pos _) hDN)
      omega)
    (fun ctx i acc hi => by
      set P := (ctx.length + 1) ^ DN
      have hx := PNP.HeytingRefutationLattice.fstWord_length_le ctx
      have hBl : (fstWord (sndWord ctx)).length ≤ ctx.length :=
        (PNP.HeytingRefutationLattice.fstWord_length_le _).trans (PNP.HeytingRefutationLattice.sndWord_length_le ctx)
      have hF : F (fstWord ctx) ≤ CB * P :=
        (hF_dn (fstWord ctx)).trans (Nat.mul_le_mul_left CB (Nat.pow_le_pow_left (Nat.add_le_add_right hx 1) DN))
      have h0 : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hctx1 : ctx.length + 1 ≤ P :=
        le_trans (by simp) (Nat.pow_le_pow_right (Nat.succ_pos _) hDN)
      set M := (2 * CB + 1) * P
      have hM : (fstWord (sndWord ctx)).length + F (fstWord ctx) + F (fstWord ctx) ≤ M := by
        have : M = 2 * (CB * P) + P := by dsimp only [M]; ring
        omega
      have hF_def : F (fstWord ctx) = Q + 3 * W (fstWord ctx) + 9 := rfl
      obtain ⟨hcs_l, hcs_b⟩ := cnfStepCellClauses_bounds
        (B := (fstWord (sndWord ctx)).length) (B' := (fstWord (sndWord ctx)).length + F (fstWord ctx))
        (Q := Q) (W := W (fstWord ctx)) (i := i) (M := M) hi (by omega) (by omega)
      have hlen := encodeCNFClausesOnto_length_le acc hcs_b
      have hstep1 := Nat.mul_le_mul_right (2 * (4 * (4 * M + 7)) + 3) hcs_l
      have hstep2 : 40 * (2 * (4 * (4 * M + 7)) + 3) ≤ (2560 * CB + 3640) * P := by
        have hMexp : 1280 * M = 2560 * (CB * P) + 1280 * P := by dsimp only [M]; ring
        have hRexp : (2560 * CB + 3640) * P = 2560 * (CB * P) + 3640 * P := by ring
        omega
      exact hlen.trans (Nat.add_le_add_left (hstep1.trans hstep2) _))

private theorem core_encode_cnfStepConst (p : BinaryMachine.Program) (m T : Word → ℕ)
    (hWU : CorePolyTimeFn (fun x => List.replicate (cnfTabW x.length (m x) (T x)) true))
    (hFU : CorePolyTimeFn (fun x => List.replicate (cnfTabFrame p x.length (m x) (T x)) true)) :
    CorePolyTimeFn (fun ctx =>
      let x := fstWord ctx
      let B := (fstWord (sndWord ctx)).length
      encodeCNFClausesOnto (cnfStepConstClauses p B (B + cnfTabFrame p x.length (m x) (T x))
        (cnfTabQ p) (cnfTabW x.length (m x) (T x))) (sndWord (sndWord ctx))) := by
  let Q := cnfTabQ p
  let W : Word → ℕ := fun x => cnfTabW x.length (m x) (T x)
  let F : Word → ℕ := fun x => cnfTabFrame p x.length (m x) (T x)
  have hB : CorePolyTimeFn (fun z => List.replicate (fstWord (sndWord z)).length true) :=
    core_replicate_by_len true (core_fst_of core_snd)
  have hW : CorePolyTimeFn (fun z => List.replicate (W (fstWord z)) true) := (core_comp hWU core_fst).of_eq fun _ => rfl
  have hF : CorePolyTimeFn (fun z => List.replicate (F (fstWord z)) true) := (core_comp hFU core_fst).of_eq fun _ => rfl
  have hB' := core_unaryAdd hB hF
  have hQ : CorePolyTimeFn (fun _ => List.replicate Q true) := core_const (List.replicate Q true)
  have hBase3W := core_unaryAdd (core_unaryAdd (core_unaryAdd (core_unaryAdd hB hQ) hW) hW) hW
  have hHsym : ∀ s : ℕ, CorePolyTimeFn (fun z =>
      List.replicate ((fstWord (sndWord z)).length + Q + 3 * W (fstWord z) + s) true) :=
    fun s => (core_unaryAdd hBase3W (core_const (List.replicate s true))).of_eq fun _ => by congr 1; omega
  have hAct : ∀ op : ℕ, CorePolyTimeFn (fun z =>
      List.replicate ((fstWord (sndWord z)).length + Q + 3 * W (fstWord z) + 3 + op) true) :=
    fun op => (core_unaryAdd hBase3W (core_const (List.replicate (3 + op) true))).of_eq fun _ => by congr 1; omega
  let cF : CorePolyTimeFn (fun _ => [false]) := core_const [false]
  let cT : CorePolyTimeFn (fun _ => [true]) := core_const [true]
  let transPairs : List (ℕ × ℕ) := ((List.range Q).map fun q => (List.range 3).map fun s => (q, s)).flatten
  have hTrans := core_encConstList transPairs
    (fun qs z =>
      let B := (fstWord (sndWord z)).length; let B' := B + F (fstWord z)
      let qo := classifyTrans p qs.1 (bmSymOfIdx qs.2)
      [[(B + qs.1, false), (B + Q + 3 * W (fstWord z) + qs.2, false), (B' + qo.1, true)],
       [(B + qs.1, false), (B + Q + 3 * W (fstWord z) + qs.2, false), (B + Q + 3 * W (fstWord z) + 3 + qo.2, true)]])
    (fun z => sndWord (sndWord z))
    (fun qs _ g hg =>
      let qo := classifyTrans p qs.1 (bmSymOfIdx qs.2)
      core_encCl3 (core_unaryAdd hB (core_const (List.replicate qs.1 true))) cF
        (hHsym qs.2) cF (core_unaryAdd hB' (core_const (List.replicate qo.1 true))) cT
        (core_encCl3 (core_unaryAdd hB (core_const (List.replicate qs.1 true))) cF
          (hHsym qs.2) cF (hAct qo.2) cT hg))
    (core_snd_of core_snd)
  let qPairs : List (ℕ × ℕ) :=
    ((List.range Q).map fun q1 => ((List.range Q).filter (fun q2 => decide (q1 < q2))).map fun q2 => (q1, q2)).flatten
  have hAmoQ := core_encConstList qPairs
    (fun qq z => let B' := (fstWord (sndWord z)).length + F (fstWord z); [[(B' + qq.1, false), (B' + qq.2, false)]]) _
    (fun qq _ g hg => core_encCl2 (core_unaryAdd hB' (core_const (List.replicate qq.1 true))) cF
      (core_unaryAdd hB' (core_const (List.replicate qq.2 true))) cF hg) hTrans
  let actPairs : List (ℕ × ℕ) :=
    ((List.range 6).map fun o1 => ((List.range 6).filter (fun o2 => decide (o1 < o2))).map fun o2 => (o1, o2)).flatten
  have hAmoAct := core_encConstList actPairs
    (fun oo z => let b := (fstWord (sndWord z)).length + Q + 3 * W (fstWord z) + 3
      [[(b + oo.1, false), (b + oo.2, false)]]) _
    (fun oo _ g hg => core_encCl2 (hAct oo.1) cF (hAct oo.2) cF hg) hAmoQ
  have hAll := core_encCl2 (hHsym 0) cF (hHsym 1) cF
    (core_encCl2 (hHsym 0) cF (hHsym 2) cF (core_encCl2 (hHsym 1) cF (hHsym 2) cF hAmoAct))
  exact hAll.of_eq fun z => by
    simp only [cnfStepConstClauses, encodeCNFClausesOnto_append, transPairs, qPairs, actPairs,
      flatten_map_flatten, List.map_map, Function.comp_def, flatten_map_singleton]; rfl

private theorem core_encode_cnfAccept (p : BinaryMachine.Program) (m T : Word → ℕ)
    (hWU : CorePolyTimeFn (fun x => List.replicate (cnfTabW x.length (m x) (T x)) true))
    (hBTU : CorePolyTimeFn (fun x => List.replicate (m x + T x * cnfTabFrame p x.length (m x) (T x)) true))
    (CB CN DN : ℕ)
    (hW_dn : ∀ x, cnfTabW x.length (m x) (T x) ≤ CB * (x.length + 1) ^ DN)
    (hN_dn : ∀ x, cnfTabVarCount p x (m x) (T x) ≤ CN * (x.length + 1) ^ DN) :
    CorePolyTimeFn (fun x =>
      encodeCNFClauses (cnfAcceptQClauses p (m x + T x * cnfTabFrame p x.length (m x) (T x)) (cnfTabQ p) ++
        (List.range (cnfTabW x.length (m x) (T x))).foldl
          (fun acc i => cnfAcceptCellClauses (m x + T x * cnfTabFrame p x.length (m x) (T x))
            (cnfTabQ p) (cnfTabW x.length (m x) (T x)) i ++ acc) [])) := by
  let Q := cnfTabQ p
  let W : Word → ℕ := fun x => cnfTabW x.length (m x) (T x)
  let F : Word → ℕ := fun x => cnfTabFrame p x.length (m x) (T x)
  let BT : Word → ℕ := fun x => m x + T x * F x
  have hEmit : CorePolyTimeFn (fun z =>
      encodeCNFClausesOnto (cnfAcceptCellClauses (BT (sndWord z)) Q (W (sndWord z))
        (fstWord (fstWord z)).length) (sndWord (fstWord z))) := by
    have hi := core_replicate_by_len true (core_fst_of core_fst)
    have hBT : CorePolyTimeFn (fun z => List.replicate (BT (sndWord z)) true) :=
      (core_comp hBTU core_snd).of_eq fun _ => rfl
    have hW : CorePolyTimeFn (fun z => List.replicate (W (sndWord z)) true) :=
      (core_comp hWU core_snd).of_eq fun _ => rfl
    have hQ : CorePolyTimeFn (fun _ => List.replicate Q true) := core_const (List.replicate Q true)
    have hH := core_unaryAdd (core_unaryAdd hBT hQ) hi
    have hIs := core_unaryAdd (core_unaryAdd (core_unaryAdd hBT hQ) hW) hi
    have hB : CorePolyTimeFn (fun z =>
        List.replicate (BT (sndWord z) + Q + 2 * W (sndWord z) + (fstWord (fstWord z)).length) true) :=
      (core_unaryAdd (core_unaryAdd (core_unaryAdd (core_unaryAdd hBT hQ) hW) hW) hi).of_eq fun _ => by
        congr 1; omega
    exact (core_encCl2 hH (core_const [false]) hIs (core_const [true])
      (core_encCl2 hH (core_const [false]) hB (core_const [true]) (core_snd_of core_fst))).of_eq fun _ => rfl
  have hCells := (core_prependRangeLoop W (fun _ => []) (fun x i => cnfAcceptCellClauses (BT x) Q (W x) i)
    hWU (core_const []) hEmit 1 (32 * CN + 62) CB DN hW_dn (fun _ => Nat.zero_le _)
    (fun x i acc hi => by
      have hlen := encodeCNFClausesOnto_length_le (N := cnfTabVarCount p x (m x) (T x)) (K := 2)
        (cs := cnfAcceptCellClauses (BT x) Q (W x) i) acc (by
        intro c hc; simp only [cnfAcceptCellClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;>
          (refine ⟨by simp, fun l hl => ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
           rcases hl with rfl | rfl <;>
             (simp only [BT, cnfTabVarCount, F, cnfTabFrame, Nat.add_mul, Nat.one_mul, Q, W] at hi ⊢; omega)))
      set P := (x.length + 1) ^ DN
      have hNx : cnfTabVarCount p x (m x) (T x) ≤ CN * P := hN_dn x
      have h1 : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hcl2 : (cnfAcceptCellClauses (BT x) Q (W x) i).length = 2 := rfl
      rw [hcl2] at hlen
      have hR : (32 * CN + 62) * P = 32 * (CN * P) + 62 * P := by ring
      omega)).of_eq fun _ => encodeCNFClausesOnto_eq _ []
  exact (core_encConstList ((List.range Q).filter (fun q => !acceptsState p q))
    (fun q x => [[(BT x + q, false)]]) _
    (fun q _ g hg => core_encCl1 (core_unaryAdd hBTU (core_const (List.replicate q true))) (core_const [false]) hg)
    hCells).of_eq fun _ => by
      rw [encodeCNFClausesOnto_eq]; congr 1
      simp only [cnfAcceptQClauses, flatten_map_singleton, List.append_nil]; rfl

private theorem core_encode_cnfSteps (p : BinaryMachine.Program) (m T : Word → ℕ)
    (hm : CorePolyTimeFn (fun x => List.replicate (m x) true))
    (hT : CorePolyTimeFn (fun x => List.replicate (T x) true))
    (hWU : CorePolyTimeFn (fun x => List.replicate (cnfTabW x.length (m x) (T x)) true))
    (hFU : CorePolyTimeFn (fun x => List.replicate (cnfTabFrame p x.length (m x) (T x)) true))
    (hAccept : CorePolyTimeFn (fun x =>
      encodeCNFClauses (cnfAcceptQClauses p (m x + T x * cnfTabFrame p x.length (m x) (T x)) (cnfTabQ p) ++
        (List.range (cnfTabW x.length (m x) (T x))).foldl
          (fun acc i => cnfAcceptCellClauses (m x + T x * cnfTabFrame p x.length (m x) (T x))
            (cnfTabQ p) (cnfTabW x.length (m x) (T x)) i ++ acc) [])))
    (CT CB CN DN : ℕ) (hDN : 1 ≤ DN)
    (hT_dn : ∀ x, T x ≤ CT * (x.length + 1) ^ DN)
    (hW_dn : ∀ x, cnfTabW x.length (m x) (T x) ≤ CB * (x.length + 1) ^ DN)
    (hF_dn : ∀ x, cnfTabFrame p x.length (m x) (T x) ≤ CB * (x.length + 1) ^ DN)
    (hN_dn : ∀ x, cnfTabVarCount p x (m x) (T x) ≤ CN * (x.length + 1) ^ DN) :
    CorePolyTimeFn (fun x =>
      encodeCNFClauses ((List.range (T x)).foldl (fun acc t =>
        let B := m x + t * cnfTabFrame p x.length (m x) (T x)
        let B' := B + cnfTabFrame p x.length (m x) (T x)
        cnfStepConstClauses p B B' (cnfTabQ p) (cnfTabW x.length (m x) (T x)) ++
          (List.range (cnfTabW x.length (m x) (T x))).foldl
            (fun a2 i => cnfStepCellClauses B B' (cnfTabQ p) (cnfTabW x.length (m x) (T x)) i ++ a2) acc)
        (cnfAcceptQClauses p (m x + T x * cnfTabFrame p x.length (m x) (T x)) (cnfTabQ p) ++
          (List.range (cnfTabW x.length (m x) (T x))).foldl
            (fun acc i => cnfAcceptCellClauses (m x + T x * cnfTabFrame p x.length (m x) (T x))
              (cnfTabQ p) (cnfTabW x.length (m x) (T x)) i ++ acc) []))) := by
  let Q := cnfTabQ p
  let W : Word → ℕ := fun x => cnfTabW x.length (m x) (T x)
  let F : Word → ℕ := fun x => cnfTabFrame p x.length (m x) (T x)
  let N : Word → ℕ := fun x => cnfTabVarCount p x (m x) (T x)
  have hStepCells := core_encode_cnfStepCells p m T hWU hFU CB DN hDN hW_dn hF_dn
  have hStepConst := core_encode_cnfStepConst p m T hWU hFU
  let stepT : Bool → Word → Word → Word := fun _ st x =>
    let rem := fstWord st
    if rem.isEmpty then st
    else
      let ba := sndWord st; let BW := fstWord ba; let B := BW.length; let B' := B + F x
      let cellCs := (List.range (W x)).foldl (fun a i => cnfStepCellClauses B B' Q (W x) i ++ a) []
      let acc1 := encodeCNFClausesOnto cellCs (sndWord ba)
      pairWord rem.tail (pairWord (BW ++ List.replicate (F x) true)
        (encodeCNFClausesOnto (cnfStepConstClauses p B B' Q (W x)) acc1))
  have hst : CorePolyTimeFn (fun z : Word => fstWord (sndWord z)) := core_fst_of core_snd
  have hx : CorePolyTimeFn (fun z : Word => sndWord (sndWord z)) := core_snd_of core_snd
  have hrem := core_fst_of hst; have hba := core_snd_of hst; have hBW := core_fst_of hba
  have hacc1 := core_comp hStepCells (core_pair hx hba)
  have hacc2 := core_comp hStepConst (core_pair hx (core_pair hBW hacc1))
  have hstepT : CorePolyTimeFn (fun z => stepT ((fstWord z).headD false) (fstWord (sndWord z)) (sndWord (sndWord z))) :=
    (core_ite (core_isNil_of hrem) hst (core_pair (core_tailW_of hrem)
      (core_pair (core_append hBW (core_comp hFU hx)) hacc2))).of_eq fun z => by
        dsimp only [stepT, Function.comp_def]
        cases fstWord (fstWord (sndWord z)) with
        | nil => simp
        | cons _ _ => simp [Q, W, F]
  let KStep := (39 + Q * Q + 6 * Q) + 40 * CB
  let CStep := KStep * (2 * (4 * (4 * CN + 7)) + 3) + 10
  let CAcc := (Q + 2 * CB) * (2 * (2 * (4 * CN + 7)) + 3)
  have hloopT := core_loopBits_bounded hT (core_pair hT (core_pair hm hAccept)) hstepT
    (fun x st => ∃ rem t acc, st = pairWord rem (pairWord (List.replicate (m x + t * F x) true) acc) ∧
      rem.length + t = T x ∧
      acc.length ≤ CAcc * (x.length + 1) ^ (2 * DN) + t * (CStep * (x.length + 1) ^ (2 * DN)))
    (6 * (CT + CN + CAcc + CT * CStep + 1)) (3 * DN)
    (fun x => by
      let accCs := cnfAcceptQClauses p (m x + T x * F x) Q ++
        (List.range (W x)).foldl (fun acc i => cnfAcceptCellClauses (m x + T x * F x) Q (W x) i ++ acc) []
      refine ⟨List.replicate (T x) true, 0, encodeCNFClauses accCs, by simp [accCs, Q, W, F], by simp, ?_⟩
      have h0 : 1 ≤ (x.length + 1) ^ DN := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hNx := hN_dn x; have hW := hW_dn x
      have htot : accCs.length ≤ Q + 2 * W x := by
        rw [List.length_append]
        have h1 : (cnfAcceptQClauses p (m x + T x * F x) Q).length ≤ Q := by
          simp only [cnfAcceptQClauses, List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
        have h2 := length_foldl_range_le (k := W x) (M := 2)
          (f := fun i => cnfAcceptCellClauses (m x + T x * F x) Q (W x) i)
          (fun _ _ => by simp [cnfAcceptCellClauses])
        omega
      have he := encodeCNFClausesOnto_length_le (N := N x) (K := 2) (cs := accCs) [] (by
        intro c hc; rw [List.mem_append] at hc
        rcases hc with hq | hi
        · simp only [cnfAcceptQClauses, List.mem_map, List.mem_filter, List.mem_range] at hq
          rcases hq with ⟨q, ⟨hql, _⟩, rfl⟩
          refine ⟨by simp, fun l hl => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl
          simp only [N, cnfTabVarCount, F, cnfTabFrame, Nat.add_mul, Nat.one_mul]; omega
        · obtain ⟨i, hil, hci⟩ := mem_foldl_range_append hi
          simp only [cnfAcceptCellClauses, List.mem_cons, List.not_mem_nil, or_false] at hci
          rcases hci with rfl | rfl <;>
            (refine ⟨by simp, fun l hl => ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
             rcases hl with rfl | rfl <;>
               (simp only [N, cnfTabVarCount, F, cnfTabFrame, Q, W, Nat.add_mul, Nat.one_mul] at hil ⊢; omega)))
      have hEq : encodeCNFClausesOnto accCs [] = encodeCNFClauses accCs := by
        simpa [encodeCNFClauses] using encodeCNFClausesOnto_eq accCs []
      rw [← hEq]; set P := (x.length + 1) ^ DN
      have h2DN : P * P = (x.length + 1) ^ (2 * DN) := by dsimp only [P]; rw [← Nat.pow_add, two_mul]
      have h1 : Q + 2 * W x ≤ (Q + 2 * CB) * P := by
        rw [Nat.add_mul, Nat.mul_assoc]; have := Nat.le_mul_of_pos_right Q h0
        dsimp only [W, P] at hW this ⊢; omega
      have h2 : 2 * (2 * (4 * N x + 7)) + 3 ≤ (2 * (2 * (4 * CN + 7)) + 3) * P := by
        have : (2 * (2 * (4 * CN + 7)) + 3) * P = 16 * (CN * P) + 31 * P := by ring
        dsimp only [N, P] at hNx this ⊢; omega
      calc (encodeCNFClausesOnto accCs []).length
          ≤ accCs.length * (2 * (2 * (4 * N x + 7)) + 3) := by simpa using he
        _ ≤ ((Q + 2 * CB) * P) * ((2 * (2 * (4 * CN + 7)) + 3) * P) := Nat.mul_le_mul (htot.trans h1) h2
        _ = CAcc * (P * P) := by dsimp only [CAcc]; ring
        _ ≤ _ := by rw [h2DN]; omega)
    (fun x _ st ⟨rem, t, acc, hst_eq, hlen, haccl⟩ => by
      subst hst_eq; set P := (x.length + 1) ^ DN; set P2 := (x.length + 1) ^ (2 * DN)
      set P3 := (x.length + 1) ^ (3 * DN)
      have h0 : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hD2 : P ≤ P2 := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      have hD3 : P2 ≤ P3 := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      have hT' : T x ≤ CT * P := hT_dn x; have hNx : N x ≤ CN * P := hN_dn x
      have hB_le : m x + t * F x ≤ N x := by
        simp only [N, cnfTabVarCount, F, Nat.add_mul, Nat.one_mul]
        have := Nat.mul_le_mul_right (cnfTabFrame p x.length (m x) (T x)) (by omega : t ≤ T x); omega
      have hP3 : P * P2 = P3 := by dsimp only [P, P2, P3]; rw [← Nat.pow_add]; congr 1; omega
      have htC : t * (CStep * P2) ≤ CT * CStep * P3 :=
        calc _ ≤ (CT * P) * (CStep * P2) := Nat.mul_le_mul_right _ (by omega)
          _ = CT * CStep * (P * P2) := by ring
          _ = _ := by rw [hP3]
      refine ⟨by
        rw [pairWord_length, pairWord_length, List.length_replicate]
        have h1 : rem.length ≤ CT * P3 :=
          (by omega : rem.length ≤ T x).trans (hT'.trans (Nat.mul_le_mul_left CT (hD2.trans hD3)))
        have h2 : m x + t * F x ≤ CN * P3 := hB_le.trans (hNx.trans (Nat.mul_le_mul_left CN (hD2.trans hD3)))
        have h3 : CAcc * P2 ≤ CAcc * P3 := Nat.mul_le_mul_left CAcc hD3
        have h1_3 : 1 ≤ P3 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have : 6 * (CT + CN + CAcc + CT * CStep + 1) * P3 =
            6 * (CT * P3) + 6 * (CN * P3) + 6 * (CAcc * P3) + 6 * (CT * CStep * P3) + 6 * P3 := by ring
        omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], t, acc, by simp [stepT], hlen, haccl⟩
      | cons _ rtl =>
        have htlt : t < T x := by simp at hlen; omega
        set B := m x + t * F x; set B' := B + F x
        let stepCs := cnfStepConstClauses p B B' Q (W x) ++
          (List.range (W x)).foldl (fun a i => cnfStepCellClauses B B' Q (W x) i ++ a) []
        refine ⟨rtl, t + 1, encodeCNFClausesOnto stepCs acc, ?_, by simp at hlen ⊢; omega, ?_⟩
        · have hB'_eq : B' = m x + (t + 1) * F x := by dsimp only [B', B]; rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
          simp only [stepT, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.length_replicate, ← List.replicate_add]
          rw [encodeCNFClausesOnto_append]
          change pairWord rtl (pairWord (List.replicate B' true)
            (encodeCNFClausesOnto (cnfStepConstClauses p B B' Q (W x)) (encodeCNFClausesOnto
              ((List.range (W x)).foldl (fun a i => cnfStepCellClauses B B' Q (W x) i ++ a) []) acc))) = _
          rw [hB'_eq]
        · have hB'_le : B' + F x ≤ N x := by
            have h1 : (t + 2) * F x ≤ (T x + 1) * F x := Nat.mul_le_mul_right (F x) (by omega)
            have h2 : (t + 2) * F x = t * F x + F x + F x := by ring
            change m x + t * F x + F x + F x ≤ m x + (T x + 1) * F x; omega
          have hF_def : F x = Q + 3 * W x + 9 := rfl
          obtain ⟨hco_l, hco_b⟩ :=
            cnfStepConstClauses_bounds p (B := B) (B' := B') (W := W x) (M := N x) (by omega) (by omega)
          have hcs_b := encodeCNFClausesOnto_length_le (N := N x) (K := 4) (cs := stepCs) acc (by
            intro c hc; rw [List.mem_append] at hc
            rcases hc with hco | hce
            · obtain ⟨hl, hv⟩ := hco_b c hco; exact ⟨by omega, hv⟩
            · obtain ⟨i, hi, hci⟩ := mem_foldl_range_append hce
              exact (cnfStepCellClauses_bounds hi (by omega) (by omega)).2 c hci)
          have hce_l := length_foldl_range_le (k := W x) (M := 40) (f := fun i => cnfStepCellClauses B B' Q (W x) i)
            (fun i hi => (cnfStepCellClauses_bounds hi (by omega : _ ≤ N x) (by omega : _ ≤ N x)).1)
          have hstep_len : stepCs.length ≤ KStep * P := by
            rw [List.length_append]
            have hW : W x ≤ CB * P := hW_dn x; have h1 := Nat.le_mul_of_pos_right (39 + Q * Q + 6 * Q) h0
            have : KStep * P = (39 + Q * Q + 6 * Q) * P + 40 * (CB * P) := by dsimp only [KStep]; ring
            dsimp only [Q, W] at hco_l hce_l hW h1 this ⊢; omega
          have h2DN : P * P = P2 := by dsimp only [P, P2]; rw [← Nat.pow_add, two_mul]
          have hper : 2 * (4 * (4 * N x + 7)) + 3 ≤ (2 * (4 * (4 * CN + 7)) + 3) * P := by
            have : (2 * (4 * (4 * CN + 7)) + 3) * P = 32 * (CN * P) + 59 * P := by ring
            omega
          have htot : stepCs.length * (2 * (4 * (4 * N x + 7)) + 3) ≤ CStep * P2 := by
            calc _ ≤ (KStep * P) * ((2 * (4 * (4 * CN + 7)) + 3) * P) := Nat.mul_le_mul hstep_len hper
              _ = KStep * (2 * (4 * (4 * CN + 7)) + 3) * (P * P) := by ring
              _ ≤ CStep * P2 := by rw [h2DN]; apply Nat.mul_le_mul_right; dsimp only [CStep]; omega
          rw [Nat.add_mul, Nat.one_mul]; omega)
  have hfoldT : ∀ (xs rem : Word) (t : ℕ) (acc : List CNFClause) (x : Word), xs.length = rem.length →
      sndWord (sndWord (xs.foldl (fun a c => stepT c a x)
        (pairWord rem (pairWord (List.replicate (m x + t * F x) true) (encodeCNFClauses acc))))) =
      encodeCNFClauses ((List.range rem.length).foldl (fun a j =>
        let B := m x + (t + j) * F x; let B' := B + F x
        cnfStepConstClauses p B B' Q (W x) ++
          (List.range (W x)).foldl (fun a2 i => cnfStepCellClauses B B' Q (W x) i ++ a2) a) acc) := by
    intro xs; induction xs with
    | nil => intro rem t acc x hlen; cases rem with | nil => simp | cons _ _ => simp at hlen
    | cons c xs ih =>
      intro rem t acc x hlen; cases rem with
      | nil => simp at hlen
      | cons b rtl =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have hst_eq : stepT c (pairWord (b :: rtl) (pairWord (List.replicate (m x + t * F x) true)
            (encodeCNFClauses acc))) x =
            pairWord rtl (pairWord (List.replicate (m x + (t + 1) * F x) true)
              (encodeCNFClauses (cnfStepConstClauses p (m x + t * F x) (m x + t * F x + F x) Q (W x) ++
                (List.range (W x)).foldl (fun a2 i =>
                  cnfStepCellClauses (m x + t * F x) (m x + t * F x + F x) Q (W x) i ++ a2) acc))) := by
          simp only [stepT, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.length_replicate, ← List.replicate_add]
          rw [encodeCNFClausesOnto_eq, encodeCNFClausesOnto_eq, ← foldl_append_shift,
            show m x + t * F x + F x = m x + (t + 1) * F x by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]]
        rw [List.foldl_cons, hst_eq, ih rtl (t + 1) _ x hlen]
        conv_rhs => rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
        simp only [Nat.add_zero]; congr 1; congr 1
        funext a j; simp only [show t + 1 + j = t + (j + 1) by omega]
  exact (core_snd_of (core_snd_of hloopT)).of_eq fun x => by
    simpa [Nat.zero_mul, Nat.add_zero] using hfoldT (List.replicate (T x) true) (List.replicate (T x) true) 0 _ x rfl

/-- Polynomial-time compilation of `bmTableauCNF p x (m x) (T x)` for any fixed program `p`
and polynomial-time unary bounds `m`, `T`. -/
theorem core_encode_bmTableauCNF (p : BinaryMachine.Program) (m T : Word → ℕ)
    (hm : CorePolyTimeFn (fun x => List.replicate (m x) true))
    (hT : CorePolyTimeFn (fun x => List.replicate (T x) true))
    (Cm CT Dm DT : ℕ)
    (hm_le : ∀ x, m x ≤ Cm * (x.length + 1) ^ Dm)
    (hT_le : ∀ x, T x ≤ CT * (x.length + 1) ^ DT) :
    CorePolyTimeFn (fun x => encodeCNF (bmTableauCNF p x (m x) (T x))) := by
  let Q := cnfTabQ p
  let W : Word → ℕ := fun x => cnfTabW x.length (m x) (T x)
  let F : Word → ℕ := fun x => cnfTabFrame p x.length (m x) (T x)
  let N : Word → ℕ := fun x => cnfTabVarCount p x (m x) (T x)
  have hxU : CorePolyTimeFn (fun x : Word => List.replicate x.length true) := core_replicate_by_len true core_id
  have hWU : CorePolyTimeFn (fun x => List.replicate (W x) true) :=
    (core_unaryAdd (core_unaryAdd (core_unaryAdd (core_unaryAdd hT hT) hxU) hm)
      (core_const (List.replicate 2 true))).of_eq fun x => by congr 1; simp only [W, cnfTabW, bmTabW]; omega
  have hFU : CorePolyTimeFn (fun x => List.replicate (F x) true) :=
    (core_unaryAdd (core_unaryAdd (core_unaryAdd (core_unaryAdd (core_const (List.replicate Q true)) hWU) hWU) hWU)
      (core_const (List.replicate 9 true))).of_eq fun x => by congr 1; simp only [F, cnfTabFrame, Q, W]; omega
  have hTFU : CorePolyTimeFn (fun x => List.replicate (T x * F x) true) :=
    (core_unaryLenMul hT hFU).of_eq fun _ => by simp
  have hBTU : CorePolyTimeFn (fun x => List.replicate (m x + T x * F x) true) := core_unaryAdd hm hTFU
  have hNU : CorePolyTimeFn (fun x => List.replicate (N x) true) :=
    (core_unaryAdd hBTU hFU).of_eq fun x => by
      congr 1; simp only [N, cnfTabVarCount, F, Nat.add_mul, Nat.one_mul]; omega
  let DB := max Dm DT + 1
  let CB := (2 * CT + 1 + Cm + 2) * (Q + 9 + 3) + 10
  let CN := Cm + (CT + 1) * CB
  let DN := 2 * DB
  have hW_le : ∀ x, W x ≤ (2 * CT + 1 + Cm + 2) * (x.length + 1) ^ DB := fun x => by
    set PB := (x.length + 1) ^ DB
    have h1 : m x ≤ Cm * PB := (hm_le x).trans
      (Nat.mul_le_mul_left Cm (Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left Dm DT) (Nat.le_succ _))))
    have h2 : T x ≤ CT * PB := (hT_le x).trans
      (Nat.mul_le_mul_left CT (Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_right Dm DT) (Nat.le_succ _))))
    have h3 : x.length + 1 ≤ PB := le_trans (by simp) (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_pos _))
    have h4 : 1 ≤ PB := Nat.one_le_pow _ _ (Nat.succ_pos _)
    simp only [W, cnfTabW, bmTabW]
    have : (2 * CT + 1 + Cm + 2) * PB = 2 * (CT * PB) + PB + Cm * PB + 2 * PB := by ring
    omega
  have hF_le : ∀ x, F x ≤ CB * (x.length + 1) ^ DB := fun x => by
    have hW := hW_le x; have h0 : 1 ≤ (x.length + 1) ^ DB := Nat.one_le_pow _ _ (Nat.succ_pos _)
    simp only [F, cnfTabFrame]
    have hQle : Q ≤ Q * ((2 * CT + 1 + Cm + 2) * (x.length + 1) ^ DB) :=
      Nat.le_mul_of_pos_right Q (Nat.mul_pos (by omega) h0)
    have : CB * (x.length + 1) ^ DB = Q * ((2 * CT + 1 + Cm + 2) * (x.length + 1) ^ DB) +
        9 * (2 * CT + 1 + Cm + 2) * (x.length + 1) ^ DB + 3 * ((2 * CT + 1 + Cm + 2) * (x.length + 1) ^ DB) +
        10 * (x.length + 1) ^ DB := by dsimp only [CB]; ring
    dsimp only [Q, W] at hW hQle this ⊢; omega
  have hDB_le_DN : DB ≤ DN := by dsimp only [DN]; omega
  have hW_dn : ∀ x, W x ≤ CB * (x.length + 1) ^ DN := fun x =>
    (hW_le x).trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hDB_le_DN)).trans
      (Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right _ (by omega : 0 < Q + 9 + 3)).trans (Nat.le_add_right _ 10))))
  have hF_dn : ∀ x, F x ≤ CB * (x.length + 1) ^ DN := fun x =>
    (hF_le x).trans (Nat.mul_le_mul_left CB (Nat.pow_le_pow_right (Nat.succ_pos _) hDB_le_DN))
  have hT_dn : ∀ x, T x ≤ CT * (x.length + 1) ^ DN := fun x =>
    (hT_le x).trans (Nat.mul_le_mul_left CT (Nat.pow_le_pow_right (Nat.succ_pos _)
      (le_trans (le_trans (le_max_right Dm DT) (Nat.le_succ _)) hDB_le_DN)))
  have hN_dn : ∀ x, N x ≤ CN * (x.length + 1) ^ DN := fun x => by
    have hm' : m x ≤ Cm * (x.length + 1) ^ DN :=
      (hm_le x).trans (Nat.mul_le_mul_left Cm (Nat.pow_le_pow_right (Nat.succ_pos _)
        (le_trans (le_trans (le_max_left Dm DT) (Nat.le_succ _)) hDB_le_DN)))
    have hT' : T x ≤ CT * (x.length + 1) ^ DB :=
      (hT_le x).trans (Nat.mul_le_mul_left CT (Nat.pow_le_pow_right (Nat.succ_pos _)
        (le_trans (le_max_right Dm DT) (Nat.le_succ _))))
    have hF' := hF_le x; have h0 : 1 ≤ (x.length + 1) ^ DB := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hB2 : (x.length + 1) ^ DB * (x.length + 1) ^ DB = (x.length + 1) ^ DN := by
      dsimp only [DN]; rw [← Nat.pow_add, two_mul]
    have hprod : (T x + 1) * F x ≤ (CT + 1) * CB * (x.length + 1) ^ DN := by
      calc _ ≤ ((CT + 1) * (x.length + 1) ^ DB) * (CB * (x.length + 1) ^ DB) :=
              Nat.mul_le_mul (by rw [Nat.add_mul, Nat.one_mul]; omega) hF'
        _ = (CT + 1) * CB * ((x.length + 1) ^ DB * (x.length + 1) ^ DB) := by ring
        _ = _ := by rw [hB2]
    have hCN : CN * (x.length + 1) ^ DN = Cm * (x.length + 1) ^ DN + (CT + 1) * CB * (x.length + 1) ^ DN := by
      dsimp only [CN]; ring
    change m x + (T x + 1) * F x ≤ CN * (x.length + 1) ^ DN; omega
  have hAccept := core_encode_cnfAccept p m T hWU hBTU CB CN DN hW_dn hN_dn
  have hSteps := core_encode_cnfSteps p m T hm hT hWU hFU hAccept CT CB CN DN (by dsimp only [DN, DB]; omega)
    hT_dn hW_dn hF_dn hN_dn
  have hInitCells : CorePolyTimeFn (fun x =>
      encodeCNFClauses ((List.range (W x)).foldl (fun acc i => cnfInitCellClauses x (m x) (T x) Q (W x) i ++ acc)
        ((List.range (T x)).foldl (fun acc t =>
          let B := m x + t * F x; let B' := B + F x
          cnfStepConstClauses p B B' Q (W x) ++
            (List.range (W x)).foldl (fun a2 i => cnfStepCellClauses B B' Q (W x) i ++ a2) acc)
          (cnfAcceptQClauses p (m x + T x * F x) Q ++
            (List.range (W x)).foldl (fun acc i => cnfAcceptCellClauses (m x + T x * F x) Q (W x) i ++ acc) [])))) := by
    have hEmit : CorePolyTimeFn (fun z =>
        encodeCNFClausesOnto (cnfInitCellClauses (sndWord z) (m (sndWord z)) (T (sndWord z)) Q
          (W (sndWord z)) (fstWord (fstWord z)).length) (sndWord (fstWord z))) := by
      have hx := core_snd; have hi := core_replicate_by_len true (core_fst_of core_fst)
      have hacc := core_snd_of core_fst; have hmZ := core_comp hm hx; have hTZ := core_comp hT hx
      have hWZ : CorePolyTimeFn (fun z => List.replicate (W (sndWord z)) true) := (core_comp hWU hx).of_eq fun _ => rfl
      have hxUZ := core_comp hxU hx
      have hQ : CorePolyTimeFn (fun _ => List.replicate Q true) := core_const (List.replicate Q true)
      have hH := core_unaryAdd (core_unaryAdd hmZ hQ) hi
      have hIs := core_unaryAdd (core_unaryAdd (core_unaryAdd hmZ hQ) hWZ) hi
      have hBv : CorePolyTimeFn (fun z =>
          List.replicate (m (sndWord z) + Q + 2 * W (sndWord z) + (fstWord (fstWord z)).length) true) :=
        (core_unaryAdd (core_unaryAdd (core_unaryAdd (core_unaryAdd hmZ hQ) hWZ) hWZ) hi).of_eq fun _ => by
          congr 1; omega
      have hTx := core_unaryAdd hTZ hxUZ; have hTxm := core_unaryAdd hTx hmZ
      have hBitX : CorePolyTimeFn (fun z => [(sndWord z).getD ((fstWord (fstWord z)).length - T (sndWord z)) false]) :=
        (core_ite (core_headBit_of (core_drop_by_len hx (core_unarySub hi hTZ)))
          (core_const [true]) (core_const [false])).of_eq fun z => by
          have hhd : ((sndWord z).drop ((fstWord (fstWord z)).length - T (sndWord z))).headD false =
              (sndWord z).getD ((fstWord (fstWord z)).length - T (sndWord z)) false := by
            simp [List.getD_eq_getElem?_getD, List.head?_drop]
          rw [List.length_replicate, ← hhd]
          cases (sndWord z).drop ((fstWord (fstWord z)).length - T (sndWord z)) with
          | nil => rfl
          | cons b _ => cases b <;> rfl
      let cbClauses : Word → List CNFClause := fun z =>
        let bv := m (sndWord z) + Q + 2 * W (sndWord z) + (fstWord (fstWord z)).length
        let i := (fstWord (fstWord z)).length
        if i < T (sndWord z) then [[(bv, false)]]
        else if i < T (sndWord z) + (sndWord z).length then [[(bv, (sndWord z).getD (i - T (sndWord z)) false)]]
        else if i < T (sndWord z) + (sndWord z).length + m (sndWord z) then
          cnfCondIff [] bv (i - T (sndWord z) - (sndWord z).length)
        else [[(bv, false)]]
      have hCB : CorePolyTimeFn (fun z => encodeCNFClausesOnto (cbClauses z) (sndWord (fstWord z))) :=
        (core_iteBool (core_unaryLt hi hTZ) (core_encCl1 hBv (core_const [false]) hacc)
          (core_iteBool (core_unaryLt hi hTx) (core_encCl1 hBv hBitX hacc)
            (core_iteBool (core_unaryLt hi hTxm)
              (core_encCondIff0 hBv (core_unarySub (core_unarySub hi hTZ) hxUZ) hacc)
              (core_encCl1 hBv (core_const [false]) hacc)))).of_eq fun z => by
          dsimp only [cbClauses]
          by_cases h1 : (fstWord (fstWord z)).length < T (sndWord z)
          · simp [h1]
          · by_cases h2 : (fstWord (fstWord z)).length < T (sndWord z) + (sndWord z).length
            · simp [h1, h2]
            · by_cases h3 : (fstWord (fstWord z)).length < T (sndWord z) + (sndWord z).length + m (sndWord z)
              · simp [h1, h2, h3]
              · simp [h1, h2, h3]
      have hIsPol : CorePolyTimeFn (fun z =>
          [decide (T (sndWord z) ≤ (fstWord (fstWord z)).length) &&
            decide ((fstWord (fstWord z)).length < T (sndWord z) + (sndWord z).length + m (sndWord z))]) :=
        (core_iteBool (core_unaryLt hi hTZ) (core_const [false]) (core_unaryLt hi hTxm)).of_eq fun z => by
          by_cases h1 : (fstWord (fstWord z)).length < T (sndWord z)
          · simp [h1, show ¬ T (sndWord z) ≤ (fstWord (fstWord z)).length by omega]
          · simp [h1, show T (sndWord z) ≤ (fstWord (fstWord z)).length by omega]
      exact (core_encCl1 hH (core_unaryEq hi hTZ) (core_encCl1 hIs hIsPol hCB)).of_eq fun z => by
        simp only [cnfInitCellClauses, cbClauses, ← encodeCNFClausesOnto_append,
          List.cons_append, List.nil_append]
    rcases hSteps with ⟨wS⟩
    let CS := wS.coeff; let DS := wS.deg
    have hCS := wS.toPolyWitness.len_le
    let DMax := max (3 * DN) DS
    exact (core_prependRangeLoop W _ (fun x i => cnfInitCellClauses x (m x) (T x) Q (W x) i)
      hWU ⟨wS⟩ hEmit CS (4 * (2 * (2 * (4 * CN + 7)) + 3)) CB DMax
      (fun x => (hW_dn x).trans
        (Nat.mul_le_mul_left CB (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [DMax]; omega))))
      (fun x => (hCS x).trans
        (Nat.mul_le_mul_left CS (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [DMax]; omega))))
      (fun x i acc hi => by
        have hNx := hN_dn x; have hF_def : F x = Q + 3 * W x + 9 := rfl
        have hlen := encodeCNFClausesOnto_length_le (N := N x) (K := 2)
          (cs := cnfInitCellClauses x (m x) (T x) Q (W x) i) acc (by
          intro c hc; unfold cnfInitCellClauses at hc
          have h1c : ∀ v p', v ≤ N x → ([(v, p')] : CNFClause).length ≤ 2 ∧ ∀ l ∈ ([(v, p')] : CNFClause), l.1 ≤ N x :=
            fun v p' hv => ⟨by simp, fun l hl => by simp at hl; subst hl; exact hv⟩
          have h2c : ∀ v1 p1 v2 p2, v1 ≤ N x → v2 ≤ N x →
              ([(v1, p1), (v2, p2)] : CNFClause).length ≤ 2 ∧ ∀ l ∈ ([(v1, p1), (v2, p2)] : CNFClause), l.1 ≤ N x :=
            fun v1 p1 v2 p2 hv1 hv2 => ⟨by simp, fun l hl => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; rcases hl with rfl | rfl <;> assumption⟩
          have hN_ge : m x + Q + 3 * W x ≤ N x := by
            simp only [N, cnfTabVarCount, cnfTabFrame, Nat.add_mul, Nat.one_mul, Q, W]; omega
          split_ifs at hc
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl <;> exact h1c _ _ (by omega)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl <;> exact h1c _ _ (by omega)
          · simp only [cnfCondIff, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl
            · exact h1c _ _ (by omega)
            · exact h1c _ _ (by omega)
            · exact h2c _ _ _ _ (by omega) (by omega)
            · exact h2c _ _ _ _ (by omega) (by omega)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl <;> exact h1c _ _ (by omega))
        have hcl : (cnfInitCellClauses x (m x) (T x) Q (W x) i).length ≤ 4 := by
          unfold cnfInitCellClauses; split_ifs <;> simp [cnfCondIff]
        have h1 : (x.length + 1) ^ DN ≤ (x.length + 1) ^ DMax :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [DMax]; omega)
        have h0 : 1 ≤ (x.length + 1) ^ DMax := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hNx' : N x ≤ CN * (x.length + 1) ^ DMax := hNx.trans (Nat.mul_le_mul_left CN h1)
        have hstep := Nat.mul_le_mul_right (2 * (2 * (4 * N x + 7)) + 3) hcl
        have : 4 * (2 * (2 * (4 * CN + 7)) + 3) * (x.length + 1) ^ DMax =
            64 * (CN * (x.length + 1) ^ DMax) + 124 * (x.length + 1) ^ DMax := by ring
        omega)).of_eq fun _ => by rw [encodeCNFClausesOnto_eq, ← foldl_append_shift]
  have hAllClauses : CorePolyTimeFn (fun x => encodeCNFClauses (bmTableauClauses p x (m x) (T x))) :=
    (core_encConstList (List.range Q) (fun q x => [[(m x + q, decide (q = 0))]]) _
      (fun q _ g hg => core_encCl1 (core_unaryAdd hm (core_const (List.replicate q true)))
        (core_const [decide (q = 0)]) hg) hInitCells).of_eq fun _ => by
      rw [encodeCNFClausesOnto_eq]; simp only [flatten_map_singleton]; rfl
  exact core_pair hNU hAllClauses

private theorem bm_evaluate_mono_clock (V : BinaryMachine.Program) (u : Word) {t₁ t₂ : ℕ} {b : Bool}
    (hle : t₁ ≤ t₂) (hb : BinaryMachine.evaluate V u t₁ = some b) :
    BinaryMachine.evaluate V u t₂ = some b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simpa using hb
  | succ d ih =>
    have hprev := ih (Nat.le_add_right t₁ d)
    have hnone : BinaryMachine.step V (BinaryMachine.boundedRun V (t₁ + d) (BinaryMachine.initial u)).1 = none :=
      BinaryMachine.haltOutput_halts V _ hprev
    have hrun : (BinaryMachine.boundedRun V (t₁ + d + 1) (BinaryMachine.initial u)).1 =
        (BinaryMachine.boundedRun V (t₁ + d) (BinaryMachine.initial u)).1 := by
      change (BinaryMachine.tick V (BinaryMachine.boundedRun V (t₁ + d) (BinaryMachine.initial u))).1 = _
      simp [BinaryMachine.tick, hnone]
    show BinaryMachine.haltOutput V _ = some b
    rw [← Nat.add_assoc, hrun]; exact hprev

/-- **Flagship Theorem 2 (`maxWeightSat_optP_complete` — Krentel 1988, Theorem 3.2):**
concrete `MAX-WEIGHT-SAT` (`maxWeightSatWord`) is `≤ₘ`-complete for `OptP` via direct
witness-preserving Cook–Levin `BinaryMachine → CNF` compilation (`bmTableauCNF`). -/
theorem maxWeightSat_optP_complete :
    OptP maxWeightSatWord ∧ ∀ f : Word → ℕ, OptP f → MetricRed f maxWeightSatWord := by
  refine ⟨maxWeightSat_in_optP, fun f hf => ?_⟩
  obtain ⟨cz, dz, M, hz_le, hM_eq⟩ := hf
  let z : ℕ → ℕ := fun n => cz * (n + 1) ^ dz
  let cm := cz + M.wCoeff; let dm := max dz M.wDeg
  let mPad : ℕ → ℕ := fun n => cm * (n + 1) ^ dm
  have hm_le_pad : ∀ n, z n + M.wCoeff * (n + 1) ^ M.wDeg ≤ mPad n := fun n => by
    simp only [mPad, z, cm, Nat.add_mul]
    exact Nat.add_le_add
      (Nat.mul_le_mul_left cz (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
      (Nat.mul_le_mul_left M.wCoeff (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
  let ver : Word → Word → Bool := fun x u =>
    let yBits := u.take (z x.length)
    let w := (u.drop (z x.length)).take (M.witLen x)
    M.valid x w && (natToBin (bitsToNatMSB yBits) == natToBin (M.val x w))
  have hzU : CorePolyTimeFn (fun x : Word => List.replicate (z x.length) true) := core_unary_poly cz dz
  have hwU : CorePolyTimeFn (fun x : Word => List.replicate (M.witLen x) true) := core_unary_poly M.wCoeff M.wDeg
  have hver_core : CorePolyTimeFn (fun p => [ver (fstWord p) (sndWord p)]) := by
    have hzP := core_comp hzU core_fst; have hwP := core_comp hwU core_fst
    have hyBits := core_take_by_len core_snd hzP
    have hw := core_take_by_len (core_drop_by_len core_snd hzP) hwP
    have hval1 : CorePolyTimeFn (fun p => [M.valid (fstWord p)
        (((sndWord p).drop (z (fstWord p).length)).take (M.witLen (fstWord p)))]) :=
      (core_comp M.valid_poly (core_pair core_fst hw)).of_eq fun _ => by
        simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate]
    have hval2 : CorePolyTimeFn (fun p => natToBin (M.val (fstWord p)
        (((sndWord p).drop (z (fstWord p).length)).take (M.witLen (fstWord p))))) :=
      (core_comp M.val_poly (core_pair core_fst hw)).of_eq fun _ => by
        simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate]
    have hyval : CorePolyTimeFn (fun p => natToBin (bitsToNatMSB ((sndWord p).take (z (fstWord p).length)))) :=
      (core_comp core_natToBin_bitsToNatMSB hyBits).of_eq fun _ => by simp only [List.length_replicate]
    exact (core_iteBool hval1 (core_eq hyval hval2) (core_const [false])).of_eq fun p => by
      dsimp only [ver]
      cases M.valid (fstWord p) (((sndWord p).drop (z (fstWord p).length)).take (M.witLen (fstWord p))) <;> simp
  let dec : Word → Bool := fun u => let p := splitConcatWitness cm dm u; ver (fstWord p) (sndWord p)
  have hdec_inP : SATCertificate.InP dec :=
    (inBM_P_iff_satInP dec).mp ((inBM_P_iff_corePolyTimeFn_singleton dec).mpr
      (core_comp hver_core (core_splitConcatWitness cm dm)))
  obtain ⟨V, ct, kt, hV⟩ := hdec_inP
  let ct' := ct * (cm + 1) ^ kt + 1; let kt' := kt * (dm + 1)
  let T : Word → ℕ := fun x => ct' * (x.length + 1) ^ kt'
  let m : Word → ℕ := fun x => mPad x.length
  have hV_spec : ∀ (x u : Word), u.length = m x →
      (BinaryMachine.evaluate V (x ++ u) (T x) = some true ↔ ver x u = true) := by
    intro x u hu
    have hclk : ct * ((x ++ u).length + 1) ^ kt ≤ T x := by
      have hlen : (x ++ u).length + 1 ≤ (cm + 1) * (x.length + 1) ^ (dm + 1) := by
        rw [List.length_append, hu]
        have h1 : x.length + 1 ≤ (x.length + 1) ^ (dm + 1) :=
          le_trans (by simp) (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_pos _))
        have h2 : cm * (x.length + 1) ^ dm ≤ cm * (x.length + 1) ^ (dm + 1) :=
          Nat.mul_le_mul_left cm (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ dm))
        simp only [m, mPad, Nat.add_mul, Nat.one_mul]; omega
      calc ct * ((x ++ u).length + 1) ^ kt
          ≤ ct * ((cm + 1) * (x.length + 1) ^ (dm + 1)) ^ kt := Nat.mul_le_mul_left ct (Nat.pow_le_pow_left hlen kt)
        _ = ct * (cm + 1) ^ kt * (x.length + 1) ^ ((dm + 1) * kt) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
        _ ≤ T x := by
          simp only [T, ct', kt', Nat.mul_comm kt (dm + 1), Nat.add_mul, Nat.one_mul]; exact Nat.le_add_right _ _
    rw [bm_evaluate_mono_clock V (x ++ u) hclk (hV (x ++ u)), Option.some.injEq]
    simp only [dec, splitConcatWitness_spec cm dm x u hu, fstWord_pairWord, sndWord_pairWord]
  let T₁ : Word → Word := fun x => encodeCNF (bmTableauCNF V x (m x) (T x))
  let T₂ : Word → ℕ → ℕ := fun x y => y / 2 ^ (cnfTabVarCount V x (m x) (T x) - z x.length)
  have hmU : CorePolyTimeFn (fun x : Word => List.replicate (m x) true) := core_unary_poly cm dm
  have hTU : CorePolyTimeFn (fun x : Word => List.replicate (T x) true) := core_unary_poly ct' kt'
  have hT₁_core : CorePolyTimeFn T₁ :=
    core_encode_bmTableauCNF V m T hmU hTU cm ct' dm kt' (fun _ => le_rfl) (fun _ => le_rfl)
  have hShiftU : CorePolyTimeFn (fun x : Word =>
      List.replicate (cnfTabVarCount V x (m x) (T x) - z x.length) true) := by
    have hxU := core_replicate_by_len true core_id
    have hWU : CorePolyTimeFn (fun x => List.replicate (cnfTabW x.length (m x) (T x)) true) :=
      (core_unaryAdd (core_unaryAdd (core_unaryAdd (core_unaryAdd hTU hTU) hxU) hmU)
        (core_const (List.replicate 2 true))).of_eq fun x => by congr 1; simp only [cnfTabW, bmTabW]; omega
    have hFU : CorePolyTimeFn (fun x => List.replicate (cnfTabFrame V x.length (m x) (T x)) true) :=
      (core_unaryAdd (core_unaryAdd (core_unaryAdd (core_unaryAdd
        (core_const (List.replicate (cnfTabQ V) true)) hWU) hWU) hWU)
        (core_const (List.replicate 9 true))).of_eq fun x => by congr 1; simp only [cnfTabFrame]; omega
    have hTFU : CorePolyTimeFn (fun x => List.replicate (T x * cnfTabFrame V x.length (m x) (T x)) true) :=
      (core_unaryLenMul hTU hFU).of_eq fun _ => by simp
    have hNU : CorePolyTimeFn (fun x => List.replicate (cnfTabVarCount V x (m x) (T x)) true) :=
      (core_unaryAdd hmU (core_unaryAdd hTFU hFU)).of_eq fun x => by
        congr 1; simp only [cnfTabVarCount, Nat.add_mul, Nat.one_mul]
    exact core_unarySub hNU hzU
  have hT₂_core : CorePolyTimeFn (fun p => natToBin (T₂ (fstWord p) (binToNat (sndWord p)))) := by
    have hfp_snd : InFP (fun p => binToNat (sndWord p)) :=
      (core_comp core_natToBin_bitsToNatMSB (core_comp core_reverse_word core_snd)).of_eq fun p => by
        rw [← binToNat_reverse (sndWord p).reverse, List.reverse_reverse]
    exact (core_natToBin_div_two_pow hfp_snd (core_comp hShiftU core_fst)).of_eq fun _ => by
      simp only [T₂, List.length_replicate]
  refine ⟨T₁, T₂, hT₁_core, hT₂_core, fun x => ?_⟩
  rw [hM_eq x]
  simp only [maxWeightSatWord, T₁, decodeCNF_encodeCNF, T₂]
  set N := cnfTabVarCount V x (m x) (T x)
  set cs := (bmTableauCNF V x (m x) (T x)).2
  have hz_le_m : z x.length ≤ m x := (Nat.le_add_right _ _).trans (hm_le_pad x.length)
  change M.optMax x = maxWeightSatCNF N cs / 2 ^ (N - z x.length)
  apply Nat.le_antisymm
  · obtain ⟨w, hw_len, hw_val, hw_eq⟩ := M.optMax_attained x
    have hv_lt : M.val x w < 2 ^ z x.length :=
      lt_of_lt_of_le (M.val_lt x w hw_len hw_val) (Nat.pow_le_pow_right (by decide) (hz_le x.length))
    let yBits := natToBitsMSB (z x.length) (M.val x w)
    let u := yBits ++ w ++ List.replicate (m x - (z x.length + M.witLen x)) false
    have hy_len : yBits.length = z x.length := natToBitsMSB_length _ _
    have hu_len : u.length = m x := by
      have hm_le := hm_le_pad x.length
      simp only [u, List.length_append, hy_len, hw_len, List.length_replicate]
      dsimp only [m, OptPMachine.witLen] at hm_le ⊢; omega
    have hu_ver : ver x u = true := by
      have htk_y : u.take (z x.length) = yBits := by
        simp only [u, List.append_assoc]
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have htk_w : (u.drop (z x.length)).take (M.witLen x) = w := by
        simp only [u, List.append_assoc]
        rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append,
          List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      dsimp only [ver]; rw [htk_y, htk_w, hw_val, bitsToNatMSB_natToBitsMSB hv_lt]; simp
    have hev : BinaryMachine.evaluate V (x ++ u) (T x) = some true := (hV_spec x u hu_len).mpr hu_ver
    let a := cnfTabAssign V x u (m x) (T x)
    have ha_len : a.length = N := cnfTabAssign_length V x u (m x) (T x) hu_len
    have ha_sat : evalCNF a cs = true := bmTableauCNF_complete V x u (m x) (T x) hu_len hev
    have ha_le : bitsToNatMSB a ≤ maxWeightSatCNF N cs :=
      Finset.le_sup (f := bitsToNatMSB) (Finset.mem_filter.mpr ⟨mem_wordsOfLen.mpr ha_len, ha_sat⟩)
    have ha_div : bitsToNatMSB a / 2 ^ (N - z x.length) = M.val x w := by
      have ha_eq : a = a.take (z x.length) ++ a.drop (z x.length) := (List.take_append_drop _ _).symm
      have hdrop_len : (a.drop (z x.length)).length = N - z x.length := by rw [List.length_drop, ha_len]
      have htk_a : a.take (z x.length) = yBits := by
        rw [show a.take (z x.length) = (a.take (m x)).take (z x.length) by rw [List.take_take, Nat.min_eq_left hz_le_m],
          cnfTabAssign_take V x u (m x) (T x) hu_len]
        simp only [u, List.append_assoc]
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      rw [ha_eq, ← hdrop_len, bitsToNatMSB_append_div, htk_a, bitsToNatMSB_natToBitsMSB hv_lt]
    rw [← hw_eq, ← ha_div]; exact Nat.div_le_div_right ha_le
  · by_cases hne : ((wordsOfLen N).filter (fun a => evalCNF a cs = true)).Nonempty
    · obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup _ hne bitsToNatMSB
      dsimp only [maxWeightSatCNF]; rw [hsup]
      obtain ⟨ha_mem, ha_sat⟩ := Finset.mem_filter.mp ha
      have ha_len : a.length = N := mem_wordsOfLen.mp ha_mem
      obtain ⟨hu_len, hev⟩ := bmTableauCNF_sound V x a (m x) (T x) ha_len ha_sat
      have hu_ver := (hV_spec x (a.take (m x)) hu_len).mp hev
      simp only [ver, Bool.and_eq_true, beq_iff_eq] at hu_ver
      obtain ⟨hw_val, hval_eq⟩ := hu_ver
      have hval_nat : bitsToNatMSB ((a.take (m x)).take (z x.length)) =
          M.val x (((a.take (m x)).drop (z x.length)).take (M.witLen x)) := by
        simpa [binToNat_natToBin] using congrArg binToNat hval_eq
      have ha_div : bitsToNatMSB a / 2 ^ (N - z x.length) = bitsToNatMSB ((a.take (m x)).take (z x.length)) := by
        have ha_eq : a = a.take (z x.length) ++ a.drop (z x.length) := (List.take_append_drop _ _).symm
        have hdrop_len : (a.drop (z x.length)).length = N - z x.length := by rw [List.length_drop, ha_len]
        conv_lhs => rw [ha_eq, ← hdrop_len, bitsToNatMSB_append_div]
        rw [List.take_take, Nat.min_eq_left hz_le_m]
      rw [ha_div, hval_nat]
      have hw_len : (((a.take (m x)).drop (z x.length)).take (M.witLen x)).length = M.witLen x := by
        have hm_le := hm_le_pad x.length; rw [List.length_take, List.length_drop, hu_len]
        dsimp only [m, OptPMachine.witLen] at hm_le ⊢; exact Nat.min_eq_left (by omega)
      exact M.le_optMax hw_len hw_val
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [maxWeightSatCNF, hne]

end PNP.Krentel88
