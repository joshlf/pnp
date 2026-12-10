/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log
import PNP.RandomizedQueryAndCommCore
import PNP.GGR13PseudodeterministicQueryAndClassCore
import PNP.BBCMWQuantumQueryPolyCore
import PNP.AlgebraicProofCore
import PNP.AC02FregeWRPBarrier

/-!
# GIP '21 Pseudodeterministic Search Complexity, `FIND1` Completeness, & Nullstellensatz Bridge

This module lays the query-complexity and algebraic-proof foundations for our formalization of
Shafi Goldwasser, Russell Impagliazzo, Toniann Pitassi, and Rahul Santhanam (*"On the
Pseudo-Deterministic Query Complexity of NP Search Problems"*, *CCC 2021*, LIPIcs Vol. 200,
Art. 36, pp. 36:1–36:22, `https://doi.org/10.4230/LIPIcs.CCC.2021.36`), incorporating the exact
repaired statements `[GIP21-E2]` and `[GIP21-E3]`:

1. **Multi-Output Query & Pseudodeterministic Search Models (`Section 1`):**
   - Promise and total search relations (`PromiseSearchRel`), verification decision trees
     (`VerifDT`), randomized decision trees (`HasRandSearchDT`), pseudodeterministic classical
     decision trees (`HasPseudodetSearchDT`, linked to `GGR13.PseudodetQueryAlg`), and multi-output
     pseudodeterministic quantum query algorithms (`PseudodetQuantumQuery`, directly compiling each
     coordinate indicator `f_y(x) = [canon x = y]` into `BBCMWQuantumQueryPolyCore.Q2Le` and
     polynomial compositions).
   - Canonical search problems `find1Rel` (`FIND1`, with unconditional constant-query `BPP^{dt}`
     upper bound `find1_rand_ub`), `cnfSearchRel` (`S_C` for unsatisfiable `k`-CNF), and
     `xorSearchRel` (`S_{(M, b)}` for unsatisfiable `𝔽₂` parity systems).
2. **Exact `m = 51 * n` Chernoff Subsampling & `FIND1` Completeness (`Section 2`, Theorem 3,
   `[GIP21-E3]`):**
   - Pure finite-product MGF Chernoff bound at `v = 4/5` (`4913 ^ 17 * 2 < 5120 ^ 17`, verified by
     `decide` with zero logarithms) proving `exists_subfamily_51n`: every `1/4`-error randomized
     search algorithm admits `m = 51 * n` deterministic trees of depth `≤ r` such that strictly more
     than `2 m / 3` trees succeed on every promise input.
   - `theorem3_find1_completeness`: proves exact simulation depth `p * (r + v) + r` (incorporating
     the `+ r` final tree evaluation cost omitted in the published proof), together with
     `randSearchDT_amp_third_to_quarter` (`1/3 → 1/9 ≤ 1/4`) and `find1_pad_false_reduction`
     embedding `≥ 2/3`-density `FIND1 (51 * n)` into `FIND1 M` for every `M` with
     `51 * n ≤ M < 51 * (n + 1)` and `n ≥ 3`.
3. **Degree-Preserving `AlgNS → PC` Bridge & Lemma 12 (`Section 3`, `[GIP21-E2]`):**
   - Multilinear reduction modulo `{X_i^2 - X_i}` preserving total degree
     (`sub_mlPoly_eq_sum_bool_deg`) and uniqueness of multilinear polynomials on `{0, 1}^n`
     (`mlPoly_eq_zero_of_eval_zero`).
   - Constructive `algNS_to_pc_deg_le`: compiles any `AlgNSRefutation R axioms` into a
     `PCProof R axioms` with `π'.deg ≤ π.deg`.
   - **Lemma 12 Forward (`lemma12_forward_cnf`, `lemma12_forward_f2Xor`, `lemma12_forward_f2Xor_tuples`):**
     exact `NS_tot(C) ≤ d(S_C) + k` over any commutative ring `R`, specializing directly to `ℝ` and
     `f2LinearSystemCNF M b` (and `t`-tuple parity disjunctions for the quantum `FIND1` lower bound).
   - **Lemma 12 `𝔽₂` Binary-Search Converse (`lemma12_converse_f2_binary_search`):**
     bit-prefix binary search over `ZMod 2` yielding `d_{𝔽₂}(S_C) ≤ π.deg * ⌈log₂ m⌉ ≤ (d_P + k) * ⌈log₂ m⌉`,
     correcting both the backwards inequality and sign typo in the published statement.

## References

- Shafi Goldwasser, Russell Impagliazzo, Toniann Pitassi, and Rahul Santhanam (2021), *On the
  Pseudo-Deterministic Query Complexity of NP Search Problems*, *36th Computational Complexity
  Conference (CCC 2021)*, LIPIcs Vol. 200, Art. 36, pp. 36:1–36:22,
  `https://doi.org/10.4230/LIPIcs.CCC.2021.36`.
-/

set_option autoImplicit false

namespace PNP.GIP21PseudodetSearchAndFind1Core

open scoped BigOperators
open Finset

open PNP.FiniteSearch (Assignment)
open PNP.QueryTFNP (QueryDT)
open PNP.DeterministicQueryLiftingCore (dtDepth)
open PNP.RandomizedQueryAndCommCore (FinDist RandDT)
open PNP.GGR13PseudodeterministicQueryAndClassCore (DetQueryTree PseudodetQueryAlg)
open PNP.BBCMWQuantumQueryPolyCore (bitVal mono DegLe degLe_const degLe_bit degLe_zero_fun
  ExactDegLe exactDeg exactDegLe_exactDeg exactDeg_le QueryAlgorithm Q2Le)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.DAGResolutionWidthSize (xorList parityClausesAux parityClausesAux_eval)
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2Dot f2MatVec)
open PNP.AC02FregeWRPBarrier (rowSupport f2LinearSystemCNF f2LinearSystemCNF_eval_iff)
open PNP.AlgebraicProofCore (polyDeg polyDeg_X_le litPoly clausePoly boolAssign
  eval_clausePoly AlgNSRefutation PCStep pcEvalStep pcLinesAux pcLines PCProof
  mlPoly mlPoly_zero mlPoly_add mlPoly_sub mlPoly_sum mlPoly_monomial mlPoly_one
  mlPoly_eq_sum algCore_monoVars algCore_mono_eq_vars_prod algCore_monoVars_length
  algCore_pcEmitMulVars)

/-! ## Section 1: Multi-Output Query Models, `FIND1`, & `S_C` -/

section SearchModels

/-- Hamming weight `|x|` of an `n`-bit Boolean assignment `x : Assignment n`. -/
def hammingWt {n : Nat} (x : Assignment n) : Nat :=
  (Finset.univ.filter fun i : Fin n => x i = true).card

/-- Hamming weight never exceeds the input length `n`. -/
theorem hammingWt_le {n : Nat} (x : Assignment n) : hammingWt x ≤ n := by
  dsimp only [hammingWt]
  exact (Finset.card_le_univ _).trans (by simp)

/-- Promise search problem `S` over `n`-bit Boolean inputs with outputs in `Out`: a promise domain
`Dom`, a solution relation `Rel`, and totality on `Dom`. -/
structure PromiseSearchRel (n : Nat) (Out : Type) where
  -- Valid promise inputs `X ⊆ {0, 1}^n`.
  Dom : Assignment n → Prop
  -- Feasible input–output relation `S ⊆ X × Out`.
  Rel : Assignment n → Out → Prop
  -- Totality on the promise domain: every `x ∈ Dom` has at least one feasible solution.
  total : ∀ x, Dom x → ∃ y : Out, Rel x y

/-- View a total search relation on `{0, 1}^n` as a `PromiseSearchRel` with trivial domain. -/
def PromiseSearchRel.ofTotal {n : Nat} {Out : Type}
    (Rel : Assignment n → Out → Prop) (htotal : ∀ x, ∃ y, Rel x y) : PromiseSearchRel n Out where
  Dom := fun _ => True
  Rel := Rel
  total := fun x _ => htotal x

/-- A total function `f : Assignment n → Out` solves promise search problem `S` if
`S.Rel x (f x)` holds for every `x` in `S.Dom`. -/
def SolvesPromise {n : Nat} {Out : Type} (S : PromiseSearchRel n Out)
    (f : Assignment n → Out) : Prop :=
  ∀ x, S.Dom x → S.Rel x (f x)

/-- Monadic composition (substitution) on deterministic decision trees: replace every leaf `a` of
`t` by the continuation tree `k a`. -/
def dtBind {n : Nat} {α β : Type} :
    QueryDT (Fin n) Bool α → (α → QueryDT (Fin n) Bool β) → QueryDT (Fin n) Bool β
  | .leaf a, k => k a
  | .branch v cont, k => .branch v fun b => dtBind (cont b) k

/-- Evaluating `dtBind t k` on `x` evaluates `k (t.eval x)` on `x`. -/
@[simp] theorem dtBind_eval {n : Nat} {α β : Type} (t : QueryDT (Fin n) Bool α)
    (k : α → QueryDT (Fin n) Bool β) (x : Assignment n) :
    (dtBind t k).eval x = (k (t.eval x)).eval x := by
  induction t with
  | leaf a => rfl
  | branch v cont ih => exact ih (x v)

/-- Depth bound for `dtBind`: if every continuation `k a` has depth `≤ d₂`, then
`dtDepth (dtBind t k) ≤ dtDepth t + d₂`. -/
theorem dtBind_depth_le {n : Nat} {α β : Type} (t : QueryDT (Fin n) Bool α)
    (k : α → QueryDT (Fin n) Bool β) {d₂ : Nat} (hk : ∀ a, dtDepth (k a) ≤ d₂) :
    dtDepth (dtBind t k) ≤ dtDepth t + d₂ := by
  induction t with
  | leaf a =>
      simp only [dtBind, dtDepth, Nat.zero_add]
      exact hk a
  | branch v cont ih =>
      simp only [dtBind, dtDepth]
      have h0 := ih false
      have h1 := ih true
      omega

/-- Number of queries asked by deterministic decision tree `t` along the execution path on `x`. -/
def dtCost {n : Nat} {α : Type} : QueryDT (Fin n) Bool α → Assignment n → Nat
  | .leaf _, _ => 0
  | .branch v cont, x => 1 + dtCost (cont (x v)) x

/-- The per-input query cost `dtCost t x` never exceeds worst-case depth `dtDepth t`. -/
theorem dtCost_le_dtDepth {n : Nat} {α : Type} (t : QueryDT (Fin n) Bool α) (x : Assignment n) :
    dtCost t x ≤ dtDepth t := by
  induction t with
  | leaf _ => exact Nat.le_refl 0
  | branch v cont ih =>
      dsimp only [dtCost, dtDepth]
      have h := ih (x v)
      cases hxv : x v <;> rw [hxv] at h <;> omega

/-- Set of coordinates queried by deterministic decision tree `t` on input `x`. -/
def dtQueries {n : Nat} {α : Type} : QueryDT (Fin n) Bool α → Assignment n → Finset (Fin n)
  | .leaf _, _ => ∅
  | .branch v cont, x => insert v (dtQueries (cont (x v)) x)

/-- The cardinality of `dtQueries t x` is bounded above by `dtCost t x`. -/
theorem dtQueries_card_le_dtCost {n : Nat} {α : Type} (t : QueryDT (Fin n) Bool α)
    (x : Assignment n) : (dtQueries t x).card ≤ dtCost t x := by
  induction t with
  | leaf _ => simp [dtQueries, dtCost]
  | branch v cont ih =>
      dsimp only [dtQueries, dtCost]
      exact (Finset.card_insert_le _ _).trans (by have := ih (x v); omega)

/-- Oracle-agreement invariance for `QueryDT`: if `x` and `y` agree on every coordinate queried by
`t` on `x`, then `t.eval x = t.eval y` and `dtCost t x = dtCost t y`. -/
theorem dtEval_eq_of_agree {n : Nat} {α : Type} (t : QueryDT (Fin n) Bool α)
    {x y : Assignment n} (hagree : ∀ v ∈ dtQueries t x, x v = y v) :
    t.eval x = t.eval y ∧ dtCost t x = dtCost t y := by
  induction t with
  | leaf a => exact ⟨rfl, rfl⟩
  | branch v cont ih =>
      dsimp only [dtQueries] at hagree
      have hv : x v = y v := hagree v (Finset.mem_insert_self _ _)
      dsimp only [QueryDT.eval, dtCost]
      rw [← hv]
      have hsub := ih (x v) (fun u hu => hagree u (Finset.mem_insert_of_mem hu))
      exact ⟨hsub.1, congrArg (1 + ·) hsub.2⟩

/-- Deterministic verification decision tree family of depth `≤ v` for promise search relation `S`:
for each candidate output `y : Out`, `tree y` decides `S.Rel x y` on every `x ∈ S.Dom` using at
most `v` queries to `x`. -/
structure VerifDT {n : Nat} {Out : Type} (S : PromiseSearchRel n Out) (v : Nat) where
  -- Verification decision tree checking whether candidate output `y` is valid for `x`.
  tree : Out → QueryDT (Fin n) Bool Bool
  -- Depth bound `≤ v` on every candidate output `y`.
  depth_le : ∀ y, dtDepth (tree y) ≤ v
  -- Exactness on the promise domain.
  sound_complete : ∀ x y, S.Dom x → ((tree y).eval x = true ↔ S.Rel x y)

/-- Bounded-error randomized decision-tree query complexity `R_ε^{dt}(S) ≤ d` for a promise search
relation `S`. -/
def HasRandSearchDT {n : Nat} {Out : Type} (S : PromiseSearchRel n Out) (ε : ℝ) (d : Nat) : Prop :=
  ∃ T : RandDT n Out, T.depth ≤ d ∧ ∀ x, S.Dom x → T.relErrProb S.Rel x ≤ ε

/-- Bounded-error pseudodeterministic decision-tree query complexity `psP_ε^{dt}(S) ≤ d`: there
exists a canonical solver `f` for `S` and a depth-`≤ d` randomized decision tree `T` computing `f`
with error `≤ ε` on every promise input `x ∈ S.Dom`. -/
def HasPseudodetSearchDT {n : Nat} {Out : Type} (S : PromiseSearchRel n Out)
    (ε : ℝ) (d : Nat) : Prop :=
  ∃ f : Assignment n → Out, SolvesPromise S f ∧
    ∃ T : RandDT n Out, T.depth ≤ d ∧ ∀ x, S.Dom x → T.fnErrProb f x ≤ ε

/-- Convert a `GGR13` fixed-depth `DetQueryTree` into a `QueryDT (Fin n) Bool Out`. -/
def detQueryTreeToQueryDT {n : Nat} {Out : Type} :
    {q : Nat} → DetQueryTree n Out q → QueryDT (Fin n) Bool Out
  | _, .leaf val _ => .leaf val
  | _, .query idx lo hi => .branch idx fun b =>
      if b then detQueryTreeToQueryDT hi else detQueryTreeToQueryDT lo

/-- `detQueryTreeToQueryDT` preserves evaluation identically. -/
theorem detQueryTreeToQueryDT_eval {n : Nat} {Out : Type} :
    {q : Nat} → (t : DetQueryTree n Out q) → (x : Assignment n) →
      (detQueryTreeToQueryDT t).eval x = t.eval x
  | _, .leaf _ _, _ => rfl
  | _, .query idx lo hi, x => by
      dsimp only [detQueryTreeToQueryDT, QueryDT.eval, DetQueryTree.eval]
      cases h : x idx
      · simp [detQueryTreeToQueryDT_eval lo x]
      · simp [detQueryTreeToQueryDT_eval hi x]

/-- `detQueryTreeToQueryDT` preserves the depth bound `≤ q`. -/
theorem detQueryTreeToQueryDT_depth_le {n : Nat} {Out : Type} :
    {q : Nat} → (t : DetQueryTree n Out q) → dtDepth (detQueryTreeToQueryDT t) ≤ q
  | _, .leaf _ _ => Nat.zero_le _
  | _, .query _ lo hi => by
      dsimp only [detQueryTreeToQueryDT, dtDepth]
      have h0 := detQueryTreeToQueryDT_depth_le lo
      have h1 := detQueryTreeToQueryDT_depth_le hi
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega

/-- Every `GGR13.PseudodetQueryAlg` for a total relation `Rel` directly yields a
`HasPseudodetSearchDT` witness at `ε = 1 / 3` and depth `q`. -/
theorem ggr13_pseudodetQueryAlg_to_hasPseudodetSearchDT {n : Nat} {Out : Type} [DecidableEq Out]
    {Rel : Assignment n → Out → Prop} {q : Nat}
    (A : PseudodetQueryAlg n Out Rel q) :
    HasPseudodetSearchDT
      (PromiseSearchRel.ofTotal Rel (fun x => ⟨A.canon x, (A.canon_spec x).1⟩))
      (1 / 3) q := by
  classical
  have hlen_pos : (0 : ℝ) < (A.trees.length : ℝ) := by exact_mod_cast A.nonempty
  let w : ℝ := 1 / (A.trees.length : ℝ)
  let T : RandDT n Out :=
    { entries := A.trees.map fun t => (w, detQueryTreeToQueryDT t)
      nonneg := by
        intro e he
        rcases List.mem_map.mp he with ⟨_, _, rfl⟩
        exact div_nonneg zero_le_one (le_of_lt hlen_pos)
      sum_one := by
        rw [List.map_map]
        have hconst : ((A.trees.map (Prod.fst ∘ fun t => (w, detQueryTreeToQueryDT t))).sum) =
            (A.trees.length : ℝ) * w := by
          have : ∀ L : List (DetQueryTree n Out q),
              (L.map fun _ => w).sum = (L.length : ℝ) * w := by
            intro L
            induction L with
            | nil => simp
            | cons _ rest ih =>
                simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
                  Nat.cast_one, ih]
                ring
          exact this A.trees
        rw [hconst]
        dsimp only [w]
        field_simp [ne_of_gt hlen_pos] }
  refine ⟨A.canon, fun x _ => (A.canon_spec x).1, T, ?_, ?_⟩
  · refine RandDT.depth_le_of_all T q fun e he => ?_
    rcases List.mem_map.mp he with ⟨t, _, rfl⟩
    exact detQueryTreeToQueryDT_depth_le t
  · intro x _
    have hgood := (A.canon_spec x).2
    have hsum_err : T.fnErrProb A.canon x =
        ((A.trees.filter fun t => decide (t.eval x ≠ A.canon x)).length : ℝ) * w := by
      dsimp only [RandDT.fnErrProb, FinDist.expect, T]
      rw [List.map_map]
      dsimp only [Function.comp_def]
      have haux : ∀ L : List (DetQueryTree n Out q),
          (L.map fun t =>
            w * (if (detQueryTreeToQueryDT t).eval x = A.canon x then (0 : ℝ) else 1)).sum =
            ((L.filter fun t => decide (t.eval x ≠ A.canon x)).length : ℝ) * w := by
        intro L
        induction L with
        | nil => simp
        | cons t rest ih =>
            rw [List.map_cons, List.sum_cons, List.filter_cons, ih, detQueryTreeToQueryDT_eval]
            by_cases heq : t.eval x = A.canon x
            · simp only [heq, ↓reduceIte, mul_zero, zero_add, ne_eq, not_true_eq_false,
                decide_false, Bool.false_eq_true]
            · simp only [heq, ↓reduceIte, mul_one, ne_eq, not_false_eq_true, decide_true,
                List.length_cons, Nat.cast_add, Nat.cast_one]
              ring
      convert haux A.trees
    have hpart : (A.trees.filter fun t => decide (t.eval x = A.canon x)).length +
        (A.trees.filter fun t => decide (t.eval x ≠ A.canon x)).length = A.trees.length := by
      have haux : ∀ L : List (DetQueryTree n Out q),
          (L.filter fun t => decide (t.eval x = A.canon x)).length +
            (L.filter fun t => decide (t.eval x ≠ A.canon x)).length = L.length := by
        intro L
        induction L with
        | nil => rfl
        | cons t rest ih =>
            simp only [List.filter_cons, List.length_cons]
            by_cases heq : t.eval x = A.canon x
            · have h1 : decide (t.eval x = A.canon x) = true := decide_eq_true heq
              have h2 : decide (t.eval x ≠ A.canon x) = false := decide_eq_false (not_not.mpr heq)
              rw [h1, h2]
              simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
              omega
            · have h1 : decide (t.eval x = A.canon x) = false := decide_eq_false heq
              have h2 : decide (t.eval x ≠ A.canon x) = true := decide_eq_true heq
              rw [h1, h2]
              simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
              omega
      exact haux A.trees
    have hbad_le : 3 * (A.trees.filter fun t => decide (t.eval x ≠ A.canon x)).length ≤
        A.trees.length := by omega
    rw [hsum_err]
    dsimp only [w]
    rw [mul_one_div, div_le_div_iff₀ hlen_pos (by norm_num : (0 : ℝ) < 3)]
    have hbad_r : (3 : ℝ) *
        ((A.trees.filter fun t => decide (t.eval x ≠ A.canon x)).length : ℝ) ≤
        (A.trees.length : ℝ) := by exact_mod_cast hbad_le
    linarith

/-- Multi-output `T`-query pseudodeterministic quantum query algorithm solving `S`: a unitary
quantum query algorithm `alg` over state space `Fin stateDim` together with an output-register
decoding map `decode : Fin stateDim → Out` and canonical solver `canon`, outputting `canon x`
with probability at least `2 / 3` on every promise input `x ∈ S.Dom`. -/
structure PseudodetQuantumQuery {n : Nat} {Out : Type} [DecidableEq Out]
    (S : PromiseSearchRel n Out) (T : Nat) where
  -- Dimension of the finite quantum workspace.
  stateDim : Nat
  -- Underlying unitary quantum query algorithm.
  alg : QueryAlgorithm n (Fin stateDim)
  -- Query-count bound `alg.T ≤ T`.
  queries_le : alg.T ≤ T
  -- Output-register decoder assigning a candidate answer in `Out` to each basis state.
  decode : Fin stateDim → Out
  -- Canonical total output function solving `S` on `S.Dom`.
  canon : Assignment n → Out
  -- Validity of `canon` on every promise input.
  canon_valid : SolvesPromise S canon
  -- Pseudodeterminism: `alg` outputs `canon x` with probability `≥ 2 / 3` on `S.Dom`.
  canon_prob : ∀ x, S.Dom x →
    2 / 3 ≤ alg.prob x (Finset.univ.filter fun s => decode s = canon x)

/-- Measurement probability that `A` outputs candidate answer `y` on input `x`. -/
def PseudodetQuantumQuery.outProb {n : Nat} {Out : Type} [DecidableEq Out]
    {S : PromiseSearchRel n Out} {T : Nat} (A : PseudodetQuantumQuery S T)
    (x : Assignment n) (y : Out) : ℝ :=
  A.alg.prob x (Finset.univ.filter fun s => A.decode s = y)

/-- For every fixed output `y`, `x ↦ A.outProb x y` is a real multilinear polynomial of degree
at most `2 * T`. -/
theorem PseudodetQuantumQuery.outProb_degLe {n : Nat} {Out : Type} [DecidableEq Out]
    {S : PromiseSearchRel n Out} {T : Nat} (A : PseudodetQuantumQuery S T) (y : Out) :
    DegLe ℝ (fun x => A.outProb x y) (2 * T) :=
  (A.alg.prob_degLe _).mono_deg (by have := A.queries_le; omega)

/-- Every measurement probability `A.outProb x y` lies in `[0, 1]` on ALL inputs `x ∈ {0, 1}^n`
(even outside `S.Dom`). -/
theorem PseudodetQuantumQuery.outProb_bounds {n : Nat} {Out : Type} [DecidableEq Out]
    {S : PromiseSearchRel n Out} {T : Nat} (A : PseudodetQuantumQuery S T)
    (x : Assignment n) (y : Out) :
    0 ≤ A.outProb x y ∧ A.outProb x y ≤ 1 :=
  ⟨A.alg.prob_nonneg x _, A.alg.prob_le_one x _⟩

/-- On every promise input `x ∈ S.Dom`, `A.outProb x y` approximates the Boolean indicator
`decide (A.canon x = y)` within additive error `1 / 3`. -/
theorem PseudodetQuantumQuery.outProb_approx_on_dom {n : Nat} {Out : Type} [DecidableEq Out]
    {S : PromiseSearchRel n Out} {T : Nat} (A : PseudodetQuantumQuery S T)
    (y : Out) {x : Assignment n} (hx : S.Dom x) :
    |A.outProb x y - bitVal ℝ (decide (A.canon x = y))| ≤ 1 / 3 := by
  have h0 := A.alg.prob_nonneg x (Finset.univ.filter fun s => A.decode s = y)
  have h1 := A.alg.prob_le_one x (Finset.univ.filter fun s => A.decode s = y)
  have hc := A.canon_prob x hx
  by_cases hcy : A.canon x = y
  · rw [hcy] at hc
    simp only [hcy, decide_true, bitVal, ↓reduceIte, PseudodetQuantumQuery.outProb]
    rw [abs_le]
    constructor <;> linarith
  · have hdisj : Disjoint
        (Finset.univ.filter fun s => A.decode s = y)
        (Finset.univ.filter fun s => A.decode s = A.canon x) := by
      rw [Finset.disjoint_filter]
      intro s _ hsy hsc
      exact hcy (hsc.symm.trans hsy)
    have hsum_le : A.outProb x y +
        A.alg.prob x (Finset.univ.filter fun s => A.decode s = A.canon x) ≤ 1 := by
      dsimp only [PseudodetQuantumQuery.outProb, QueryAlgorithm.prob]
      rw [← Finset.sum_union hdisj]
      calc ∑ s ∈ (Finset.univ.filter fun s => A.decode s = y) ∪
              (Finset.univ.filter fun s => A.decode s = A.canon x),
            Complex.normSq (A.alg.state x A.alg.T s)
          ≤ ∑ s : Fin A.stateDim, Complex.normSq (A.alg.state x A.alg.T s) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => Complex.normSq_nonneg _)
        _ = 1 := A.alg.state_norm x A.alg.T
    have h0' : 0 ≤ A.outProb x y := h0
    simp only [hcy, decide_false, bitVal, Bool.false_eq_true, ↓reduceIte, sub_zero]
    rw [abs_le]
    constructor <;> linarith

/-- For any total search problem (`S.Dom = fun _ => True`), a `T`-query `PseudodetQuantumQuery`
immediately yields `Q2Le (fun x => decide (A.canon x = y)) T` for every fixed `y : Out`. -/
theorem PseudodetQuantumQuery.toQ2Le {n : Nat} {Out : Type} [DecidableEq Out]
    {Rel : Assignment n → Out → Prop} {htot : ∀ x, ∃ y, Rel x y} {T : Nat}
    (A : PseudodetQuantumQuery (PromiseSearchRel.ofTotal Rel htot) T) (y : Out) :
    Q2Le (fun x => decide (A.canon x = y)) T :=
  ⟨A.stateDim, A.alg, Finset.univ.filter (fun s => A.decode s = y), A.queries_le,
    fun _ => A.outProb_approx_on_dom y trivial⟩

/-- Composing a degree-`≤ d₁` real multilinear function `p : Assignment M → ℝ` with `M` Boolean
functions `g : Fin M → Assignment n → Bool`, each of exact degree `≤ d₂`, yields a real
multilinear function `x ↦ p (fun j => g j x)` of degree `≤ d₁ * d₂`. -/
theorem degLe_comp_bool {M n d₁ d₂ : Nat} {p : Assignment M → ℝ}
    (hp : DegLe ℝ p d₁) (g : Fin M → Assignment n → Bool)
    (hg : ∀ j : Fin M, ExactDegLe (g j) d₂) :
    DegLe ℝ (fun x => p (fun j => g j x)) (d₁ * d₂) := by
  obtain ⟨c, hc, hrep⟩ := hp
  have hprod : ∀ S : Finset (Fin M), S.card ≤ d₁ →
      DegLe ℝ (fun x => mono ℝ S (fun j => g j x)) (d₁ * d₂) := by
    intro S hScard
    have hind : ∀ T : Finset (Fin M),
        DegLe ℝ (fun x => mono ℝ T (fun j => g j x)) (T.card * d₂) := by
      intro T
      induction T using Finset.induction with
      | empty =>
          refine ((degLe_const (1 : ℝ)).mono_deg (Nat.zero_le _)).congr fun x => ?_
          simp [mono]
      | @insert a U ha ih =>
          have hmul := (hg a).mul ih
          refine (hmul.mono_deg ?_).congr fun x => ?_
          · rw [Finset.card_insert_of_notMem ha, Nat.succ_mul]; omega
          · simp [mono, Finset.prod_insert ha]
    exact (hind S).mono_deg (Nat.mul_le_mul_right d₂ hScard)
  have hterm : ∀ S ∈ (Finset.univ : Finset (Finset (Fin M))),
      DegLe ℝ (fun x => c S * mono ℝ S (fun j => g j x)) (d₁ * d₂) := by
    intro S _
    by_cases hS : d₁ < S.card
    · refine (degLe_zero_fun (d₁ * d₂)).congr fun x => ?_
      rw [hc S hS, zero_mul]
    · exact (hprod S (Nat.le_of_not_lt hS)).const_mul (c S)
  exact (DegLe.sum Finset.univ hterm).congr fun x => hrep (fun j => g j x)

/-- **`FIND1` (GIP '21 Definition 2):** given an `n`-bit string `x` with `|x| ≥ n / 2`
(equivalently `n ≤ 2 * hammingWt x`), find an index `i : Fin n` such that `x i = true`. -/
def find1Rel (n : Nat) (hn : 1 ≤ n) : PromiseSearchRel n (Fin n) where
  Dom := fun x => n ≤ 2 * hammingWt x
  Rel := fun x i => x i = true
  total := by
    intro x hx
    have hpos : 0 < hammingWt x := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- `FIND1` has a `1`-query deterministic verifier: simply query coordinate `i`. -/
def verif_find1 (n : Nat) (hn : 1 ≤ n) : VerifDT (find1Rel n hn) 1 where
  tree := fun i => .branch i fun b => .leaf b
  depth_le := fun _ => by simp [dtDepth]
  sound_complete := fun x i _ => by simp [find1Rel, QueryDT.eval]

/-- **GIP '21 Theorem 4(1) (`BPP^{dt}(FIND1) = O(1)`):** for every `n ≥ 1`, querying two
independent uniformly random coordinates solves `FIND1 n` with depth `2` and error `≤ 1 / 4 ≤ 1 / 3`. -/
theorem find1_rand_ub (n : Nat) (hn : 1 ≤ n) :
    HasRandSearchDT (find1Rel n hn) (1 / 4) 2 ∧
    HasRandSearchDT (find1Rel n hn) (1 / 3) 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let pairs : List (Fin n × Fin n) :=
    (List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i, j)
  have hpairs_len : pairs.length = n * n := by
    dsimp only [pairs]
    have haux : ∀ L : List (Fin n),
        (L.flatMap fun i => (List.finRange n).map fun j => (i, j)).length = L.length * n := by
      intro L
      induction L with
      | nil => simp
      | cons _ rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
            List.length_cons, ih, Nat.add_one_mul]
          omega
    rw [haux, List.length_finRange]
  let mkTree : Fin n × Fin n → QueryDT (Fin n) Bool (Fin n) :=
    fun p => .branch p.1 fun b => if b then .leaf p.1 else .branch p.2 fun _ => .leaf p.2
  let w : ℝ := 1 / ((n : ℝ) * (n : ℝ))
  let T : RandDT n (Fin n) :=
    { entries := pairs.map fun p => (w, mkTree p)
      nonneg := by
        intro e he
        rcases List.mem_map.mp he with ⟨_, _, rfl⟩
        exact div_nonneg zero_le_one (mul_nonneg (le_of_lt hn_pos) (le_of_lt hn_pos))
      sum_one := by
        rw [List.map_map]
        dsimp only [Function.comp_def]
        have hconst : ∀ L : List (Fin n × Fin n), (L.map fun _ => w).sum = (L.length : ℝ) * w := by
          intro L
          induction L with
          | nil => simp
          | cons _ rest ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
                Nat.cast_one, ih]
              ring
        rw [hconst, hpairs_len]
        dsimp only [w]
        push_cast
        field_simp [ne_of_gt hn_pos] }
  have hdepth : T.depth ≤ 2 := by
    refine RandDT.depth_le_of_all T 2 fun e he => ?_
    rcases List.mem_map.mp he with ⟨p, _, rfl⟩
    simp [mkTree, dtDepth]
  have herr : ∀ x, (find1Rel n hn).Dom x → T.relErrProb (find1Rel n hn).Rel x ≤ 1 / 4 := by
    intro x hx
    let z : Nat := (Finset.univ.filter fun i : Fin n => x i = false).card
    have hz_add : hammingWt x + z = n := by
      dsimp only [hammingWt, z]
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => x i = true)
          (Finset.univ.filter fun i : Fin n => x i = false) := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; cases h2
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion : (Finset.univ.filter fun i : Fin n => x i = true) ∪
          (Finset.univ.filter fun i : Fin n => x i = false) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases x i <;> simp
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    have h2z : 2 * z ≤ n := by
      dsimp only [find1Rel] at hx
      omega
    have hsum : T.relErrProb (find1Rel n hn).Rel x = ((z : ℝ) * (z : ℝ)) * w := by
      classical
      dsimp only [RandDT.relErrProb, FinDist.expect, T, pairs]
      rw [List.map_map]
      dsimp only [Function.comp_def]
      have hlist_z : ((List.finRange n).map fun j =>
          if x j = false then (1 : ℝ) else 0).sum = (z : ℝ) := by
        have hfin : (∑ j : Fin n, if x j = false then (1 : ℝ) else 0) = (z : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [← hfin, Fin.sum_univ_def]
      have hinner : ∀ i : Fin n,
          (((List.finRange n).map fun j => (i, j)).map
            (fun p => w * if (find1Rel n hn).Rel x ((mkTree p).eval x) then (0 : ℝ) else 1)).sum =
            if x i = false then (z : ℝ) * w else 0 := by
        intro i
        rw [List.map_map]
        dsimp only [Function.comp_def]
        cases hxi : x i with
        | true =>
            have hzero : ∀ L : List (Fin n),
                (L.map fun j => w * if (find1Rel n hn).Rel x ((mkTree (i, j)).eval x)
                  then (0 : ℝ) else 1).sum = 0 := by
              intro L
              induction L with
              | nil => simp
              | cons j rest ih =>
                  rw [List.map_cons, List.sum_cons, ih]
                  simp [mkTree, QueryDT.eval, find1Rel, hxi]
            simp only [Bool.true_eq_false, ↓reduceIte]
            exact hzero (List.finRange n)
        | false =>
            have hstep : ∀ L : List (Fin n),
                (L.map fun j => w * if (find1Rel n hn).Rel x ((mkTree (i, j)).eval x)
                  then (0 : ℝ) else 1).sum =
                  (L.map fun j => if x j = false then (1 : ℝ) else 0).sum * w := by
              intro L
              induction L with
              | nil => simp
              | cons j rest ih =>
                  rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
                  dsimp only [mkTree, QueryDT.eval, find1Rel]
                  simp only [hxi, Bool.false_eq_true, ↓reduceIte, QueryDT.eval]
                  cases x j
                  · simp; ring
                  · simp
            simp only [↓reduceIte]
            rw [hstep (List.finRange n), hlist_z]
      have houter : ∀ L : List (Fin n),
          ((L.flatMap fun i => (List.finRange n).map fun j => (i, j)).map
            (fun p => w * if (find1Rel n hn).Rel x ((mkTree p).eval x) then (0 : ℝ) else 1)).sum =
            (L.map fun i => if x i = false then (1 : ℝ) else 0).sum * ((z : ℝ) * w) := by
        intro L
        induction L with
        | nil => simp
        | cons i rest ih =>
            rw [List.flatMap_cons, List.map_append, List.sum_append, hinner i, ih,
              List.map_cons, List.sum_cons]
            cases x i
            · simp; ring
            · simp
      rw [houter, hlist_z]; ring
    rw [hsum]
    dsimp only [w]
    have h2z_r : (2 : ℝ) * (z : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2z
    have hsq : 4 * ((z : ℝ) * (z : ℝ)) ≤ (n : ℝ) * (n : ℝ) := by nlinarith
    have hnn_pos : (0 : ℝ) < (n : ℝ) * (n : ℝ) := mul_pos hn_pos hn_pos
    rw [mul_one_div, div_le_div_iff₀ hnn_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  exact ⟨⟨T, hdepth, herr⟩, ⟨T, hdepth, fun x hx => (herr x hx).trans (by norm_num)⟩⟩

/-- **CNF Falsified-Clause Search Problem `S_C` (GIP '21 Definition 5):** given an unsatisfiable
CNF formula `cnf : CNF n`, find the index `i : Fin cnf.length` of a clause falsified by `x`. -/
def cnfSearchRel {n : Nat} (cnf : CNF n) (hunsat : cnf.Unsatisfiable) :
    PromiseSearchRel n (Fin cnf.length) :=
  PromiseSearchRel.ofTotal
    (fun x i => (cnf[i.val]).eval x = false)
    (fun x => by
      have hfalse := hunsat x
      dsimp only [CNF.eval] at hfalse
      have hex : ∃ c ∈ cnf, Clause.eval c x = false := by
        by_contra hall
        push Not at hall
        have hall_t : cnf.all (fun c => Clause.eval c x) = true := by
          rw [List.all_eq_true]
          intro c hc
          exact Bool.eq_true_of_not_eq_false (hall c hc)
        rw [hall_t] at hfalse; cases hfalse
      obtain ⟨c, hc, hce⟩ := hex
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      exact ⟨⟨i, hi⟩, hce⟩)

/-- Deterministic decision tree checking whether a single clause `c` is falsified by `x`, using at
most `c.length` queries. -/
def clauseFalsifiedDT {n : Nat} : Clause n → QueryDT (Fin n) Bool Bool
  | [] => .leaf true
  | l :: ls =>
      .branch l.var fun b =>
        if (b == l.sign) then .leaf false else clauseFalsifiedDT ls

/-- `clauseFalsifiedDT c` returns `true` iff `c.eval x = false`. -/
theorem clauseFalsifiedDT_eval {n : Nat} (c : Clause n) (x : Assignment n) :
    (clauseFalsifiedDT c).eval x = !(c.eval x) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      have hc : Clause.eval (l :: ls) x = (l.eval x || Clause.eval ls x) := rfl
      rw [hc]
      dsimp only [clauseFalsifiedDT, QueryDT.eval, Lit.eval]
      cases x l.var <;> cases l.sign <;> simp [QueryDT.eval, ih]

/-- `clauseFalsifiedDT c` has depth at most `c.length`. -/
theorem clauseFalsifiedDT_depth_le {n : Nat} (c : Clause n) :
    dtDepth (clauseFalsifiedDT c) ≤ c.length := by
  induction c with
  | nil => simp [clauseFalsifiedDT, dtDepth]
  | cons l ls ih =>
      simp only [clauseFalsifiedDT, dtDepth, List.length_cons]
      cases l.sign <;> simp [dtDepth] <;> omega

/-- Any `k`-CNF search problem `S_C` admits a deterministic `k`-query verifier. -/
def verif_cnfSearchRel {n k : Nat} (cnf : CNF n) (hunsat : cnf.Unsatisfiable)
    (hk : ∀ c ∈ cnf, c.length ≤ k) : VerifDT (cnfSearchRel cnf hunsat) k where
  tree := fun i => clauseFalsifiedDT cnf[i.val]
  depth_le := fun i => (clauseFalsifiedDT_depth_le _).trans (hk _ (List.getElem_mem i.isLt))
  sound_complete := fun x i _ => by
    simp only [clauseFalsifiedDT_eval, cnfSearchRel, PromiseSearchRel.ofTotal, Bool.not_eq_true']

/-- **`k`-XOR Falsified-Equation Search Problem `S_{(M, b)}` (GIP '21 Definition 5):** given an
unsatisfiable `𝔽₂`-linear system `M · x = b`, find a row `i : Fin m` with `f2Dot (M i) x ≠ b i`. -/
def xorSearchRel {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (hunsat : ∀ x : Assignment n, f2MatVec M x ≠ b) : PromiseSearchRel n (Fin m) :=
  PromiseSearchRel.ofTotal
    (fun x i => f2Dot (M i) x ≠ b i)
    (fun x => by
      by_contra hall
      push Not at hall
      exact hunsat x (funext fun i => hall i))

/-- Deterministic decision tree evaluating the parity of variables `vs` against target `rhs`
(returning `true` iff `xorList x vs ≠ rhs`). -/
def xorFalsifiedDT {n : Nat} : List (Fin n) → Bool → QueryDT (Fin n) Bool Bool
  | [], rhs => .leaf rhs
  | v :: vs, rhs => .branch v fun b => xorFalsifiedDT vs (xor b rhs)

/-- `xorFalsifiedDT vs rhs` evaluates to `decide (xorList x vs ≠ rhs)`. -/
theorem xorFalsifiedDT_eval {n : Nat} (vs : List (Fin n)) (rhs : Bool) (x : Assignment n) :
    (xorFalsifiedDT vs rhs).eval x = decide (xorList x vs ≠ rhs) := by
  induction vs generalizing rhs with
  | nil =>
      cases rhs <;> rfl
  | cons v vs ih =>
      dsimp only [xorFalsifiedDT, QueryDT.eval, xorList]
      rw [ih (xor (x v) rhs)]
      have hbool : ∀ a b c : Bool, decide (b ≠ xor a c) = decide (xor a b ≠ c) := by decide
      exact hbool (x v) (xorList x vs) rhs

/-- `xorFalsifiedDT vs rhs` has depth at most `vs.length`. -/
theorem xorFalsifiedDT_depth_le {n : Nat} (vs : List (Fin n)) (rhs : Bool) :
    dtDepth (xorFalsifiedDT vs rhs) ≤ vs.length := by
  induction vs generalizing rhs with
  | nil => simp [xorFalsifiedDT, dtDepth]
  | cons v vs ih =>
      simp only [xorFalsifiedDT, dtDepth, List.length_cons]
      have h0 := ih (xor false rhs)
      have h1 := ih (xor true rhs)
      omega

/-- Helper: `xorList x (rowSupport M i) = f2Dot (M i) x`. -/
theorem xorList_rowSupport_eq_f2Dot {m n : Nat} (M : F2Matrix m n) (i : Fin m) (x : Assignment n) :
    xorList x (rowSupport M i) = f2Dot (M i) x := by
  dsimp only [rowSupport, f2Dot]
  have hgo : ∀ (L : List (Fin n)) (init : Bool),
      xor init (xorList x (L.filter fun j => M i j)) =
        L.foldl (fun acc j => xor acc (M i j && x j)) init := by
    intro L
    induction L with
    | nil => intro init; simp [xorList]
    | cons j rest ih =>
        intro init
        simp only [List.filter_cons, List.foldl_cons]
        cases hM : M i j with
        | false =>
            simp only [Bool.false_and, Bool.xor_false]
            exact ih init
        | true =>
            simp only [Bool.true_and, ↓reduceIte]
            dsimp only [xorList]
            rw [← Bool.xor_assoc]
            exact ih (xor init (x j))
  simpa using hgo (List.finRange n) false

/-- Any `W`-bounded-row-weight `𝔽₂`-XOR search problem admits a deterministic `W`-query verifier. -/
def verif_xorSearchRel {m n W : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (hunsat : ∀ x : Assignment n, f2MatVec M x ≠ b)
    (hwt : ∀ i : Fin m, (rowSupport M i).length ≤ W) :
    VerifDT (xorSearchRel M b hunsat) W where
  tree := fun i => xorFalsifiedDT (rowSupport M i) (b i)
  depth_le := fun i => (xorFalsifiedDT_depth_le _ _).trans (hwt i)
  sound_complete := fun x i _ => by
    simp only [xorFalsifiedDT_eval, xorList_rowSupport_eq_f2Dot, xorSearchRel,
      PromiseSearchRel.ofTotal, decide_eq_true_eq]

end SearchModels

/-! ## Section 2: Exact `m = 51 * n` Chernoff Subsampling & Theorem 3 (`[GIP21-E3]`) -/

section Theorem3Find1Completeness

/-- Exact rational Chernoff witness for `[GIP21-E3]`:
`2 * ((5 / 4) ^ 2 * (17 / 20) ^ 3) ^ 17 = 2 * (4913 / 5120) ^ 17 < 1`. -/
theorem chernoff_4913_5120_witness : 4913 ^ 17 * 2 < 5120 ^ 17 := by decide

/-- Amplification of a verifiable search randomized decision tree from error `1 / 3` to `1 / 9 ≤ 1 / 4`
at query cost `2 * r + v`: run `T`, check with verifier `V`; if rejected, run an independent copy
of `T`. -/
theorem randSearchDT_amp_third_to_quarter {n r v : Nat} {Out : Type}
    {S : PromiseSearchRel n Out} (V : VerifDT S v)
    (hT : HasRandSearchDT S (1 / 3) r) :
    HasRandSearchDT S (1 / 4) (2 * r + v) := by
  classical
  obtain ⟨T, hdepth, herr⟩ := hT
  let comb : QueryDT (Fin n) Bool Out × QueryDT (Fin n) Bool Out → QueryDT (Fin n) Bool Out :=
    fun p => dtBind p.1 fun y => dtBind (V.tree y) fun ok => if ok then .leaf y else p.2
  let T₂ : RandDT n Out := (T.prod T).map comb
  refine ⟨T₂, ?_, ?_⟩
  · refine RandDT.depth_le_of_all T₂ (2 * r + v) fun e he => ?_
    dsimp only [T₂, FinDist.map] at he
    rcases List.mem_map.mp he with ⟨⟨w, ⟨t₁, t₂⟩⟩, hp, rfl⟩
    dsimp only [FinDist.prod] at hp
    rcases List.mem_flatMap.mp hp with ⟨e₁, he₁, hp'⟩
    rcases List.mem_map.mp hp' with ⟨e₂, he₂, hp_eq⟩
    injection hp_eq with _ hp_snd
    injection hp_snd with ht₁ ht₂
    subst ht₁; subst ht₂
    have hd₁ : dtDepth e₁.2 ≤ r := (T.dtDepth_le_depth e₁ he₁).trans hdepth
    have hd₂ : dtDepth e₂.2 ≤ r := (T.dtDepth_le_depth e₂ he₂).trans hdepth
    refine (dtBind_depth_le e₁.2 _ (d₂ := v + r) fun y => ?_).trans (by omega)
    refine (dtBind_depth_le (V.tree y) _ (d₂ := r) fun ok => ?_).trans
      (Nat.add_le_add_right (V.depth_le y) r)
    cases ok
    · exact hd₂
    · simp [dtDepth]
  · intro x hx
    have hfail_prod : T₂.relErrProb S.Rel x =
        T.relErrProb S.Rel x * T.relErrProb S.Rel x := by
      dsimp only [RandDT.relErrProb, T₂]
      rw [FinDist.expect_map, FinDist.expect_prod]
      have hfactor : ∀ p : QueryDT (Fin n) Bool Out × QueryDT (Fin n) Bool Out,
          (if S.Rel x ((comb p).eval x) then (0 : ℝ) else 1) =
            (if S.Rel x (p.1.eval x) then (0 : ℝ) else 1) *
              (if S.Rel x (p.2.eval x) then (0 : ℝ) else 1) := by
        intro ⟨t₁, t₂⟩
        dsimp only [comb]
        rw [dtBind_eval, dtBind_eval]
        by_cases h1 : S.Rel x (t₁.eval x)
        · have hv : (V.tree (t₁.eval x)).eval x = true := (V.sound_complete x _ hx).mpr h1
          simp [hv, QueryDT.eval, h1]
        · have hv : (V.tree (t₁.eval x)).eval x = false := by
            by_contra ht
            exact h1 ((V.sound_complete x _ hx).mp (Bool.eq_true_of_not_eq_false ht))
          simp [hv, h1]
      simp_rw [hfactor]
      have hpull : ∀ t₁ : QueryDT (Fin n) Bool Out,
          T.expect (fun t₂ =>
            (if S.Rel x (t₁.eval x) then (0 : ℝ) else 1) *
              (if S.Rel x (t₂.eval x) then (0 : ℝ) else 1)) =
            (if S.Rel x (t₁.eval x) then (0 : ℝ) else 1) * T.relErrProb S.Rel x := fun t₁ => by
        dsimp only [RandDT.relErrProb]
        exact FinDist.expect_const_mul T _ _
      simp_rw [hpull, mul_comm _ (T.relErrProb S.Rel x)]
      exact (FinDist.expect_const_mul T _ _).trans (mul_comm _ _)
    rw [hfail_prod]
    have hnn : 0 ≤ T.relErrProb S.Rel x := by
      have h0 := FinDist.expect_le_expect T (f := fun _ => (0 : ℝ))
        (g := fun t => if S.Rel x (t.eval x) then 0 else 1) (fun _ _ => by split_ifs <;> norm_num)
      have hz : T.expect (fun _ => (0 : ℝ)) = 0 := by
        dsimp only [FinDist.expect]
        have : ∀ L : List (ℝ × QueryDT (Fin n) Bool Out), (L.map fun e => e.1 * (0 : ℝ)).sum = 0 := by
          intro L; induction L with | nil => rfl | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih]; simp
        exact this T.entries
      rw [hz] at h0
      exact h0
    have hle := herr x hx
    nlinarith

/-- **Exact `m = 51 * n` Chernoff Subsampling (`[GIP21-E3]`):**
Given any `n ≥ 1`, any promise search relation `S` on `Assignment n`, and any randomized decision
tree `T` of depth `≤ r` with error `≤ 1 / 4` on `S.Dom`, there exists a family
`F : Fin (51 * n) → QueryDT (Fin n) Bool Out` of `m = 51 * n` deterministic depth-`≤ r` trees such
that on EVERY promise input `x ∈ S.Dom`, strictly more than `34 * n = 2 m / 3` trees in `F` output
a valid solution for `S` on `x`. -/
theorem exists_subfamily_51n {n r : Nat} (hn : 1 ≤ n) {Out : Type}
    (S : PromiseSearchRel n Out) (T : RandDT n Out)
    (hdepth : T.depth ≤ r) (herr : ∀ x, S.Dom x → T.relErrProb S.Rel x ≤ 1 / 4) :
    ∃ F : Fin (51 * n) → QueryDT (Fin n) Bool Out,
      (∀ i, dtDepth (F i) ≤ r) ∧
      ∀ x, S.Dom x →
        ∃ G : Finset (Fin (51 * n)), 34 * n < G.card ∧ ∀ i ∈ G, S.Rel x ((F i).eval x) := by
  classical
  let k : Nat := T.entries.length
  let w : Fin k → ℝ := fun a => (T.entries[a.val]).1
  let tr : Fin k → QueryDT (Fin n) Bool Out := fun a => (T.entries[a.val]).2
  have hw_nn : ∀ a : Fin k, 0 ≤ w a := fun a => T.nonneg _ (List.getElem_mem a.isLt)
  have hw_sum : ∑ a : Fin k, w a = 1 := by
    have hlist : (T.entries.map Prod.fst).sum = ∑ a : Fin k, w a := by
      rw [← Fin.sum_univ_getElem (l := T.entries.map Prod.fst)]
      refine Finset.sum_bij
        (fun (i : Fin (T.entries.map Prod.fst).length) _ =>
          (⟨i.val, Nat.lt_of_lt_of_eq i.isLt (List.length_map _)⟩ : Fin k))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun a _ => ⟨⟨a.val, by rw [List.length_map]; exact a.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => by simp [w])
    rw [← hlist, T.sum_one]
  have htr_depth : ∀ a : Fin k, dtDepth (tr a) ≤ r :=
    fun a => (T.dtDepth_le_depth _ (List.getElem_mem a.isLt)).trans hdepth
  let m : Nat := 51 * n
  let W : (Fin m → Fin k) → ℝ := fun σ => ∏ j : Fin m, w (σ j)
  have hW_nn : ∀ σ, 0 ≤ W σ := fun σ => Finset.prod_nonneg fun j _ => hw_nn (σ j)
  have hW_sum : ∑ σ : Fin m → Fin k, W σ = 1 := by
    dsimp only [W]
    rw [← Fintype.prod_sum (fun (_ : Fin m) (a : Fin k) => w a)]
    simp [hw_sum]
  let bad : Assignment n → (Fin m → Fin k) → Prop := fun x σ =>
    S.Dom x ∧ (Finset.univ.filter fun j : Fin m => S.Rel x ((tr (σ j)).eval x)).card ≤ 34 * n
  have hbad_x : ∀ x : Assignment n,
      (∑ σ : Fin m → Fin k, if bad x σ then W σ else 0) ≤
        ((4913 : ℝ) / 5120) ^ (17 * n) := by
    intro x
    by_cases hx : S.Dom x
    · have hexp_err : ∑ a : Fin k, w a * (if S.Rel x ((tr a).eval x) then (0 : ℝ) else 1) ≤ 1 / 4 := by
        have heq : T.relErrProb S.Rel x =
            ∑ a : Fin k, w a * (if S.Rel x ((tr a).eval x) then (0 : ℝ) else 1) := by
          dsimp only [RandDT.relErrProb, FinDist.expect]
          rw [← Fin.sum_univ_getElem (l := T.entries.map _)]
          refine Finset.sum_bij
            (fun (i : Fin (T.entries.map _).length) _ =>
              (⟨i.val, Nat.lt_of_lt_of_eq i.isLt (List.length_map _)⟩ : Fin k))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
            (fun a _ => ⟨⟨a.val, by rw [List.length_map]; exact a.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun i _ => by simp [w, tr])
        rw [← heq]
        exact herr x hx
      have hmgf_one : ∑ a : Fin k, w a * (if S.Rel x ((tr a).eval x) then (4 / 5 : ℝ) else 1) ≤
          17 / 20 := by
        have hrew : ∀ a : Fin k,
            w a * (if S.Rel x ((tr a).eval x) then (4 / 5 : ℝ) else 1) =
              (4 / 5 : ℝ) * w a +
                (1 / 5 : ℝ) * (w a * (if S.Rel x ((tr a).eval x) then (0 : ℝ) else 1)) := by
          intro a; split_ifs <;> ring
        simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hw_sum]
        linarith
      have hmgf_all : ∑ σ : Fin m → Fin k,
          W σ * ((4 / 5 : ℝ) ^
            (Finset.univ.filter fun j : Fin m => S.Rel x ((tr (σ j)).eval x)).card) ≤
          (17 / 20 : ℝ) ^ m := by
        have hterm : ∀ σ : Fin m → Fin k,
            W σ * ((4 / 5 : ℝ) ^
              (Finset.univ.filter fun j : Fin m => S.Rel x ((tr (σ j)).eval x)).card) =
              ∏ j : Fin m, (w (σ j) *
                if S.Rel x ((tr (σ j)).eval x) then (4 / 5 : ℝ) else 1) := by
          intro σ
          dsimp only [W]
          rw [Finset.prod_mul_distrib]
          congr 1
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        simp_rw [hterm]
        rw [← Fintype.prod_sum
          (fun (_ : Fin m) (a : Fin k) =>
            w a * if S.Rel x ((tr a).eval x) then (4 / 5 : ℝ) else 1)]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_pow_left₀
          (Finset.sum_nonneg fun a _ =>
            mul_nonneg (hw_nn a) (by split_ifs <;> norm_num))
          hmgf_one m
      have hmarkov : (4 / 5 : ℝ) ^ (34 * n) *
          (∑ σ : Fin m → Fin k, if bad x σ then W σ else 0) ≤ (17 / 20 : ℝ) ^ m := by
        rw [Finset.mul_sum]
        refine le_trans (Finset.sum_le_sum fun σ _ => ?_) hmgf_all
        by_cases hb : bad x σ
        · simp only [hb, ↓reduceIte]
          have hpow : (4 / 5 : ℝ) ^ (34 * n) ≤
              (4 / 5 : ℝ) ^
                (Finset.univ.filter fun j : Fin m => S.Rel x ((tr (σ j)).eval x)).card :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hb.2
          nlinarith [hW_nn σ]
        · simp only [hb, ↓reduceIte, mul_zero]
          exact mul_nonneg (hW_nn σ) (pow_nonneg (by norm_num) _)
      have hpow_pos : (0 : ℝ) < (4 / 5 : ℝ) ^ (34 * n) := pow_pos (by norm_num) _
      have hdiv : (∑ σ : Fin m → Fin k, if bad x σ then W σ else 0) ≤
          (17 / 20 : ℝ) ^ m / (4 / 5 : ℝ) ^ (34 * n) :=
        (le_div_iff₀' hpow_pos).mpr hmarkov
      have halg : (17 / 20 : ℝ) ^ m / (4 / 5 : ℝ) ^ (34 * n) =
          ((4913 : ℝ) / 5120) ^ (17 * n) := by
        have hm3 : m = 3 * (17 * n) := by dsimp only [m]; omega
        have h34 : 34 * n = 2 * (17 * n) := by omega
        calc (17 / 20 : ℝ) ^ m / (4 / 5 : ℝ) ^ (34 * n)
            = (17 / 20 : ℝ) ^ (3 * (17 * n)) / (4 / 5 : ℝ) ^ (2 * (17 * n)) := by rw [hm3, h34]
          _ = ((17 / 20 : ℝ) ^ 3) ^ (17 * n) / ((4 / 5 : ℝ) ^ 2) ^ (17 * n) := by
              rw [pow_mul (17 / 20 : ℝ) 3 (17 * n), pow_mul (4 / 5 : ℝ) 2 (17 * n)]
          _ = ((17 / 20 : ℝ) ^ 3 / (4 / 5 : ℝ) ^ 2) ^ (17 * n) := by rw [← div_pow]
          _ = ((4913 : ℝ) / 5120) ^ (17 * n) := by congr 1; norm_num
      rwa [halg] at hdiv
    · have hzero : (∑ σ : Fin m → Fin k, if bad x σ then W σ else 0) = 0 := by
        refine Finset.sum_eq_zero fun σ _ => ?_
        have hnb : ¬ bad x σ := fun hb => hx hb.1
        simp [hnb]
      rw [hzero]
      exact pow_nonneg (by norm_num) _
  have htot_lt : (∑ σ : Fin m → Fin k,
      W σ * (∑ x : Assignment n, if bad x σ then (1 : ℝ) else 0)) < 1 := by
    have hswap : (∑ σ : Fin m → Fin k,
        W σ * (∑ x : Assignment n, if bad x σ then (1 : ℝ) else 0)) =
        ∑ x : Assignment n, ∑ σ : Fin m → Fin k, if bad x σ then W σ else 0 := by
      simp_rw [Finset.mul_sum, mul_ite, mul_one, mul_zero]
      exact Finset.sum_comm
    rw [hswap]
    have hsum_le : (∑ x : Assignment n, ∑ σ : Fin m → Fin k, if bad x σ then W σ else 0) ≤
        ((2 : ℝ) * ((4913 : ℝ) / 5120) ^ 17) ^ n := by
      have hcardA : (Fintype.card (Assignment n) : ℝ) = (2 : ℝ) ^ n := by
        dsimp only [Assignment]
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        push_cast; rfl
      calc (∑ x : Assignment n, ∑ σ : Fin m → Fin k, (if bad x σ then W σ else 0))
          ≤ ∑ _x : Assignment n, ((4913 : ℝ) / 5120) ^ (17 * n) :=
            Finset.sum_le_sum fun x _ => hbad_x x
        _ = (2 : ℝ) ^ n * ((4913 : ℝ) / 5120) ^ (17 * n) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardA]
        _ = ((2 : ℝ) * ((4913 : ℝ) / 5120) ^ 17) ^ n := by
            rw [mul_pow, ← pow_mul]
    have hbase_lt : (2 : ℝ) * ((4913 : ℝ) / 5120) ^ 17 < 1 := by
      rw [div_pow, mul_div_assoc', div_lt_one (pow_pos (by norm_num : (0 : ℝ) < 5120) 17)]
      have hw : (4913 : ℝ) ^ 17 * 2 < (5120 : ℝ) ^ 17 := by
        exact_mod_cast chernoff_4913_5120_witness
      linarith
    exact lt_of_le_of_lt hsum_le (pow_lt_one₀ (by positivity) hbase_lt (by omega))
  have hex_good : ∃ σ : Fin m → Fin k, ∀ x : Assignment n, ¬ bad x σ := by
    by_contra hall
    push Not at hall
    have hge : (1 : ℝ) ≤ ∑ σ : Fin m → Fin k,
        W σ * (∑ x : Assignment n, if bad x σ then (1 : ℝ) else 0) := by
      calc (1 : ℝ) = ∑ σ : Fin m → Fin k, W σ := hW_sum.symm
        _ = ∑ σ : Fin m → Fin k, W σ * 1 := by simp
        _ ≤ ∑ σ : Fin m → Fin k,
              W σ * (∑ x : Assignment n, if bad x σ then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ (hW_nn σ)
            obtain ⟨x₀, hx₀⟩ := hall σ
            calc (1 : ℝ) = (if bad x₀ σ then (1 : ℝ) else 0) := by simp [hx₀]
              _ ≤ ∑ x : Assignment n, (if bad x σ then (1 : ℝ) else 0) :=
                Finset.single_le_sum (f := fun x : Assignment n => if bad x σ then (1 : ℝ) else 0)
                  (fun x _ => by split_ifs <;> norm_num) (Finset.mem_univ x₀)
    linarith
  obtain ⟨σ, hσ⟩ := hex_good
  refine ⟨fun i => tr (σ i), fun i => htr_depth (σ i), fun x hx => ?_⟩
  have hnb := hσ x
  dsimp only [bad] at hnb
  refine ⟨Finset.univ.filter fun i : Fin (51 * n) => S.Rel x ((tr (σ i)).eval x), ?_, ?_⟩
  · by_contra hle
    exact hnb ⟨hx, Nat.le_of_not_lt hle⟩
  · intro i hi; exact (Finset.mem_filter.mp hi).2

/-- Compose an outer `FIND1 m` decision tree `t'` with an `m`-family of depth-`≤ r` search trees
`F` and a depth-`≤ v` verifier `V`: each query to bit `i : Fin m` runs `F i` and verifies its
output via `V`, and each leaf `j : Fin m` evaluates `F j` on `x` (`[GIP21-E3]` `+ r` final step). -/
def simulateViaFind1DT {m n : Nat} {Out : Type}
    (F : Fin m → QueryDT (Fin n) Bool Out)
    (V : Out → QueryDT (Fin n) Bool Bool) :
    QueryDT (Fin m) Bool (Fin m) → QueryDT (Fin n) Bool Out
  | .leaf j => F j
  | .branch i cont =>
      dtBind (F i) fun y =>
        dtBind (V y) fun ok =>
          simulateViaFind1DT F V (cont ok)

/-- Exact evaluation identity for `simulateViaFind1DT`: on input `x`, it evaluates `F (t'.eval z_x)`
where `z_x i := (V ((F i).eval x)).eval x`. -/
theorem simulateViaFind1DT_eval {m n : Nat} {Out : Type}
    (F : Fin m → QueryDT (Fin n) Bool Out)
    (V : Out → QueryDT (Fin n) Bool Bool)
    (t' : QueryDT (Fin m) Bool (Fin m)) (x : Assignment n) :
    (simulateViaFind1DT F V t').eval x =
      (F (t'.eval fun i => (V ((F i).eval x)).eval x)).eval x := by
  induction t' with
  | leaf j => rfl
  | branch i cont ih =>
      simp only [simulateViaFind1DT, dtBind_eval, QueryDT.eval]
      exact ih _

/-- Exact `[GIP21-E3]` depth bound for `simulateViaFind1DT`:
`dtDepth (simulateViaFind1DT F V t') ≤ dtDepth t' * (r + v) + r`. -/
theorem simulateViaFind1DT_depth_le {m n r v : Nat} {Out : Type}
    (F : Fin m → QueryDT (Fin n) Bool Out)
    (V : Out → QueryDT (Fin n) Bool Bool)
    (hF : ∀ i, dtDepth (F i) ≤ r) (hV : ∀ y, dtDepth (V y) ≤ v)
    (t' : QueryDT (Fin m) Bool (Fin m)) :
    dtDepth (simulateViaFind1DT F V t') ≤ dtDepth t' * (r + v) + r := by
  induction t' with
  | leaf j =>
      simp only [simulateViaFind1DT, dtDepth, Nat.zero_mul, Nat.zero_add]
      exact hF j
  | branch i cont ih =>
      dsimp only [simulateViaFind1DT, dtDepth]
      have hmax : ∀ b, dtDepth (simulateViaFind1DT F V (cont b)) ≤
          max (dtDepth (cont false)) (dtDepth (cont true)) * (r + v) + r := by
        intro b
        refine (ih b).trans ?_
        have hle : dtDepth (cont b) ≤ max (dtDepth (cont false)) (dtDepth (cont true)) := by
          cases b <;> [exact le_max_left _ _; exact le_max_right _ _]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hle) r
      refine (dtBind_depth_le (F i) _
        (d₂ := v + (max (dtDepth (cont false)) (dtDepth (cont true)) * (r + v) + r)) fun y =>
          (dtBind_depth_le (V y) _ (fun b => hmax b)).trans
            (Nat.add_le_add_right (hV y) _)).trans ?_
      have hFi := hF i
      have hmul : (max (dtDepth (cont false)) (dtDepth (cont true)) + 1) * (r + v) + r =
          r + (v + (max (dtDepth (cont false)) (dtDepth (cont true)) * (r + v) + r)) := by ring
      rw [hmul]
      omega

/-- **GIP '21 Theorem 3 (`FIND1` Completeness, repaired `[GIP21-E3]`):**
Let `S` be a promise search problem on `n ≥ 1` bits verifiable with `v` deterministic queries and
solvable by a `1/4`-error randomized decision tree of depth `r`. If `FIND1 (51 * n)` is solved
pseudodeterministically with error `≤ ε` and depth `p`, then `S` is solved pseudodeterministically
with error `≤ ε` and exact depth `p * (r + v) + r`. -/
theorem theorem3_find1_completeness {n r v p : Nat} (hn : 1 ≤ n) {Out : Type} {ε : ℝ}
    {S : PromiseSearchRel n Out} (V : VerifDT S v)
    (hR : HasRandSearchDT S (1 / 4) r)
    (hFind1 : HasPseudodetSearchDT (find1Rel (51 * n) (by omega)) ε p) :
    HasPseudodetSearchDT S ε (p * (r + v) + r) := by
  classical
  obtain ⟨T, hTdepth, hTerr⟩ := hR
  obtain ⟨F, hFdepth, hFgood⟩ := exists_subfamily_51n hn S T hTdepth hTerr
  obtain ⟨f', hf'_solves, T', hT'depth, hT'err⟩ := hFind1
  let zOf : Assignment n → Assignment (51 * n) :=
    fun x i => (V.tree ((F i).eval x)).eval x
  have hz_dom : ∀ x, S.Dom x → (find1Rel (51 * n) (by omega)).Dom (zOf x) := by
    intro x hx
    dsimp only [find1Rel, hammingWt]
    obtain ⟨G, hGcard, hGrel⟩ := hFgood x hx
    have hsub : G ⊆ Finset.univ.filter fun i : Fin (51 * n) => zOf x i = true := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      exact (V.sound_complete x _ hx).mpr (hGrel i hi)
    have hle := Finset.card_le_card hsub
    omega
  let f : Assignment n → Out := fun x => (F (f' (zOf x))).eval x
  refine ⟨f, ?_, T'.map (simulateViaFind1DT F V.tree), ?_, ?_⟩
  · intro x hx
    have hrel : zOf x (f' (zOf x)) = true := hf'_solves (zOf x) (hz_dom x hx)
    exact (V.sound_complete x _ hx).mp hrel
  · refine RandDT.depth_le_of_all _ _ fun e he => ?_
    dsimp only [FinDist.map] at he
    rcases List.mem_map.mp he with ⟨e', he', rfl⟩
    have hd' : dtDepth e'.2 ≤ p := (T'.dtDepth_le_depth e' he').trans hT'depth
    exact (simulateViaFind1DT_depth_le F V.tree hFdepth V.depth_le e'.2).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hd') r)
  · intro x hx
    dsimp only [RandDT.fnErrProb]
    rw [FinDist.expect_map]
    refine (FinDist.expect_le_expect T' fun e _ => ?_).trans (hT'err (zOf x) (hz_dom x hx))
    dsimp only [f]
    rw [simulateViaFind1DT_eval]
    by_cases heq : e.2.eval (zOf x) = f' (zOf x)
    · rw [heq]; simp
    · split_ifs <;> norm_num

/-- `1/3`-error corollary of `theorem3_find1_completeness`: starting from `HasRandSearchDT S (1/3) r`
and `VerifDT S v`, first amplify to `1/4` (`depth ≤ 2 * r + v`) to obtain
`HasPseudodetSearchDT S ε (p * (2 * r + 2 * v) + (2 * r + v))`. -/
theorem theorem3_find1_completeness_from_third {n r v p : Nat} (hn : 1 ≤ n) {Out : Type} {ε : ℝ}
    {S : PromiseSearchRel n Out} (V : VerifDT S v)
    (hR : HasRandSearchDT S (1 / 3) r)
    (hFind1 : HasPseudodetSearchDT (find1Rel (51 * n) (by omega)) ε p) :
    HasPseudodetSearchDT S ε (p * ((2 * r + v) + v) + (2 * r + v)) :=
  theorem3_find1_completeness hn V (randSearchDT_amp_third_to_quarter V hR) hFind1

/-- Sub-promise of `FIND1 (51 * n)` restricted to inputs with strictly more than `34 * n = 2/3`
fraction of ones. -/
def find1TwoThirdsRel (n : Nat) (hn : 1 ≤ n) : PromiseSearchRel (51 * n) (Fin (51 * n)) where
  Dom := fun z => 34 * n < hammingWt z
  Rel := fun z i => z i = true
  total := by
    intro z hz
    have hpos : 0 < hammingWt z := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- Pad an assignment `z : Assignment (51 * n)` with `false` on indices `≥ 51 * n` to obtain an
assignment on `Fin M` (`51 * n ≤ M`). -/
def padFalse {k M : Nat} (_h : k ≤ M) (z : Assignment k) : Assignment M :=
  fun i => if hi : i.val < k then z ⟨i.val, hi⟩ else false

/-- Padding with `false` preserves Hamming weight identically. -/
theorem hammingWt_padFalse {k M : Nat} (h : k ≤ M) (z : Assignment k) :
    hammingWt (padFalse h z) = hammingWt z := by
  dsimp only [hammingWt]
  refine Finset.card_bij (fun (i : Fin M) hi =>
    (⟨i.val, by
      have ht := (Finset.mem_filter.mp hi).2
      dsimp only [padFalse] at ht
      split_ifs at ht with hlt
      exact hlt⟩ : Fin k))
    (fun i hi => by
      have ht := (Finset.mem_filter.mp hi).2
      dsimp only [padFalse] at ht
      split_ifs at ht with hlt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
    (fun _ _ _ _ heq => Fin.ext (Fin.mk.inj heq))
    (fun j hj => ⟨⟨j.val, lt_of_lt_of_le j.isLt h⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only [padFalse]
        simp [j.isLt, (Finset.mem_filter.mp hj).2]⟩,
      Fin.ext rfl⟩)

/-- Restrict a `QueryDT` over `Fin M` along `padFalse h`: queries to coordinates `≥ k` take the
`false` branch, and leaf indices `< k` are clamped into `Fin k`. -/
def restrictPadFalseDT {k M : Nat} (hk : 1 ≤ k) (h : k ≤ M) :
    QueryDT (Fin M) Bool (Fin M) → QueryDT (Fin k) Bool (Fin k)
  | .leaf j => .leaf (if hj : j.val < k then ⟨j.val, hj⟩ else ⟨0, hk⟩)
  | .branch i cont =>
      if hi : i.val < k then
        .branch ⟨i.val, hi⟩ fun b => restrictPadFalseDT hk h (cont b)
      else
        restrictPadFalseDT hk h (cont false)

/-- `restrictPadFalseDT` never increases depth. -/
theorem restrictPadFalseDT_depth_le {k M : Nat} (hk : 1 ≤ k) (h : k ≤ M)
    (t : QueryDT (Fin M) Bool (Fin M)) :
    dtDepth (restrictPadFalseDT hk h t) ≤ dtDepth t := by
  induction t with
  | leaf _ => simp [restrictPadFalseDT, dtDepth]
  | branch i cont ih =>
      dsimp only [restrictPadFalseDT, dtDepth]
      split_ifs with hi
      · dsimp only [dtDepth]
        have h0 := ih false
        have h1 := ih true
        omega
      · exact (ih false).trans (by omega)

/-- Evaluation of `restrictPadFalseDT` matches evaluating `t` on `padFalse h z` whenever the output
index is `< k`. -/
theorem restrictPadFalseDT_eval {k M : Nat} (hk : 1 ≤ k) (h : k ≤ M)
    (t : QueryDT (Fin M) Bool (Fin M)) (z : Assignment k) :
    (restrictPadFalseDT hk h t).eval z =
      let j := t.eval (padFalse h z)
      if hj : j.val < k then ⟨j.val, hj⟩ else ⟨0, hk⟩ := by
  induction t with
  | leaf _ => rfl
  | branch i cont ih =>
      dsimp only [restrictPadFalseDT, QueryDT.eval, padFalse]
      by_cases hi : i.val < k
      · simp only [hi, ↓reduceDIte]
        exact ih (z ⟨i.val, hi⟩)
      · simp only [hi, ↓reduceDIte]
        exact ih false

/-- **Arbitrary-Length `FIND1` Padding Reduction:**
Whenever `n ≥ 3` and `51 * n ≤ M < 51 * (n + 1)`, every pseudodeterministic classical decision tree
for `FIND1 M` restricts (without increasing depth) to one for `find1TwoThirdsRel n`, and the same
padding embeds `find1TwoThirdsRel n` into `find1Rel M` for quantum polynomial lower bounds. -/
theorem find1_pad_false_reduction {n M p : Nat} {ε : ℝ}
    (hn : 3 ≤ n) (hlo : 51 * n ≤ M) (hhi : M < 51 * (n + 1))
    (hFind1 : HasPseudodetSearchDT (find1Rel M (by omega)) ε p) :
    HasPseudodetSearchDT (find1TwoThirdsRel n (by omega)) ε p := by
  obtain ⟨fM, hfM_solves, TM, hTMdepth, hTMerr⟩ := hFind1
  have hdom_pad : ∀ z, (find1TwoThirdsRel n (by omega)).Dom z →
      (find1Rel M (by omega)).Dom (padFalse hlo z) := by
    intro z hz
    dsimp only [find1Rel, find1TwoThirdsRel] at hz ⊢
    rw [hammingWt_padFalse hlo z]
    omega
  have hlt_out : ∀ z, (find1TwoThirdsRel n (by omega)).Dom z → (fM (padFalse hlo z)).val < 51 * n := by
    intro z hz
    have ht := hfM_solves (padFalse hlo z) (hdom_pad z hz)
    dsimp only [find1Rel, padFalse] at ht
    split_ifs at ht with hlt
    exact hlt
  let f : Assignment (51 * n) → Fin (51 * n) := fun z =>
    let j := fM (padFalse hlo z)
    if hj : j.val < 51 * n then ⟨j.val, hj⟩ else ⟨0, by omega⟩
  refine ⟨f, ?_, TM.map (restrictPadFalseDT (by omega) hlo), ?_, ?_⟩
  · intro z hz
    have hj := hlt_out z hz
    have ht := hfM_solves (padFalse hlo z) (hdom_pad z hz)
    dsimp only [f, find1TwoThirdsRel]
    simp only [hj, ↓reduceDIte]
    dsimp only [find1Rel, padFalse] at ht
    simpa [hj] using ht
  · refine RandDT.depth_le_of_all _ _ fun e he => ?_
    dsimp only [FinDist.map] at he
    rcases List.mem_map.mp he with ⟨e', he', rfl⟩
    exact (restrictPadFalseDT_depth_le _ _ e'.2).trans
      ((TM.dtDepth_le_depth e' he').trans hTMdepth)
  · intro z hz
    dsimp only [RandDT.fnErrProb]
    rw [FinDist.expect_map]
    refine (FinDist.expect_le_expect TM fun e _ => ?_).trans (hTMerr (padFalse hlo z) (hdom_pad z hz))
    rw [restrictPadFalseDT_eval]
    dsimp only [f]
    by_cases heq : e.2.eval (padFalse hlo z) = fM (padFalse hlo z)
    · rw [heq]; simp
    · split_ifs <;> norm_num

end Theorem3Find1Completeness

/-! ## Section 3: Multilinear Reduction, `AlgNS → PC` Degree Bridge, & Lemma 12 (`[GIP21-E2]`) -/

section Lemma12AndAlgNSBridge

/-- Helper: `clampMono μ` has total degree at most `μ.sum (fun _ e => e)`. -/
private theorem clampMono_sum_le {n : Nat} (μ : Fin n →₀ Nat) :
    (PNP.AlgebraicProofCore.clampMono μ).sum (fun _ e => e) ≤ μ.sum (fun _ e => e) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
  refine Finset.sum_le_sum fun i _ => ?_
  dsimp only [PNP.AlgebraicProofCore.clampMono]
  by_cases h0 : μ i = 0
  · simp [h0]
  · have hpos : 1 ≤ μ i := Nat.pos_of_ne_zero h0
    simp [h0, hpos]

/-- Multilinearization `mlPoly` never increases total degree. -/
theorem polyDeg_mlPoly_le {R : Type} [CommRing R] {n : Nat} (p : MvPolynomial (Fin n) R) :
    polyDeg (mlPoly p) ≤ polyDeg p := by
  dsimp only [polyDeg, MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro τ hτ
  rw [mlPoly_eq_sum] at hτ
  have hmem := Finset.mem_of_subset MvPolynomial.support_sum hτ
  rcases Finset.mem_biUnion.mp hmem with ⟨μ, hμ, hτ'⟩
  have hτ_eq : τ = PNP.AlgebraicProofCore.clampMono μ :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hτ')
  subst hτ_eq
  exact le_trans (clampMono_sum_le μ)
    (Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hμ)

/-- Helper: total degree of `MvPolynomial.monomial μ c` is at most `μ.sum (fun _ e => e)`. -/
private theorem polyDeg_monomial_le {R : Type} [CommRing R] {n : Nat}
    (μ : Fin n →₀ Nat) (c : R) :
    polyDeg (MvPolynomial.monomial μ c) ≤ μ.sum (fun _ e => e) := by
  dsimp only [polyDeg, MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro τ hτ
  have hτ_eq : τ = μ := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hτ)
  subst hτ_eq
  exact Nat.le_refl _

/-- Helper: total degree of a sum of two polynomials is at most the max of their total degrees. -/
theorem polyDeg_add_le {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) :
    polyDeg (p + q) ≤ max (polyDeg p) (polyDeg q) :=
  MvPolynomial.totalDegree_add p q

/-- Helper: total degree of a negation equals the original total degree. -/
theorem polyDeg_neg {R : Type} [CommRing R] {n : Nat} (p : MvPolynomial (Fin n) R) :
    polyDeg (-p) = polyDeg p := by
  dsimp only [polyDeg, MvPolynomial.totalDegree]
  congr 1; ext μ; simp [MvPolynomial.mem_support_iff]

/-- Helper: total degree of a difference is at most the max of the two total degrees. -/
theorem polyDeg_sub_le {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) :
    polyDeg (p - q) ≤ max (polyDeg p) (polyDeg q) := by
  rw [sub_eq_add_neg, ← polyDeg_neg q]
  exact polyDeg_add_le p (-q)

/-- Helper: total degree of a finite sum is bounded by `D` if every summand has degree `≤ D`. -/
theorem polyDeg_sum_le {R ι : Type} [CommRing R] {n D : Nat}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) R)
    (hf : ∀ i ∈ s, polyDeg (f i) ≤ D) :
    polyDeg (∑ i ∈ s, f i) ≤ D := by
  classical
  induction s using Finset.induction with
  | empty => simp [polyDeg]
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact (polyDeg_add_le _ _).trans (max_le (hf a (Finset.mem_insert_self a t))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Helper: total degree of a product is at most the sum of total degrees. -/
theorem polyDeg_mul_le {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) :
    polyDeg (p * q) ≤ polyDeg p + polyDeg q :=
  MvPolynomial.totalDegree_mul p q

/-- Helper: total degree of a scalar multiple is at most the polynomial's degree. -/
theorem polyDeg_smul_le {R : Type} [CommRing R] {n : Nat}
    (a : R) (p : MvPolynomial (Fin n) R) :
    polyDeg (a • p) ≤ polyDeg p := by
  dsimp only [polyDeg, MvPolynomial.totalDegree]
  exact Finset.sup_mono MvPolynomial.support_smul

/-- Helper: total degree of a single clause polynomial `clausePoly R c` is at most `c.length`. -/
theorem polyDeg_clausePoly_le {R : Type} [CommRing R] {n : Nat} (c : Clause n) :
    polyDeg (clausePoly R c) ≤ c.length := by
  induction c with
  | nil => simp [clausePoly, polyDeg]
  | cons l ls ih =>
      have hcons : clausePoly R (l :: ls) = litPoly R l * clausePoly R ls := by
        simp [clausePoly]
      rw [hcons, List.length_cons]
      have hl : polyDeg (litPoly R l) ≤ 1 := by
        dsimp only [litPoly]
        split_ifs
        · exact (polyDeg_sub_le (1 : MvPolynomial (Fin n) R) _).trans
            (max_le (by simp [polyDeg]) (polyDeg_X_le l.var))
        · exact polyDeg_X_le l.var
      exact (polyDeg_mul_le _ _).trans (by omega)

/-- Single-monomial multilinear reduction modulo `{X_i^2 - X_i}` preserving degree `≤ μ.sum`. -/
private theorem monomial_sub_clamp_eq_sum_bool {R : Type} [CommRing R] {n : Nat}
    (μ : Fin n →₀ Nat) (c : R) :
    ∃ q : Fin n → MvPolynomial (Fin n) R,
      MvPolynomial.monomial μ c - MvPolynomial.monomial (PNP.AlgebraicProofCore.clampMono μ) c =
        ∑ i : Fin n, q i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) ∧
      ∀ i : Fin n, q i = 0 ∨ polyDeg (q i) + 2 ≤ μ.sum (fun _ e => e) := by
  let excess : (Fin n →₀ Nat) → Nat := fun ν =>
    ν.sum (fun _ e => e) - (PNP.AlgebraicProofCore.clampMono ν).sum (fun _ e => e)
  suffices h : ∀ k : Nat, ∀ ν : Fin n →₀ Nat, excess ν = k →
      ∃ q : Fin n → MvPolynomial (Fin n) R,
        MvPolynomial.monomial ν c - MvPolynomial.monomial (PNP.AlgebraicProofCore.clampMono ν) c =
          ∑ i : Fin n, q i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) ∧
        ∀ i : Fin n, q i = 0 ∨ polyDeg (q i) + 2 ≤ ν.sum (fun _ e => e) by
    exact h (excess μ) μ rfl
  intro k
  induction k with
  | zero =>
      intro ν hν0
      have hclamp : ν = PNP.AlgebraicProofCore.clampMono ν := by
        ext i
        have hle := clampMono_sum_le ν
        have hsum_eq : ν.sum (fun _ e => e) =
            (PNP.AlgebraicProofCore.clampMono ν).sum (fun _ e => e) := by
          dsimp only [excess] at hν0; omega
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl),
          Finsupp.sum_fintype _ _ (fun _ => rfl)] at hsum_eq
        have hall : ∀ j : Fin n, PNP.AlgebraicProofCore.clampMono ν j ≤ ν j := by
          intro j
          dsimp only [PNP.AlgebraicProofCore.clampMono]
          by_cases h0 : ν j = 0 <;> simp [h0]
          exact Nat.pos_of_ne_zero h0
        have heq_j : ∀ j ∈ (Finset.univ : Finset (Fin n)),
            PNP.AlgebraicProofCore.clampMono ν j = ν j := by
          by_contra hne
          push Not at hne
          obtain ⟨j, _, hj⟩ := hne
          have hlt : PNP.AlgebraicProofCore.clampMono ν j < ν j :=
            lt_of_le_of_ne (hall j) hj
          have hsum_lt := Finset.sum_lt_sum (fun x _ => hall x) ⟨j, Finset.mem_univ j, hlt⟩
          omega
        exact (heq_j i (Finset.mem_univ i)).symm
      refine ⟨fun _ => 0, ?_, fun _ => Or.inl rfl⟩
      rw [← hclamp, sub_self]
      simp
  | succ k ih =>
      intro ν hνk
      have hex_ge2 : ∃ j : Fin n, 2 ≤ ν j := by
        by_contra hall
        push Not at hall
        have hclamp : ν = PNP.AlgebraicProofCore.clampMono ν := by
          ext j
          have hlt := hall j
          dsimp only [PNP.AlgebraicProofCore.clampMono]
          by_cases h0 : ν j = 0
          · simp [h0]
          · simp [h0]; omega
        dsimp only [excess] at hνk
        rw [← hclamp, Nat.sub_self] at hνk
        cases hνk
      obtain ⟨j, hj2⟩ := hex_ge2
      let ν₀ : Fin n →₀ Nat := ν - Finsupp.single j 2
      let ν₁ : Fin n →₀ Nat := ν₀ + Finsupp.single j 1
      have hν_eq : ν = ν₀ + Finsupp.single j 2 := by
        ext i
        dsimp only [ν₀]
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hij : j = i
        · subst hij; simp; omega
        · simp [hij]
      have hν₁_clamp : PNP.AlgebraicProofCore.clampMono ν₁ =
          PNP.AlgebraicProofCore.clampMono ν := by
        ext i
        dsimp only [PNP.AlgebraicProofCore.clampMono]
        by_cases hij : j = i
        · subst hij
          have h1 : ν j ≠ 0 := by omega
          have h2 : ν₁ j ≠ 0 := by dsimp only [ν₁, ν₀]; simp
          simp [h1, h2]
        · have heq : ν₁ i = ν i := by
            dsimp only [ν₁, ν₀]
            simp [hij]
          simp [heq]
      have hsum_ν : ν.sum (fun _ e => e) = ν₀.sum (fun _ e => e) + 2 := by
        rw [hν_eq, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl]
      have hsum_ν₁ : ν₁.sum (fun _ e => e) = ν₀.sum (fun _ e => e) + 1 := by
        dsimp only [ν₁]
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl]
      have hex_ν₁ : excess ν₁ = k := by
        dsimp only [excess] at hνk ⊢
        rw [hν₁_clamp, hsum_ν₁]
        have hle := clampMono_sum_le ν
        omega
      obtain ⟨q₁, hq₁_eq, hq₁_deg⟩ := ih ν₁ hex_ν₁
      have hstep : MvPolynomial.monomial ν c - MvPolynomial.monomial ν₁ c =
          MvPolynomial.monomial ν₀ c * (MvPolynomial.X j ^ 2 - MvPolynomial.X j) := by
        have hX2 : (MvPolynomial.X j ^ 2 : MvPolynomial (Fin n) R) =
            MvPolynomial.monomial (Finsupp.single j 2) 1 := by
          rw [MvPolynomial.X_pow_eq_monomial]
        have hX1 : (MvPolynomial.X j : MvPolynomial (Fin n) R) =
            MvPolynomial.monomial (Finsupp.single j 1) 1 := by
          rw [← pow_one (MvPolynomial.X j), MvPolynomial.X_pow_eq_monomial]
        rw [hX2, hX1, mul_sub, MvPolynomial.monomial_mul_monomial,
          MvPolynomial.monomial_mul_monomial, mul_one, ← hν_eq]
      let q : Fin n → MvPolynomial (Fin n) R := fun i =>
        q₁ i + if i = j then MvPolynomial.monomial ν₀ c else 0
      refine ⟨q, ?_, ?_⟩
      · calc MvPolynomial.monomial ν c -
                MvPolynomial.monomial (PNP.AlgebraicProofCore.clampMono ν) c
            = (MvPolynomial.monomial ν c - MvPolynomial.monomial ν₁ c) +
                (MvPolynomial.monomial ν₁ c -
                  MvPolynomial.monomial (PNP.AlgebraicProofCore.clampMono ν₁) c) := by
              rw [hν₁_clamp]; ring
          _ = MvPolynomial.monomial ν₀ c * (MvPolynomial.X j ^ 2 - MvPolynomial.X j) +
                ∑ i : Fin n, q₁ i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
              rw [hstep, hq₁_eq]
          _ = ∑ i : Fin n, q i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
              dsimp only [q]
              simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
                Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              ring
      · intro i
        dsimp only [q]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          have hd0 : polyDeg (MvPolynomial.monomial ν₀ c) + 2 ≤ ν.sum (fun _ e => e) := by
            have := polyDeg_monomial_le ν₀ c; omega
          rcases hq₁_deg i with h0 | hd1
          · rw [h0, zero_add]; exact Or.inr hd0
          · refine Or.inr ?_
            have hadd := polyDeg_add_le (q₁ i) (MvPolynomial.monomial ν₀ c)
            omega
        · simp only [hij, ↓reduceIte, add_zero]
          rcases hq₁_deg i with h0 | hd1
          · exact Or.inl h0
          · exact Or.inr (by omega)

/-- **Degree-Preserving Multilinear Reduction Modulo `{X_i^2 - X_i}`:**
Every `p : MvPolynomial (Fin n) R` reduces to `mlPoly p` modulo `{X_i^2 - X_i}` with multipliers
`q i` satisfying `q i = 0 ∨ polyDeg (q i) + 2 ≤ polyDeg p`. -/
theorem sub_mlPoly_eq_sum_bool_deg {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) :
    ∃ q : Fin n → MvPolynomial (Fin n) R,
      p - mlPoly p = ∑ i : Fin n, q i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) ∧
      ∀ i : Fin n, q i = 0 ∨ polyDeg (q i) + 2 ≤ polyDeg p := by
  classical
  have hex : ∀ μ ∈ p.support,
      ∃ q : Fin n → MvPolynomial (Fin n) R,
        MvPolynomial.monomial μ (p.coeff μ) -
          MvPolynomial.monomial (PNP.AlgebraicProofCore.clampMono μ) (p.coeff μ) =
          ∑ i : Fin n, q i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) ∧
        ∀ i : Fin n, q i = 0 ∨ polyDeg (q i) + 2 ≤ polyDeg p := by
    intro μ hμ
    obtain ⟨q, hq_eq, hq_deg⟩ := monomial_sub_clamp_eq_sum_bool μ (p.coeff μ)
    have hμ_le : μ.sum (fun _ e => e) ≤ polyDeg p :=
      Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hμ
    exact ⟨q, hq_eq, fun i => (hq_deg i).imp id fun hd => le_trans hd hμ_le⟩
  choose Q hQ_eq hQ_deg using hex
  let qTot : Fin n → MvPolynomial (Fin n) R := fun i =>
    ∑ μ ∈ p.support.attach, Q μ.1 μ.2 i
  refine ⟨qTot, ?_, ?_⟩
  · calc p - mlPoly p
        = (∑ μ ∈ p.support, MvPolynomial.monomial μ (p.coeff μ)) -
            (∑ μ ∈ p.support,
              MvPolynomial.monomial (PNP.AlgebraicProofCore.clampMono μ) (p.coeff μ)) := by
          nth_rw 1 [MvPolynomial.as_sum p, mlPoly_eq_sum]
      _ = ∑ μ ∈ p.support.attach,
            (MvPolynomial.monomial μ.1 (p.coeff μ.1) -
              MvPolynomial.monomial (PNP.AlgebraicProofCore.clampMono μ.1) (p.coeff μ.1)) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_attach]
      _ = ∑ μ ∈ p.support.attach,
            ∑ i : Fin n, Q μ.1 μ.2 i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) :=
          Finset.sum_congr rfl fun μ _ => hQ_eq μ.1 μ.2
      _ = ∑ i : Fin n, qTot i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [qTot]; rw [Finset.sum_mul]
  · intro i
    by_cases hzero : ∀ μ : { x // x ∈ p.support }, Q μ.1 μ.2 i = 0
    · left
      dsimp only [qTot]
      exact Finset.sum_eq_zero fun μ _ => hzero μ
    · right
      push Not at hzero
      obtain ⟨μ₀, hμ₀_ne⟩ := hzero
      have h2_le : 2 ≤ polyDeg p := by
        rcases hQ_deg μ₀.1 μ₀.2 i with h0 | hd
        · exact absurd h0 hμ₀_ne
        · omega
      have hdeg_le : polyDeg (qTot i) ≤ polyDeg p - 2 := by
        refine polyDeg_sum_le _ _ fun μ _ => ?_
        rcases hQ_deg μ.1 μ.2 i with h0 | hd
        · rw [h0]; simp [polyDeg]
        · omega
      omega

/-- Multilinear evaluation invariance: `mlPoly p` and `p` agree on every Boolean assignment. -/
theorem eval_mlPoly_boolAssign {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) (x : Assignment n) :
    MvPolynomial.eval (boolAssign R x) (mlPoly p) = MvPolynomial.eval (boolAssign R x) p := by
  obtain ⟨q, hq, _⟩ := sub_mlPoly_eq_sum_bool_deg p
  have hev := congrArg (MvPolynomial.eval (boolAssign R x)) hq
  simp only [map_sub, map_sum, map_mul, map_pow, MvPolynomial.eval_X] at hev
  have hzero : (∑ i : Fin n, MvPolynomial.eval (boolAssign R x) (q i) *
      (boolAssign R x i ^ 2 - boolAssign R x i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    dsimp only [boolAssign]
    cases x i <;> simp
  rw [hzero] at hev
  exact (sub_eq_zero.mp hev).symm

/-- Uniqueness of multilinear polynomials over `{0, 1}^n` for ANY commutative ring `R`:
if every monomial in `p.support` has all exponents `≤ 1` and `p` vanishes on all Boolean points
`{0, 1}^n`, then `p = 0`. -/
theorem multilinear_eq_zero_of_eval_zero {R : Type} [CommRing R] :
    ∀ {n : Nat} (p : MvPolynomial (Fin n) R),
      (∀ μ ∈ p.support, ∀ i : Fin n, μ i ≤ 1) →
      (∀ x : Assignment n, MvPolynomial.eval (boolAssign R x) p = 0) →
      p = 0
  | 0, p, _, hev => by
      have h0 : MvPolynomial.eval (boolAssign R Fin.elim0) p = 0 := hev Fin.elim0
      ext μ
      have hμ : μ = 0 := by ext i; exact Fin.elim0 i
      subst hμ
      rw [AddMonoidAlgebra.coeff_zero]
      have heval_const : MvPolynomial.eval (boolAssign R Fin.elim0) p = p.coeff 0 := by
        rw [MvPolynomial.eval_eq']
        refine (Finset.sum_eq_single 0 ?_ ?_).trans ?_
        · intro b _ hb; exact absurd (by ext i; exact Fin.elim0 i) hb
        · intro h0'; simp [MvPolynomial.notMem_support_iff.mp h0']
        · simp
      rwa [heval_const] at h0
  | n + 1, p, hml, hev => by
      let strip : (Fin (n + 1) →₀ Nat) → (Fin n →₀ Nat) :=
        fun μ => Finsupp.equivFunOnFinite.symm fun j : Fin n => μ j.succ
      let p₀ : MvPolynomial (Fin n) R :=
        ∑ μ ∈ p.support.filter (fun μ => μ 0 = 0), MvPolynomial.monomial (strip μ) (p.coeff μ)
      let p₁ : MvPolynomial (Fin n) R :=
        ∑ μ ∈ p.support.filter (fun μ => μ 0 = 1), MvPolynomial.monomial (strip μ) (p.coeff μ)
      have hp_split : ∀ (x₀ : Bool) (y : Assignment n),
          MvPolynomial.eval (boolAssign R (Fin.cons x₀ y)) p =
            MvPolynomial.eval (boolAssign R y) p₀ +
              (if x₀ then 1 else 0) * MvPolynomial.eval (boolAssign R y) p₁ := by
        intro x₀ y
        have hpart : p.support =
            p.support.filter (fun μ => μ 0 = 0) ∪ p.support.filter (fun μ => μ 0 = 1) := by
          ext μ
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hμ
            have hle := hml μ hμ 0
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
            · exact Or.inl ⟨hμ, h0⟩
            · exact Or.inr ⟨hμ, h1⟩
          · rintro (⟨hμ, _⟩ | ⟨hμ, _⟩) <;> exact hμ
        have hdisj : Disjoint (p.support.filter (fun μ => μ 0 = 0))
            (p.support.filter (fun μ => μ 0 = 1)) := by
          rw [Finset.disjoint_filter]; intro μ _ h0 h1; omega
        rw [MvPolynomial.eval_eq', hpart, Finset.sum_union hdisj]
        have hev_term : ∀ (μ : Fin (n + 1) →₀ Nat),
            p.coeff μ * (∏ i : Fin (n + 1), boolAssign R (Fin.cons x₀ y) i ^ μ i) =
              (if x₀ then (1 : R) else 0) ^ μ 0 *
                MvPolynomial.eval (boolAssign R y)
                  (MvPolynomial.monomial (strip μ) (p.coeff μ)) := by
          intro μ
          rw [Fin.prod_univ_succ, MvPolynomial.eval_monomial]
          have hrest : (∏ i : Fin n, boolAssign R (Fin.cons x₀ y) i.succ ^ μ i.succ) =
              (strip μ).prod (fun i e => boolAssign R y i ^ e) := by
            rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
            refine Finset.prod_congr rfl fun i _ => ?_
            simp [strip, boolAssign]
          rw [hrest]
          simp only [boolAssign, Fin.cons_zero]
          ring
        simp_rw [hev_term]
        have hsum0 : (∑ μ ∈ p.support.filter (fun μ => μ 0 = 0),
            (if x₀ then (1 : R) else 0) ^ μ 0 *
              MvPolynomial.eval (boolAssign R y)
                (MvPolynomial.monomial (strip μ) (p.coeff μ))) =
            MvPolynomial.eval (boolAssign R y) p₀ := by
          dsimp only [p₀]
          rw [map_sum]
          refine Finset.sum_congr rfl fun μ hμ => ?_
          rw [(Finset.mem_filter.mp hμ).2, pow_zero, one_mul]
        have hsum1 : (∑ μ ∈ p.support.filter (fun μ => μ 0 = 1),
            (if x₀ then (1 : R) else 0) ^ μ 0 *
              MvPolynomial.eval (boolAssign R y)
                (MvPolynomial.monomial (strip μ) (p.coeff μ))) =
            (if x₀ then 1 else 0) * MvPolynomial.eval (boolAssign R y) p₁ := by
          dsimp only [p₁]
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ hμ => ?_
          rw [(Finset.mem_filter.mp hμ).2, pow_one]
        rw [hsum0, hsum1]
      have hml_sub : ∀ (b : Nat), ∀ τ ∈ (∑ μ ∈ p.support.filter (fun μ => μ 0 = b),
          MvPolynomial.monomial (strip μ) (p.coeff μ)).support, ∀ j : Fin n, τ j ≤ 1 := by
        intro b τ hτ j
        have hmem := Finset.mem_of_subset MvPolynomial.support_sum hτ
        rcases Finset.mem_biUnion.mp hmem with ⟨μ, hμ, hτ'⟩
        have hτ_eq : τ = strip μ :=
          Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hτ')
        subst hτ_eq
        exact hml μ (Finset.mem_filter.mp hμ).1 j.succ
      have hp₀_zero : p₀ = 0 := by
        refine multilinear_eq_zero_of_eval_zero p₀ (hml_sub 0) fun y => ?_
        have h := hp_split false y
        rw [hev (Fin.cons false y)] at h
        simpa using h.symm
      have hp₁_zero : p₁ = 0 := by
        refine multilinear_eq_zero_of_eval_zero p₁ (hml_sub 1) fun y => ?_
        have h := hp_split true y
        rw [hev (Fin.cons true y), hp₀_zero, map_zero] at h
        simpa using h.symm
      have hcoeff_strip : ∀ (b : Nat) (μ : Fin (n + 1) →₀ Nat), μ 0 = b →
          (∑ ν ∈ p.support.filter (fun ν => ν 0 = b),
            MvPolynomial.monomial (strip ν) (p.coeff ν)).coeff (strip μ) = p.coeff μ := by
        intro b μ hμb
        rw [MvPolynomial.coeff_sum]
        simp_rw [MvPolynomial.coeff_monomial]
        by_cases hμs : μ ∈ p.support
        · rw [Finset.sum_eq_single μ]
          · simp
          · intro ν hν hne
            have hstrip_ne : strip ν ≠ strip μ := by
              intro hseq
              apply hne
              ext i
              refine Fin.cases ?_ ?_ i
              · rw [(Finset.mem_filter.mp hν).2, hμb]
              · intro j
                have := DFunLike.congr_fun hseq j
                simpa [strip] using this
            simp [hstrip_ne]
          · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hμs, hμb⟩) hnot
        · rw [Finset.sum_eq_zero]
          · exact (MvPolynomial.notMem_support_iff.mp hμs).symm
          · intro ν hν
            have hstrip_ne : strip ν ≠ strip μ := by
              intro hseq
              have hνeq : ν = μ := by
                ext i
                refine Fin.cases ?_ ?_ i
                · rw [(Finset.mem_filter.mp hν).2, hμb]
                · intro j
                  have := DFunLike.congr_fun hseq j
                  simpa [strip] using this
              exact hμs (hνeq ▸ (Finset.mem_filter.mp hν).1)
            simp [hstrip_ne]
      ext μ
      rw [AddMonoidAlgebra.coeff_zero]
      by_cases hμs : μ ∈ p.support
      · have hle := hml μ hμs 0
        have hcases : μ 0 = 0 ∨ μ 0 = 1 := by omega
        rcases hcases with h0 | h1
        · have hc := hcoeff_strip 0 μ h0
          change p₀.coeff (strip μ) = p.coeff μ at hc
          rw [hp₀_zero, AddMonoidAlgebra.coeff_zero] at hc
          exact hc.symm
        · have hc := hcoeff_strip 1 μ h1
          change p₁.coeff (strip μ) = p.coeff μ at hc
          rw [hp₁_zero, AddMonoidAlgebra.coeff_zero] at hc
          exact hc.symm
      · exact MvPolynomial.notMem_support_iff.mp hμs

/-- Corollary: `mlPoly p = 0` whenever `p` vanishes on all Boolean assignments `{0, 1}^n`. -/
theorem mlPoly_eq_zero_of_eval_zero {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R)
    (hev : ∀ x : Assignment n, MvPolynomial.eval (boolAssign R x) p = 0) :
    mlPoly p = 0 := by
  refine multilinear_eq_zero_of_eval_zero (mlPoly p) ?_ (fun x => by
    rw [eval_mlPoly_boolAssign, hev x])
  intro τ hτ i
  rw [mlPoly_eq_sum] at hτ
  have hmem := Finset.mem_of_subset MvPolynomial.support_sum hτ
  rcases Finset.mem_biUnion.mp hmem with ⟨μ, _, hτ'⟩
  have hτ_eq : τ = PNP.AlgebraicProofCore.clampMono μ :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hτ')
  subst hτ_eq
  exact PNP.AlgebraicProofCore.clampMono_le_one μ i

/-- Helper: `pcLinesAux` preserves previously derived lines and tracks degree upper bounds across
`algCore_pcEmitMulVars`. -/
private theorem pcEmitMulVars_deg_spec {R : Type} [CommRing R] {n D : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) :
    ∀ (vs : List (Fin n)) (acc : List (MvPolynomial (Fin n) R)) (idx : Nat),
      idx < acc.length →
      polyDeg (acc.getD idx 0) + vs.length ≤ D →
      let out := pcLinesAux axioms acc (algCore_pcEmitMulVars idx acc.length vs)
      out.length = acc.length + vs.length ∧
      (∀ q ∈ out, q ∈ acc ∨ polyDeg q ≤ D) ∧
      (∀ i < acc.length, out.getD i 0 = acc.getD i 0) ∧
      (vs ≠ [] →
        out.getD (acc.length + vs.length - 1) 0 =
          (vs.map MvPolynomial.X).prod * acc.getD idx 0) := by
  intro vs
  induction vs with
  | nil =>
      intro acc idx _ _
      exact ⟨rfl, fun _ h => Or.inl h, fun _ _ => rfl, by simp⟩
  | cons v vs ih =>
      intro acc idx hidx hdeg
      let p1 := MvPolynomial.X v * acc.getD idx 0
      let acc' := acc ++ [p1]
      have hp1_deg : polyDeg p1 ≤ polyDeg (acc.getD idx 0) + 1 := by
        calc polyDeg p1 ≤ polyDeg (MvPolynomial.X v : MvPolynomial (Fin n) R) +
              polyDeg (acc.getD idx 0) := polyDeg_mul_le _ _
          _ ≤ 1 + polyDeg (acc.getD idx 0) := Nat.add_le_add_right (polyDeg_X_le v) _
          _ = polyDeg (acc.getD idx 0) + 1 := by omega
      have hidx' : acc.length < acc'.length := by simp [acc']
      have hacc'_len : acc'.length = acc.length + 1 := by simp [acc']
      have hp1_get : acc'.getD acc.length 0 = p1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      have hdeg' : polyDeg (acc'.getD acc.length 0) + vs.length ≤ D := by
        rw [hp1_get]; simp only [List.length_cons] at hdeg; omega
      have hsub := ih acc' acc.length hidx' hdeg'
      have hstep : pcLinesAux axioms acc (algCore_pcEmitMulVars idx acc.length (v :: vs)) =
          pcLinesAux axioms acc' (algCore_pcEmitMulVars acc.length acc'.length vs) := by
        dsimp only [algCore_pcEmitMulVars, pcLinesAux, pcEvalStep, acc', p1]
        rw [hacc'_len]
      rw [hstep]
      refine ⟨by rw [hsub.1, hacc'_len]; simp [List.length_cons]; omega, ?_, ?_, ?_⟩
      · intro q hq
        rcases hsub.2.1 q hq with hqa | hqd
        · rcases List.mem_append.mp hqa with hq_old | hq_new
          · exact Or.inl hq_old
          · rw [List.mem_singleton] at hq_new; subst hq_new
            exact Or.inr (by simp only [List.length_cons] at hdeg; omega)
        · exact Or.inr hqd
      · intro i hi
        rw [hsub.2.2.1 i (by rw [hacc'_len]; omega)]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]
      · intro _
        cases vs with
        | nil =>
            simpa [algCore_pcEmitMulVars, pcLinesAux, p1] using hp1_get
        | cons v₂ vs₂ =>
            have hidx_eq : acc.length + (v :: v₂ :: vs₂).length - 1 =
                acc'.length + (v₂ :: vs₂).length - 1 := by
              rw [hacc'_len]; simp [List.length_cons]; omega
            rw [hidx_eq, hsub.2.2.2 (List.cons_ne_nil v₂ vs₂), hp1_get]
            simp only [p1, List.map_cons, List.prod_cons]
            ring

/-- Helper: given line `baseIdx` holding `g` and a polynomial `p` with
`polyDeg p + polyDeg g ≤ D`, emit `PC` steps adding `p * g` onto `curIdx` (holding `cur`) while
keeping every newly emitted line of degree `≤ D`. -/
private theorem pcEmitAddMulPoly_deg {R : Type} [CommRing R] {n D : Nat}
    (axioms : List (MvPolynomial (Fin n) R))
    (p g : MvPolynomial (Fin n) R) (hpg : polyDeg p + polyDeg g ≤ D)
    (acc : List (MvPolynomial (Fin n) R)) (baseIdx curIdx : Nat)
    (hbase_lt : baseIdx < acc.length) (hbase_eq : acc.getD baseIdx 0 = g)
    (hcur_lt : curIdx < acc.length) (hcur_deg : polyDeg (acc.getD curIdx 0) ≤ D) :
    ∃ st : List (PCStep R n),
      let out := pcLinesAux axioms acc st
      (∀ q ∈ out, q ∈ acc ∨ polyDeg q ≤ D) ∧
      (∀ i < acc.length, out.getD i 0 = acc.getD i 0) ∧
      ∃ newIdx < out.length,
        out.getD newIdx 0 = acc.getD curIdx 0 + p * g := by
  classical
  have hlist : ∀ (ms : List (Fin n →₀ Nat)),
      (∀ μ ∈ ms, μ.sum (fun _ e => e) ≤ polyDeg p) →
      ∀ (acc0 : List (MvPolynomial (Fin n) R)) (bIdx cIdx : Nat),
        bIdx < acc0.length → acc0.getD bIdx 0 = g →
        cIdx < acc0.length → polyDeg (acc0.getD cIdx 0) ≤ D →
        ∃ st : List (PCStep R n),
          let out := pcLinesAux axioms acc0 st
          (∀ q ∈ out, q ∈ acc0 ∨ polyDeg q ≤ D) ∧
          (∀ i < acc0.length, out.getD i 0 = acc0.getD i 0) ∧
          ∃ nIdx < out.length,
            out.getD nIdx 0 = acc0.getD cIdx 0 +
              (ms.map fun μ => MvPolynomial.monomial μ (p.coeff μ) * g).sum := by
    intro ms
    induction ms with
    | nil =>
        intro _ acc0 _ cIdx _ _ hc_lt _
        refine ⟨[], fun _ h => Or.inl h, fun _ _ => rfl, cIdx, hc_lt, by simp [pcLinesAux]⟩
    | cons μ rest ih =>
        intro hms acc0 bIdx cIdx hb_lt hb_eq hc_lt hc_deg
        have hμ_le : μ.sum (fun _ e => e) ≤ polyDeg p := hms μ List.mem_cons_self
        let vs := algCore_monoVars μ
        have hvs_len : vs.length = μ.sum (fun _ e => e) := algCore_monoVars_length μ
        have hmul_deg : polyDeg (acc0.getD bIdx 0) + vs.length ≤ D := by
          rw [hb_eq, hvs_len]; omega
        let st1 : List (PCStep R n) := algCore_pcEmitMulVars bIdx acc0.length vs
        let acc1 := pcLinesAux axioms acc0 st1
        have h1 := pcEmitMulVars_deg_spec (D := D) axioms vs acc0 bIdx hb_lt hmul_deg
        change acc1.length = acc0.length + vs.length ∧
          (∀ q ∈ acc1, q ∈ acc0 ∨ polyDeg q ≤ D) ∧
          (∀ i < acc0.length, acc1.getD i 0 = acc0.getD i 0) ∧
          (vs ≠ [] → acc1.getD (acc0.length + vs.length - 1) 0 =
            (vs.map MvPolynomial.X).prod * acc0.getD bIdx 0) at h1
        let mIdx : Nat := if vs = [] then bIdx else acc0.length + vs.length - 1
        have hmIdx_lt : mIdx < acc1.length := by
          dsimp only [mIdx]; split_ifs with hnil
          · rw [h1.1]; omega
          · have hpos : 0 < vs.length := List.length_pos_of_ne_nil hnil
            rw [h1.1]; omega
        have hmIdx_eq : acc1.getD mIdx 0 = MvPolynomial.monomial μ (1 : R) * g := by
          dsimp only [mIdx]; split_ifs with hnil
          · rw [h1.2.2.1 bIdx hb_lt, hb_eq, algCore_mono_eq_vars_prod]
            change g = (vs.map MvPolynomial.X).prod * g
            rw [hnil]; simp
          · rw [h1.2.2.2 hnil, hb_eq, algCore_mono_eq_vars_prod]
        let stepAdd : PCStep R n := .lincomb 1 cIdx (p.coeff μ) mIdx
        let newPol := pcEvalStep axioms acc1 stepAdd
        let acc2 := acc1 ++ [newPol]
        have hnew_eq : newPol =
            acc0.getD cIdx 0 + MvPolynomial.monomial μ (p.coeff μ) * g := by
          dsimp only [newPol, pcEvalStep, stepAdd]
          rw [h1.2.2.1 cIdx hc_lt, hmIdx_eq, one_smul]
          congr 1
          rw [← smul_mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        have hnew_deg : polyDeg newPol ≤ D := by
          rw [hnew_eq]
          refine (polyDeg_add_le _ _).trans (max_le hc_deg ?_)
          exact (polyDeg_mul_le _ _).trans
            (Nat.add_le_add_right (polyDeg_monomial_le μ (p.coeff μ)) _ |>.trans (by omega))
        have hacc2_len : acc2.length = acc1.length + 1 := by simp [acc2]
        have hb2_lt : bIdx < acc2.length := by rw [hacc2_len, h1.1]; omega
        have hb2_eq : acc2.getD bIdx 0 = g := by
          have hlt1 : bIdx < acc1.length := by rw [h1.1]; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1,
            ← List.getD_eq_getElem?_getD, h1.2.2.1 bIdx hb_lt, hb_eq]
        have hc2_lt : acc1.length < acc2.length := by rw [hacc2_len]; omega
        have hc2_eq : acc2.getD acc1.length 0 = newPol := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        obtain ⟨st2, h2_deg, h2_pres, nIdx, hnIdx_lt, hnIdx_eq⟩ :=
          ih (fun ν hν => hms ν (List.mem_cons_of_mem μ hν)) acc2 bIdx acc1.length
            hb2_lt hb2_eq hc2_lt (by rw [hc2_eq]; exact hnew_deg)
        have hpc_app : ∀ (s1 s2 : List (PCStep R n)) (a : List (MvPolynomial (Fin n) R)),
            pcLinesAux axioms a (s1 ++ s2) = pcLinesAux axioms (pcLinesAux axioms a s1) s2 := by
          intro s1
          induction s1 with
          | nil => intro _ _; rfl
          | cons s ss ihs => intro s2 a; exact ihs s2 (a ++ [pcEvalStep axioms a s])
        refine ⟨st1 ++ (stepAdd :: st2), ?_, ?_, nIdx, ?_, ?_⟩
        · intro q hq
          rw [hpc_app] at hq
          change q ∈ pcLinesAux axioms acc2 st2 at hq
          rcases h2_deg q hq with hq2 | hqd
          · rcases List.mem_append.mp hq2 with hq1 | hqn
            · exact h1.2.1 q hq1
            · rw [List.mem_singleton] at hqn; subst hqn; exact Or.inr hnew_deg
          · exact Or.inr hqd
        · intro i hi
          rw [hpc_app]
          change (pcLinesAux axioms acc2 st2).getD i 0 = acc0.getD i 0
          have hi1 : i < acc1.length := by rw [h1.1]; omega
          rw [h2_pres i (by rw [hacc2_len]; omega), List.getD_eq_getElem?_getD,
            List.getElem?_append_left hi1, ← List.getD_eq_getElem?_getD, h1.2.2.1 i hi]
        · rw [hpc_app]; exact hnIdx_lt
        · rw [hpc_app]
          change (pcLinesAux axioms acc2 st2).getD nIdx 0 = _
          rw [hnIdx_eq, hc2_eq, hnew_eq, List.map_cons, List.sum_cons]
          ring
  obtain ⟨st, hdeg, hpres, nIdx, hn_lt, hn_eq⟩ :=
    hlist p.support.toList
      (fun μ hμ => Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e)
        (Finset.mem_toList.mp hμ))
      acc baseIdx curIdx hbase_lt hbase_eq hcur_lt hcur_deg
  refine ⟨st, hdeg, hpres, nIdx, hn_lt, ?_⟩
  rw [hn_eq]
  congr 1
  have hsum_eq : (p.support.toList.map fun μ => MvPolynomial.monomial μ (p.coeff μ) * g).sum =
      (∑ μ ∈ p.support, MvPolynomial.monomial μ (p.coeff μ)) * g := by
    rw [Finset.sum_mul]
    dsimp only [Finset.toList]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]
    rfl
  rw [hsum_eq, ← MvPolynomial.as_sum p]

/-- **Degree-Preserving `AlgNS → PC` Bridge (`[GIP21-E2]`):**
Over any nontrivial commutative ring `R`, every `AlgNSRefutation R axioms` of degree `π.deg`
compiles constructively into a `PCProof R axioms` of degree `π'.deg ≤ π.deg`. -/
theorem algNS_to_pc_deg_le {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : AlgNSRefutation R axioms) :
    ∃ π' : PCProof R axioms, π'.deg ≤ π.deg := by
  classical
  let D := π.deg
  have hpc_app : ∀ (s1 s2 : List (PCStep R n)) (a : List (MvPolynomial (Fin n) R)),
      pcLinesAux axioms a (s1 ++ s2) = pcLinesAux axioms (pcLinesAux axioms a s1) s2 := by
    intro s1
    induction s1 with
    | nil => intro _ _; rfl
    | cons s ss ih => intro s2 a; exact ih s2 (a ++ [pcEvalStep axioms a s])
  -- Initial zero line via `lincomb 0 0 0 0` (degree `0 ≤ D`).
  let initStep : PCStep R n := .lincomb 0 0 0 0
  let acc0 : List (MvPolynomial (Fin n) R) := [0]
  have hacc0_eq : pcLines axioms [initStep] = acc0 := by
    simp [pcLines, pcLinesAux, pcEvalStep, initStep, acc0]
  -- Phase 1: accumulate axiom terms `∑_{j ∈ js} axPolys[j] * axioms[j]`.
  have hphase1 : ∀ (js : List (Fin axioms.length)) (acc : List (MvPolynomial (Fin n) R))
      (cIdx : Nat),
      (∀ q ∈ acc, polyDeg q ≤ D) → cIdx < acc.length →
      ∃ st : List (PCStep R n),
        let out := pcLinesAux axioms acc st
        (∀ q ∈ out, polyDeg q ≤ D) ∧
        ∃ cIdx' < out.length,
          out.getD cIdx' 0 = acc.getD cIdx 0 +
            (js.map fun j =>
              (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axioms[j.val]).sum := by
    intro js
    induction js with
    | nil =>
        intro acc cIdx hacc hc_lt
        exact ⟨[], hacc, cIdx, hc_lt, by simp [pcLinesAux]⟩
    | cons j rest ih =>
        intro acc cIdx hacc hc_lt
        let pj := π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
        let fj := axioms[j.val]
        by_cases h0 : pj = 0 ∨ fj = 0
        · obtain ⟨st, hd, c', hc', heq⟩ := ih acc cIdx hacc hc_lt
          refine ⟨st, hd, c', hc', ?_⟩
          rw [heq, List.map_cons, List.sum_cons]
          rcases h0 with hp0 | hf0
          · simp [pj, hp0]
          · simp [fj, hf0]
        · have hdeg_term : polyDeg pj + polyDeg fj ≤ D := by
            have hle := Finset.le_sup (f := fun k : Fin axioms.length =>
              let p := π.axPolys[k.val]'(by rw [π.axLen]; exact k.isLt)
              if p = 0 ∨ axioms[k.val] = 0 then 0 else polyDeg p + polyDeg axioms[k.val])
              (Finset.mem_univ j)
            dsimp only [D, AlgNSRefutation.deg]
            refine le_trans ?_ (le_trans hle (le_max_left _ _))
            simp [pj, fj, h0]
          let acc1 := acc ++ [fj]
          have hax_step : pcLinesAux axioms acc [.axiomStep j.val] = acc1 := by
            simp only [pcLinesAux, pcEvalStep, acc1, fj]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
          have hacc1_deg : ∀ q ∈ acc1, polyDeg q ≤ D := by
            intro q hq
            rcases List.mem_append.mp hq with hqa | hqf
            · exact hacc q hqa
            · rw [List.mem_singleton] at hqf; subst hqf; omega
          have hb_lt : acc.length < acc1.length := by simp [acc1]
          have hb_eq : acc1.getD acc.length 0 = fj := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          have hc1_lt : cIdx < acc1.length := by simp [acc1]; omega
          have hc1_eq : acc1.getD cIdx 0 = acc.getD cIdx 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hc_lt,
              ← List.getD_eq_getElem?_getD]
          obtain ⟨st1, hd1, _, c1, hc1', heq1⟩ :=
            pcEmitAddMulPoly_deg axioms pj fj hdeg_term acc1 acc.length cIdx hb_lt hb_eq
              hc1_lt (by rw [hc1_eq]; exact hacc _ (by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc_lt, Option.getD_some]
                exact List.getElem_mem hc_lt))
          have hdeg_mid : ∀ q ∈ pcLinesAux axioms acc1 st1, polyDeg q ≤ D := by
            intro q hq
            rcases hd1 q hq with hqa | hqd
            · exact hacc1_deg q hqa
            · exact hqd
          obtain ⟨st2, hd2, c2, hc2', heq2⟩ := ih (pcLinesAux axioms acc1 st1) c1 hdeg_mid hc1'
          have hstep_ax : pcLinesAux axioms acc (.axiomStep j.val :: st1) =
              pcLinesAux axioms acc1 st1 := by
            dsimp only [pcLinesAux]
            have h1 : acc ++ [pcEvalStep axioms acc (.axiomStep j.val)] = acc1 := by
              simp only [pcEvalStep, acc1, fj]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
            rw [h1]
          refine ⟨(.axiomStep j.val :: st1) ++ st2, ?_, c2, ?_, ?_⟩
          · rw [hpc_app, hstep_ax]; exact hd2
          · rw [hpc_app, hstep_ax]; exact hc2'
          · rw [hpc_app, hstep_ax, heq2, heq1, hc1_eq, List.map_cons, List.sum_cons]
            ring
  -- Phase 2: accumulate Boolean-axiom terms `∑_{i ∈ is} boolPolys i * (X i ^ 2 - X i)`.
  have hphase2 : ∀ (is : List (Fin n)) (acc : List (MvPolynomial (Fin n) R)) (cIdx : Nat),
      (∀ q ∈ acc, polyDeg q ≤ D) → cIdx < acc.length →
      ∃ st : List (PCStep R n),
        let out := pcLinesAux axioms acc st
        (∀ q ∈ out, polyDeg q ≤ D) ∧
        ∃ cIdx' < out.length,
          out.getD cIdx' 0 = acc.getD cIdx 0 +
            (is.map fun i => π.boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)).sum := by
    intro is
    induction is with
    | nil =>
        intro acc cIdx hacc hc_lt
        exact ⟨[], hacc, cIdx, hc_lt, by simp [pcLinesAux]⟩
    | cons i rest ih =>
        intro acc cIdx hacc hc_lt
        let bi : MvPolynomial (Fin n) R := MvPolynomial.X i ^ 2 - MvPolynomial.X i
        by_cases h0 : π.boolPolys i = 0
        · obtain ⟨st, hd, c', hc', heq⟩ := ih acc cIdx hacc hc_lt
          refine ⟨st, hd, c', hc', ?_⟩
          rw [heq, List.map_cons, List.sum_cons, h0, zero_mul, zero_add]
        · have hbi_deg : polyDeg (bi : MvPolynomial (Fin n) R) ≤ 2 := by
            dsimp only [bi]
            refine (polyDeg_sub_le _ _).trans (max_le ?_ ((polyDeg_X_le i).trans (by decide)))
            rw [sq]
            exact (polyDeg_mul_le _ _).trans (Nat.add_le_add (polyDeg_X_le i) (polyDeg_X_le i))
          have hdeg_term : polyDeg (π.boolPolys i) + polyDeg (bi : MvPolynomial (Fin n) R) ≤ D := by
            have hle := Finset.le_sup (f := fun k : Fin n =>
              if π.boolPolys k = 0 then 0 else polyDeg (π.boolPolys k) + 2) (Finset.mem_univ i)
            have hlt : polyDeg (π.boolPolys i) + 2 ≤ D := by
              change polyDeg (π.boolPolys i) + 2 ≤ π.deg
              dsimp only [AlgNSRefutation.deg]
              refine le_trans ?_ (le_trans hle (le_max_right _ _))
              simp [h0]
            omega
          let acc1 := acc ++ [bi]
          have hbool_step : pcLinesAux axioms acc [.boolStep i] = acc1 := rfl
          have hacc1_deg : ∀ q ∈ acc1, polyDeg q ≤ D := by
            intro q hq
            rcases List.mem_append.mp hq with hqa | hqb
            · exact hacc q hqa
            · rw [List.mem_singleton] at hqb; subst hqb; omega
          have hb_lt : acc.length < acc1.length := by simp [acc1]
          have hb_eq : acc1.getD acc.length 0 = bi := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          have hc1_lt : cIdx < acc1.length := by simp [acc1]; omega
          have hc1_eq : acc1.getD cIdx 0 = acc.getD cIdx 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hc_lt,
              ← List.getD_eq_getElem?_getD]
          obtain ⟨st1, hd1, _, c1, hc1', heq1⟩ :=
            pcEmitAddMulPoly_deg axioms (π.boolPolys i) bi hdeg_term acc1 acc.length cIdx
              hb_lt hb_eq hc1_lt (by rw [hc1_eq]; exact hacc _ (by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc_lt, Option.getD_some]
                exact List.getElem_mem hc_lt))
          have hdeg_mid : ∀ q ∈ pcLinesAux axioms acc1 st1, polyDeg q ≤ D := by
            intro q hq
            rcases hd1 q hq with hqa | hqd
            · exact hacc1_deg q hqa
            · exact hqd
          obtain ⟨st2, hd2, c2, hc2', heq2⟩ := ih (pcLinesAux axioms acc1 st1) c1 hdeg_mid hc1'
          refine ⟨(.boolStep i :: st1) ++ st2, ?_, c2, ?_, ?_⟩
          · rw [hpc_app]; exact hd2
          · rw [hpc_app]; exact hc2'
          · rw [hpc_app]
            change (pcLinesAux axioms (pcLinesAux axioms acc1 st1) st2).getD c2 0 = _
            rw [heq2, heq1, hc1_eq, List.map_cons, List.sum_cons]
            ring
  obtain ⟨st1, hd1, c1, hc1, heq1⟩ := hphase1 (List.finRange axioms.length) acc0 0
    (fun q hq => by
      dsimp only [acc0] at hq
      rw [List.mem_singleton] at hq; subst hq; simp [polyDeg])
    (by simp [acc0])
  obtain ⟨st2, hd2, c2, hc2, heq2⟩ := hphase2 (List.finRange n) (pcLinesAux axioms acc0 st1) c1
    hd1 hc1
  let finalStep : PCStep R n := .lincomb 1 c2 0 0
  let allSteps : List (PCStep R n) := [initStep] ++ st1 ++ st2 ++ [finalStep]
  have hall_lines : pcLines axioms allSteps =
      pcLinesAux axioms (pcLinesAux axioms acc0 st1) st2 ++ [1] := by
    dsimp only [pcLines, allSteps]
    rw [hpc_app, hpc_app, hpc_app]
    change pcLinesAux axioms (pcLinesAux axioms (pcLines axioms [initStep]) st1) st2 ++
      [pcEvalStep axioms (pcLinesAux axioms (pcLinesAux axioms (pcLines axioms [initStep]) st1) st2)
        finalStep] = _
    rw [hacc0_eq]
    congr 1
    dsimp only [pcEvalStep, finalStep]
    rw [one_smul, zero_smul, add_zero, heq2, heq1]
    have h0 : acc0.getD 0 0 = 0 := rfl
    rw [h0, zero_add]
    have hsum1 : ((List.finRange axioms.length).map fun j =>
        (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axioms[j.val]).sum =
        ∑ j : Fin axioms.length,
          (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axioms[j.val] := by
      rw [Fin.sum_univ_def]
    have hsum2 : ((List.finRange n).map fun i =>
        π.boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)).sum =
        ∑ i : Fin n, π.boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
      rw [Fin.sum_univ_def]
    rw [hsum1, hsum2, π.sum_eq_one]
  refine ⟨⟨allSteps, by rw [hall_lines, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl⟩, ?_⟩
  dsimp only [PCProof.deg]
  have hfold : ∀ (L : List Nat) (init : Nat),
      init ≤ D → (∀ x ∈ L, x ≤ D) → L.foldl max init ≤ D := by
    intro L
    induction L with
    | nil => intro init hi _; exact hi
    | cons a rest ih =>
        intro init hi hall
        exact ih (max init a) (max_le hi (hall a List.mem_cons_self))
          (fun x hx => hall x (List.mem_cons_of_mem a hx))
  refine hfold _ 0 (Nat.zero_le D) fun d hd => ?_
  rcases List.mem_map.mp hd with ⟨q, hq, rfl⟩
  rw [hall_lines] at hq
  rcases List.mem_append.mp hq with hq2 | hq1
  · exact hd2 q hq2
  · rw [List.mem_singleton] at hq1; subst hq1; simp [polyDeg]

/-- Convert a real `ExactDegLe g d` witness (`BBCMWQuantumQueryPolyCore`) into an explicit
`MvPolynomial (Fin n) ℝ` of total degree `≤ d` matching `bitVal ℝ (g x)` on all Boolean inputs. -/
theorem exactDegLe_to_mvPoly {n d : Nat} {g : Assignment n → Bool}
    (hg : ExactDegLe g d) :
    ∃ P : MvPolynomial (Fin n) ℝ,
      polyDeg P ≤ d ∧
      ∀ x : Assignment n, MvPolynomial.eval (boolAssign ℝ x) P = bitVal ℝ (g x) := by
  obtain ⟨c, hc, hrep⟩ := hg
  dsimp only at hrep
  let monoPoly : Finset (Fin n) → MvPolynomial (Fin n) ℝ :=
    fun S => ∏ i ∈ S, MvPolynomial.X i
  have hmono_deg : ∀ S : Finset (Fin n), polyDeg (monoPoly S) ≤ S.card := by
    intro S
    classical
    induction S using Finset.induction with
    | empty => simp [monoPoly, polyDeg]
    | @insert a U ha ih =>
        rw [Finset.card_insert_of_notMem ha]
        have hstep : monoPoly (insert a U) = MvPolynomial.X a * monoPoly U := by
          dsimp only [monoPoly]; exact Finset.prod_insert ha
        rw [hstep]
        exact (polyDeg_mul_le _ _).trans (by have := polyDeg_X_le (R := ℝ) a; omega)
  have hmono_eval : ∀ (S : Finset (Fin n)) (x : Assignment n),
      MvPolynomial.eval (boolAssign ℝ x) (monoPoly S) = mono ℝ S x := by
    intro S x
    dsimp only [monoPoly, mono]
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [boolAssign, bitVal]
  let P : MvPolynomial (Fin n) ℝ :=
    ∑ S : Finset (Fin n), MvPolynomial.C (c S) * monoPoly S
  refine ⟨P, ?_, ?_⟩
  · refine polyDeg_sum_le _ _ fun S _ => ?_
    by_cases hS : d < S.card
    · rw [hc S hS, map_zero, zero_mul]; simp [polyDeg]
    · exact (polyDeg_mul_le _ _).trans
        (by
          have hC : polyDeg (MvPolynomial.C (c S) : MvPolynomial (Fin n) ℝ) = 0 := by
            simp [polyDeg]
          have hm := hmono_deg S
          omega)
  · intro x
    dsimp only [P]
    rw [map_sum, hrep x]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [map_mul, MvPolynomial.eval_C, hmono_eval]

/-- **GIP '21 Lemma 12 (Forward Direction, `[GIP21-E2]`):**
Let `C : CNF n` have clause width `≤ k`, and let `f : Assignment n → Fin C.length` solve
`S_C` (`∀ x, (C[f x]).eval x = false`). If each coordinate indicator `f_i(x) = [f x = i]` is
represented over a commutative ring `R` by a polynomial `P_i` of degree `≤ d`, then `C` has an
`AlgNSRefutation R (C.map (clausePoly R))` of total degree `≤ d + k` (and hence, when `R` is
nontrivial, a `PCProof R` of degree `≤ d + k`). -/
theorem lemma12_forward_cnf {R : Type} [CommRing R] {n k d : Nat}
    (C : CNF n) (hk : ∀ c ∈ C, c.length ≤ k)
    (f : Assignment n → Fin C.length) (hf : ∀ x, (C[(f x).val]).eval x = false)
    (P : Fin C.length → MvPolynomial (Fin n) R)
    (hPdeg : ∀ i, polyDeg (P i) ≤ d)
    (hPeval : ∀ i x, MvPolynomial.eval (boolAssign R x) (P i) = if f x = i then 1 else 0) :
    ∃ π : AlgNSRefutation R (C.map (clausePoly R)), π.deg ≤ d + k := by
  let axioms := C.map (clausePoly R)
  let S : MvPolynomial (Fin n) R :=
    ∑ i : Fin C.length, P i * clausePoly R C[i.val]
  have hS_eval : ∀ x : Assignment n, MvPolynomial.eval (boolAssign R x) S = 1 := by
    intro x
    dsimp only [S]
    rw [map_sum]
    rw [Finset.sum_eq_single (f x)]
    · rw [map_mul, hPeval (f x) x, eval_clausePoly, hf x]
      simp
    · intro i _ hne
      rw [map_mul, hPeval i x]
      simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_univ (f x)) hnot
  have hS_deg : polyDeg S ≤ d + k := by
    refine polyDeg_sum_le _ _ fun i _ => ?_
    exact (polyDeg_mul_le _ _).trans
      (Nat.add_le_add (hPdeg i) ((polyDeg_clausePoly_le _).trans (hk _ (List.getElem_mem i.isLt))))
  have h1S_deg : polyDeg (1 - S) ≤ d + k :=
    (polyDeg_sub_le (1 : MvPolynomial (Fin n) R) S).trans
      (max_le (by simp [polyDeg]) hS_deg)
  obtain ⟨q, hq_eq, hq_deg⟩ := sub_mlPoly_eq_sum_bool_deg (1 - S)
  have hml0 : mlPoly (1 - S) = 0 :=
    mlPoly_eq_zero_of_eval_zero (1 - S) fun x => by
      simp only [map_sub, map_one, hS_eval x, sub_self]
  rw [hml0, sub_zero] at hq_eq
  let axP : List (MvPolynomial (Fin n) R) := (List.finRange C.length).map P
  have haxLen : axP.length = axioms.length := by simp [axP, axioms]
  have hsum_eq : (∑ j : Fin axioms.length,
      (axP[j.val]'(by rw [haxLen]; exact j.isLt)) * axioms[j.val]) = S := by
    dsimp only [S]
    refine Finset.sum_bij
      (fun (j : Fin axioms.length) _ =>
        (⟨j.val, Nat.lt_of_lt_of_eq j.isLt (List.length_map _)⟩ : Fin C.length))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun i _ => ⟨⟨i.val, by rw [List.length_map]; exact i.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun j _ => by simp [axP, axioms])
  refine ⟨⟨axP, haxLen, q, by rw [hsum_eq, ← hq_eq]; ring⟩, ?_⟩
  dsimp only [AlgNSRefutation.deg]
  refine max_le (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun i _ => ?_)
  · split_ifs
    · exact Nat.zero_le _
    · have hjC : j.val < C.length := by simpa [axioms] using j.isLt
      have hp_eq : axP[j.val]'(by rw [haxLen]; exact j.isLt) = P ⟨j.val, hjC⟩ := by simp [axP]
      have ha_eq : axioms[j.val] = clausePoly R C[j.val] := by simp [axioms]
      rw [hp_eq, ha_eq]
      exact Nat.add_le_add (hPdeg ⟨j.val, hjC⟩)
        ((polyDeg_clausePoly_le _).trans (hk _ (List.getElem_mem hjC)))
  · split_ifs with h0
    · exact Nat.zero_le _
    · rcases hq_deg i with hqi0 | hqd
      · exact absurd hqi0 h0
      · exact hqd.trans h1S_deg

/-- Exact evaluation of the sum of `clausePoly R c` over `c ∈ parityClausesAux vs target`:
evaluates to `1` on Boolean assignment `x` iff `xorList x vs ≠ target`, and `0` otherwise. -/
theorem sum_clausePoly_parityClausesAux_eval {R : Type} [CommRing R] {n : Nat}
    (vs : List (Fin n)) (target : Bool) (x : Assignment n) :
    MvPolynomial.eval (boolAssign R x)
      ((parityClausesAux vs target).map (clausePoly R)).sum =
      if xorList x vs ≠ target then 1 else 0 := by
  induction vs generalizing target with
  | nil =>
      cases target <;> simp [parityClausesAux, clausePoly, xorList]
  | cons v vs ih =>
      simp only [parityClausesAux, List.map_append, List.sum_append, map_add, List.map_map]
      have hmap_cons : ∀ (lt : Lit n) (cs : CNF n),
          (cs.map (clausePoly R ∘ fun c => lt :: c)).sum =
            litPoly R lt * (cs.map (clausePoly R)).sum := by
        intro lt cs
        induction cs with
        | nil => simp
        | cons c rest ihc =>
            simp only [List.map_cons, Function.comp_apply, List.sum_cons, ihc]
            have hcp : clausePoly R (lt :: c) = litPoly R lt * clausePoly R c := by
              simp [clausePoly]
            rw [hcp, mul_add]
      rw [hmap_cons ⟨v, false⟩, hmap_cons ⟨v, true⟩, map_mul, map_mul, ih (!target), ih target]
      have hltF : MvPolynomial.eval (boolAssign R x) (litPoly R ⟨v, false⟩) =
          if x v then 1 else 0 := by
        simp [litPoly, boolAssign]
      have hltT : MvPolynomial.eval (boolAssign R x) (litPoly R ⟨v, true⟩) =
          if x v then 0 else 1 := by
        simp only [litPoly, ↓reduceIte, map_sub, map_one, MvPolynomial.eval_X, boolAssign]
        cases x v <;> simp
      rw [hltF, hltT]
      dsimp only [xorList]
      have hstep_b : ∀ (a b c : Bool),
          (if a = true then (1 : R) else 0) * (if b ≠ !c then 1 else 0) +
            (if a = true then 0 else 1) * (if b ≠ c then 1 else 0) =
            if xor a b ≠ c then 1 else 0 := by
        intro a b c; cases a <;> cases b <;> cases c <;> simp
      exact hstep_b (x v) (xorList x vs) target

/-- **Row-Indexed `k`-XOR `Lemma 12` Forward (`lemma12_forward_f2Xor`):**
If `f : Assignment n → Fin m` solves `xorSearchRel M b` (`HasBoundedRowWeight M W`) and each
indicator `decide (f x = i)` has real `ExactDegLe · d`, then `f2LinearSystemCNF M b` has a
`PCProof ℝ` of degree `≤ d + W`. -/
theorem lemma12_forward_f2Xor {m n W d : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (hwt : ∀ i : Fin m, (rowSupport M i).length ≤ W)
    (f : Assignment n → Fin m) (hf : ∀ x, f2Dot (M (f x)) x ≠ b (f x))
    (hdeg : ∀ i : Fin m, ExactDegLe (fun x => decide (f x = i)) d) :
    ∃ π : PCProof ℝ ((f2LinearSystemCNF M b).map (clausePoly ℝ)), π.deg ≤ d + W := by
  classical
  choose P hPdeg hPeval using fun i : Fin m => exactDegLe_to_mvPoly (hdeg i)
  let cnf := f2LinearSystemCNF M b
  let axioms := cnf.map (clausePoly ℝ)
  -- For each row `i`, assign multiplier `P i` to every clause in `parityClausesAux (rowSupport M i) (b i)`.
  let axP : List (MvPolynomial (Fin n) ℝ) :=
    (List.finRange m).flatMap fun i =>
      (parityClausesAux (rowSupport M i) (b i)).map fun _ => P i
  have haxLen : axP.length = axioms.length := by
    dsimp only [axP, axioms, cnf, f2LinearSystemCNF]
    rw [List.length_map]
    have haux : ∀ L : List (Fin m),
        (L.flatMap fun i => (parityClausesAux (rowSupport M i) (b i)).map fun _ => P i).length =
          (L.flatMap fun i => parityClausesAux (rowSupport M i) (b i)).length := by
      intro L
      induction L with
      | nil => rfl
      | cons i rest ih => simp
    exact haux (List.finRange m)
  let S : MvPolynomial (Fin n) ℝ :=
    ∑ j : Fin axioms.length,
      (axP[j.val]'(by rw [haxLen]; exact j.isLt)) * axioms[j.val]
  have hS_eq : S = ∑ i : Fin m,
      P i * ((parityClausesAux (rowSupport M i) (b i)).map (clausePoly ℝ)).sum := by
    have hzip : ∀ (L : List (Fin m)),
        ((L.flatMap fun i => (parityClausesAux (rowSupport M i) (b i)).map fun _ => P i).zipWith
          (· * ·)
          ((L.flatMap fun i => parityClausesAux (rowSupport M i) (b i)).map (clausePoly ℝ))).sum =
          (L.map fun i => P i * ((parityClausesAux (rowSupport M i) (b i)).map (clausePoly ℝ)).sum).sum := by
      intro L
      induction L with
      | nil => simp
      | cons i rest ih =>
          simp only [List.flatMap_cons, List.map_append, List.map_cons, List.sum_cons]
          have hlen_i : ((parityClausesAux (rowSupport M i) (b i)).map fun _ => P i).length =
              ((parityClausesAux (rowSupport M i) (b i)).map (clausePoly ℝ)).length := by simp
          rw [List.zipWith_append (h := hlen_i), List.sum_append, ih]
          congr 1
          have hmul_row : ∀ cs : CNF n,
              ((cs.map fun _ => P i).zipWith (· * ·) (cs.map (clausePoly ℝ))).sum =
                P i * (cs.map (clausePoly ℝ)).sum := by
            intro cs
            induction cs with
            | nil => simp
            | cons c cs' ihc =>
                rw [List.map_cons, List.map_cons, List.zipWith_cons_cons, List.sum_cons,
                  List.sum_cons, ihc, mul_add]
          exact hmul_row _
    have hS_zip : S = (axP.zipWith (· * ·) axioms).sum := by
      dsimp only [S]
      have hlen_z : (axP.zipWith (· * ·) axioms).length = axioms.length := by
        rw [List.length_zipWith, haxLen, min_self]
      rw [← Fin.sum_univ_getElem (l := axP.zipWith (· * ·) axioms)]
      refine Finset.sum_bij
        (fun (j : Fin axioms.length) _ =>
          (⟨j.val, by rw [hlen_z]; exact j.isLt⟩ : Fin (axP.zipWith (· * ·) axioms).length))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j _ => ⟨⟨j.val, by rw [← hlen_z]; exact j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ => by simp)
    rw [hS_zip]
    dsimp only [axP, axioms, cnf, f2LinearSystemCNF]
    rw [hzip (List.finRange m), Fin.sum_univ_def]
  have hS_eval : ∀ x : Assignment n, MvPolynomial.eval (boolAssign ℝ x) S = 1 := by
    intro x
    rw [hS_eq, map_sum, Finset.sum_eq_single (f x)]
    · rw [map_mul, hPeval (f x) x, sum_clausePoly_parityClausesAux_eval,
        xorList_rowSupport_eq_f2Dot]
      simp [bitVal, hf x]
    · intro i _ hne
      rw [map_mul, hPeval i x]
      simp [bitVal, Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_univ (f x)) hnot
  have hclause_len : ∀ c ∈ cnf, c.length ≤ W := by
    intro c hc
    rcases List.mem_flatMap.mp hc with ⟨i, _, hci⟩
    have hlen_aux : ∀ (vs : List (Fin n)) (rhs : Bool),
        ∀ cl ∈ parityClausesAux vs rhs, cl.length ≤ vs.length := by
      intro vs
      induction vs with
      | nil =>
          intro rhs cl hcl
          cases rhs
          · cases hcl
          · simp only [parityClausesAux, ↓reduceIte, List.mem_singleton] at hcl
            subst hcl; exact Nat.le_refl 0
      | cons v vs ih =>
          intro rhs cl hcl
          simp only [parityClausesAux, List.mem_append, List.mem_map] at hcl
          rcases hcl with ⟨c0, hc0, rfl⟩ | ⟨c0, hc0, rfl⟩
          · exact Nat.succ_le_succ (ih (!rhs) c0 hc0)
          · exact Nat.succ_le_succ (ih rhs c0 hc0)
    exact (hlen_aux _ _ c hci).trans (hwt i)
  have haxP_deg : ∀ p ∈ axP, polyDeg p ≤ d := by
    intro p hp
    rcases List.mem_flatMap.mp hp with ⟨i, _, hpi⟩
    rcases List.mem_map.mp hpi with ⟨_, _, rfl⟩
    exact hPdeg i
  have hS_deg : polyDeg S ≤ d + W := by
    refine polyDeg_sum_le _ _ fun j _ => ?_
    have hj1 : polyDeg (axP[j.val]'(by rw [haxLen]; exact j.isLt)) ≤ d :=
      haxP_deg _ (List.getElem_mem _)
    have hj2 : polyDeg axioms[j.val] ≤ W := by
      have hm : axioms[j.val] ∈ axioms := List.getElem_mem j.isLt
      rcases List.mem_map.mp hm with ⟨c, hc, heq⟩
      rw [← heq]
      exact (polyDeg_clausePoly_le c).trans (hclause_len c hc)
    exact (polyDeg_mul_le _ _).trans (Nat.add_le_add hj1 hj2)
  have h1S_deg : polyDeg (1 - S) ≤ d + W :=
    (polyDeg_sub_le (1 : MvPolynomial (Fin n) ℝ) S).trans (max_le (by simp [polyDeg]) hS_deg)
  obtain ⟨q, hq_eq, hq_deg⟩ := sub_mlPoly_eq_sum_bool_deg (1 - S)
  have hml0 : mlPoly (1 - S) = 0 :=
    mlPoly_eq_zero_of_eval_zero (1 - S) fun x => by
      simp only [map_sub, map_one, hS_eval x, sub_self]
  rw [hml0, sub_zero] at hq_eq
  let ns : AlgNSRefutation ℝ axioms :=
    ⟨axP, haxLen, q, by change S + _ = 1; rw [← hq_eq]; ring⟩
  have hns_deg : ns.deg ≤ d + W := by
    dsimp only [AlgNSRefutation.deg, ns]
    refine max_le (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun i _ => ?_)
    · split_ifs
      · exact Nat.zero_le _
      · have hj1 := haxP_deg _ (List.getElem_mem (by rw [haxLen]; exact j.isLt))
        have hm : axioms[j.val] ∈ axioms := List.getElem_mem j.isLt
        rcases List.mem_map.mp hm with ⟨c, hc, heq⟩
        rw [← heq]
        exact Nat.add_le_add hj1 ((polyDeg_clausePoly_le c).trans (hclause_len c hc))
    · split_ifs with h0
      · exact Nat.zero_le _
      · rcases hq_deg i with hqi0 | hqd
        · exact absurd hqi0 h0
        · exact hqd.trans h1S_deg
  obtain ⟨π', hπ'⟩ := algNS_to_pc_deg_le ns
  exact ⟨π', hπ'.trans hns_deg⟩

/-- Helper: finite-product telescoping identity `1 - ∏_{a < t} (1 - E a)` written as a linear
combination `∑_{a < t} (∏_{b < a} (1 - E b)) * E a` (lies in the ideal generated by `{E a}`!). -/
private theorem one_sub_prod_one_sub {R : Type} [CommRing R] :
    ∀ {t : Nat} (E : Fin t → R),
      1 - ∏ a : Fin t, (1 - E a) =
        ∑ a : Fin t, (∏ b : Fin t, if b.val < a.val then 1 - E b else 1) * E a
  | 0, _ => by simp
  | t + 1, E => by
      rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
      have ih := one_sub_prod_one_sub (fun a : Fin t => E a.castSucc)
      have hlast : (∏ b : Fin (t + 1), if b.val < (Fin.last t).val then 1 - E b else 1) =
          ∏ b : Fin t, (1 - E b.castSucc) := by
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, mul_one]
        exact Finset.prod_congr rfl fun b _ => by simp [b.isLt]
      have hcast : (∑ a : Fin t,
          (∏ b : Fin (t + 1), if b.val < a.castSucc.val then 1 - E b else 1) * E a.castSucc) =
          ∑ a : Fin t, (∏ b : Fin t, if b.val < a.val then 1 - E b.castSucc else 1) *
            E a.castSucc := by
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        rw [Fin.prod_univ_castSucc]
        have hnot : ¬ (Fin.last t).val < a.castSucc.val := by
          simp only [Fin.val_last, Fin.val_castSucc]; omega
        simp only [hnot, ↓reduceIte, mul_one]
        rfl
      rw [hlast, hcast, ← ih]
      ring

/-- **`t`-Tuple Disjunction `Lemma 12` Forward (`lemma12_forward_f2Xor_tuples`):**
Given `M : F2Matrix m n` of row weight `≤ W`, `b : Fin m → Bool`, and `q` tuples of `t` rows
`tuples : Fin q → Fin t → Fin m`, if `h : Assignment n → Fin q` always selects a tuple containing
at least one row falsified by `x` and every indicator `decide (h x = u)` has real
`ExactDegLe · d`, then `f2LinearSystemCNF M b` has a `PCProof ℝ` of degree `≤ d + t * W`. -/
theorem lemma12_forward_f2Xor_tuples {m n W q t d : Nat}
    (M : F2Matrix m n) (b : Fin m → Bool)
    (hwt : ∀ i : Fin m, (rowSupport M i).length ≤ W)
    (tuples : Fin q → Fin t → Fin m)
    (h : Assignment n → Fin q)
    (hh : ∀ x, ∃ a : Fin t, f2Dot (M (tuples (h x) a)) x ≠ b (tuples (h x) a))
    (hdeg : ∀ u : Fin q, ExactDegLe (fun x => decide (h x = u)) d) :
    ∃ π : PCProof ℝ ((f2LinearSystemCNF M b).map (clausePoly ℝ)), π.deg ≤ d + t * W := by
  classical
  choose P hPdeg hPeval using fun u : Fin q => exactDegLe_to_mvPoly (hdeg u)
  let rowPoly : Fin m → MvPolynomial (Fin n) ℝ := fun i =>
    ((parityClausesAux (rowSupport M i) (b i)).map (clausePoly ℝ)).sum
  have hrow_deg : ∀ i : Fin m, polyDeg (rowPoly i) ≤ W := by
    intro i
    dsimp only [rowPoly]
    have hlen_aux : ∀ (vs : List (Fin n)) (rhs : Bool),
        ∀ cl ∈ parityClausesAux vs rhs, cl.length ≤ vs.length := by
      intro vs
      induction vs with
      | nil =>
          intro rhs cl hcl
          cases rhs
          · cases hcl
          · simp only [parityClausesAux, ↓reduceIte, List.mem_singleton] at hcl
            subst hcl; exact Nat.le_refl 0
      | cons v vs ih =>
          intro rhs cl hcl
          simp only [parityClausesAux, List.mem_append, List.mem_map] at hcl
          rcases hcl with ⟨c0, hc0, rfl⟩ | ⟨c0, hc0, rfl⟩
          · exact Nat.succ_le_succ (ih (!rhs) c0 hc0)
          · exact Nat.succ_le_succ (ih rhs c0 hc0)
    have hlist_deg : ∀ (L : List (MvPolynomial (Fin n) ℝ)),
        (∀ p ∈ L, polyDeg p ≤ W) → polyDeg L.sum ≤ W := by
      intro L
      induction L with
      | nil => intro _; simp [polyDeg]
      | cons p rest ih =>
          intro hL
          simp only [List.sum_cons]
          exact (polyDeg_add_le _ _).trans
            (max_le (hL p List.mem_cons_self)
              (ih fun q hq => hL q (List.mem_cons_of_mem p hq)))
    refine hlist_deg _ fun p hp => ?_
    rcases List.mem_map.mp hp with ⟨cl, hcl, rfl⟩
    exact (polyDeg_clausePoly_le cl).trans ((hlen_aux _ _ cl hcl).trans (hwt i))
  have hrow_eval : ∀ (i : Fin m) (x : Assignment n),
      MvPolynomial.eval (boolAssign ℝ x) (rowPoly i) =
        if f2Dot (M i) x ≠ b i then 1 else 0 := fun i x => by
    dsimp only [rowPoly]
    rw [sum_clausePoly_parityClausesAux_eval, xorList_rowSupport_eq_f2Dot]
  -- Multiplier for row `i` gathered across all tuples `u` and positions `a` with `tuples u a = i`.
  let prefixProd : Fin q → Fin t → MvPolynomial (Fin n) ℝ := fun u a =>
    ∏ bIdx : Fin t, if bIdx.val < a.val then 1 - rowPoly (tuples u bIdx) else 1
  have hprefix_deg : ∀ u a, polyDeg (prefixProd u a) ≤ (t - 1) * W := by
    intro u a
    dsimp only [prefixProd]
    have hprod_deg : ∀ (s : Finset (Fin t)),
        polyDeg (∏ bIdx ∈ s, if bIdx.val < a.val then 1 - rowPoly (tuples u bIdx) else 1) ≤
          (s.filter fun bIdx => bIdx.val < a.val).card * W := by
      intro s
      induction s using Finset.induction with
      | empty => simp [polyDeg]
      | @insert x s' hx ih =>
          rw [Finset.prod_insert hx, Finset.filter_insert]
          split_ifs with hlt
          · rw [Finset.card_insert_of_notMem (by simp [hx]), Nat.succ_mul]
            have h1 : polyDeg (1 - rowPoly (tuples u x)) ≤ W :=
              (polyDeg_sub_le (1 : MvPolynomial (Fin n) ℝ) _).trans
                (max_le (by simp [polyDeg]) (hrow_deg _))
            exact (polyDeg_mul_le _ _).trans (by omega)
          · rw [one_mul]; exact ih
    refine (hprod_deg Finset.univ).trans (Nat.mul_le_mul_right W ?_)
    have hsub : (Finset.univ.filter fun bIdx : Fin t => bIdx.val < a.val) ⊆
        Finset.univ.erase a := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
      intro heq; subst heq
      exact lt_irrefl _ (Finset.mem_filter.mp hx).2
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  let rowMult : Fin m → MvPolynomial (Fin n) ℝ := fun i =>
    ∑ u : Fin q, ∑ a : Fin t, if tuples u a = i then P u * prefixProd u a else 0
  have hrowMult_deg : ∀ i : Fin m, polyDeg (rowMult i) ≤ d + (t - 1) * W := by
    intro i
    refine polyDeg_sum_le _ _ fun u _ => polyDeg_sum_le _ _ fun a _ => ?_
    split_ifs
    · exact (polyDeg_mul_le _ _).trans (Nat.add_le_add (hPdeg u) (hprefix_deg u a))
    · simp [polyDeg]
  have hsum_ident : (∑ i : Fin m, rowMult i * rowPoly i) =
      ∑ u : Fin q, P u * (1 - ∏ a : Fin t, (1 - rowPoly (tuples u a))) := by
    dsimp only [rowMult]
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    have hinner : (∑ a : Fin t, ∑ i : Fin m,
        if tuples u a = i then P u * prefixProd u a * rowPoly i else 0) =
        ∑ a : Fin t, P u * (prefixProd u a * rowPoly (tuples u a)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_ite_eq Finset.univ (tuples u a)]
      simp [mul_assoc]
    rw [hinner, ← Finset.mul_sum, one_sub_prod_one_sub]
  -- Assemble `AlgNSRefutation` over `f2LinearSystemCNF M b`.
  let cnf := f2LinearSystemCNF M b
  let axioms := cnf.map (clausePoly ℝ)
  let axP : List (MvPolynomial (Fin n) ℝ) :=
    (List.finRange m).flatMap fun i =>
      (parityClausesAux (rowSupport M i) (b i)).map fun _ => rowMult i
  have haxLen : axP.length = axioms.length := by
    dsimp only [axP, axioms, cnf, f2LinearSystemCNF]
    rw [List.length_map]
    have haux : ∀ L : List (Fin m),
        (L.flatMap fun i =>
          (parityClausesAux (rowSupport M i) (b i)).map fun _ => rowMult i).length =
          (L.flatMap fun i => parityClausesAux (rowSupport M i) (b i)).length := by
      intro L
      induction L with
      | nil => rfl
      | cons i rest ih => simp
    exact haux (List.finRange m)
  let S : MvPolynomial (Fin n) ℝ :=
    ∑ j : Fin axioms.length,
      (axP[j.val]'(by rw [haxLen]; exact j.isLt)) * axioms[j.val]
  have hS_eq : S = ∑ i : Fin m, rowMult i * rowPoly i := by
    have hzip : ∀ (L : List (Fin m)),
        ((L.flatMap fun i =>
          (parityClausesAux (rowSupport M i) (b i)).map fun _ => rowMult i).zipWith
          (· * ·)
          ((L.flatMap fun i => parityClausesAux (rowSupport M i) (b i)).map (clausePoly ℝ))).sum =
          (L.map fun i => rowMult i * rowPoly i).sum := by
      intro L
      induction L with
      | nil => simp
      | cons i rest ih =>
          simp only [List.flatMap_cons, List.map_append, List.map_cons, List.sum_cons]
          have hlen_i : ((parityClausesAux (rowSupport M i) (b i)).map fun _ => rowMult i).length =
              ((parityClausesAux (rowSupport M i) (b i)).map (clausePoly ℝ)).length := by simp
          rw [List.zipWith_append (h := hlen_i), List.sum_append, ih]
          congr 1
          have hmul_row : ∀ cs : CNF n,
              ((cs.map fun _ => rowMult i).zipWith (· * ·) (cs.map (clausePoly ℝ))).sum =
                rowMult i * (cs.map (clausePoly ℝ)).sum := by
            intro cs
            induction cs with
            | nil => simp
            | cons c cs' ihc =>
                rw [List.map_cons, List.map_cons, List.zipWith_cons_cons, List.sum_cons,
                  List.sum_cons, ihc, mul_add]
          exact hmul_row _
    have hS_zip : S = (axP.zipWith (· * ·) axioms).sum := by
      dsimp only [S]
      have hlen_z : (axP.zipWith (· * ·) axioms).length = axioms.length := by
        rw [List.length_zipWith, haxLen, min_self]
      rw [← Fin.sum_univ_getElem (l := axP.zipWith (· * ·) axioms)]
      refine Finset.sum_bij
        (fun (j : Fin axioms.length) _ =>
          (⟨j.val, by rw [hlen_z]; exact j.isLt⟩ : Fin (axP.zipWith (· * ·) axioms).length))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j _ => ⟨⟨j.val, by rw [← hlen_z]; exact j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ => by simp)
    rw [hS_zip]
    dsimp only [axP, axioms, cnf, f2LinearSystemCNF]
    rw [hzip (List.finRange m), Fin.sum_univ_def]
  have hS_eval : ∀ x : Assignment n, MvPolynomial.eval (boolAssign ℝ x) S = 1 := by
    intro x
    rw [hS_eq, hsum_ident, map_sum, Finset.sum_eq_single (h x)]
    · rw [map_mul, hPeval (h x) x, map_sub, map_one, map_prod]
      obtain ⟨a₀, ha₀⟩ := hh x
      have hprod0 : (∏ a : Fin t,
          MvPolynomial.eval (boolAssign ℝ x) (1 - rowPoly (tuples (h x) a))) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ a₀) ?_
        rw [map_sub, map_one, hrow_eval]
        simp [ha₀]
      rw [hprod0]
      simp [bitVal]
    · intro u _ hne
      rw [map_mul, hPeval u x]
      simp [bitVal, Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_univ (h x)) hnot
  have ht_pos : 1 ≤ t := by
    obtain ⟨a₀, _⟩ := hh (fun _ => false)
    exact Nat.pos_of_ne_zero (by intro ht0; subst ht0; exact Fin.elim0 a₀)
  have hbound : d + (t - 1) * W + W = d + t * W := by
    have : (t - 1) * W + W = t * W := by
      conv_rhs => rw [show t = (t - 1) + 1 by omega, Nat.add_one_mul]
    omega
  have hclause_len : ∀ c ∈ cnf, c.length ≤ W := by
    intro c hc
    rcases List.mem_flatMap.mp hc with ⟨i, _, hci⟩
    have hlen_aux : ∀ (vs : List (Fin n)) (rhs : Bool),
        ∀ cl ∈ parityClausesAux vs rhs, cl.length ≤ vs.length := by
      intro vs
      induction vs with
      | nil =>
          intro rhs cl hcl
          cases rhs
          · cases hcl
          · simp only [parityClausesAux, ↓reduceIte, List.mem_singleton] at hcl
            subst hcl; exact Nat.le_refl 0
      | cons v vs ih =>
          intro rhs cl hcl
          simp only [parityClausesAux, List.mem_append, List.mem_map] at hcl
          rcases hcl with ⟨c0, hc0, rfl⟩ | ⟨c0, hc0, rfl⟩
          · exact Nat.succ_le_succ (ih (!rhs) c0 hc0)
          · exact Nat.succ_le_succ (ih rhs c0 hc0)
    exact (hlen_aux _ _ c hci).trans (hwt i)
  have haxP_deg : ∀ p ∈ axP, polyDeg p ≤ d + (t - 1) * W := by
    intro p hp
    rcases List.mem_flatMap.mp hp with ⟨i, _, hpi⟩
    rcases List.mem_map.mp hpi with ⟨_, _, rfl⟩
    exact hrowMult_deg i
  have hS_deg : polyDeg S ≤ d + t * W := by
    rw [← hbound]
    refine polyDeg_sum_le _ _ fun j _ => ?_
    have hj1 := haxP_deg _ (List.getElem_mem (by rw [haxLen]; exact j.isLt))
    have hm : axioms[j.val] ∈ axioms := List.getElem_mem j.isLt
    rcases List.mem_map.mp hm with ⟨c, hc, heq⟩
    rw [← heq]
    exact (polyDeg_mul_le _ _).trans
      (Nat.add_le_add hj1 ((polyDeg_clausePoly_le c).trans (hclause_len c hc)))
  have h1S_deg : polyDeg (1 - S) ≤ d + t * W :=
    (polyDeg_sub_le (1 : MvPolynomial (Fin n) ℝ) S).trans (max_le (by simp [polyDeg]) hS_deg)
  obtain ⟨qB, hq_eq, hq_deg⟩ := sub_mlPoly_eq_sum_bool_deg (1 - S)
  have hml0 : mlPoly (1 - S) = 0 :=
    mlPoly_eq_zero_of_eval_zero (1 - S) fun x => by
      simp only [map_sub, map_one, hS_eval x, sub_self]
  rw [hml0, sub_zero] at hq_eq
  let ns : AlgNSRefutation ℝ axioms :=
    ⟨axP, haxLen, qB, by change S + _ = 1; rw [← hq_eq]; ring⟩
  have hns_deg : ns.deg ≤ d + t * W := by
    dsimp only [AlgNSRefutation.deg, ns]
    refine max_le (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun i _ => ?_)
    · split_ifs
      · exact Nat.zero_le _
      · rw [← hbound]
        have hj1 := haxP_deg _ (List.getElem_mem (by rw [haxLen]; exact j.isLt))
        have hm : axioms[j.val] ∈ axioms := List.getElem_mem j.isLt
        rcases List.mem_map.mp hm with ⟨c, hc, heq⟩
        rw [← heq]
        exact Nat.add_le_add hj1 ((polyDeg_clausePoly_le c).trans (hclause_len c hc))
    · split_ifs with h0
      · exact Nat.zero_le _
      · rcases hq_deg i with hqi0 | hqd
        · exact absurd hqi0 h0
        · exact hqd.trans h1S_deg
  obtain ⟨π', hπ'⟩ := algNS_to_pc_deg_le ns
  exact ⟨π', hπ'.trans hns_deg⟩

/-- Helper: each axiom-multiplier product in an `AlgNSRefutation` has total degree `≤ π.deg`. -/
private theorem algNS_deg_ge_axTerm {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : AlgNSRefutation R axioms)
    (j : Fin axioms.length) :
    polyDeg ((π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axioms[j.val]) ≤ π.deg := by
  classical
  let pj := π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
  by_cases h0 : pj = 0 ∨ axioms[j.val] = 0
  · rcases h0 with hp0 | ha0
    · change polyDeg (pj * axioms[j.val]) ≤ π.deg
      rw [hp0, zero_mul]; simp [polyDeg]
    · change polyDeg (pj * axioms[j.val]) ≤ π.deg
      rw [ha0, mul_zero]; simp [polyDeg]
  · have hle : (if pj = 0 ∨ axioms[j.val] = 0 then 0 else polyDeg pj + polyDeg axioms[j.val]) ≤
        π.deg := by
      dsimp only [AlgNSRefutation.deg]
      refine le_trans ?_ (le_max_left _ _)
      exact Finset.le_sup (f := fun k : Fin axioms.length =>
        let p := π.axPolys[k.val]'(by rw [π.axLen]; exact k.isLt)
        if p = 0 ∨ axioms[k.val] = 0 then 0 else polyDeg p + polyDeg axioms[k.val])
        (Finset.mem_univ j)
    have hval : (if pj = 0 ∨ axioms[j.val] = 0 then 0 else polyDeg pj + polyDeg axioms[j.val]) =
        polyDeg pj + polyDeg axioms[j.val] := by
      split_ifs with h
      · exact absurd h h0
      · rfl
    rw [hval] at hle
    exact (polyDeg_mul_le pj axioms[j.val]).trans hle

/-- **GIP '21 Lemma 12 (`𝔽₂` Binary-Search Converse, `[GIP21-E2]`):**
Given an unsatisfiable CNF `C` with `m = C.length ≥ 1` clauses and an `𝔽₂` Nullstellensatz
refutation `π : AlgNSRefutation (ZMod 2) (C.map (clausePoly (ZMod 2)))`, bit-prefix binary search
produces a total solver `f : Assignment n → Fin C.length` for `S_C` (`(C[f x]).eval x = false`)
whose indicator functions `decide (f x = i)` are represented over `ZMod 2` by polynomials `F_i` of
total degree at most `π.deg * Nat.clog 2 C.length`. -/
theorem lemma12_converse_f2_binary_search {n : Nat} (C : CNF n)
    (π : AlgNSRefutation (ZMod 2) (C.map (clausePoly (ZMod 2)))) :
    ∃ (f : Assignment n → Fin C.length) (F : Fin C.length → MvPolynomial (Fin n) (ZMod 2)),
      (∀ x, (C[(f x).val]).eval x = false) ∧
      (∀ i, polyDeg (F i) ≤ π.deg * Nat.clog 2 C.length) ∧
      (∀ i x, MvPolynomial.eval (boolAssign (ZMod 2) x) (F i) = if f x = i then 1 else 0) := by
  let m := C.length
  let L := Nat.clog 2 m
  let axioms := C.map (clausePoly (ZMod 2))
  let t : Fin m → MvPolynomial (Fin n) (ZMod 2) := fun j =>
    let hj : j.val < axioms.length := by rw [List.length_map]; exact j.isLt
    (π.axPolys[j.val]'(by rw [π.axLen]; exact hj)) * clausePoly (ZMod 2) C[j.val]
  have ht_deg : ∀ j : Fin m, polyDeg (t j) ≤ π.deg := by
    intro j
    let jA : Fin axioms.length := ⟨j.val, by rw [List.length_map]; exact j.isLt⟩
    have h := algNS_deg_ge_axTerm π jA
    simpa [t, jA, axioms] using h
  have hsum_t_one : ∀ x : Assignment n,
      (∑ j : Fin m, MvPolynomial.eval (boolAssign (ZMod 2) x) (t j)) = 1 := by
    intro x
    have hev := congrArg (MvPolynomial.eval (boolAssign (ZMod 2) x)) π.sum_eq_one
    simp only [map_add, map_sum, map_mul, map_sub, map_pow, MvPolynomial.eval_X, map_one] at hev
    have hbool0 : (∑ i : Fin n, MvPolynomial.eval (boolAssign (ZMod 2) x) (π.boolPolys i) *
        (boolAssign (ZMod 2) x i ^ 2 - boolAssign (ZMod 2) x i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      dsimp only [boolAssign]
      cases x i <;> simp
    rw [hbool0, add_zero] at hev
    rw [← hev]
    refine Finset.sum_bij
      (fun (j : Fin m) _ => (⟨j.val, by rw [List.length_map]; exact j.isLt⟩ : Fin axioms.length))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun j _ => ⟨⟨j.val, Nat.lt_of_lt_of_eq j.isLt (List.length_map _)⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun j _ => by simp [t])
  -- Prefix-sum polynomial `S b p = ∑_{j.val / 2^(L - b) = p} t j`.
  let S : Nat → Nat → MvPolynomial (Fin n) (ZMod 2) := fun b p =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val / 2 ^ (L - b) = p), t j
  have hS_deg : ∀ b p, polyDeg (S b p) ≤ π.deg :=
    fun b p => polyDeg_sum_le _ _ fun j _ => ht_deg j
  have hS_split : ∀ (b : Nat) (hb : b < L) (p : Nat),
      S b p = S (b + 1) (2 * p) + S (b + 1) (2 * p + 1) := by
    intro b hb p
    dsimp only [S]
    have hdisj : Disjoint
        (Finset.univ.filter fun j : Fin m => j.val / 2 ^ (L - (b + 1)) = 2 * p)
        (Finset.univ.filter fun j : Fin m => j.val / 2 ^ (L - (b + 1)) = 2 * p + 1) := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
    rw [← Finset.sum_union hdisj]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    have hpow : 2 ^ (L - b) = 2 ^ (L - (b + 1)) * 2 := by
      have : L - b = (L - (b + 1)) + 1 := by omega
      rw [this, pow_succ]
    rw [hpow, ← Nat.div_div_eq_div_mul]
    omega
  have hS_zero : ∀ x : Assignment n, MvPolynomial.eval (boolAssign (ZMod 2) x) (S 0 0) = 1 := by
    intro x
    dsimp only [S]
    have hall : (Finset.univ.filter fun j : Fin m => j.val / 2 ^ (L - 0) = 0) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Nat.sub_zero]
      exact Nat.div_eq_of_lt (lt_of_lt_of_le j.isLt (Nat.le_pow_clog (by decide) m))
    rw [hall, map_sum, hsum_t_one x]
  -- Path polynomial for index `i : Fin m`: product over `b : Fin L`.
  let stepFactor : Fin m → Fin L → MvPolynomial (Fin n) (ZMod 2) := fun i b =>
    let p := i.val / 2 ^ (L - b.val)
    let bit := (i.val / 2 ^ (L - 1 - b.val)) % 2
    if bit = 0 then S (b.val + 1) (2 * p) else 1 + S (b.val + 1) (2 * p)
  let F : Fin m → MvPolynomial (Fin n) (ZMod 2) := fun i =>
    ∏ b : Fin L, stepFactor i b
  have hF_deg : ∀ i : Fin m, polyDeg (F i) ≤ π.deg * L := by
    intro i
    dsimp only [F]
    have hprod : ∀ (s : Finset (Fin L)),
        polyDeg (∏ b ∈ s, stepFactor i b) ≤ π.deg * s.card := by
      intro s
      classical
      induction s using Finset.induction with
      | empty => simp [polyDeg]
      | @insert a s' ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.mul_succ]
          have hsf : polyDeg (stepFactor i a) ≤ π.deg := by
            dsimp only [stepFactor]
            split_ifs
            · exact hS_deg _ _
            · exact (polyDeg_add_le (1 : MvPolynomial (Fin n) (ZMod 2)) _).trans
                (max_le (by simp [polyDeg]) (hS_deg _ _))
          exact (polyDeg_mul_le _ _).trans (by omega)
    simpa using hprod Finset.univ
  -- Recursive binary search prefix `walk x k` at depth `k ≤ L`.
  let walk : Assignment n → Nat → Nat := fun x k =>
    Nat.rec 0 (fun b p =>
      if MvPolynomial.eval (boolAssign (ZMod 2) x) (S (b + 1) (2 * p)) = 1
      then 2 * p else 2 * p + 1) k
  have hwalk_spec : ∀ (x : Assignment n) (k : Nat), k ≤ L →
      MvPolynomial.eval (boolAssign (ZMod 2) x) (S k (walk x k)) = 1 := by
    intro x k
    induction k with
    | zero => intro _; exact hS_zero x
    | succ b ih =>
        intro hb
        have hprev := ih (by omega)
        have hsp := congrArg (MvPolynomial.eval (boolAssign (ZMod 2) x))
          (hS_split b (by omega) (walk x b))
        rw [map_add, hprev] at hsp
        change MvPolynomial.eval (boolAssign (ZMod 2) x)
          (S (b + 1) (if MvPolynomial.eval (boolAssign (ZMod 2) x) (S (b + 1) (2 * walk x b)) = 1
            then 2 * walk x b else 2 * walk x b + 1)) = 1
        split_ifs with hleft
        · exact hleft
        · have hleft0 : MvPolynomial.eval (boolAssign (ZMod 2) x) (S (b + 1) (2 * walk x b)) = 0 := by
            generalize hv : MvPolynomial.eval (boolAssign (ZMod 2) x) (S (b + 1) (2 * walk x b)) = v at hleft ⊢
            fin_cases v
            · rfl
            · exact absurd rfl hleft
          rw [hleft0, zero_add] at hsp
          exact hsp.symm
  have hS_L_zero : ∀ p : Nat, m ≤ p → S L p = 0 := by
    intro p hp
    dsimp only [S]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hval := (Finset.mem_filter.mp hj).2
    simp only [Nat.sub_self, pow_zero, Nat.div_one] at hval
    omega
  have hS_L_single : ∀ i : Fin m, S L i.val = t i := by
    intro i
    dsimp only [S]
    refine Finset.sum_eq_single i ?_ ?_
    · intro j hj hne
      have hval := (Finset.mem_filter.mp hj).2
      simp only [Nat.sub_self, pow_zero, Nat.div_one] at hval
      exact absurd (Fin.ext hval) hne
    · intro hnot
      exfalso; apply hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp
  have hwalk_lt_m : ∀ x : Assignment n, walk x L < m := by
    intro x
    refine Classical.byContradiction fun hge => ?_
    have h1 := hwalk_spec x L (Nat.le_refl L)
    rw [hS_L_zero (walk x L) (Nat.le_of_not_lt hge), map_zero] at h1
    exact zero_ne_one h1
  let f : Assignment n → Fin m := fun x => ⟨walk x L, hwalk_lt_m x⟩
  have hwalk_prefix : ∀ (x : Assignment n) (k : Nat), k ≤ L →
      walk x k = walk x L / 2 ^ (L - k) := by
    intro x k hk
    suffices hstep : ∀ d : Nat, k + d ≤ L → walk x k = walk x (k + d) / 2 ^ d by
      have h := hstep (L - k) (by omega)
      have hkl : k + (L - k) = L := by omega
      rwa [hkl] at h
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
        intro hkd
        have hprev := ih (by omega)
        have hnext : walk x (k + (d + 1)) / 2 = walk x (k + d) := by
          change (if MvPolynomial.eval (boolAssign (ZMod 2) x) (S (k + d + 1) (2 * walk x (k + d))) = 1
            then 2 * walk x (k + d) else 2 * walk x (k + d) + 1) / 2 = walk x (k + d)
          split_ifs <;> omega
        rw [hprev, ← hnext, pow_succ', Nat.div_div_eq_div_mul]
  refine ⟨f, F, ?_, hF_deg, ?_⟩
  · intro x
    have h1 := hwalk_spec x L (Nat.le_refl L)
    have hsum_s : S L (walk x L) = t (f x) := hS_L_single (f x)
    rw [hsum_s] at h1
    dsimp only [t] at h1
    rw [map_mul, eval_clausePoly] at h1
    cases hce : (C[(f x).val]).eval x with
    | false => rfl
    | true =>
        simp [hce] at h1
  · intro i x
    dsimp only [F]
    rw [map_prod]
    by_cases hfi : f x = i
    · simp only [hfi, ↓reduceIte]
      refine Finset.prod_eq_one fun b _ => ?_
      have hp_eq : i.val / 2 ^ (L - b.val) = walk x b.val := by
        rw [← hfi]; exact (hwalk_prefix x b.val (le_of_lt b.isLt)).symm
      have hp_next : i.val / 2 ^ (L - (b.val + 1)) = walk x (b.val + 1) := by
        rw [← hfi]; exact (hwalk_prefix x (b.val + 1) b.isLt).symm
      have hsub_eq : L - 1 - b.val = L - (b.val + 1) := by omega
      dsimp only [stepFactor]
      rw [hp_eq, hsub_eq, hp_next]
      change MvPolynomial.eval (boolAssign (ZMod 2) x)
        (if (if MvPolynomial.eval (boolAssign (ZMod 2) x) (S (b.val + 1) (2 * walk x b.val)) = 1
            then 2 * walk x b.val else 2 * walk x b.val + 1) % 2 = 0
          then S (b.val + 1) (2 * walk x b.val)
          else 1 + S (b.val + 1) (2 * walk x b.val)) = 1
      split_ifs with hleft hmod
      · exact hleft
      · omega
      · omega
      · rw [map_add, map_one]
        have hleft0 : MvPolynomial.eval (boolAssign (ZMod 2) x) (S (b.val + 1) (2 * walk x b.val)) = 0 := by
          generalize hv : MvPolynomial.eval (boolAssign (ZMod 2) x) (S (b.val + 1) (2 * walk x b.val)) = v at hleft ⊢
          fin_cases v
          · rfl
          · exact absurd rfl hleft
        rw [hleft0, add_zero]
    · simp only [hfi, ↓reduceIte]
      -- Find the smallest depth `b < L` where `i`'s prefix diverges from `walk x`.
      have hne_val : i.val ≠ walk x L := fun h => hfi (Fin.ext h.symm)
      have hLpos : 0 < L := by
        by_contra hL0
        have hL_eq : L = 0 := by omega
        have hm_le : m ≤ 1 := by
          have := Nat.le_pow_clog (b := 2) (by decide) m
          change m ≤ 2 ^ L at this
          rw [hL_eq] at this; exact this
        have hi0 : i.val = 0 := by omega
        have hw0 : walk x L = 0 := by rw [hL_eq]; rfl
        exact hne_val (by omega)
      have hex_div : ∃ b : Nat, b < L ∧ i.val / 2 ^ (L - (b + 1)) ≠ walk x (b + 1) := by
        refine ⟨L - 1, by omega, ?_⟩
        have h1 : L - 1 + 1 = L := by omega
        rw [h1, Nat.sub_self, pow_zero, Nat.div_one]
        exact hne_val
      let b₀ : Nat := Nat.find hex_div
      have hb₀_spec := Nat.find_spec hex_div
      have hb₀_lt : b₀ < L := hb₀_spec.1
      have hb₀_ne : i.val / 2 ^ (L - (b₀ + 1)) ≠ walk x (b₀ + 1) := hb₀_spec.2
      have hb₀_eq : i.val / 2 ^ (L - b₀) = walk x b₀ := by
        cases hb0 : b₀ with
        | zero =>
            rw [Nat.sub_zero, Nat.div_eq_of_lt (lt_of_lt_of_le i.isLt (Nat.le_pow_clog (by decide) m))]
            rfl
        | succ b' =>
            have hmin := Nat.find_min hex_div (m := b') (by omega)
            push Not at hmin
            exact hmin (by omega)
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨b₀, hb₀_lt⟩ : Fin L)) ?_
      have hsub_eq : L - 1 - b₀ = L - (b₀ + 1) := by omega
      have hdiv2 : i.val / 2 ^ (L - (b₀ + 1)) =
          2 * (i.val / 2 ^ (L - b₀)) + (i.val / 2 ^ (L - (b₀ + 1))) % 2 := by
        have hpow : 2 ^ (L - b₀) = 2 ^ (L - (b₀ + 1)) * 2 := by
          have : L - b₀ = (L - (b₀ + 1)) + 1 := by omega
          rw [this, pow_succ]
        rw [hpow, ← Nat.div_div_eq_div_mul]
        omega
      dsimp only [stepFactor]
      rw [hb₀_eq, hsub_eq]
      rw [hb₀_eq] at hdiv2
      by_cases hleft : MvPolynomial.eval (boolAssign (ZMod 2) x) (S (b₀ + 1) (2 * walk x b₀)) = 1
      · have hw_next : walk x (b₀ + 1) = 2 * walk x b₀ := by
          change (if MvPolynomial.eval (boolAssign (ZMod 2) x) (S (b₀ + 1) (2 * walk x b₀)) = 1
            then 2 * walk x b₀ else 2 * walk x b₀ + 1) = 2 * walk x b₀
          simp only [hleft, ↓reduceIte]
        have hmod1 : (i.val / 2 ^ (L - (b₀ + 1))) % 2 ≠ 0 := by omega
        simp only [hmod1, ↓reduceIte, map_add, map_one, hleft]
        decide
      · have hw_next : walk x (b₀ + 1) = 2 * walk x b₀ + 1 := by
          change (if MvPolynomial.eval (boolAssign (ZMod 2) x) (S (b₀ + 1) (2 * walk x b₀)) = 1
            then 2 * walk x b₀ else 2 * walk x b₀ + 1) = 2 * walk x b₀ + 1
          simp only [hleft, ↓reduceIte]
        have hmod0 : (i.val / 2 ^ (L - (b₀ + 1))) % 2 = 0 := by omega
        simp only [hmod0, ↓reduceIte]
        generalize hv : MvPolynomial.eval (boolAssign (ZMod 2) x) (S (b₀ + 1) (2 * walk x b₀)) = v at hleft ⊢
        fin_cases v
        · rfl
        · exact absurd rfl hleft

end Lemma12AndAlgNSBridge

end PNP.GIP21PseudodetSearchAndFind1Core
