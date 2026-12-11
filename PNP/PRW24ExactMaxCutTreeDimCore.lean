/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LLSZ21LaminarUncrossingCutDimCore
import PNP.LLSZ21ApproxCutDimLinearQueryTheorem
import PNP.RandomizedQueryAndCommCore
import PNP.IK10MomentMethodChernoffCore
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PRW '24 Module 1: Cut-Query Models, Exact Max-Cut / MSF Dimension, & `< 1/2` Phase Transitions

This module formalizes the cut-query decision tree models and Appendices A, C, and E of Orestis
Plevrakis, Seyoon Ragavan, and S. Matthew Weinberg, *On the Cut-Query Complexity of Approximating
Max-Cut*, *51st ICALP (2024)*, LIPIcs Vol. 297, Art. 115, pp. 115:1–115:20
(`https://doi.org/10.4230/LIPIcs.ICALP.2024.115`; full version `arXiv:2211.04506v3`):

1. **Deterministic & Randomized Cut-Query Models (`Section 1`):**
   - `CutQueryTree`, `NonAdaptiveCutAlg`, and `CutRandTree` (over `FinDist`) at universe `0`,
     with adaptive query traces, indistinguishability (`eval_eq_of_traceQueries_agree`), and exact /
     `c`-approximate value-estimation and cut-finding correctness predicates.
2. **Exact Deterministic Max-Cut Query Lower Bound (`Appendix A`, `Theorems A.1`, `Lemmas A.3–A.7`):**
   - Defines `supportCutVec`, `maxCutSpace`, and `maxCutDim` for weighted graphs `G`.
   - Proves `lemA3_maxCutDim_le_queries` (cut-dimension lower bound via small edge-weight
     perturbations), `lemA5_kn_maxCutSpace_odd` (`maxCutDim K_n = choose n 2` for `n ≥ 3` odd),
     `lemA6_kn_maxCutDim_even_ge` and `lemA7_kn_maxCutDim_even_le_and_char` (`maxCutDim K_n =
     choose (n - 1) 2` and uniform-degree characterization for `n ≥ 4` even), `lemA4_kn_maxCutDim`,
     and `thmA1_exact_maxCut_query_lb`.
3. **Exact Deterministic MSF / Max-Tree Lower Bound (`Appendix A.1`, `Lemmas A.8–A.11`):**
   - Defines spanning trees on `Fin n`, `treeVec`, `maxTreeSpace`, and `maxTreeDim`, proving
     `lemA10_maxTreeDim_le_queries` and `lemA11_kn_maxTreeDim` (`maxTreeDim K_n = choose n 2` for
     `n ≥ 3` via explicit path-swap trees).
4. **Algorithms for `c ≤ 1/2` (`Appendix E`, `Lemmas E.1, E.3, E.5`, `Cor E.2`, `Thm E.4`):**
   - Proves `lemE1_uniform_cut_expect`, `corE2_rand_half_minus_eps` (`O(1)` randomized
     non-adaptive `(1/2 - ε)`-approximation), `lemE3_cut_cover_exists` via `ik10_hoeffding_lower`,
     repaired `thmE4_det_nonadaptive_half_minus_eps` using unordered `i < j` edge weights together
     with the `K_3` unordered-vs-ordered witness, and `lemE5_det_adaptive_half_greedy` (`5n`-query
     adaptive greedy `(1/2)`-approximation).
5. **Lower Bounds for `c < 1/2` (`Appendix C`, `Theorem C.1`, `Lemma C.2`, `Cors C.3–C.4`):**
   - Proves `lemC2_uncrossed_edge_prob` (guarding `n ≥ 2`), `thmC1_rand_eps_approx_fail_prob` via
     `finite_yao_minimax`, `corC3_det_eps_approx_log_lb` (`≥ log_2 n`), and repaired
     `corC4_rand_eps_approx_prob_lb` separating `p > 1/2` from `0 < p ≤ 1/2`.

## References

- Orestis Plevrakis, Seyoon Ragavan, and S. Matthew Weinberg (2024), *On the Cut-Query Complexity
  of Approximating Max-Cut*, *51st ICALP*, LIPIcs Vol. 297, Art. 115, pp. 115:1–115:20,
  `https://doi.org/10.4230/LIPIcs.ICALP.2024.115`; full version `arXiv:2211.04506v3`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PRW24ExactMaxCutTreeDimCore

open scoped BigOperators
open PNP.LLSZ21LaminarUncrossingCutDimCore
open PNP.LLSZ21ApproxCutDimLinearQueryTheorem
open PNP.RandomizedQueryAndCommCore
open PNP.IK10MomentMethodChernoffCore

/-! ## Section 1: Cut-Query Decision Trees, Randomized Trees, & Max-Cut Specifications -/

/-- Clocked `Type 0` adaptive cut-query decision tree of depth `d` querying cut weights `F(S)` on
an `n`-vertex weighted graph with edge weights in `F` and returning an output of type `α`. -/
inductive CutQueryTree (n : ℕ) (F α : Type) : ℕ → Type where
  | leaf (out : α) : CutQueryTree n F α 0
  | branch {d : ℕ} (S : Finset (Fin n)) (next : F → CutQueryTree n F α d) :
      CutQueryTree n F α (d + 1)

/-- Evaluate a `CutQueryTree` against an arbitrary cut oracle `f : Finset (Fin n) → F`. -/
def CutQueryTree.evalOracle {n : ℕ} {F α : Type} :
    {d : ℕ} → CutQueryTree n F α d → (Finset (Fin n) → F) → α
  | 0, .leaf out, _ => out
  | _ + 1, .branch S next, f => (next (f S)).evalOracle f

/-- Evaluate a `CutQueryTree` on a weighted graph `G : WeightedGraph n F`. -/
def CutQueryTree.eval {n : ℕ} {F α : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d : ℕ} (T : CutQueryTree n F α d) (G : WeightedGraph n F) : α :=
  T.evalOracle (cutWeight G)

/-- Sequence of cuts queried by `T` when executed against oracle `f`. -/
def CutQueryTree.traceQueriesOracle {n : ℕ} {F α : Type} :
    {d : ℕ} → CutQueryTree n F α d → (Finset (Fin n) → F) → List (Finset (Fin n))
  | 0, .leaf _, _ => []
  | _ + 1, .branch S next, f => S :: (next (f S)).traceQueriesOracle f

/-- Sequence of cuts queried by `T` on graph `G`. -/
def CutQueryTree.traceQueries {n : ℕ} {F α : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d : ℕ} (T : CutQueryTree n F α d) (G : WeightedGraph n F) : List (Finset (Fin n)) :=
  T.traceQueriesOracle (cutWeight G)

/-- The query trace of a depth-`d` `CutQueryTree` has exact length `d`. -/
theorem CutQueryTree.traceQueriesOracle_length {n : ℕ} {F α : Type}
    {d : ℕ} (T : CutQueryTree n F α d) (f : Finset (Fin n) → F) :
    (T.traceQueriesOracle f).length = d := by
  induction T with
  | leaf _ => rfl
  | branch _ _ ih => simp [traceQueriesOracle, ih]

/-- **Adaptive Cut-Query Indistinguishability:** if two cut oracles `f, f'` agree on every cut
queried along `T`'s execution on `f`, then `T` produces the same trace and output on both. -/
theorem CutQueryTree.evalOracle_eq_of_traceQueries_agree {n : ℕ} {F α : Type}
    {d : ℕ} (T : CutQueryTree n F α d) {f f' : Finset (Fin n) → F}
    (hagree : ∀ S ∈ T.traceQueriesOracle f, f' S = f S) :
    T.evalOracle f' = T.evalOracle f := by
  induction T with
  | leaf _ => rfl
  | branch S next ih =>
      have hS : f' S = f S := hagree S List.mem_cons_self
      simp only [evalOracle, hS]
      exact ih (f S) (fun S' hS' => hagree S' (List.mem_cons_of_mem S hS'))

/-- Graph specialization of `evalOracle_eq_of_traceQueries_agree`. -/
theorem CutQueryTree.eval_eq_of_traceQueries_agree {n : ℕ} {F α : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {d : ℕ} (T : CutQueryTree n F α d) {G G' : WeightedGraph n F}
    (hagree : ∀ S ∈ T.traceQueries G, cutWeight G' S = cutWeight G S) :
    T.eval G' = T.eval G :=
  T.evalOracle_eq_of_traceQueries_agree hagree

/-- Non-adaptive `q`-query cut algorithm: fixes `q` cut queries in advance and outputs a value
depending only on the `q` answers. -/
structure NonAdaptiveCutAlg (n : ℕ) (F α : Type) (q : ℕ) where
  -- Fixed sequence of `q` cut queries.
  queries : Fin q → Finset (Fin n)
  -- Output function applied to the vector of query answers.
  decideFn : (Fin q → F) → α

/-- Evaluate a non-adaptive cut algorithm against an oracle `f`. -/
def NonAdaptiveCutAlg.evalOracle {n : ℕ} {F α : Type} {q : ℕ}
    (A : NonAdaptiveCutAlg n F α q) (f : Finset (Fin n) → F) : α :=
  A.decideFn (fun k => f (A.queries k))

/-- Compile a `NonAdaptiveCutAlg` into an equivalent adaptive `CutQueryTree` of the same depth. -/
def NonAdaptiveCutAlg.toCutQueryTreeAux {n : ℕ} {F α : Type} :
    (k : ℕ) → (Fin k → Finset (Fin n)) → ((Fin k → F) → α) → CutQueryTree n F α k
  | 0, _, dec => .leaf (dec Fin.elim0)
  | k + 1, qs, dec =>
      .branch (qs 0) fun a =>
        NonAdaptiveCutAlg.toCutQueryTreeAux k (fun i => qs i.succ)
          (fun rest => dec (Fin.cons a rest))

/-- Soundness of `toCutQueryTreeAux`: evaluation against any oracle agrees with `decideFn`. -/
theorem NonAdaptiveCutAlg.toCutQueryTreeAux_eval {n : ℕ} {F α : Type} :
    ∀ (k : ℕ) (qs : Fin k → Finset (Fin n)) (dec : (Fin k → F) → α) (f : Finset (Fin n) → F),
      (NonAdaptiveCutAlg.toCutQueryTreeAux k qs dec).evalOracle f = dec (fun i => f (qs i))
  | 0, _, dec, _ => by
      simp [NonAdaptiveCutAlg.toCutQueryTreeAux, CutQueryTree.evalOracle]
      congr 1; ext i; exact Fin.elim0 i
  | k + 1, qs, dec, f => by
      simp only [NonAdaptiveCutAlg.toCutQueryTreeAux, CutQueryTree.evalOracle]
      rw [NonAdaptiveCutAlg.toCutQueryTreeAux_eval k]
      congr 1
      ext i
      refine Fin.cases rfl (fun j => rfl) i

/-- Compile a `NonAdaptiveCutAlg` of query budget `q` to a `CutQueryTree` of depth `q`. -/
def NonAdaptiveCutAlg.toCutQueryTree {n : ℕ} {F α : Type} {q : ℕ}
    (A : NonAdaptiveCutAlg n F α q) : CutQueryTree n F α q :=
  NonAdaptiveCutAlg.toCutQueryTreeAux q A.queries A.decideFn

/-- The compiled `CutQueryTree` computes the identical function as `NonAdaptiveCutAlg.evalOracle`. -/
theorem NonAdaptiveCutAlg.toCutQueryTree_eval {n : ℕ} {F α : Type} {q : ℕ}
    (A : NonAdaptiveCutAlg n F α q) (f : Finset (Fin n) → F) :
    A.toCutQueryTree.evalOracle f = A.evalOracle f :=
  NonAdaptiveCutAlg.toCutQueryTreeAux_eval q A.queries A.decideFn f

/-- Randomized `q`-query cut algorithm, modeled as a finite distribution `FinDist` over
deterministic `CutQueryTree`s of depth `q`. -/
abbrev CutRandTree (n : ℕ) (F α : Type) (q : ℕ) : Type :=
  FinDist (CutQueryTree n F α q)

/-- Complete unweighted graph `K_n` (all edge slots have weight `1`). -/
def completeGraph (n : ℕ) (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    WeightedGraph n F where
  w _ := 1
  w_nonneg _ := zero_le_one

/-- Sum of all edge weights in `G`. -/
def totalEdgeWeight {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) : F :=
  ∑ e : EdgeSlot n, G.w e

/-- Every cut weight is bounded above by the total edge weight of `G`. -/
theorem cutWeight_le_totalEdgeWeight {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph n F) (S : Finset (Fin n)) :
    cutWeight G S ≤ totalEdgeWeight G := by
  unfold cutWeight totalEdgeWeight
  refine Finset.sum_le_sum fun e _ => ?_
  split_ifs
  · exact le_rfl
  · exact G.w_nonneg e

/-- Maximum cut value `max_{S ⊆ Fin n} F(S)` of a weighted graph `G`. -/
def maxCutValue {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) : F :=
  (Finset.univ.image (cutWeight G)).max' (Finset.Nonempty.image Finset.univ_nonempty (cutWeight G))

/-- Every cut `S` has cut weight at most `maxCutValue G`. -/
theorem cutWeight_le_maxCutValue {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph n F) (S : Finset (Fin n)) :
    cutWeight G S ≤ maxCutValue G :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ S))

/-- There exists a cut `S` attaining `maxCutValue G`. -/
theorem exists_maxCut {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) : ∃ S : Finset (Fin n), cutWeight G S = maxCutValue G := by
  have hmem : maxCutValue G ∈ Finset.univ.image (cutWeight G) :=
    Finset.max'_mem _ _
  obtain ⟨S, _, hS⟩ := Finset.mem_image.mp hmem
  exact ⟨S, hS⟩

/-- `maxCutValue G` is nonnegative and at most `totalEdgeWeight G`. -/
theorem maxCutValue_bounds {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) : 0 ≤ maxCutValue G ∧ maxCutValue G ≤ totalEdgeWeight G := by
  obtain ⟨S, hS⟩ := exists_maxCut G
  rw [← hS]
  exact ⟨cutWeight_nonneg G S, cutWeight_le_totalEdgeWeight G S⟩

/-- Predicate: `S` is an exact maximum cut of `G`. -/
def IsMaxCut {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (S : Finset (Fin n)) : Prop :=
  cutWeight G S = maxCutValue G

/-- Predicate: `T` is a `c`-approximate cut value estimate for `G` (`c * OPT ≤ out ≤ OPT`). -/
def IsApproxCutVal {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (c opt out : F) : Prop :=
  c * opt ≤ out ∧ out ≤ opt

/-- Deterministic `CutQueryTree` solves exact max-cut value estimation if `T.eval G = maxCutValue G`
for all `G`. -/
def SolvesExactMaxCutValue (n : ℕ) (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d : ℕ} (T : CutQueryTree n F F d) : Prop :=
  ∀ G : WeightedGraph n F, T.eval G = maxCutValue G

/-- Deterministic `CutQueryTree` achieves `c`-approximation in the value-estimation setting. -/
def SolvesApproxMaxCutValue (n : ℕ) (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (c : F) {d : ℕ} (T : CutQueryTree n F F d) : Prop :=
  ∀ G : WeightedGraph n F, IsApproxCutVal c (maxCutValue G) (T.eval G)

/-- Deterministic `CutQueryTree` achieves `c`-approximation in the cut-finding setting. -/
def SolvesApproxMaxCutFind (n : ℕ) (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (c : F) {d : ℕ} (T : CutQueryTree n F (Finset (Fin n)) d) : Prop :=
  ∀ G : WeightedGraph n F, c * maxCutValue G ≤ cutWeight G (T.eval G)

/-- Exact cut weight of a cut `S` in `K_n` equals `|S| * (n - |S|)`. -/
theorem cutWeight_completeGraph {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (S : Finset (Fin n)) :
    cutWeight (completeGraph n F) S = ((S.card * (n - S.card) : ℕ) : F) := by
  have hcard_compl : (Finset.univ \ S).card = n - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hbij : (Finset.univ.filter fun e : EdgeSlot n => edgeCrosses S e).card =
      S.card * (n - S.card) := by
    rw [← hcard_compl, ← Finset.card_product]
    refine Finset.card_bij
      (fun e he =>
        if h1 : e.1.1 ∈ S then (e.1.1, e.1.2) else (e.1.2, e.1.1)) ?_ ?_ ?_
    · intro e he
      have hcr : (e.1.1 ∈ S) ≠ (e.1.2 ∈ S) := (Finset.mem_filter.mp he).2
      split_ifs with h1
      · have h2 : e.1.2 ∉ S := fun hc => hcr (by simp [h1, hc])
        exact Finset.mem_product.mpr ⟨h1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩⟩
      · have h2 : e.1.2 ∈ S := by by_contra hc; exact hcr (by simp [h1, hc])
        exact Finset.mem_product.mpr ⟨h2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩⟩
    · intro e₁ he₁ e₂ he₂ heq
      have hcr₁ := (Finset.mem_filter.mp he₁).2
      have hcr₂ := (Finset.mem_filter.mp he₂).2
      split_ifs at heq with h1 h2 h2
      · exact Subtype.ext (Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq))
      · have he1 : e₁.1.1 = e₂.1.2 := congrArg Prod.fst heq
        have he2 : e₁.1.2 = e₂.1.1 := congrArg Prod.snd heq
        have hlt1 := e₁.2
        have hlt2 := e₂.2
        rw [he1, he2] at hlt1
        exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
      · have he1 : e₁.1.2 = e₂.1.1 := congrArg Prod.fst heq
        have he2 : e₁.1.1 = e₂.1.2 := congrArg Prod.snd heq
        have hlt1 := e₁.2
        have hlt2 := e₂.2
        rw [← he1, ← he2] at hlt2
        exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
      · exact Subtype.ext (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
    · intro p hp
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp hp
      have hv' := (Finset.mem_sdiff.mp hv).2
      have huv : p.1 ≠ p.2 := fun h => hv' (h ▸ hu)
      refine ⟨mkEdge p.1 p.2 huv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [edgeCrosses_mkEdge]; simp [hu, hv']
      · unfold mkEdge
        split_ifs with hlt
        · simp [hu]
        · simp [hv']
  unfold cutWeight completeGraph
  rw [← Finset.sum_filter]
  simp [hbij]

/-- Elementary integer bound: for `k ≤ n`, `4 * k * (n - k) ≤ n^2`, and in fact
`k * (n - k) ≤ (n / 2) * (n - n / 2)`. -/
theorem nat_card_mul_sub_le_half (n k : ℕ) (hk : k ≤ n) :
    k * (n - k) ≤ (n / 2) * (n - n / 2) := by
  have h1 : 4 * (k * (n - k)) ≤ n ^ 2 := by
    zify [hk]
    nlinarith [sq_nonneg ((2 : ℤ) * (k : ℤ) - (n : ℤ))]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hhalf : (m + m) / 2 = m := by omega
    rw [hhalf]
    have h2 : m + m - m = m := by omega
    rw [h2]
    nlinarith
  · have hhalf : (2 * m + 1) / 2 = m := by omega
    rw [hhalf]
    have h2 : 2 * m + 1 - m = m + 1 := by omega
    rw [h2]
    have hodd : 4 * (k * (2 * m + 1 - k)) ≤ 4 * (m * (m + 1)) := by
      have : 4 * (k * (2 * m + 1 - k)) < (2 * m + 1) ^ 2 := by
        zify [show k ≤ 2 * m + 1 from hk]
        have hsq : 1 ≤ ((2 : ℤ) * k - (2 * m + 1)) ^ 2 := by
          have hne : (2 : ℤ) * k - (2 * m + 1) ≠ 0 := by omega
          exact Int.one_le_abs hne |>.trans (by
            have := sq_abs ((2 : ℤ) * k - (2 * m + 1))
            nlinarith [abs_nonneg ((2 : ℤ) * k - (2 * m + 1))])
        nlinarith
      nlinarith
    omega

/-- Exact max-cut value of `K_n` equals `(n / 2) * (n - n / 2)`. -/
theorem maxCutValue_completeGraph (n : ℕ) {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    maxCutValue (completeGraph n F) = (((n / 2) * (n - n / 2) : ℕ) : F) := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := exists_maxCut (completeGraph n F)
    rw [← hS, cutWeight_completeGraph]
    exact_mod_cast nat_card_mul_sub_le_half n S.card (by
      simpa using Finset.card_le_univ S)
  · obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq
      (show n / 2 ≤ (Finset.univ : Finset (Fin n)).card by simp; omega)
    have hle := cutWeight_le_maxCutValue (completeGraph n F) S
    rw [cutWeight_completeGraph, hScard] at hle
    exact hle

/-- Characterization of maximum cuts of `K_n`: `S` is a max cut iff `|S| = n / 2` or
`|S| = n - n / 2`. -/
theorem isMaxCut_completeGraph_iff {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (S : Finset (Fin n)) :
    IsMaxCut (completeGraph n F) S ↔ S.card = n / 2 ∨ S.card = n - n / 2 := by
  unfold IsMaxCut
  rw [cutWeight_completeGraph, maxCutValue_completeGraph]
  have hcast : (((S.card * (n - S.card) : ℕ) : F) = (((n / 2) * (n - n / 2) : ℕ) : F)) ↔
      S.card * (n - S.card) = (n / 2) * (n - n / 2) := Nat.cast_inj
  rw [hcast]
  have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
  constructor
  · intro heq
    have hdiff : ((2 : ℤ) * S.card - n) ^ 2 = ((n : ℤ) - 2 * ((n / 2 : ℕ) : ℤ)) ^ 2 := by
      have heqZ : (S.card : ℤ) * ((n - S.card : ℕ) : ℤ) =
          ((n / 2 : ℕ) : ℤ) * ((n - n / 2 : ℕ) : ℤ) := by exact_mod_cast heq
      have h1 : ((n - S.card : ℕ) : ℤ) = (n : ℤ) - (S.card : ℤ) := by omega
      have h2 : ((n - n / 2 : ℕ) : ℤ) = (n : ℤ) - ((n / 2 : ℕ) : ℤ) := by omega
      rw [h1, h2] at heqZ
      nlinarith
    have habs := sq_eq_sq_iff_eq_or_eq_neg.mp hdiff
    rcases habs with hpos | hneg <;> omega
  · rintro (hc | hc)
    · rw [hc]
    · rw [hc]
      have : n - (n - n / 2) = n / 2 := by omega
      rw [this, mul_comm]

/-! ## Section 2: `Appendix A` Exact Deterministic Max-Cut Lower Bound (`Theorem A.1`) -/

section AppendixA

/-- Support-restricted cut indicator vector `v_S ∈ ℝ^{|E(G)|}` (zero outside `supportEdges G`). -/
noncomputable def supportCutVec {n : ℕ} (G : WeightedGraph n ℝ) (S : Finset (Fin n)) : EdgeSlot n → ℝ :=
  fun e => if e ∈ supportEdges G ∧ edgeCrosses S e then 1 else 0

/-- `cutWeight G S` equals `slotDot (supportCutVec G S) G.w`. -/
theorem cutWeight_eq_slotDot_supportCutVec {n : ℕ} (G : WeightedGraph n ℝ) (S : Finset (Fin n)) :
    cutWeight G S = slotDot (supportCutVec G S) G.w := by
  unfold cutWeight slotDot supportCutVec
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hmem : e ∈ supportEdges G
  · by_cases hcr : edgeCrosses S e <;> simp [hmem, hcr]
  · have hw0 : G.w e = 0 := by
      rw [mem_supportEdges, not_lt] at hmem
      exact le_antisymm hmem (G.w_nonneg e)
    by_cases hcr : edgeCrosses S e <;> simp [hmem, hcr, hw0]

/-- Max-cut space of `G`: linear span of `{supportCutVec G S | IsMaxCut G S}`. -/
def maxCutSpace {n : ℕ} (G : WeightedGraph n ℝ) : Submodule ℝ (EdgeSlot n → ℝ) :=
  Submodule.span ℝ { v : EdgeSlot n → ℝ | ∃ S : Finset (Fin n), IsMaxCut G S ∧ v = supportCutVec G S }

/-- Max-cut dimension of `G`: `finrank ℝ (maxCutSpace G)`. -/
noncomputable def maxCutDim {n : ℕ} (G : WeightedGraph n ℝ) : ℕ :=
  Module.finrank ℝ (maxCutSpace G)

/-- For `K_n`, `supportCutVec` agrees with `cutSlotVec`. -/
theorem supportCutVec_completeGraph {n : ℕ} (S : Finset (Fin n)) :
    supportCutVec (completeGraph n ℝ) S = cutSlotVec (F := ℝ) S := by
  ext e
  have hmem : e ∈ supportEdges (completeGraph n ℝ) := by
    simp [mem_supportEdges, completeGraph]
  unfold supportCutVec cutSlotVec
  by_cases hcr : edgeCrosses S e <;> simp [hmem, hcr]

/-- **Lemma A.3 (`lemA3_maxCutDim_le_queries`):** any deterministic `CutQueryTree` computing
`maxCutValue` on all weighted graphs of `n` vertices requires at least `maxCutDim G` queries for
every weighted graph `G`. -/
theorem lemA3_maxCutDim_le_queries {n d : ℕ} (G : WeightedGraph n ℝ)
    {T : CutQueryTree n ℝ ℝ d} (hT : SolvesExactMaxCutValue n ℝ T) :
    maxCutDim G ≤ d := by
  by_contra hlt
  push Not at hlt
  let Q : List (Finset (Fin n)) := T.traceQueries G
  let Φ : maxCutSpace G →ₗ[ℝ] (Fin Q.length → ℝ) :=
    { toFun := fun z i => slotDot (cutSlotVec (F := ℝ) Q[i]) z.1
      map_add' := fun z₁ z₂ => by
        ext i
        simp only [Submodule.coe_add, Pi.add_apply, slotDot, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c z => by
        ext i
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, slotDot,
          mul_left_comm, ← Finset.mul_sum] }
  have hfin : Module.finrank ℝ (Fin Q.length → ℝ) < Module.finrank ℝ (maxCutSpace G) := by
    rw [Module.finrank_fin_fun]
    have hlen : Q.length = d := T.traceQueriesOracle_length (cutWeight G)
    unfold maxCutDim at hlt
    omega
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := by
    intro hker
    have hinj : Function.Injective Φ := LinearMap.ker_eq_bot.mp hker
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    unfold maxCutDim at hlt
    omega
  obtain ⟨zsub, hzmem_ker, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let z : EdgeSlot n → ℝ := zsub.1
  have hz_space : z ∈ maxCutSpace G := zsub.2
  have hz_ne0 : z ≠ 0 := fun h => hz_ne (Subtype.ext h)
  have hz_supp : ∀ e : EdgeSlot n, e ∉ supportEdges G → z e = 0 := by
    let suppSub : Submodule ℝ (EdgeSlot n → ℝ) :=
      { toAddSubmonoid :=
          { carrier := { v | ∀ e ∉ supportEdges G, v e = 0 }
            add_mem' := fun ha hb e he => by simp [ha e he, hb e he]
            zero_mem' := fun _ _ => rfl }
        smul_mem' := fun c _ ha e he => by simp [ha e he] }
    have hsub : maxCutSpace G ≤ suppSub := by
      rw [maxCutSpace, Submodule.span_le]
      rintro v ⟨S, _, rfl⟩ e he
      simp [suppSub, supportCutVec, he]
    exact hsub hz_space
  have hz_orth : ∀ S ∈ Q, slotDot (cutSlotVec (F := ℝ) S) z = 0 := by
    intro S hS
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hS
    have hi0 := congrFun (LinearMap.mem_ker.mp hzmem_ker) ⟨i, hi⟩
    simpa [Φ] using hi0
  have hmax_witness : ∃ C : Finset (Fin n), IsMaxCut G C ∧ slotDot (supportCutVec G C) z ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have horth_self : slotDot z z = 0 := by
      let orthSub : Submodule ℝ (EdgeSlot n → ℝ) :=
        { toAddSubmonoid :=
            { carrier := { v | slotDot v z = 0 }
              add_mem' := fun {a b} ha hb => by
                change slotDot (a + b) z = 0
                have ha' : slotDot a z = 0 := ha
                have hb' : slotDot b z = 0 := hb
                unfold slotDot at ha' hb' ⊢
                simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
                linarith
              zero_mem' := by change slotDot 0 z = 0; simp [slotDot] }
          smul_mem' := fun c {a} ha => by
            change slotDot (c • a) z = 0
            have ha' : slotDot a z = 0 := ha
            unfold slotDot at ha' ⊢
            simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
            rw [ha', mul_zero] }
      have hsub : maxCutSpace G ≤ orthSub := by
        rw [maxCutSpace, Submodule.span_le]
        rintro v ⟨C, hC, rfl⟩
        exact hnone C hC
      exact hsub hz_space
    have hsq0 : ∀ e : EdgeSlot n, z e * z e = 0 := by
      intro e
      have hsum0 : ∑ e' : EdgeSlot n, z e' * z e' = 0 := horth_self
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun e' _ => mul_self_nonneg (z e'))).mp
        hsum0 e (Finset.mem_univ e)
    apply hz_ne0
    ext e
    exact mul_self_eq_zero.mp (hsq0 e)
  obtain ⟨C, hC, hCz_ne⟩ := hmax_witness
  -- Flip sign of `z` if necessary so `slotDot (supportCutVec G C) z' > 0`
  let z' : EdgeSlot n → ℝ := if 0 < slotDot (supportCutVec G C) z then z else -z
  have hz'_pos : 0 < slotDot (supportCutVec G C) z' := by
    dsimp only [z']
    split_ifs with hp
    · exact hp
    · have hneg : slotDot (supportCutVec G C) z < 0 := lt_of_le_of_ne (not_lt.mp hp) hCz_ne
      rw [show slotDot (supportCutVec G C) (-z) = -slotDot (supportCutVec G C) z by
        simp only [slotDot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]]
      linarith
  have hz'_orth : ∀ S ∈ Q, slotDot (cutSlotVec (F := ℝ) S) z' = 0 := by
    intro S hS
    dsimp only [z']
    split_ifs
    · exact hz_orth S hS
    · rw [show slotDot (cutSlotVec (F := ℝ) S) (-z) = -slotDot (cutSlotVec (F := ℝ) S) z by
        simp only [slotDot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]]
      rw [hz_orth S hS, neg_zero]
  have hz'_supp : ∀ e : EdgeSlot n, e ∉ supportEdges G → z' e = 0 := by
    intro e he
    dsimp only [z']
    split_ifs <;> simp [hz_supp e he]
  -- Since `0 < slotDot (supportCutVec G C) z'`, `supportEdges G` is nonempty.
  have hsupp_ne : (supportEdges G).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hzero : supportCutVec G C = 0 := by
      ext e
      have he : e ∉ supportEdges G := by rw [hempty]; exact Finset.notMem_empty e
      simp [supportCutVec, he]
    rw [hzero, slotDot_zero_left] at hz'_pos
    exact lt_irrefl 0 hz'_pos
  let wMin : ℝ := ((supportEdges G).image G.w).min' (Finset.Nonempty.image hsupp_ne G.w)
  have hwMin_pos : 0 < wMin := by
    have hmem := Finset.min'_mem ((supportEdges G).image G.w) (Finset.Nonempty.image hsupp_ne G.w)
    obtain ⟨e, he, hwe⟩ := Finset.mem_image.mp hmem
    dsimp only [wMin]
    rw [← hwe]
    exact (mem_supportEdges G e).mp he
  let absImg := (supportEdges G).image (fun e => |z' e|)
  have habsImg_ne : absImg.Nonempty := Finset.Nonempty.image hsupp_ne (fun e => |z' e|)
  let M : ℝ := absImg.max' habsImg_ne + 1
  have hM_pos : 0 < M := by
    obtain ⟨e₀, he₀⟩ := hsupp_ne
    have hle : |z' e₀| ≤ absImg.max' habsImg_ne :=
      Finset.le_max' absImg |z' e₀| (Finset.mem_image_of_mem (fun e => |z' e|) he₀)
    have hnn : 0 ≤ |z' e₀| := abs_nonneg _
    dsimp only [M]
    linarith
  let eps : ℝ := wMin / (2 * M)
  have heps_pos : 0 < eps := div_pos hwMin_pos (by linarith)
  let G' : WeightedGraph n ℝ :=
    { w := fun e => G.w e + eps * z' e
      w_nonneg := fun e => by
        by_cases he : e ∈ supportEdges G
        · have hw_ge : wMin ≤ G.w e :=
            Finset.min'_le _ _ (Finset.mem_image_of_mem _ he)
          have hz_le : |z' e| ≤ M := by
            have hle := Finset.le_max' _ _ (Finset.mem_image_of_mem (fun e => |z' e|) he)
            dsimp only [M]
            linarith
          have hneg : -(eps * M) ≤ eps * z' e := by
            have h1 : -M ≤ z' e := neg_le_of_abs_le hz_le
            nlinarith
          have hepsM : eps * M = wMin / 2 := by
            dsimp only [eps]
            field_simp [hM_pos.ne']
          linarith
        · rw [hz'_supp e he, mul_zero, add_zero]
          exact G.w_nonneg e }
  have hagree : ∀ S ∈ T.traceQueries G, cutWeight G' S = cutWeight G S := by
    intro S hS
    rw [cutWeight_eq_slotDot_cutSlotVec, cutWeight_eq_slotDot_cutSlotVec]
    have hdot_eq : slotDot (cutSlotVec (F := ℝ) S) G'.w =
        slotDot (cutSlotVec (F := ℝ) S) G.w + eps * slotDot (cutSlotVec (F := ℝ) S) z' := by
      unfold slotDot
      calc ∑ e : EdgeSlot n, cutSlotVec (F := ℝ) S e * G'.w e
          = ∑ e : EdgeSlot n, (cutSlotVec (F := ℝ) S e * G.w e +
              eps * (cutSlotVec (F := ℝ) S e * z' e)) :=
            Finset.sum_congr rfl fun e _ => by dsimp [G']; ring
        _ = (∑ e : EdgeSlot n, cutSlotVec (F := ℝ) S e * G.w e) +
              eps * ∑ e : EdgeSlot n, cutSlotVec (F := ℝ) S e * z' e := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hdot_eq, hz'_orth S hS, mul_zero, add_zero]
  have hTeval := T.eval_eq_of_traceQueries_agree hagree
  rw [hT G', hT G] at hTeval
  have hC_val' : cutWeight G C < cutWeight G' C := by
    rw [cutWeight_eq_slotDot_supportCutVec, cutWeight_eq_slotDot_supportCutVec]
    have hsupp_eq : supportEdges G' = supportEdges G := by
      ext e
      simp only [mem_supportEdges]
      constructor
      · intro hpos
        by_contra hnot
        have hw0 : G.w e = 0 := le_antisymm (not_lt.mp hnot) (G.w_nonneg e)
        have hz0 : z' e = 0 := hz'_supp e (by simp [mem_supportEdges, hnot])
        dsimp only [G'] at hpos
        rw [hw0, hz0, mul_zero, add_zero] at hpos
        exact lt_irrefl 0 hpos
      · intro he
        have he' : e ∈ supportEdges G := (mem_supportEdges G e).mpr he
        have hw_ge : wMin ≤ G.w e :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ he')
        have hz_le : |z' e| ≤ M := by
          have hle := Finset.le_max' _ _
            (Finset.mem_image_of_mem (fun e => |z' e|) he')
          dsimp only [M]
          linarith
        have hneg : -(eps * M) ≤ eps * z' e := by
          have h1 : -M ≤ z' e := neg_le_of_abs_le hz_le
          nlinarith
        have hepsM : eps * M = wMin / 2 := by
          dsimp only [eps]
          field_simp [hM_pos.ne']
        dsimp only [G']
        linarith
    have hvec_eq : supportCutVec G' C = supportCutVec G C := by
      ext e; simp [supportCutVec, hsupp_eq]
    rw [hvec_eq]
    have hdot_eq : slotDot (supportCutVec G C) G'.w =
        slotDot (supportCutVec G C) G.w + eps * slotDot (supportCutVec G C) z' := by
      unfold slotDot
      calc ∑ e : EdgeSlot n, supportCutVec G C e * G'.w e
          = ∑ e : EdgeSlot n, (supportCutVec G C e * G.w e +
              eps * (supportCutVec G C e * z' e)) :=
            Finset.sum_congr rfl fun e _ => by dsimp [G']; ring
        _ = (∑ e : EdgeSlot n, supportCutVec G C e * G.w e) +
              eps * ∑ e : EdgeSlot n, supportCutVec G C e * z' e := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hdot_eq]
    linarith [mul_pos heps_pos hz'_pos]
  have hle_max : cutWeight G' C ≤ maxCutValue G' := cutWeight_le_maxCutValue G' C
  have hC_isMax : cutWeight G C = maxCutValue G := hC
  linarith

/-- Single-edge indicator vector `v_{a,b} ∈ ℝ^{EdgeSlot n}` equal to `1` on `mkEdge a b h`
and `0` elsewhere. -/
noncomputable def pairSlotVec {n : ℕ} (a b : Fin n) (h : a ≠ b) : EdgeSlot n → ℝ :=
  fun e => if e = mkEdge a b h then 1 else 0

/-- Expansion of `cutSlotVec S` into a finite sum of single-edge indicator vectors `pairSlotVec`. -/
theorem cutSlotVec_eq_sum_pairSlotVec {n : ℕ} (S : Finset (Fin n)) :
    cutSlotVec (F := ℝ) S =
      ∑ e ∈ Finset.univ.filter (edgeCrosses S),
        pairSlotVec e.1.1 e.1.2 (ne_of_lt e.2) := by
  ext e
  simp only [Finset.sum_apply, pairSlotVec, mkEdge_eta]
  by_cases hcr : edgeCrosses S e
  · have hmem : e ∈ Finset.univ.filter (edgeCrosses S) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ e, hcr⟩
    rw [Finset.sum_eq_single e]
    · simp [cutSlotVec, hcr]
    · intro e' _ hne; simp [hne.symm]
    · intro hnot; exact absurd hmem hnot
  · rw [Finset.sum_eq_zero]
    · simp [cutSlotVec, hcr]
    · intro e' he'
      have hcr' : edgeCrosses S e' := (Finset.mem_filter.mp he').2
      have hne : e' ≠ e := fun h => hcr (h ▸ hcr')
      simp [hne.symm]

/-- Any `EdgeSlot n → ℝ` vector lies in the span of `{pairSlotVec a b h | a ≠ b}`. -/
theorem span_pairSlotVec_eq_top (n : ℕ) :
    Submodule.span ℝ { v : EdgeSlot n → ℝ | ∃ (a b : Fin n) (h : a ≠ b), v = pairSlotVec a b h } =
      ⊤ := by
  rw [eq_top_iff]
  intro w _
  have hw : w = ∑ e : EdgeSlot n, w e • pairSlotVec e.1.1 e.1.2 (ne_of_lt e.2) := by
    ext e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pairSlotVec, mkEdge_eta]
    rw [Finset.sum_eq_single e]
    · simp
    · intro e' _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_univ e) hnot
  rw [hw]
  refine Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨e.1.1, e.1.2, ne_of_lt e.2, rfl⟩

/-- Pointwise evaluation of `cutSlotVec S₁ - cutSlotVec S₂ + (cutSlotVec S₃ - cutSlotVec S₄)` in
Step 1 of `Lemma A.5` when `A, B` partition `Finset.univ \ {a, b, c}`. -/
private theorem lemA5_step1_vec_eq {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (A B : Finset (Fin n))
    (hA_disj : a ∉ A ∧ b ∉ A ∧ c ∉ A)
    (hB_disj : a ∉ B ∧ b ∉ B ∧ c ∉ B)
    (hAB : Disjoint A B)
    (hcov : ∀ x : Fin n, x = a ∨ x = b ∨ x = c ∨ x ∈ A ∨ x ∈ B) :
    let S₁ := insert a (insert b A)
    let S₂ := insert b A
    let S₃ := insert a (insert b B)
    let S₄ := insert b B
    cutSlotVec (F := ℝ) S₁ - cutSlotVec (F := ℝ) S₂ +
      (cutSlotVec (F := ℝ) S₃ - cutSlotVec (F := ℝ) S₄) =
      (2 : ℝ) • (pairSlotVec a c hac - pairSlotVec a b hab) := by
  intro S₁ S₂ S₃ S₄
  ext e
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pairSlotVec]
  have hdiff : ∀ (T : Finset (Fin n)) (haT : a ∉ T),
      cutSlotVec (F := ℝ) (insert a T) e - cutSlotVec (F := ℝ) T e =
        if e.1.1 = a then (if e.1.2 ∈ T then -1 else 1)
        else if e.1.2 = a then (if e.1.1 ∈ T then -1 else 1)
        else 0 := by
    intro T haT
    unfold cutSlotVec edgeCrosses
    by_cases h1 : e.1.1 = a
    · have h2ne : e.1.2 ≠ a := h1 ▸ ne_of_gt e.2
      simp only [h1, ↓reduceIte, Finset.mem_insert, true_or, h2ne, false_or, haT]
      by_cases h2T : e.1.2 ∈ T <;> simp [h2T]
    · by_cases h2 : e.1.2 = a
      · simp only [h1, h2, ↓reduceIte, Finset.mem_insert, true_or, false_or, haT]
        by_cases h1T : e.1.1 ∈ T <;> simp [h1T]
      · simp only [h1, h2, ↓reduceIte, Finset.mem_insert, false_or]
        by_cases h1T : e.1.1 ∈ T <;> by_cases h2T : e.1.2 ∈ T <;> simp [h1T, h2T]
  have haS₂ : a ∉ S₂ := by simp [S₂, hab, hA_disj.1]
  have haS₄ : a ∉ S₄ := by simp [S₄, hab, hB_disj.1]
  rw [hdiff S₂ haS₂, hdiff S₄ haS₄]
  by_cases h1 : e.1.1 = a
  · have h2ne : e.1.2 ≠ a := h1 ▸ ne_of_gt e.2
    have hm1 : e = mkEdge a c hac ↔ e.1.2 = c := by
      conv_lhs => rw [← mkEdge_eta e]
      rw [mkEdge_eq_iff (ne_of_lt e.2) hac]
      constructor
      · rintro (⟨_, rfl⟩ | ⟨hca, _⟩)
        · rfl
        · exact absurd (h1.symm.trans hca) hac
      · intro h; exact Or.inl ⟨h1, h⟩
    have hm2 : e = mkEdge a b hab ↔ e.1.2 = b := by
      conv_lhs => rw [← mkEdge_eta e]
      rw [mkEdge_eq_iff (ne_of_lt e.2) hab]
      constructor
      · rintro (⟨_, rfl⟩ | ⟨hba, _⟩)
        · rfl
        · exact absurd (h1.symm.trans hba) hab
      · intro h; exact Or.inl ⟨h1, h⟩
    simp only [h1, ↓reduceIte, hm1, hm2]
    rcases hcov e.1.2 with h2' | h2' | h2' | hxA | hxB
    · exact absurd h2' h2ne
    · rw [h2']
      have hbS₂ : b ∈ S₂ := Finset.mem_insert_self _ _
      have hbS₄ : b ∈ S₄ := Finset.mem_insert_self _ _
      simp [hbS₂, hbS₄, hbc]
      norm_num
    · rw [h2']
      have hcS₂ : c ∉ S₂ := by simp [S₂, hbc.symm, hA_disj.2.2]
      have hcS₄ : c ∉ S₄ := by simp [S₄, hbc.symm, hB_disj.2.2]
      simp [hcS₂, hcS₄, hbc.symm]
      norm_num
    · have hxS₂ : e.1.2 ∈ S₂ := Finset.mem_insert_of_mem hxA
      have hxS₄ : e.1.2 ∉ S₄ := by
        simp only [S₄, Finset.mem_insert]
        rintro (rfl | hxB)
        · exact hA_disj.2.1 hxA
        · exact Finset.disjoint_left.mp hAB hxA hxB
      have hxb : e.1.2 ≠ b := fun h => hA_disj.2.1 (h ▸ hxA)
      have hxc : e.1.2 ≠ c := fun h => hA_disj.2.2 (h ▸ hxA)
      simp [hxS₂, hxS₄, hxb, hxc]
    · have hxS₂ : e.1.2 ∉ S₂ := by
        simp only [S₂, Finset.mem_insert]
        rintro (rfl | hxA)
        · exact hB_disj.2.1 hxB
        · exact Finset.disjoint_left.mp hAB hxA hxB
      have hxS₄ : e.1.2 ∈ S₄ := Finset.mem_insert_of_mem hxB
      have hxb : e.1.2 ≠ b := fun h => hB_disj.2.1 (h ▸ hxB)
      have hxc : e.1.2 ≠ c := fun h => hB_disj.2.2 (h ▸ hxB)
      simp [hxS₂, hxS₄, hxb, hxc]
  · by_cases h2 : e.1.2 = a
    · have h1ne : e.1.1 ≠ a := h1
      have hm1 : e = mkEdge a c hac ↔ e.1.1 = c := by
        conv_lhs => rw [← mkEdge_eta e]
        rw [mkEdge_eq_iff (ne_of_lt e.2) hac]
        constructor
        · rintro (⟨_, hca⟩ | ⟨hca, _⟩)
          · exact absurd (h2.symm.trans hca) hac
          · exact hca
        · intro h; exact Or.inr ⟨h, h2⟩
      have hm2 : e = mkEdge a b hab ↔ e.1.1 = b := by
        conv_lhs => rw [← mkEdge_eta e]
        rw [mkEdge_eq_iff (ne_of_lt e.2) hab]
        constructor
        · rintro (⟨_, hba⟩ | ⟨hba, _⟩)
          · exact absurd (h2.symm.trans hba) hab
          · exact hba
        · intro h; exact Or.inr ⟨h, h2⟩
      simp only [h1, h2, ↓reduceIte, hm1, hm2]
      rcases hcov e.1.1 with h1' | h1' | h1' | hxA | hxB
      · exact absurd h1' h1ne
      · rw [h1']
        have hbS₂ : b ∈ S₂ := Finset.mem_insert_self _ _
        have hbS₄ : b ∈ S₄ := Finset.mem_insert_self _ _
        simp [hbS₂, hbS₄, hbc]
        norm_num
      · rw [h1']
        have hcS₂ : c ∉ S₂ := by simp [S₂, hbc.symm, hA_disj.2.2]
        have hcS₄ : c ∉ S₄ := by simp [S₄, hbc.symm, hB_disj.2.2]
        simp [hcS₂, hcS₄, hbc.symm]
        norm_num
      · have hxS₂ : e.1.1 ∈ S₂ := Finset.mem_insert_of_mem hxA
        have hxS₄ : e.1.1 ∉ S₄ := by
          simp only [S₄, Finset.mem_insert]
          rintro (rfl | hxB)
          · exact hA_disj.2.1 hxA
          · exact Finset.disjoint_left.mp hAB hxA hxB
        have hxb : e.1.1 ≠ b := fun h => hA_disj.2.1 (h ▸ hxA)
        have hxc : e.1.1 ≠ c := fun h => hA_disj.2.2 (h ▸ hxA)
        simp [hxS₂, hxS₄, hxb, hxc]
      · have hxS₂ : e.1.1 ∉ S₂ := by
          simp only [S₂, Finset.mem_insert]
          rintro (rfl | hxA)
          · exact hB_disj.2.1 hxB
          · exact Finset.disjoint_left.mp hAB hxA hxB
        have hxS₄ : e.1.1 ∈ S₄ := Finset.mem_insert_of_mem hxB
        have hxb : e.1.1 ≠ b := fun h => hB_disj.2.1 (h ▸ hxB)
        have hxc : e.1.1 ≠ c := fun h => hB_disj.2.2 (h ▸ hxB)
        simp [hxS₂, hxS₄, hxb, hxc]
    · have hm1 : e ≠ mkEdge a c hac := by
        intro heq
        rw [← mkEdge_eta e, mkEdge_eq_iff (ne_of_lt e.2) hac] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact h1 rfl
        · exact h2 rfl
      have hm2 : e ≠ mkEdge a b hab := by
        intro heq
        rw [← mkEdge_eta e, mkEdge_eq_iff (ne_of_lt e.2) hab] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact h1 rfl
        · exact h2 rfl
      simp [h1, h2, hm1, hm2]

/-- **Lemma A.5 (`lemA5_kn_maxCutSpace_odd`):** for any odd `n ≥ 3`, the max-cut space of `K_n` is
all of `EdgeSlot n → ℝ`, and `maxCutDim K_n = Nat.choose n 2`. -/
theorem lemA5_kn_maxCutSpace_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    maxCutSpace (completeGraph n ℝ) = ⊤ ∧
    maxCutDim (completeGraph n ℝ) = Nat.choose n 2 := by
  have hstep1 : ∀ (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c),
      pairSlotVec a b hab - pairSlotVec a c hac ∈ maxCutSpace (completeGraph n ℝ) := by
    intro a b c hab hac
    by_cases hbc : b = c
    · subst hbc; simp [pairSlotVec]
    · let R : Finset (Fin n) := Finset.univ \ {a, b, c}
      have h3card : ({a, b, c} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hbc]
        · simp [hab, hac]
      have hRcard : R.card = n - 3 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, h3card]
      obtain ⟨m, hm_eq⟩ := hodd
      have hm1 : 1 ≤ m := by omega
      have hhalf_le : m - 1 ≤ R.card := by omega
      obtain ⟨A, hAR, hAcard⟩ := Finset.exists_subset_card_eq hhalf_le
      let B : Finset (Fin n) := R \ A
      have hBcard : B.card = m - 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAR, hRcard, hAcard]; omega
      have hAcard' : A.card = m - 1 := by omega
      have hA_disj : a ∉ A ∧ b ∉ A ∧ c ∉ A := by
        refine ⟨fun ha => ?_, fun hb => ?_, fun hc => ?_⟩
        · have := Finset.mem_sdiff.mp (hAR ha); simp at this
        · have := Finset.mem_sdiff.mp (hAR hb); simp at this
        · have := Finset.mem_sdiff.mp (hAR hc); simp at this
      have hB_disj : a ∉ B ∧ b ∉ B ∧ c ∉ B := by
        refine ⟨fun ha => ?_, fun hb => ?_, fun hc => ?_⟩
        · have := Finset.mem_sdiff.mp (Finset.sdiff_subset ha); simp at this
        · have := Finset.mem_sdiff.mp (Finset.sdiff_subset hb); simp at this
        · have := Finset.mem_sdiff.mp (Finset.sdiff_subset hc); simp at this
      have hAB : Disjoint A B := disjoint_sdiff_self_right
      have hcov : ∀ x : Fin n, x = a ∨ x = b ∨ x = c ∨ x ∈ A ∨ x ∈ B := by
        intro x
        by_cases hxa : x = a; · exact Or.inl hxa
        by_cases hxb : x = b; · exact Or.inr (Or.inl hxb)
        by_cases hxc : x = c; · exact Or.inr (Or.inr (Or.inl hxc))
        have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxa, hxb, hxc]⟩
        by_cases hxA : x ∈ A
        · exact Or.inr (Or.inr (Or.inr (Or.inl hxA)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hxR, hxA⟩))))
      let S₁ : Finset (Fin n) := insert a (insert b A)
      let S₂ : Finset (Fin n) := insert b A
      let S₃ : Finset (Fin n) := insert a (insert b B)
      let S₄ : Finset (Fin n) := insert b B
      have hS₁ : IsMaxCut (completeGraph n ℝ) S₁ := by
        rw [isMaxCut_completeGraph_iff]
        right
        have hc1 : S₁.card = m + 1 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, hAcard']
          · omega
          · exact hA_disj.2.1
          · simp [hab, hA_disj.1]
        omega
      have hS₂ : IsMaxCut (completeGraph n ℝ) S₂ := by
        rw [isMaxCut_completeGraph_iff]
        left
        rw [Finset.card_insert_of_notMem hA_disj.2.1, hAcard']
        omega
      have hS₃ : IsMaxCut (completeGraph n ℝ) S₃ := by
        rw [isMaxCut_completeGraph_iff]
        right
        have hc3 : S₃.card = m + 1 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, hBcard]
          · omega
          · exact hB_disj.2.1
          · simp [hab, hB_disj.1]
        omega
      have hS₄ : IsMaxCut (completeGraph n ℝ) S₄ := by
        rw [isMaxCut_completeGraph_iff]
        left
        rw [Finset.card_insert_of_notMem hB_disj.2.1, hBcard]
        omega
      have hm1' : cutSlotVec (F := ℝ) S₁ ∈ maxCutSpace (completeGraph n ℝ) :=
        Submodule.subset_span ⟨S₁, hS₁, (supportCutVec_completeGraph S₁).symm⟩
      have hm2' : cutSlotVec (F := ℝ) S₂ ∈ maxCutSpace (completeGraph n ℝ) :=
        Submodule.subset_span ⟨S₂, hS₂, (supportCutVec_completeGraph S₂).symm⟩
      have hm3' : cutSlotVec (F := ℝ) S₃ ∈ maxCutSpace (completeGraph n ℝ) :=
        Submodule.subset_span ⟨S₃, hS₃, (supportCutVec_completeGraph S₃).symm⟩
      have hm4' : cutSlotVec (F := ℝ) S₄ ∈ maxCutSpace (completeGraph n ℝ) :=
        Submodule.subset_span ⟨S₄, hS₄, (supportCutVec_completeGraph S₄).symm⟩
      have hcomb : cutSlotVec (F := ℝ) S₁ - cutSlotVec (F := ℝ) S₂ +
          (cutSlotVec (F := ℝ) S₃ - cutSlotVec (F := ℝ) S₄) ∈
          maxCutSpace (completeGraph n ℝ) :=
        Submodule.add_mem _ (Submodule.sub_mem _ hm1' hm2') (Submodule.sub_mem _ hm3' hm4')
      rw [lemA5_step1_vec_eq a b c hab hac hbc A B hA_disj hB_disj hAB hcov] at hcomb
      have hhalf : (1 / 2 : ℝ) • ((2 : ℝ) • (pairSlotVec a c hac - pairSlotVec a b hab)) ∈
          maxCutSpace (completeGraph n ℝ) :=
        Submodule.smul_mem _ _ hcomb
      have hneg : -(pairSlotVec a c hac - pairSlotVec a b hab) =
          pairSlotVec a b hab - pairSlotVec a c hac := by abel
      have hdone : pairSlotVec a c hac - pairSlotVec a b hab ∈
          maxCutSpace (completeGraph n ℝ) := by
        simpa [smul_smul] using hhalf
      rw [← hneg]
      exact Submodule.neg_mem _ hdone
  have hstep2 : ∀ (a b c d : Fin n) (hab : a ≠ b) (hcd : c ≠ d),
      pairSlotVec a b hab - pairSlotVec c d hcd ∈ maxCutSpace (completeGraph n ℝ) := by
    intro a b c d hab hcd
    by_cases hac : a = c
    · subst hac; exact hstep1 a b d hab hcd
    · have hp1 := hstep1 a b c hab hac
      have hp2 := hstep1 c a d (Ne.symm hac) hcd
      have hsym : pairSlotVec c a (Ne.symm hac) = pairSlotVec a c hac := by
        ext e; simp only [pairSlotVec]; rw [mkEdge_symm]
      rw [hsym] at hp2
      have hadd : (pairSlotVec a b hab - pairSlotVec a c hac) +
          (pairSlotVec a c hac - pairSlotVec c d hcd) =
          pairSlotVec a b hab - pairSlotVec c d hcd := by abel
      rw [← hadd]
      exact Submodule.add_mem _ hp1 hp2
  have hstep3 : ∀ (a b : Fin n) (hab : a ≠ b),
      pairSlotVec a b hab ∈ maxCutSpace (completeGraph n ℝ) := by
    intro a b hab
    obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq
      (show n / 2 ≤ (Finset.univ : Finset (Fin n)).card by simp; omega)
    have hSmax : IsMaxCut (completeGraph n ℝ) S := by
      rw [isMaxCut_completeGraph_iff]; left; exact hScard
    have hSin : cutSlotVec (F := ℝ) S ∈ maxCutSpace (completeGraph n ℝ) :=
      Submodule.subset_span ⟨S, hSmax, (supportCutVec_completeGraph S).symm⟩
    let E_S := Finset.univ.filter (edgeCrosses S)
    have hsum_diff : (∑ e ∈ E_S, (pairSlotVec a b hab - pairSlotVec e.1.1 e.1.2 (ne_of_lt e.2))) ∈
        maxCutSpace (completeGraph n ℝ) :=
      Submodule.sum_mem _ fun e _ => hstep2 a b e.1.1 e.1.2 hab (ne_of_lt e.2)
    have hsum_eq : (∑ e ∈ E_S, (pairSlotVec a b hab - pairSlotVec e.1.1 e.1.2 (ne_of_lt e.2))) +
        cutSlotVec (F := ℝ) S = (E_S.card : ℝ) • pairSlotVec a b hab := by
      rw [Finset.sum_sub_distrib, ← cutSlotVec_eq_sum_pairSlotVec, sub_add_cancel]
      ext e
      simp [Finset.sum_const, nsmul_eq_mul]
    have hmul_in : (E_S.card : ℝ) • pairSlotVec a b hab ∈ maxCutSpace (completeGraph n ℝ) := by
      rw [← hsum_eq]
      exact Submodule.add_mem _ hsum_diff hSin
    have hcard_pos : 0 < E_S.card := by
      have hc : (E_S.card : ℝ) = cutWeight (completeGraph n ℝ) S := by
        unfold cutWeight completeGraph E_S
        rw [← Finset.sum_filter]
        simp
      rw [cutWeight_completeGraph, hScard] at hc
      have hnat : E_S.card = (n / 2) * (n - n / 2) := by exact_mod_cast hc
      rw [hnat]
      exact Nat.mul_pos (by omega) (by omega)
    have hne : (E_S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    have hdiv := Submodule.smul_mem (maxCutSpace (completeGraph n ℝ)) ((E_S.card : ℝ)⁻¹) hmul_in
    simpa [smul_smul, inv_mul_cancel₀ hne] using hdiv
  have htop : maxCutSpace (completeGraph n ℝ) = ⊤ := by
    rw [eq_top_iff, ← span_pairSlotVec_eq_top n, Submodule.span_le]
    rintro v ⟨a, b, hab, rfl⟩
    exact hstep3 a b hab
  refine ⟨htop, ?_⟩
  unfold maxCutDim
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, card_edgeSlot]

/-- **Lemma A.6 (`lemA6_kn_maxCutDim_even_ge`):** for any even `n ≥ 4`,
`maxCutDim K_n ≥ Nat.choose (n - 1) 2`. -/
theorem lemA6_kn_maxCutDim_even_ge {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    Nat.choose (n - 1) 2 ≤ maxCutDim (completeGraph n ℝ) := by
  obtain ⟨m, rfl⟩ := heven
  have hm2 : 2 ≤ m := by omega
  have hodd : Odd (m + m - 1) := ⟨m - 1, by omega⟩
  have h3 : 3 ≤ m + m - 1 := by omega
  let lastV : Fin (m + m) := ⟨m + m - 1, by omega⟩
  let castV : Fin (m + m - 1) ↪ Fin (m + m) :=
    ⟨fun i => ⟨i.1, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩
  let embedEdge : EdgeSlot (m + m - 1) → EdgeSlot (m + m) := fun e =>
    ⟨(castV e.1.1, castV e.1.2), e.2⟩
  let P : (EdgeSlot (m + m) → ℝ) →ₗ[ℝ] (EdgeSlot (m + m - 1) → ℝ) :=
    { toFun := fun w e => w (embedEdge e)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hmap_top : Submodule.map P (maxCutSpace (completeGraph (m + m) ℝ)) = ⊤ := by
    rw [eq_top_iff, ← (lemA5_kn_maxCutSpace_odd h3 hodd).1, maxCutSpace, Submodule.span_le]
    rintro v ⟨T, hT, rfl⟩
    rw [supportCutVec_completeGraph]
    let T' : Finset (Fin (m + m - 1)) :=
      if T.card = (m + m - 1) / 2 then T else Finset.univ \ T
    have hT'_card : T'.card = m - 1 := by
      rw [isMaxCut_completeGraph_iff] at hT
      dsimp only [T']
      split_ifs with hTc
      · omega
      · have hTc2 : T.card = (m + m - 1) - (m + m - 1) / 2 := by
          rcases hT with h1 | h2
          · exact absurd h1 hTc
          · exact h2
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
    have hT'_vec : cutSlotVec (F := ℝ) T' = cutSlotVec (F := ℝ) T := by
      dsimp only [T']
      split_ifs
      · rfl
      · ext e
        simp only [cutSlotVec, edgeCrosses_sdiff_univ]
    rw [← hT'_vec]
    let S : Finset (Fin (m + m)) := insert lastV (T'.map castV)
    have hlast_not : lastV ∉ T'.map castV := by
      simp only [Finset.mem_map, not_exists, not_and]
      intro x _ hx
      have h1 : (castV x).1 = lastV.1 := congrArg Fin.val hx
      change x.1 = m + m - 1 at h1
      have hxlt := x.2
      omega
    have hScard : S.card = m := by
      dsimp only [S]
      rw [Finset.card_insert_of_notMem hlast_not, Finset.card_map, hT'_card]
      omega
    have hSmax : IsMaxCut (completeGraph (m + m) ℝ) S := by
      rw [isMaxCut_completeGraph_iff]; left; omega
    refine ⟨cutSlotVec (F := ℝ) S,
      Submodule.subset_span ⟨S, hSmax, (supportCutVec_completeGraph S).symm⟩, ?_⟩
    ext e
    dsimp only [P]
    unfold cutSlotVec edgeCrosses
    have hmem1 : castV e.1.1 ∈ S ↔ e.1.1 ∈ T' := by
      dsimp only [S]
      simp only [Finset.mem_insert, Finset.mem_map]
      constructor
      · rintro (heq | ⟨x, hx, hxeq⟩)
        · have h1 : (castV e.1.1).1 = lastV.1 := congrArg Fin.val heq
          change e.1.1.1 = m + m - 1 at h1
          have helt := e.1.1.2
          omega
        · exact castV.injective hxeq ▸ hx
      · intro h; exact Or.inr ⟨e.1.1, h, rfl⟩
    have hmem2 : castV e.1.2 ∈ S ↔ e.1.2 ∈ T' := by
      dsimp only [S]
      simp only [Finset.mem_insert, Finset.mem_map]
      constructor
      · rintro (heq | ⟨x, hx, hxeq⟩)
        · have h1 : (castV e.1.2).1 = lastV.1 := congrArg Fin.val heq
          change e.1.2.1 = m + m - 1 at h1
          have helt := e.1.2.2
          omega
        · exact castV.injective hxeq ▸ hx
      · intro h; exact Or.inr ⟨e.1.2, h, rfl⟩
    simp [embedEdge, hmem1, hmem2]
  have hrank : Module.finrank ℝ (EdgeSlot (m + m - 1) → ℝ) ≤
      maxCutDim (completeGraph (m + m) ℝ) := by
    calc Module.finrank ℝ (EdgeSlot (m + m - 1) → ℝ)
        = Module.finrank ℝ (⊤ : Submodule ℝ (EdgeSlot (m + m - 1) → ℝ)) :=
          (finrank_top _ _).symm
      _ = Module.finrank ℝ (Submodule.map P (maxCutSpace (completeGraph (m + m) ℝ))) := by
          rw [hmap_top]
      _ ≤ Module.finrank ℝ (maxCutSpace (completeGraph (m + m) ℝ)) :=
          Submodule.finrank_map_le P _
  rw [Module.finrank_fintype_fun_eq_card, card_edgeSlot] at hrank
  exact hrank

/-- Incidence indicator of vertex `i` on edge slot `e`. -/
noncomputable def degSlotVec {n : ℕ} (i : Fin n) : EdgeSlot n → ℝ :=
  fun e => if e.1.1 = i ∨ e.1.2 = i then 1 else 0

/-- For `n ≥ 4` even and any max cut `S` of `K_n`, `slotDot (degSlotVec i) (cutSlotVec S) = n / 2`. -/
theorem slotDot_degSlotVec_maxCut_even {n : ℕ} (heven : Even n) (i : Fin n)
    {S : Finset (Fin n)} (hS : IsMaxCut (completeGraph n ℝ) S) :
    slotDot (degSlotVec i) (cutSlotVec (F := ℝ) S) = (n / 2 : ℕ) := by
  obtain ⟨m, rfl⟩ := heven
  rw [isMaxCut_completeGraph_iff] at hS
  have hScard : S.card = m := by rcases hS with h1 | h2 <;> omega
  have hcompl : (Finset.univ \ S).card = m := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hScard]; omega
  let T : Finset (Fin (m + m)) := if i ∈ S then Finset.univ \ S else S
  have hTcard : T.card = m := by dsimp only [T]; split_ifs <;> assumption
  have hiT : i ∉ T := by by_cases hi : i ∈ S <;> simp [T, hi]
  have hsum_eq : slotDot (degSlotVec i) (cutSlotVec (F := ℝ) S) = (T.card : ℝ) := by
    unfold slotDot degSlotVec cutSlotVec edgeCrosses
    have hbij : (Finset.univ.filter fun e : EdgeSlot (m + m) =>
        (e.1.1 = i ∨ e.1.2 = i) ∧ (e.1.1 ∈ S) ≠ (e.1.2 ∈ S)).card = T.card := by
      refine Finset.card_bij
        (fun e _ => if e.1.1 = i then e.1.2 else e.1.1) ?_ ?_ ?_
      · intro e he
        obtain ⟨hinc, hcr⟩ := (Finset.mem_filter.mp he).2
        dsimp only [T]
        rcases hinc with rfl | rfl
        · simp only [↓reduceIte]
          split_ifs with hi
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h2 => hcr (by simp [hi, h2])⟩
          · by_contra h2; exact hcr (by simp [hi, h2])
        · have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
          simp only [hne, ↓reduceIte]
          split_ifs with hi
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h1 => hcr (by simp [hi, h1])⟩
          · by_contra h1; exact hcr (by simp [hi, h1])
      · intro e₁ he₁ e₂ he₂ heq
        obtain ⟨hinc₁, _⟩ := (Finset.mem_filter.mp he₁).2
        obtain ⟨hinc₂, _⟩ := (Finset.mem_filter.mp he₂).2
        split_ifs at heq with h1 h2 h2
        · apply Subtype.ext; apply Prod.ext; exact h1.trans h2.symm; exact heq
        · rw [← mkEdge_eta e₁, ← mkEdge_eta e₂]
          rw [mkEdge_eq_iff (ne_of_lt e₁.2) (ne_of_lt e₂.2)]
          right
          rcases hinc₂ with h2' | h2'
          · exact absurd h2' h2
          · exact ⟨h1.trans h2'.symm, heq⟩
        · rw [← mkEdge_eta e₁, ← mkEdge_eta e₂]
          rw [mkEdge_eq_iff (ne_of_lt e₁.2) (ne_of_lt e₂.2)]
          right
          rcases hinc₁ with h1' | h1'
          · exact absurd h1' h1
          · exact ⟨heq, h1'.trans h2.symm⟩
        · rcases hinc₁ with h1' | h1'
          · exact absurd h1' h1
          · rcases hinc₂ with h2' | h2'
            · exact absurd h2' h2
            · exact Subtype.ext (Prod.ext heq (h1'.trans h2'.symm))
      · intro j hj
        have hji : j ≠ i := fun h => hiT (h ▸ hj)
        refine ⟨mkEdge i j hji.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · unfold mkEdge
          split_ifs with hlt
          · left; rfl
          · right; rfl
        · change edgeCrosses S (mkEdge i j hji.symm)
          rw [edgeCrosses_mkEdge]
          dsimp only [T] at hj
          split_ifs at hj with hi
          · have hjS := (Finset.mem_sdiff.mp hj).2
            simp [hi, hjS]
          · simp [hi, hj]
        · unfold mkEdge
          by_cases hlt : i < j
          · simp [hlt]
          · simp [hlt, hji]
    calc ∑ e : EdgeSlot (m + m),
            (if e.1.1 = i ∨ e.1.2 = i then 1 else 0) * (if edgeCrosses S e then (1 : ℝ) else 0)
        = ∑ e : EdgeSlot (m + m),
            (if (e.1.1 = i ∨ e.1.2 = i) ∧ (e.1.1 ∈ S) ≠ (e.1.2 ∈ S) then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases h1 : e.1.1 = i ∨ e.1.2 = i <;> by_cases h2 : edgeCrosses S e <;>
            simp [h1, h2, edgeCrosses]
      _ = ∑ e ∈ Finset.univ.filter (fun e : EdgeSlot (m + m) =>
            (e.1.1 = i ∨ e.1.2 = i) ∧ (e.1.1 ∈ S) ≠ (e.1.2 ∈ S)), (1 : ℝ) := by
          rw [← Finset.sum_filter]
      _ = ((Finset.univ.filter fun e : EdgeSlot (m + m) =>
            (e.1.1 = i ∨ e.1.2 = i) ∧ (e.1.1 ∈ S) ≠ (e.1.2 ∈ S)).card : ℝ) := by simp
      _ = (T.card : ℝ) := by exact_mod_cast hbij
  rw [hsum_eq, hTcard]
  have hm_eq : (m + m) / 2 = m := by omega
  rw [hm_eq]

/-- **Lemma A.7 (`lemA7_kn_maxCutDim_even_le_and_char`):** for any even `n ≥ 4`,
`maxCutDim K_n ≤ Nat.choose (n - 1) 2`, and `maxCutSpace K_n` equals the space of all edge-weight
vectors with identical total weight incident to every vertex. -/
theorem lemA7_kn_maxCutDim_even_le_and_char {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    maxCutDim (completeGraph n ℝ) ≤ Nat.choose (n - 1) 2 ∧
    maxCutSpace (completeGraph n ℝ) =
      { toAddSubmonoid :=
          { carrier := { w : EdgeSlot n → ℝ | ∀ i j : Fin n,
              slotDot (degSlotVec i) w = slotDot (degSlotVec j) w }
            add_mem' := fun ha hb i j => by
              change slotDot (degSlotVec i) (_ + _) = slotDot (degSlotVec j) (_ + _)
              have hai := ha i j
              have hbi := hb i j
              unfold slotDot at hai hbi ⊢
              simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
              linarith
            zero_mem' := fun i j => by simp [slotDot] }
        smul_mem' := fun c _ ha i j => by
          change slotDot (degSlotVec i) (c • _) = slotDot (degSlotVec j) (c • _)
          have hai := ha i j
          unfold slotDot at hai ⊢
          simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]
          rw [hai] } := by
  let lastV : Fin n := ⟨n - 1, by omega⟩
  let degEqSpace : Submodule ℝ (EdgeSlot n → ℝ) :=
    { toAddSubmonoid :=
        { carrier := { w : EdgeSlot n → ℝ | ∀ i j : Fin n,
            slotDot (degSlotVec i) w = slotDot (degSlotVec j) w }
          add_mem' := fun ha hb i j => by
            change slotDot (degSlotVec i) (_ + _) = slotDot (degSlotVec j) (_ + _)
            have hai := ha i j
            have hbi := hb i j
            unfold slotDot at hai hbi ⊢
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
            linarith
          zero_mem' := fun i j => by simp [slotDot] }
      smul_mem' := fun c _ ha i j => by
        change slotDot (degSlotVec i) (c • _) = slotDot (degSlotVec j) (c • _)
        have hai := ha i j
        unfold slotDot at hai ⊢
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]
        rw [hai] }
  have hle_deg : maxCutSpace (completeGraph n ℝ) ≤ degEqSpace := by
    rw [maxCutSpace, Submodule.span_le]
    rintro v ⟨S, hS, rfl⟩ i j
    rw [supportCutVec_completeGraph]
    rw [slotDot_degSlotVec_maxCut_even heven i hS, slotDot_degSlotVec_maxCut_even heven j hS]
  let Ψ : (EdgeSlot n → ℝ) →ₗ[ℝ] (Fin (n - 1) → ℝ) :=
    { toFun := fun w k =>
        slotDot (degSlotVec ⟨k.1, by omega⟩) w - slotDot (degSlotVec lastV) w
      map_add' := fun w₁ w₂ => by
        ext k
        simp only [Pi.add_apply, slotDot, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c w => by
        ext k
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, slotDot, mul_left_comm,
          ← Finset.mul_sum]
        ring }
  have hker_eq : LinearMap.ker Ψ = degEqSpace := by
    ext w
    rw [LinearMap.mem_ker]
    constructor
    · intro h i j
      have hi : slotDot (degSlotVec i) w = slotDot (degSlotVec lastV) w := by
        by_cases hlast : i = lastV
        · rw [hlast]
        · have hilt : i.1 < n - 1 := by
            have := i.2
            have hne : i.1 ≠ n - 1 := fun h => hlast (Fin.ext h)
            omega
          have hk : slotDot (degSlotVec i) w - slotDot (degSlotVec lastV) w = 0 := by
            have hk0 := congrFun h ⟨i.1, hilt⟩
            change slotDot (degSlotVec ⟨i.1, _⟩) w - slotDot (degSlotVec lastV) w = 0 at hk0
            simpa [show (⟨i.1, hilt.trans (by omega)⟩ : Fin n) = i from Fin.ext rfl] using hk0
          linarith
      have hj : slotDot (degSlotVec j) w = slotDot (degSlotVec lastV) w := by
        by_cases hlast : j = lastV
        · rw [hlast]
        · have hjlt : j.1 < n - 1 := by
            have := j.2
            have hne : j.1 ≠ n - 1 := fun h => hlast (Fin.ext h)
            omega
          have hk : slotDot (degSlotVec j) w - slotDot (degSlotVec lastV) w = 0 := by
            have hk0 := congrFun h ⟨j.1, hjlt⟩
            change slotDot (degSlotVec ⟨j.1, _⟩) w - slotDot (degSlotVec lastV) w = 0 at hk0
            simpa [show (⟨j.1, hjlt.trans (by omega)⟩ : Fin n) = j from Fin.ext rfl] using hk0
          linarith
      exact hi.trans hj.symm
    · intro hw
      ext k
      exact sub_eq_zero.mpr (hw ⟨k.1, by omega⟩ lastV)
  have hsurj : LinearMap.range Ψ = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hbasis : ∀ k : Fin (n - 1),
        (fun i : Fin (n - 1) => if i = k then (1 : ℝ) else 0) ∈ LinearMap.range Ψ := by
      intro k
      have hk1 : ∃ j : Fin (n - 1), j ≠ k := by
        have h0lt : 0 < n - 1 := by omega
        have h1lt : 1 < n - 1 := by omega
        have hklt := k.2
        rcases eq_or_ne k.1 0 with hk0 | hk0
        · exact ⟨⟨1, h1lt⟩, Fin.ne_of_val_ne (by dsimp only; omega)⟩
        · exact ⟨⟨0, h0lt⟩, Fin.ne_of_val_ne (by dsimp only; omega)⟩
      obtain ⟨j, hjk⟩ := hk1
      have hk2 : ∃ l : Fin (n - 1), l ≠ k ∧ l ≠ j := by
        have hcard : ({k, j} : Finset (Fin (n - 1))).card ≤ 2 :=
          (Finset.card_insert_le _ _).trans (by simp)
        have hlt : ({k, j} : Finset (Fin (n - 1))).card <
            (Finset.univ : Finset (Fin (n - 1))).card := by
          rw [Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨l, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, not_or, true_and] at hl
        exact ⟨l, hl.1, hl.2⟩
      obtain ⟨l, hlk, hlj⟩ := hk2
      let kv : Fin n := ⟨k.1, by omega⟩
      let jv : Fin n := ⟨j.1, by omega⟩
      let lv : Fin n := ⟨l.1, by omega⟩
      have hkjv : kv ≠ jv := fun h => hjk (Fin.ext (by simpa using congrArg Fin.val h)).symm
      have hklv : kv ≠ lv := fun h => hlk (Fin.ext (by simpa using congrArg Fin.val h)).symm
      have hjlv : jv ≠ lv := fun h => hlj (Fin.ext (by simpa using congrArg Fin.val h)).symm
      have hdot_pair : ∀ (a b : Fin n) (hab : a ≠ b) (ha : a ≠ lastV) (hb : b ≠ lastV)
          (t : Fin (n - 1)),
          Ψ (pairSlotVec a b hab) t =
            (if (⟨t.1, by omega⟩ : Fin n) = a then 1 else 0) +
            (if (⟨t.1, by omega⟩ : Fin n) = b then 1 else 0) := by
        intro a b hab ha hb t
        let tv : Fin n := ⟨t.1, by omega⟩
        have htv_last : tv ≠ lastV := fun h => by
          have hv : tv.1 = lastV.1 := congrArg Fin.val h
          dsimp [tv, lastV] at hv; have := t.2; omega
        have hsingle : ∀ x : Fin n,
            slotDot (degSlotVec x) (pairSlotVec a b hab) =
              if x = a ∨ x = b then 1 else 0 := by
          intro x
          unfold slotDot degSlotVec pairSlotVec
          rw [Finset.sum_eq_single (mkEdge a b hab)]
          · have hinc : ((mkEdge a b hab).1.1 = x ∨ (mkEdge a b hab).1.2 = x) ↔
                (x = a ∨ x = b) := by
              unfold mkEdge
              split_ifs <;> tauto
            simp [hinc]
          · intro e _ hne; simp [hne]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        change slotDot (degSlotVec tv) (pairSlotVec a b hab) -
          slotDot (degSlotVec lastV) (pairSlotVec a b hab) =
          (if tv = a then 1 else 0) + (if tv = b then 1 else 0)
        rw [hsingle tv, hsingle lastV]
        have hlast_ab : ¬(lastV = a ∨ lastV = b) := by
          rintro (h | h)
          · exact ha h.symm
          · exact hb h.symm
        simp only [hlast_ab, ↓reduceIte, sub_zero]
        by_cases hta : tv = a
        · have htb : tv ≠ b := fun h => hab (hta.symm.trans h)
          simp [hta, htb, hab]
        · by_cases htb : tv = b <;> simp [hta, htb, hab.symm]
      have hka : kv ≠ lastV := fun h => by
        have hv : kv.1 = lastV.1 := congrArg Fin.val h
        dsimp [kv, lastV] at hv; have := k.2; omega
      have hja : jv ≠ lastV := fun h => by
        have hv : jv.1 = lastV.1 := congrArg Fin.val h
        dsimp [jv, lastV] at hv; have := j.2; omega
      have hla : lv ≠ lastV := fun h => by
        have hv : lv.1 = lastV.1 := congrArg Fin.val h
        dsimp [lv, lastV] at hv; have := l.2; omega
      let w0 := (1 / 2 : ℝ) •
        (pairSlotVec kv jv hkjv + pairSlotVec kv lv hklv - pairSlotVec jv lv hjlv)
      refine ⟨w0, ?_⟩
      ext i
      simp only [w0, map_smul, map_sub, map_add, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
        smul_eq_mul]
      rw [hdot_pair kv jv hkjv hka hja i, hdot_pair kv lv hklv hka hla i,
        hdot_pair jv lv hjlv hja hla i]
      have hcast_inj : ∀ a b : Fin (n - 1),
          (⟨a.1, by omega⟩ : Fin n) = ⟨b.1, by omega⟩ ↔ a = b := fun a b =>
        ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => by subst h; rfl⟩
      by_cases hik : i = k
      · rw [hik]
        simp [kv, jv, lv, hcast_inj, hjk.symm, hlk.symm, hik]
        norm_num
      · by_cases hij : i = j
        · rw [hij]
          simp [kv, jv, lv, hcast_inj, hjk, hlj.symm, hik]
        · by_cases hil : i = l
          · rw [hil]
            simp [kv, jv, lv, hcast_inj, hlk, hlj, hik]
          · simp [kv, jv, lv, hcast_inj, hik, hij, hil]
    have hy : y = ∑ k : Fin (n - 1),
        y k • (fun i : Fin (n - 1) => if i = k then (1 : ℝ) else 0) := by
      ext i
      simp [Finset.sum_apply]
    rw [hy]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hbasis k)
  have hrank_deg : Module.finrank ℝ degEqSpace = Nat.choose (n - 1) 2 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker Ψ
    rw [hsurj, hker_eq, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Module.finrank_fintype_fun_eq_card, card_edgeSlot] at hrk
    have hchoose : Nat.choose n 2 = Nat.choose (n - 1) 2 + (n - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      simp
    omega
  have hle_rank : maxCutDim (completeGraph n ℝ) ≤ Nat.choose (n - 1) 2 := by
    unfold maxCutDim
    calc Module.finrank ℝ (maxCutSpace (completeGraph n ℝ))
        ≤ Module.finrank ℝ degEqSpace := Submodule.finrank_mono hle_deg
      _ = Nat.choose (n - 1) 2 := hrank_deg
  refine ⟨hle_rank, ?_⟩
  have hge_rank : Nat.choose (n - 1) 2 ≤ maxCutDim (completeGraph n ℝ) :=
    lemA6_kn_maxCutDim_even_ge hn heven
  have hfin_eq : Module.finrank ℝ (maxCutSpace (completeGraph n ℝ)) = Module.finrank ℝ degEqSpace := by
    unfold maxCutDim at hge_rank hle_rank
    omega
  exact Submodule.eq_of_le_of_finrank_le hle_deg hfin_eq.ge

/-- **Lemma A.4 (`lemA4_kn_maxCutDim`):** for `n ≥ 3`, `maxCutDim K_n = choose n 2` if `n` is odd
and `choose (n - 1) 2` if `n` is even. -/
theorem lemA4_kn_maxCutDim {n : ℕ} (hn : 3 ≤ n) :
    maxCutDim (completeGraph n ℝ) =
      if Odd n then Nat.choose n 2 else Nat.choose (n - 1) 2 := by
  by_cases hodd : Odd n
  · simp [hodd, (lemA5_kn_maxCutSpace_odd hn hodd).2]
  · have heven : Even n := Nat.not_odd_iff_even.mp hodd
    have hn4 : 4 ≤ n := by obtain ⟨m, rfl⟩ := heven; omega
    simp only [hodd, ↓reduceIte]
    exact le_antisymm (lemA7_kn_maxCutDim_even_le_and_char hn4 heven).1
      (lemA6_kn_maxCutDim_even_ge hn4 heven)

/-- **Theorem A.1 (`thmA1_exact_maxCut_query_lb`):** for `n ≥ 3`, any deterministic `CutQueryTree`
computing the exact max-cut value of every weighted graph on `n` vertices must make at least
`Nat.choose n 2` queries when `n` is odd and at least `Nat.choose (n - 1) 2` queries when `n` is
even. -/
theorem thmA1_exact_maxCut_query_lb {n d : ℕ} (hn : 3 ≤ n)
    {T : CutQueryTree n ℝ ℝ d} (hT : SolvesExactMaxCutValue n ℝ T) :
    (Odd n → Nat.choose n 2 ≤ d) ∧ (Even n → Nat.choose (n - 1) 2 ≤ d) := by
  have hle := lemA3_maxCutDim_le_queries (completeGraph n ℝ) hT
  rw [lemA4_kn_maxCutDim hn] at hle
  constructor
  · intro hodd; simp only [hodd, ↓reduceIte] at hle; exact hle
  · intro heven
    have hnodd : ¬ Odd n := Nat.not_odd_iff_even.mpr heven
    simp only [hnodd, ↓reduceIte] at hle
    exact hle

end AppendixA

/-! ## Section 3: `Appendix A.1` Exact Maximum Spanning Forest / Tree Dimension -/

section AppendixA1

/-- An edge set `E : Finset (EdgeSlot n)` is connected iff every nontrivial vertex cut is
crossed by at least one edge in `E`. -/
def EdgeSetConnected (n : ℕ) (E : Finset (EdgeSlot n)) : Prop :=
  ∀ S : Finset (Fin n), IsNontrivialCut n S → ∃ e ∈ E, edgeCrosses S e

/-- Decidability instance for `EdgeSetConnected`. -/
instance instDecidableEdgeSetConnected (n : ℕ) (E : Finset (EdgeSlot n)) :
    Decidable (EdgeSetConnected n E) :=
  inferInstanceAs (Decidable (∀ S : Finset (Fin n), IsNontrivialCut n S → ∃ e ∈ E, edgeCrosses S e))

/-- An edge set `E` forms a spanning tree on `Fin n` iff `E.card + 1 = n` and `E` is connected. -/
def IsSpanningTree (n : ℕ) (E : Finset (EdgeSlot n)) : Prop :=
  E.card + 1 = n ∧ EdgeSetConnected n E

/-- Decidability instance for `IsSpanningTree`. -/
instance instDecidableIsSpanningTree (n : ℕ) (E : Finset (EdgeSlot n)) :
    Decidable (IsSpanningTree n E) :=
  inferInstanceAs (Decidable (E.card + 1 = n ∧ EdgeSetConnected n E))

/-- `G` is connected iff its support edges are connected. -/
def IsConnectedWeighted (n : ℕ) (G : WeightedGraph n ℝ) : Prop :=
  EdgeSetConnected n (supportEdges G)

/-- Spanning tree indicator vector `a(T) ∈ ℝ^{EdgeSlot n}` (`Definition A.8`). -/
noncomputable def treeVec {n : ℕ} (T : Finset (EdgeSlot n)) : EdgeSlot n → ℝ :=
  fun e => if e ∈ T then 1 else 0

/-- Total weight of edge set `T` in `G` (`w^T a(T)`). -/
noncomputable def treeWeight {n : ℕ} (G : WeightedGraph n ℝ) (T : Finset (EdgeSlot n)) : ℝ :=
  slotDot (treeVec T) G.w

/-- Set of all spanning trees supported in `supportEdges G`. -/
noncomputable def spanningTreesOf {n : ℕ} (G : WeightedGraph n ℝ) : Finset (Finset (EdgeSlot n)) :=
  Finset.univ.filter fun E => E ⊆ supportEdges G ∧ IsSpanningTree n E

/-- Maximum spanning tree weight of a weighted graph `G` (`0` if `G` has no spanning tree). -/
noncomputable def maxTreeWeight {n : ℕ} (G : WeightedGraph n ℝ) : ℝ :=
  if h : (spanningTreesOf G).Nonempty then
    ((spanningTreesOf G).image (treeWeight G)).max' (Finset.Nonempty.image h (treeWeight G))
  else 0

/-- Every spanning tree of `G` has weight at most `maxTreeWeight G`. -/
theorem treeWeight_le_maxTreeWeight {n : ℕ} (G : WeightedGraph n ℝ) {T : Finset (EdgeSlot n)}
    (hT : T ∈ spanningTreesOf G) :
    treeWeight G T ≤ maxTreeWeight G := by
  have hne : (spanningTreesOf G).Nonempty := ⟨T, hT⟩
  unfold maxTreeWeight
  split_ifs
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hT)

/-- Predicate: `T` is a maximum spanning tree (MST) of `G`. -/
def IsMST {n : ℕ} (G : WeightedGraph n ℝ) (T : Finset (EdgeSlot n)) : Prop :=
  T ∈ spanningTreesOf G ∧ treeWeight G T = maxTreeWeight G

/-- Max-tree space of `G` (`Definition A.9`): linear span of `{treeVec T | IsMST G T}`. -/
def maxTreeSpace {n : ℕ} (G : WeightedGraph n ℝ) : Submodule ℝ (EdgeSlot n → ℝ) :=
  Submodule.span ℝ { v : EdgeSlot n → ℝ | ∃ T : Finset (EdgeSlot n), IsMST G T ∧ v = treeVec T }

/-- Max-tree dimension of `G` (`Definition A.9`): `finrank ℝ (maxTreeSpace G)`. -/
noncomputable def maxTreeDim {n : ℕ} (G : WeightedGraph n ℝ) : ℕ :=
  Module.finrank ℝ (maxTreeSpace G)

/-- Deterministic `CutQueryTree` solves exact maximum spanning tree weight on all weighted graphs
with at least one spanning tree. -/
def SolvesExactMSTWeight (n : ℕ) {d : ℕ} (Alg : CutQueryTree n ℝ ℝ d) : Prop :=
  ∀ G : WeightedGraph n ℝ, (spanningTreesOf G).Nonempty → Alg.eval G = maxTreeWeight G

/-- **Lemma A.10 (`lemA10_maxTreeDim_le_queries`):** any deterministic `CutQueryTree` computing
`maxTreeWeight` on all connected graphs of `n` vertices requires at least `maxTreeDim G` queries
for every weighted graph `G` with `(spanningTreesOf G).Nonempty`. -/
theorem lemA10_maxTreeDim_le_queries {n d : ℕ} (G : WeightedGraph n ℝ)
    (hconn : (spanningTreesOf G).Nonempty)
    {Alg : CutQueryTree n ℝ ℝ d} (hAlg : SolvesExactMSTWeight n Alg) :
    maxTreeDim G ≤ d := by
  by_contra hlt
  push Not at hlt
  let Q : List (Finset (Fin n)) := Alg.traceQueries G
  let Φ : maxTreeSpace G →ₗ[ℝ] (Fin Q.length → ℝ) :=
    { toFun := fun z i => slotDot (cutSlotVec (F := ℝ) Q[i]) z.1
      map_add' := fun z₁ z₂ => by
        ext i
        simp only [Submodule.coe_add, Pi.add_apply, slotDot, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c z => by
        ext i
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, slotDot,
          mul_left_comm, ← Finset.mul_sum] }
  have hfin : Module.finrank ℝ (Fin Q.length → ℝ) < Module.finrank ℝ (maxTreeSpace G) := by
    rw [Module.finrank_fin_fun]
    have hlen : Q.length = d := Alg.traceQueriesOracle_length (cutWeight G)
    unfold maxTreeDim at hlt
    omega
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := by
    intro hker
    have hinj : Function.Injective Φ := LinearMap.ker_eq_bot.mp hker
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    unfold maxTreeDim at hlt
    omega
  obtain ⟨zsub, hzmem_ker, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let z : EdgeSlot n → ℝ := zsub.1
  have hz_space : z ∈ maxTreeSpace G := zsub.2
  have hz_ne0 : z ≠ 0 := fun h => hz_ne (Subtype.ext h)
  have hz_supp : ∀ e : EdgeSlot n, e ∉ supportEdges G → z e = 0 := by
    let suppSub : Submodule ℝ (EdgeSlot n → ℝ) :=
      { toAddSubmonoid :=
          { carrier := { v | ∀ e ∉ supportEdges G, v e = 0 }
            add_mem' := fun ha hb e he => by simp [ha e he, hb e he]
            zero_mem' := fun _ _ => rfl }
        smul_mem' := fun c _ ha e he => by simp [ha e he] }
    have hsub : maxTreeSpace G ≤ suppSub := by
      rw [maxTreeSpace, Submodule.span_le]
      rintro v ⟨T, hT, rfl⟩ e he
      have hT_sub : T ⊆ supportEdges G := (Finset.mem_filter.mp hT.1).2.1
      have heT : e ∉ T := fun h => he (hT_sub h)
      simp [suppSub, treeVec, heT]
    exact hsub hz_space
  have hz_orth : ∀ S ∈ Q, slotDot (cutSlotVec (F := ℝ) S) z = 0 := by
    intro S hS
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hS
    have hi0 := congrFun (LinearMap.mem_ker.mp hzmem_ker) ⟨i, hi⟩
    simpa [Φ] using hi0
  have hmst_ex : ∃ T : Finset (EdgeSlot n), IsMST G T ∧ slotDot (treeVec T) z ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have horth_self : slotDot z z = 0 := by
      let orthSub : Submodule ℝ (EdgeSlot n → ℝ) :=
        { toAddSubmonoid :=
            { carrier := { v | slotDot v z = 0 }
              add_mem' := fun {a b} ha hb => by
                change slotDot (a + b) z = 0
                have ha' : slotDot a z = 0 := ha
                have hb' : slotDot b z = 0 := hb
                unfold slotDot at ha' hb' ⊢
                simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
                linarith
              zero_mem' := by change slotDot 0 z = 0; simp [slotDot] }
          smul_mem' := fun c {a} ha => by
            change slotDot (c • a) z = 0
            have ha' : slotDot a z = 0 := ha
            unfold slotDot at ha' ⊢
            simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
            rw [ha', mul_zero] }
      have hsub : maxTreeSpace G ≤ orthSub := by
        rw [maxTreeSpace, Submodule.span_le]
        rintro v ⟨T, hT, rfl⟩
        exact hnone T hT
      exact hsub hz_space
    have hsq0 : ∀ e : EdgeSlot n, z e * z e = 0 := by
      intro e
      have hsum0 : ∑ e' : EdgeSlot n, z e' * z e' = 0 := horth_self
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun e' _ => mul_self_nonneg (z e'))).mp
        hsum0 e (Finset.mem_univ e)
    apply hz_ne0
    ext e
    exact mul_self_eq_zero.mp (hsq0 e)
  obtain ⟨T, hT, hTz_ne⟩ := hmst_ex
  let z' : EdgeSlot n → ℝ := if 0 < slotDot (treeVec T) z then z else -z
  have hz'_pos : 0 < slotDot (treeVec T) z' := by
    dsimp only [z']
    split_ifs with hp
    · exact hp
    · have hneg : slotDot (treeVec T) z < 0 := lt_of_le_of_ne (not_lt.mp hp) hTz_ne
      rw [show slotDot (treeVec T) (-z) = -slotDot (treeVec T) z by
        simp only [slotDot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]]
      linarith
  have hz'_orth : ∀ S ∈ Q, slotDot (cutSlotVec (F := ℝ) S) z' = 0 := by
    intro S hS
    dsimp only [z']
    split_ifs
    · exact hz_orth S hS
    · rw [show slotDot (cutSlotVec (F := ℝ) S) (-z) = -slotDot (cutSlotVec (F := ℝ) S) z by
        simp only [slotDot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]]
      rw [hz_orth S hS, neg_zero]
  have hz'_supp : ∀ e : EdgeSlot n, e ∉ supportEdges G → z' e = 0 := by
    intro e he
    dsimp only [z']
    split_ifs <;> simp [hz_supp e he]
  have hsupp_ne : (supportEdges G).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hzero : treeVec T = 0 := by
      ext e
      have hT_sub : T ⊆ supportEdges G := (Finset.mem_filter.mp hT.1).2.1
      have heT : e ∉ T := fun h => by
        have := hT_sub h; rw [hempty] at this; exact Finset.notMem_empty e this
      simp [treeVec, heT]
    rw [hzero, slotDot_zero_left] at hz'_pos
    exact lt_irrefl 0 hz'_pos
  let wMin : ℝ := ((supportEdges G).image G.w).min' (Finset.Nonempty.image hsupp_ne G.w)
  have hwMin_pos : 0 < wMin := by
    have hmem := Finset.min'_mem ((supportEdges G).image G.w) (Finset.Nonempty.image hsupp_ne G.w)
    obtain ⟨e, he, hwe⟩ := Finset.mem_image.mp hmem
    dsimp only [wMin]
    rw [← hwe]
    exact (mem_supportEdges G e).mp he
  let absImg := (supportEdges G).image (fun e => |z' e|)
  have habsImg_ne : absImg.Nonempty := Finset.Nonempty.image hsupp_ne (fun e => |z' e|)
  let M : ℝ := absImg.max' habsImg_ne + 1
  have hM_pos : 0 < M := by
    obtain ⟨e₀, he₀⟩ := hsupp_ne
    have hle : |z' e₀| ≤ absImg.max' habsImg_ne :=
      Finset.le_max' absImg |z' e₀| (Finset.mem_image_of_mem (fun e => |z' e|) he₀)
    have hnn : 0 ≤ |z' e₀| := abs_nonneg _
    dsimp only [M]
    linarith
  let eps : ℝ := wMin / (2 * M)
  have heps_pos : 0 < eps := div_pos hwMin_pos (by linarith)
  let G' : WeightedGraph n ℝ :=
    { w := fun e => G.w e + eps * z' e
      w_nonneg := fun e => by
        by_cases he : e ∈ supportEdges G
        · have hw_ge : wMin ≤ G.w e :=
            Finset.min'_le _ _ (Finset.mem_image_of_mem _ he)
          have hz_le : |z' e| ≤ M := by
            have hle := Finset.le_max' _ _ (Finset.mem_image_of_mem (fun e => |z' e|) he)
            dsimp only [M]
            linarith
          have hneg : -(eps * M) ≤ eps * z' e := by
            have h1 : -M ≤ z' e := neg_le_of_abs_le hz_le
            nlinarith
          have hepsM : eps * M = wMin / 2 := by
            dsimp only [eps]
            field_simp [hM_pos.ne']
          linarith
        · rw [hz'_supp e he, mul_zero, add_zero]
          exact G.w_nonneg e }
  have hsupp_eq : supportEdges G' = supportEdges G := by
    ext e
    simp only [mem_supportEdges]
    constructor
    · intro hpos
      by_contra hnot
      have hw0 : G.w e = 0 := le_antisymm (not_lt.mp hnot) (G.w_nonneg e)
      have hz0 : z' e = 0 := hz'_supp e (by simp [mem_supportEdges, hnot])
      dsimp only [G'] at hpos
      rw [hw0, hz0, mul_zero, add_zero] at hpos
      exact lt_irrefl 0 hpos
    · intro he
      have he' : e ∈ supportEdges G := (mem_supportEdges G e).mpr he
      have hw_ge : wMin ≤ G.w e := Finset.min'_le _ _ (Finset.mem_image_of_mem _ he')
      have hz_le : |z' e| ≤ M := by
        have hle := Finset.le_max' _ _ (Finset.mem_image_of_mem (fun e => |z' e|) he')
        dsimp only [M]
        linarith
      have hneg : -(eps * M) ≤ eps * z' e := by
        have h1 : -M ≤ z' e := neg_le_of_abs_le hz_le
        nlinarith
      have hepsM : eps * M = wMin / 2 := by
        dsimp only [eps]
        field_simp [hM_pos.ne']
      dsimp only [G']
      linarith
  have hsp_eq : spanningTreesOf G' = spanningTreesOf G := by
    ext E; simp [spanningTreesOf, hsupp_eq]
  have hconn' : (spanningTreesOf G').Nonempty := by rw [hsp_eq]; exact hconn
  have hagree : ∀ S ∈ Alg.traceQueries G, cutWeight G' S = cutWeight G S := by
    intro S hS
    rw [cutWeight_eq_slotDot_cutSlotVec, cutWeight_eq_slotDot_cutSlotVec]
    have hdot_eq : slotDot (cutSlotVec (F := ℝ) S) G'.w =
        slotDot (cutSlotVec (F := ℝ) S) G.w + eps * slotDot (cutSlotVec (F := ℝ) S) z' := by
      unfold slotDot
      calc ∑ e : EdgeSlot n, cutSlotVec (F := ℝ) S e * G'.w e
          = ∑ e : EdgeSlot n, (cutSlotVec (F := ℝ) S e * G.w e +
              eps * (cutSlotVec (F := ℝ) S e * z' e)) :=
            Finset.sum_congr rfl fun e _ => by dsimp [G']; ring
        _ = (∑ e : EdgeSlot n, cutSlotVec (F := ℝ) S e * G.w e) +
              eps * ∑ e : EdgeSlot n, cutSlotVec (F := ℝ) S e * z' e := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hdot_eq, hz'_orth S hS, mul_zero, add_zero]
  have hAlgeval := Alg.eval_eq_of_traceQueries_agree hagree
  rw [hAlg G' hconn', hAlg G hconn] at hAlgeval
  have hT_val' : treeWeight G T < treeWeight G' T := by
    unfold treeWeight
    have hdot_eq : slotDot (treeVec T) G'.w =
        slotDot (treeVec T) G.w + eps * slotDot (treeVec T) z' := by
      unfold slotDot
      calc ∑ e : EdgeSlot n, treeVec T e * G'.w e
          = ∑ e : EdgeSlot n, (treeVec T e * G.w e + eps * (treeVec T e * z' e)) :=
            Finset.sum_congr rfl fun e _ => by dsimp [G']; ring
        _ = (∑ e : EdgeSlot n, treeVec T e * G.w e) +
              eps * ∑ e : EdgeSlot n, treeVec T e * z' e := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hdot_eq]
    linarith [mul_pos heps_pos hz'_pos]
  have hT_in' : T ∈ spanningTreesOf G' := hsp_eq ▸ hT.1
  have hle_max : treeWeight G' T ≤ maxTreeWeight G' := treeWeight_le_maxTreeWeight G' hT_in'
  have hT_isMax : treeWeight G T = maxTreeWeight G := hT.2
  linarith

/-- Edge set of a simple path `L : List (Fin n)` through adjacent vertices. -/
def pathEdgeSet {n : ℕ} : List (Fin n) → Finset (EdgeSlot n)
  | [] => ∅
  | [_] => ∅
  | u :: v :: rest =>
      if h : u ≠ v then insert (mkEdge u v h) (pathEdgeSet (v :: rest))
      else pathEdgeSet (v :: rest)

/-- `pathEdgeSet` has at most `L.length - 1` edges, and exact cardinality `L.length - 1` when
`L.Nodup` and `L ≠ []`. -/
theorem pathEdgeSet_card_of_nodup {n : ℕ} :
    ∀ (L : List (Fin n)), L.Nodup → L ≠ [] → (pathEdgeSet L).card + 1 = L.length
  | [], _, hne => absurd rfl hne
  | [_], _, _ => rfl
  | u :: v :: rest, hnd, _ => by
      have huv : u ≠ v := fun h => by
        rw [List.nodup_cons] at hnd
        exact hnd.1 (h ▸ List.mem_cons_self)
      have hnd_tail : (v :: rest).Nodup := (List.nodup_cons.mp hnd).2
      have ih := pathEdgeSet_card_of_nodup (v :: rest) hnd_tail (List.cons_ne_nil v rest)
      have hnot_mem : mkEdge u v huv ∉ pathEdgeSet (v :: rest) := by
        have hmem_ep : ∀ (L' : List (Fin n)) (e : EdgeSlot n), e ∈ pathEdgeSet L' →
            e.1.1 ∈ L' ∧ e.1.2 ∈ L' := by
          intro L' e he
          induction L' with
          | nil => simp [pathEdgeSet] at he
          | cons x xs ihx =>
              cases xs with
              | nil => simp [pathEdgeSet] at he
              | cons y ys =>
                  unfold pathEdgeSet at he
                  split_ifs at he with hxy
                  · rcases Finset.mem_insert.mp he with rfl | he'
                    · unfold mkEdge
                      split_ifs <;> simp
                    · have := ihx he'
                      exact ⟨List.mem_cons_of_mem x this.1, List.mem_cons_of_mem x this.2⟩
                  · have := ihx he
                    exact ⟨List.mem_cons_of_mem x this.1, List.mem_cons_of_mem x this.2⟩
        intro hmem
        have hep := hmem_ep (v :: rest) (mkEdge u v huv) hmem
        have hu_mem : u ∈ v :: rest := by
          have h1 : (mkEdge u v huv).1.1 = u ∨ (mkEdge u v huv).1.2 = u := by
            unfold mkEdge; split_ifs <;> simp
          rcases h1 with h | h
          · exact h ▸ hep.1
          · exact h ▸ hep.2
        exact (List.nodup_cons.mp hnd).1 hu_mem
      unfold pathEdgeSet
      split_ifs
      rw [Finset.card_insert_of_notMem hnot_mem]
      simp only [List.length_cons] at ih ⊢
      omega

/-- Any path covering all vertices of `Fin n` has a crossing edge in `pathEdgeSet L` for every
nontrivial cut `S`. -/
theorem pathEdgeSet_connected {n : ℕ} (L : List (Fin n)) (hcov : ∀ x : Fin n, x ∈ L) :
    EdgeSetConnected n (pathEdgeSet L) := by
  intro S hS
  obtain ⟨u, hu⟩ := hS.1
  have hv_ex : ∃ v : Fin n, v ∉ S := by
    by_contra hnone
    push Not at hnone
    exact hS.2 (Finset.eq_univ_iff_forall.mpr hnone)
  obtain ⟨v, hv⟩ := hv_ex
  have hwalk : ∀ (L' : List (Fin n)) (x y : Fin n), x ∈ L' → y ∈ L' → (x ∈ S) ≠ (y ∈ S) →
      ∃ e ∈ pathEdgeSet L', edgeCrosses S e := by
    intro L'
    induction L' with
    | nil => intro _ _ hx; simp at hx
    | cons a as iha =>
        intro x y hx hy hne
        cases as with
        | nil =>
            simp only [List.mem_singleton] at hx hy
            subst hx; subst hy; exact absurd rfl hne
        | cons b bs =>
            by_cases hab : a = b
            · have hx' : x ∈ b :: bs := by
                rcases List.mem_cons.mp hx with rfl | h
                · rw [hab]; exact List.mem_cons_self
                · exact h
              have hy' : y ∈ b :: bs := by
                rcases List.mem_cons.mp hy with rfl | h
                · rw [hab]; exact List.mem_cons_self
                · exact h
              obtain ⟨e, he, hcr⟩ := iha x y hx' hy' hne
              refine ⟨e, ?_, hcr⟩
              unfold pathEdgeSet
              split_ifs
              · exact Finset.mem_insert_of_mem he
              · exact he
            · by_cases hcr_ab : (a ∈ S) ≠ (b ∈ S)
              · refine ⟨mkEdge a b hab, ?_, ?_⟩
                · unfold pathEdgeSet
                  split_ifs with h
                  · exact Finset.mem_insert_self _ _
                  · exact absurd hab h
                · rw [edgeCrosses_mkEdge]; exact hcr_ab
              · have h_eq : (a ∈ S) ↔ (b ∈ S) := iff_of_eq (not_ne_iff.mp hcr_ab)
                let x' : Fin n := if x = a then b else x
                let y' : Fin n := if y = a then b else y
                have hx' : x' ∈ b :: bs := by
                  dsimp only [x']
                  rcases List.mem_cons.mp hx with rfl | h
                  · simp [List.mem_cons_self]
                  · split_ifs
                    · exact List.mem_cons_self
                    · exact h
                have hy' : y' ∈ b :: bs := by
                  dsimp only [y']
                  rcases List.mem_cons.mp hy with rfl | h
                  · simp [List.mem_cons_self]
                  · split_ifs
                    · exact List.mem_cons_self
                    · exact h
                have hne' : (x' ∈ S) ≠ (y' ∈ S) := by
                  dsimp only [x', y']
                  split_ifs with hxa hya hya <;> simp [h_eq, hne, hxa, hya] at * <;> exact hne
                obtain ⟨e, he, hcr⟩ := iha x' y' hx' hy' hne'
                refine ⟨e, ?_, hcr⟩
                unfold pathEdgeSet
                split_ifs with h
                · exact Finset.mem_insert_of_mem he
                · exact absurd hab h
  exact hwalk L u v (hcov u) (hcov v) (by simp [hu, hv])

/-- `pathEdgeSet L` is a spanning tree of `K_n` whenever `L` is `Nodup` of length `n` (`n ≥ 1`). -/
theorem pathEdgeSet_isMST_completeGraph {n : ℕ} (hn : 1 ≤ n) (L : List (Fin n))
    (hnd : L.Nodup) (hlen : L.length = n) :
    IsMST (completeGraph n ℝ) (pathEdgeSet L) := by
  have hcov : ∀ x : Fin n, x ∈ L := by
    intro x
    have hcard : L.toFinset.card = n := by rw [List.toFinset_card_of_nodup hnd, hlen]
    have huniv : L.toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hcard, Fintype.card_fin])
    rw [← List.mem_toFinset, huniv]
    exact Finset.mem_univ x
  have hne : L ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  have hst : IsSpanningTree n (pathEdgeSet L) := by
    refine ⟨?_, pathEdgeSet_connected L hcov⟩
    rw [pathEdgeSet_card_of_nodup L hnd hne, hlen]
  have hsupp : pathEdgeSet L ⊆ supportEdges (completeGraph n ℝ) := by
    intro e _; simp [mem_supportEdges, completeGraph]
  have hin : pathEdgeSet L ∈ spanningTreesOf (completeGraph n ℝ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp, hst⟩
  have hwt : ∀ E ∈ spanningTreesOf (completeGraph n ℝ),
      treeWeight (completeGraph n ℝ) E = (n - 1 : ℕ) := by
    intro E hE
    have hcard : E.card + 1 = n := (Finset.mem_filter.mp hE).2.2.1
    unfold treeWeight slotDot treeVec completeGraph
    simp only [mul_one, Finset.sum_boole]
    have hflt : (Finset.univ.filter fun e => e ∈ E) = E := by
      ext e; simp
    rw [hflt]
    have hc : E.card = n - 1 := by omega
    rw [hc]
  refine ⟨hin, ?_⟩
  apply le_antisymm (treeWeight_le_maxTreeWeight (completeGraph n ℝ) hin)
  unfold maxTreeWeight
  have hne_sp : (spanningTreesOf (completeGraph n ℝ)).Nonempty := ⟨pathEdgeSet L, hin⟩
  split_ifs
  have hmax_mem := Finset.max'_mem ((spanningTreesOf (completeGraph n ℝ)).image
      (treeWeight (completeGraph n ℝ))) (Finset.Nonempty.image hne_sp _)
  obtain ⟨E, hE, hEeq⟩ := Finset.mem_image.mp hmax_mem
  rw [← hEeq, hwt E hE, hwt (pathEdgeSet L) hin]

/-- Path-swap edge identity: for `L` disjoint from `[a, b, c]` with `a, b, c` pairwise distinct,
`treeVec (pathEdgeSet (L ++ [a, b, c])) - treeVec (pathEdgeSet (L ++ [a, c, b])) =
pairSlotVec a b hab - pairSlotVec a c hac`. -/
private theorem pathEdgeSet_swap_diff {n : ℕ} (L : List (Fin n)) (hLnd : L.Nodup)
    (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (haL : a ∉ L) (hbL : b ∉ L) (hcL : c ∉ L) :
    treeVec (pathEdgeSet (L ++ [a, b, c])) - treeVec (pathEdgeSet (L ++ [a, c, b])) =
      pairSlotVec a b hab - pairSlotVec a c hac := by
  have happend : ∀ (M : List (Fin n)) (x y z : Fin n)
      (_ : M.Nodup) (hxM : x ∉ M) (_ : y ∉ M) (_ : z ∉ M) (hxy : x ≠ y) (hyz : y ≠ z),
      pathEdgeSet (M ++ [x, y, z]) =
        insert (mkEdge x y hxy) (insert (mkEdge y z hyz)
          (if hM : M = [] then ∅
           else insert (mkEdge (M.getLast hM) x (fun heq => hxM (heq ▸ List.getLast_mem hM)))
             (pathEdgeSet M))) := by
    intro M
    induction M with
    | nil =>
        intro x y z _ _ _ _ hxy hyz
        simp [pathEdgeSet, hxy, hyz]
    | cons u us ih =>
        intro x y z hnd hx hy hz hxy hyz
        have hnd' : us.Nodup := (List.nodup_cons.mp hnd).2
        have hx' : x ∉ us := fun h => hx (List.mem_cons_of_mem u h)
        have hy' : y ∉ us := fun h => hy (List.mem_cons_of_mem u h)
        have hz' : z ∉ us := fun h => hz (List.mem_cons_of_mem u h)
        cases us with
        | nil =>
            have hux : u ≠ x := fun h => hx (h ▸ List.mem_cons_self)
            simp [pathEdgeSet, hux, hxy, hyz]
            ext e; simp [Finset.mem_insert]; tauto
        | cons v vs =>
            have huv : u ≠ v := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
            have ih' := ih x y z hnd' hx' hy' hz' hxy hyz
            have hne1 : (u :: v :: vs) ≠ [] := List.cons_ne_nil _ _
            have hne2 : (v :: vs) ≠ [] := List.cons_ne_nil _ _
            have hstep : pathEdgeSet ((u :: v :: vs) ++ [x, y, z]) =
                insert (mkEdge u v huv) (pathEdgeSet ((v :: vs) ++ [x, y, z])) := by
              rw [List.cons_append, List.cons_append]
              change (if h : u ≠ v then insert (mkEdge u v h) (pathEdgeSet (v :: (vs ++ [x, y, z])))
                else pathEdgeSet (v :: (vs ++ [x, y, z]))) = _
              split_ifs
              rfl
            rw [hstep, ih']
            simp only [hne1, hne2, ↓reduceDIte]
            have hlast : (u :: v :: vs).getLast hne1 = (v :: vs).getLast hne2 := by
              simp [List.getLast_cons hne2]
            rw [Finset.insert_comm (mkEdge u v huv)]
            congr 1
            rw [Finset.insert_comm (mkEdge u v huv)]
            congr 1
            rw [Finset.insert_comm (mkEdge u v huv)]
            congr 1
            ext e
            simp [Finset.mem_insert, pathEdgeSet, huv, hlast]
  have h1 := happend L a b c hLnd haL hbL hcL hab hbc
  have h2 := happend L a c b hLnd haL hcL hbL hac hbc.symm
  let base : Finset (EdgeSlot n) :=
    if hL : L = [] then ∅
    else insert (mkEdge (L.getLast hL) a (fun heq => haL (heq ▸ List.getLast_mem hL)))
      (pathEdgeSet L)
  have hcb : mkEdge c b hbc.symm = mkEdge b c hbc := mkEdge_symm c b hbc.symm
  have hnot_ab : mkEdge a b hab ∉ base := by
    intro hmem
    dsimp only [base] at hmem
    split_ifs at hmem with hL
    · exact Finset.notMem_empty _ hmem
    · rcases Finset.mem_insert.mp hmem with heq | hmem'
      · rw [mkEdge_eq_iff] at heq
        rcases heq with ⟨h1', _⟩ | ⟨_, h2'⟩
        · exact haL (h1'.symm ▸ List.getLast_mem hL)
        · exact hbL (h2'.symm ▸ List.getLast_mem hL)
      · have hmem_ep : ∀ (L' : List (Fin n)) (e : EdgeSlot n), e ∈ pathEdgeSet L' →
            e.1.1 ∈ L' ∧ e.1.2 ∈ L' := by
          intro L' e he
          induction L' with
          | nil => simp [pathEdgeSet] at he
          | cons x xs ihx =>
              cases xs with
              | nil => simp [pathEdgeSet] at he
              | cons y ys =>
                  unfold pathEdgeSet at he
                  split_ifs at he with hxy
                  · rcases Finset.mem_insert.mp he with rfl | he'
                    · unfold mkEdge; split_ifs <;> simp
                    · have := ihx he'
                      exact ⟨List.mem_cons_of_mem x this.1, List.mem_cons_of_mem x this.2⟩
                  · have := ihx he
                    exact ⟨List.mem_cons_of_mem x this.1, List.mem_cons_of_mem x this.2⟩
        have hep := hmem_ep L (mkEdge a b hab) hmem'
        have ha_mem : a ∈ L := by
          have : (mkEdge a b hab).1.1 = a ∨ (mkEdge a b hab).1.2 = a := by
            unfold mkEdge; split_ifs <;> simp
          rcases this with h | h <;> [exact h ▸ hep.1; exact h ▸ hep.2]
        exact haL ha_mem
  have hnot_ac : mkEdge a c hac ∉ base := by
    intro hmem
    dsimp only [base] at hmem
    split_ifs at hmem with hL
    · exact Finset.notMem_empty _ hmem
    · rcases Finset.mem_insert.mp hmem with heq | hmem'
      · rw [mkEdge_eq_iff] at heq
        rcases heq with ⟨h1', _⟩ | ⟨_, h2'⟩
        · exact haL (h1'.symm ▸ List.getLast_mem hL)
        · exact hcL (h2'.symm ▸ List.getLast_mem hL)
      · have hmem_ep : ∀ (L' : List (Fin n)) (e : EdgeSlot n), e ∈ pathEdgeSet L' →
            e.1.1 ∈ L' ∧ e.1.2 ∈ L' := by
          intro L' e he
          induction L' with
          | nil => simp [pathEdgeSet] at he
          | cons x xs ihx =>
              cases xs with
              | nil => simp [pathEdgeSet] at he
              | cons y ys =>
                  unfold pathEdgeSet at he
                  split_ifs at he with hxy
                  · rcases Finset.mem_insert.mp he with rfl | he'
                    · unfold mkEdge; split_ifs <;> simp
                    · have := ihx he'
                      exact ⟨List.mem_cons_of_mem x this.1, List.mem_cons_of_mem x this.2⟩
                  · have := ihx he
                    exact ⟨List.mem_cons_of_mem x this.1, List.mem_cons_of_mem x this.2⟩
        have hep := hmem_ep L (mkEdge a c hac) hmem'
        have ha_mem : a ∈ L := by
          have : (mkEdge a c hac).1.1 = a ∨ (mkEdge a c hac).1.2 = a := by
            unfold mkEdge; split_ifs <;> simp
          rcases this with h | h <;> [exact h ▸ hep.1; exact h ▸ hep.2]
        exact haL ha_mem
  have hne_ab_ac : mkEdge a b hab ≠ mkEdge a c hac := by
    intro heq
    rw [mkEdge_eq_iff] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨hac', hab'⟩
    · exact hbc rfl
    · exact hab hab'.symm
  have hne_ab_bc : mkEdge a b hab ≠ mkEdge b c hbc := by
    intro heq
    rw [mkEdge_eq_iff] at heq
    rcases heq with ⟨hab', _⟩ | ⟨hac', _⟩
    · exact hab hab'
    · exact hac hac'
  have hne_ac_bc : mkEdge a c hac ≠ mkEdge b c hbc := by
    intro heq
    rw [mkEdge_eq_iff] at heq
    rcases heq with ⟨hab', _⟩ | ⟨_, hcb'⟩
    · exact hab hab'
    · exact hbc hcb'.symm
  ext e
  simp only [Pi.sub_apply, treeVec, pairSlotVec]
  rw [h1, h2]
  change (if e ∈ insert (mkEdge a b hab) (insert (mkEdge b c hbc) base) then 1 else 0) -
      (if e ∈ insert (mkEdge a c hac) (insert (mkEdge c b hbc.symm) base) then 1 else 0) =
    (if e = mkEdge a b hab then 1 else 0) - (if e = mkEdge a c hac then 1 else 0)
  rw [hcb]
  simp only [Finset.mem_insert]
  by_cases he1 : e = mkEdge a b hab
  · subst he1
    simp [hne_ab_bc, hne_ab_ac, hnot_ab]
  · by_cases he2 : e = mkEdge a c hac
    · subst he2
      simp [hne_ab_ac.symm, hne_ac_bc, hnot_ac]
    · by_cases he3 : e = mkEdge b c hbc
      · subst he3; simp [hne_ab_bc.symm, hne_ac_bc.symm]
      · by_cases he4 : e ∈ base <;> simp [he1, he2, he3, he4]

/-- **Lemma A.11 (`lemA11_kn_maxTreeDim`):** for `n ≥ 3`, the max-tree dimension of `K_n` is
`Nat.choose n 2` (so `maxTreeSpace K_n = ⊤`). -/
theorem lemA11_kn_maxTreeDim {n : ℕ} (hn : 3 ≤ n) :
    maxTreeSpace (completeGraph n ℝ) = ⊤ ∧
    maxTreeDim (completeGraph n ℝ) = Nat.choose n 2 := by
  have hstep1 : ∀ (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c),
      pairSlotVec a b hab - pairSlotVec a c hac ∈ maxTreeSpace (completeGraph n ℝ) := by
    intro a b c hab hac
    by_cases hbc : b = c
    · subst hbc; simp [pairSlotVec]
    · let R : Finset (Fin n) := Finset.univ \ {a, b, c}
      let L : List (Fin n) := R.toList
      have hLnd : L.Nodup := Finset.nodup_toList R
      have haL : a ∉ L := fun h => by
        have := Finset.mem_sdiff.mp (Finset.mem_toList.mp h); simp at this
      have hbL : b ∉ L := fun h => by
        have := Finset.mem_sdiff.mp (Finset.mem_toList.mp h); simp at this
      have hcL : c ∉ L := fun h => by
        have := Finset.mem_sdiff.mp (Finset.mem_toList.mp h); simp at this
      have h3card : ({a, b, c} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hbc]
        · simp [hab, hac]
      have hLlen : L.length = n - 3 := by
        rw [Finset.length_toList]
        simp only [R]
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, h3card]
      have hnd1 : (L ++ [a, b, c]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hLnd, ?_, ?_⟩
        · simp [hab, hac, hbc]
        · intro x hx y hy heq
          subst heq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl
          · exact haL hx
          · exact hbL hx
          · exact hcL hx
      have hnd2 : (L ++ [a, c, b]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hLnd, ?_, ?_⟩
        · simp [hab, hac, Ne.symm hbc]
        · intro x hx y hy heq
          subst heq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl
          · exact haL hx
          · exact hcL hx
          · exact hbL hx
      have hlen1 : (L ++ [a, b, c]).length = n := by simp [hLlen]; omega
      have hlen2 : (L ++ [a, c, b]).length = n := by simp [hLlen]; omega
      have hmst1 := pathEdgeSet_isMST_completeGraph (by omega) (L ++ [a, b, c]) hnd1 hlen1
      have hmst2 := pathEdgeSet_isMST_completeGraph (by omega) (L ++ [a, c, b]) hnd2 hlen2
      have hin1 : treeVec (pathEdgeSet (L ++ [a, b, c])) ∈ maxTreeSpace (completeGraph n ℝ) :=
        Submodule.subset_span ⟨_, hmst1, rfl⟩
      have hin2 : treeVec (pathEdgeSet (L ++ [a, c, b])) ∈ maxTreeSpace (completeGraph n ℝ) :=
        Submodule.subset_span ⟨_, hmst2, rfl⟩
      rw [← pathEdgeSet_swap_diff L hLnd a b c hab hac hbc haL hbL hcL]
      exact Submodule.sub_mem _ hin1 hin2
  have hstep2 : ∀ (a b c d : Fin n) (hab : a ≠ b) (hcd : c ≠ d),
      pairSlotVec a b hab - pairSlotVec c d hcd ∈ maxTreeSpace (completeGraph n ℝ) := by
    intro a b c d hab hcd
    by_cases hac : a = c
    · subst hac; exact hstep1 a b d hab hcd
    · have hp1 := hstep1 a b c hab hac
      have hp2 := hstep1 c a d (Ne.symm hac) hcd
      have hsym : pairSlotVec c a (Ne.symm hac) = pairSlotVec a c hac := by
        ext e; simp only [pairSlotVec]; rw [mkEdge_symm]
      rw [hsym] at hp2
      have hadd : (pairSlotVec a b hab - pairSlotVec a c hac) +
          (pairSlotVec a c hac - pairSlotVec c d hcd) =
          pairSlotVec a b hab - pairSlotVec c d hcd := by abel
      rw [← hadd]
      exact Submodule.add_mem _ hp1 hp2
  have hstep3 : ∀ (a b : Fin n) (hab : a ≠ b),
      pairSlotVec a b hab ∈ maxTreeSpace (completeGraph n ℝ) := by
    intro a b hab
    let L0 : List (Fin n) := List.finRange n
    have hnd0 : L0.Nodup := List.nodup_finRange n
    have hlen0 : L0.length = n := List.length_finRange
    have hmst0 := pathEdgeSet_isMST_completeGraph (by omega) L0 hnd0 hlen0
    let T0 := pathEdgeSet L0
    have hT0_in : treeVec T0 ∈ maxTreeSpace (completeGraph n ℝ) :=
      Submodule.subset_span ⟨T0, hmst0, rfl⟩
    have hsum_diff : (∑ e ∈ T0, (pairSlotVec a b hab - pairSlotVec e.1.1 e.1.2 (ne_of_lt e.2))) ∈
        maxTreeSpace (completeGraph n ℝ) :=
      Submodule.sum_mem _ fun e _ => hstep2 a b e.1.1 e.1.2 hab (ne_of_lt e.2)
    have hT0_vec : treeVec T0 =
        ∑ e ∈ T0, pairSlotVec e.1.1 e.1.2 (ne_of_lt e.2) := by
      ext e
      simp only [Finset.sum_apply, pairSlotVec, mkEdge_eta, treeVec]
      by_cases he : e ∈ T0
      · rw [Finset.sum_eq_single e]
        · simp [he]
        · intro e' _ hne; simp [hne.symm]
        · intro hnot; exact absurd he hnot
      · rw [Finset.sum_eq_zero]
        · simp [he]
        · intro e' he'
          have hne : e' ≠ e := fun h => he (h ▸ he')
          simp [hne.symm]
    have hsum_eq : (∑ e ∈ T0, (pairSlotVec a b hab - pairSlotVec e.1.1 e.1.2 (ne_of_lt e.2))) +
        treeVec T0 = (T0.card : ℝ) • pairSlotVec a b hab := by
      rw [Finset.sum_sub_distrib, ← hT0_vec, sub_add_cancel]
      ext e
      simp [Finset.sum_const, nsmul_eq_mul]
    have hmul_in : (T0.card : ℝ) • pairSlotVec a b hab ∈ maxTreeSpace (completeGraph n ℝ) := by
      rw [← hsum_eq]
      exact Submodule.add_mem _ hsum_diff hT0_in
    have hcard_eq : T0.card + 1 = n := (Finset.mem_filter.mp hmst0.1).2.2.1
    have hcard_pos : 0 < T0.card := by omega
    have hne : (T0.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    have hdiv := Submodule.smul_mem (maxTreeSpace (completeGraph n ℝ)) ((T0.card : ℝ)⁻¹) hmul_in
    simpa [smul_smul, inv_mul_cancel₀ hne] using hdiv
  have htop : maxTreeSpace (completeGraph n ℝ) = ⊤ := by
    rw [eq_top_iff, ← span_pairSlotVec_eq_top n, Submodule.span_le]
    rintro v ⟨a, b, hab, rfl⟩
    exact hstep3 a b hab
  refine ⟨htop, ?_⟩
  unfold maxTreeDim
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, card_edgeSlot]

/-- **MSF Deterministic Query Lower Bound (`Appendix A.1`):** any deterministic `CutQueryTree`
computing the maximum spanning tree weight of every connected weighted graph on `n ≥ 3` vertices
requires at least `Nat.choose n 2` queries. -/
theorem thmA1_msf_query_lb {n d : ℕ} (hn : 3 ≤ n)
    {Alg : CutQueryTree n ℝ ℝ d} (hAlg : SolvesExactMSTWeight n Alg) :
    Nat.choose n 2 ≤ d := by
  have hmst := pathEdgeSet_isMST_completeGraph (by omega) (List.finRange n)
    (List.nodup_finRange n) List.length_finRange
  have hconn : (spanningTreesOf (completeGraph n ℝ)).Nonempty := ⟨_, hmst.1⟩
  have hle := lemA10_maxTreeDim_le_queries (completeGraph n ℝ) hconn hAlg
  rw [(lemA11_kn_maxTreeDim hn).2] at hle
  exact hle

end AppendixA1

end PNP.PRW24ExactMaxCutTreeDimCore
